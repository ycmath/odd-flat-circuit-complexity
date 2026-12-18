#!/usr/bin/env python3
"""Deterministic temp-dir LaTeX builder and strict gate runner for Companion Release 29.

All pdflatex/bibtex runs execute inside fresh operating-system temporary directories
(``tempfile.TemporaryDirectory``) strictly outside the repository root. Dry-run modes
(``--check-only`` and ``--no-gates``) leave the repository strictly read-only without
invoking cleanup. Page rendering executes in an ephemeral temporary directory first and
replaces only explicitly owned ``page-NNN.png`` files in ``--render-dir`` upon success.
"""

from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

if not __debug__:
    raise RuntimeError(
        "python -O (__debug__ == False) is not permitted for build_paper.py"
    )

PAPER_DIR = Path(__file__).resolve().parent
REPO_ROOT = PAPER_DIR.parent
DEFAULT_PDF_NAME = "odd_flat_circuit_complexity_v1_0.pdf"
DEFAULT_PDF = PAPER_DIR / DEFAULT_PDF_NAME
STAGED_PDF_NAME = f".{DEFAULT_PDF_NAME}.tmp"
NUM_SCRIPT = PAPER_DIR / "verify_paper_numbers.py"
SOURCE_DATE_EPOCH_DEFAULT = "1797552000"  # 2026-12-18T00:00:00Z

SKIP_NAMES = frozenset(
    {
        DEFAULT_PDF_NAME,
        STAGED_PDF_NAME,
        "__pycache__",
        "build_paper.py",
        "verify_paper_numbers.py",
        "number_manifest.json",
    }
)
KNOWN_BUILD_ARTIFACTS: tuple[str, ...] = (
    "paper.aux",
    "paper.bbl",
    "paper.blg",
    "paper.log",
    "paper.out",
    "paper.toc",
    "paper.fls",
    "paper.fdb_latexmk",
    "paper.synctex.gz",
    STAGED_PDF_NAME,
)
CACHE_DIR_NAMES = frozenset({"__pycache__", ".ruff_cache", ".pytest_cache"})

RE_OWNED_PAGE_PNG = re.compile(r"^page-\d+\.png$")
RE_PDF_NAME_TOKEN = re.compile(rb"/([^\x00\t\n\f\r ()<>\[\]{}/%]+)")
RE_PDF_HEX_ESC = re.compile(rb"#([0-9A-Fa-f]{2})")
PDF_WS_BYTES = frozenset(b"\x00\t\n\f\r ")
RE_OVERFULL = re.compile(r"Overfull \\[hv]box.*")
RE_UNDERFULL = re.compile(r"Underfull \\[hv]box.*")
RE_UNDEF = re.compile(
    r"(?i)(?:Reference|Citation).*undefined"
    r"|There were undefined (?:references|citations)"
    r"|There were multiply-defined labels"
    r"|Label .* multiply defined"
)
RE_RERUN = re.compile(r"(?i)rerun to get .* right|label\(s\) may have changed")
RE_GENERIC_WARN = re.compile(
    r"(?m)^(?:LaTeX|LaTeX Font|Class [^:\n]+|Package [^:\n]+)\s+Warning:.*"
    r"|^Missing character:.*"
)
RE_BIB_WARN = re.compile(
    r"(?i)Warning--|I couldn't open|I found no|error message|There (?:was|were) \d+ error"
)
RE_DRIVE_PATH = re.compile(r"(?<![A-Za-z0-9_])[A-Za-z]:[/\\](?=[A-Za-z0-9._~$-])")

GENERIC_HOST_BSLASH: tuple[str, ...] = tuple(
    a + b
    for a, b in (
        ("d:", "\\etc"),
        ("c:", "\\users"),
        (".gem", "ini"),
    )
)
GENERIC_HOST_POSIX: tuple[str, ...] = tuple(
    a + b
    for a, b in (
        ("/us", "ers/"),
        ("/ho", "me/"),
    )
)


def _assert_clean_tree(root: Path) -> None:
    """Strictly read-only check that no builder artifacts or Python cache dirs exist under root."""
    for name in KNOWN_BUILD_ARTIFACTS:
        p = root / name
        if p.exists():
            raise RuntimeError(f"Stale build artifact present in paper/: {name}")
    for p in root.rglob("*"):
        if p.is_dir() and p.name in CACHE_DIR_NAMES:
            rel = p.relative_to(root).as_posix()
            raise RuntimeError(f"Cache directory present in paper/: {rel}")


def _clean_stale(root: Path) -> None:
    """Remove only explicitly known builder-generated files and Python cache dirs in paper/."""
    for name in KNOWN_BUILD_ARTIFACTS:
        p = root / name
        if p.is_file():
            p.unlink()
    for cache_name in CACHE_DIR_NAMES:
        for d in list(root.rglob(cache_name)):
            if d.is_dir():
                shutil.rmtree(d)


def _check_hygiene_and_preamble(root: Path) -> None:
    """Verify LF-only UTF-8 text across paper/ and required deterministic PDF preamble directives."""
    for p in sorted(root.rglob("*")):
        if p.is_file() and p.suffix.lower() in (".tex", ".bib", ".py", ".json", ".md"):
            raw = p.read_bytes()
            rel = p.relative_to(REPO_ROOT).as_posix()
            if raw.startswith(b"\xef\xbb\xbf"):
                raise RuntimeError(f"UTF-8 BOM detected in {rel}")
            if b"\r" in raw:
                raise RuntimeError(f"CR byte detected in {rel}")
            try:
                raw.decode("utf-8")
            except UnicodeDecodeError as exc:
                raise RuntimeError(f"Non-UTF-8 encoding in {rel}") from exc

    tex_root = root / "paper.tex"
    if not tex_root.is_file():
        raise FileNotFoundError("Missing required manuscript root: paper/paper.tex")
    tex_txt = tex_root.read_text(encoding="utf-8")
    for directive in (r"\pdfinfoomitdate=1", r"\pdftrailerid{}"):
        if directive not in tex_txt:
            raise RuntimeError(
                f"paper/paper.tex must include {directive} for byte-deterministic PDF output"
            )


def _raise_walk_error(exc: OSError) -> None:
    raise RuntimeError(
        f"Directory traversal failed during repository validation ({exc.__class__.__name__})"
    ) from exc


def _iter_repo_files() -> list[Path]:
    out: list[Path] = []
    lean_resolved = (REPO_ROOT / "lean").resolve()
    for dirpath, dirnames, filenames in os.walk(REPO_ROOT, onerror=_raise_walk_error):
        dirnames[:] = [
            d
            for d in dirnames
            if d != ".git"
            and not (d == ".lake" and Path(dirpath).resolve() == lean_resolved)
        ]
        dp = Path(dirpath)
        for fn in filenames:
            out.append(dp / fn)
    return out


def _assert_outside_repo(path: Path, label: str) -> Path:
    """Validate that path (expanded absolute & resolved) lies strictly outside REPO_ROOT (F17)."""
    repo_resolved = REPO_ROOT.resolve()
    expanded = path.expanduser()
    abs_path = Path(os.path.abspath(expanded))
    resolved = abs_path.resolve(strict=False)
    if resolved == repo_resolved or repo_resolved in resolved.parents:
        raise ValueError(f"{label} must lie strictly outside repository root: {path}")
    for cand in (abs_path, *abs_path.parents, resolved, *resolved.parents):
        if cand.exists():
            if os.path.samefile(cand, REPO_ROOT):
                raise ValueError(
                    f"{label} aliases repository root via filesystem link: {path}"
                )
    return resolved


def _validate_external_output_file(raw_path: Path, label: str) -> Path:
    """Canonicalize and validate a single external output file target, rejecting symlinks & dirs (F13)."""
    expanded = raw_path.expanduser()
    abs_path = Path(os.path.abspath(expanded))
    if expanded.is_symlink() or abs_path.is_symlink():
        raise ValueError(f"{label} must not be a symlink (including dangling symlinks): {raw_path}")
    resolved = _assert_outside_repo(abs_path, label)
    if resolved.is_symlink():
        raise ValueError(f"{label} resolves to a symlink: {raw_path}")
    if resolved.exists() and resolved.is_dir():
        raise ValueError(f"{label} is an existing directory: {resolved}")
    _assert_not_samefile_as_repo(resolved, label)
    return resolved


def _assert_not_samefile_as_repo(target: Path, label: str) -> None:
    """Reject existing target paths sharing OS file identity (e.g. hard links) with any repository file."""
    if not target.exists():
        return
    if os.path.samefile(target, REPO_ROOT):
        raise ValueError(f"{label} shares file identity with repository root")
    for repo_file in _iter_repo_files():
        if repo_file.exists() and os.path.samefile(target, repo_file):
            rel = repo_file.relative_to(REPO_ROOT).as_posix()
            raise ValueError(f"{label} shares file identity with repository file {rel}")


def _select_external_temp_base() -> Path:
    """Return the active OS temporary base directory after confirming it lies strictly outside REPO_ROOT."""
    return _assert_outside_repo(
        Path(tempfile.gettempdir()), "temporary build base directory"
    )


def _collect_box_hits(log_txt: str, pattern: re.Pattern[str]) -> list[str]:
    cur_file = "paper.tex"
    hits: list[str] = []
    for ln in log_txt.splitlines():
        for fm in re.finditer(r"\((?:\./)?((?:sections|figures)/[^)\s]+\.tex)", ln):
            cur_file = fm.group(1)
        for m in pattern.finditer(ln):
            hits.append(f"[{cur_file}] {m.group(0)}")
    return hits


def _check_logs(log_txt: str, blg_txt: str, *, allow_underfull: bool = False) -> None:
    """Enforce zero overfull/underfull boxes, zero undefined refs/citations, and zero BibTeX warnings."""
    overfull = _collect_box_hits(log_txt, RE_OVERFULL)
    if overfull:
        raise RuntimeError("Overfull boxes detected:\n" + "\n".join(overfull[:30]))

    if not allow_underfull:
        underfull = _collect_box_hits(log_txt, RE_UNDERFULL)
        if underfull:
            raise RuntimeError("Underfull boxes detected:\n" + "\n".join(underfull[:30]))

    undef = RE_UNDEF.findall(log_txt)
    if undef:
        raise RuntimeError(
            "Undefined/multiply-defined references or citations:\n" + "\n".join(undef)
        )

    rerun = RE_RERUN.findall(log_txt)
    if rerun:
        raise RuntimeError("LaTeX rerun warning persisted:\n" + "\n".join(rerun))

    generic_warn = RE_GENERIC_WARN.findall(log_txt)
    if generic_warn:
        raise RuntimeError(
            "LaTeX/package warnings or missing characters:\n" + "\n".join(generic_warn[:30])
        )

    if blg_txt and RE_BIB_WARN.search(blg_txt):
        bad_lines = [ln for ln in blg_txt.splitlines() if RE_BIB_WARN.search(ln)]
        raise RuntimeError(
            "BibTeX warnings/errors in paper.blg:\n" + "\n".join(bad_lines or [blg_txt])
        )


def _check_fonts(pdf_path: Path) -> None:
    """Verify all PDF fonts are embedded and zero Type 3 bitmap fonts are present."""
    pdffonts_bin = shutil.which("pdffonts")
    if pdffonts_bin is None:
        raise RuntimeError("pdffonts is required to verify PDF font embedding")
    r = subprocess.run(
        [pdffonts_bin, str(pdf_path)],
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if r.returncode != 0:
        raise RuntimeError(f"pdffonts failed: {r.stderr}")
    lines = [ln for ln in r.stdout.splitlines()[2:] if ln.strip()]
    if not lines:
        raise RuntimeError("pdffonts reported no font entries")
    for ln in lines:
        if "Type 3" in ln:
            raise RuntimeError(f"Type 3 bitmap font detected: {ln}")
        cols = ln.split()
        if len(cols) < 6 or cols[-5] not in ("yes", "no"):
            raise RuntimeError(f"Could not parse pdffonts row: {ln}")
        if cols[-5] != "yes":
            raise RuntimeError(f"Non-embedded font in PDF: {ln}")


def _decode_pdf_name(raw_name: bytes) -> bytes:
    if b"#" not in raw_name:
        return raw_name
    return RE_PDF_HEX_ESC.sub(lambda m: bytes([int(m.group(1), 16)]), raw_name)


def _skip_pdf_ws_and_comments(pdf_bytes: bytes, pos: int) -> int:
    n = len(pdf_bytes)
    while pos < n:
        b = pdf_bytes[pos]
        if b in PDF_WS_BYTES:
            pos += 1
        elif b == 0x25:  # '%' comment until CR or LF
            pos += 1
            while pos < n and pdf_bytes[pos] not in (0x0A, 0x0D):
                pos += 1
        else:
            break
    return pos


def check_pdf_raw_reproducibility(pdf_bytes: bytes) -> None:
    """Reject /CreationDate, /ModDate, comment/hex-variant /ID [...], and generic host paths (F14)."""
    for m in RE_PDF_NAME_TOKEN.finditer(pdf_bytes):
        name = _decode_pdf_name(m.group(1))
        if name in (b"CreationDate", b"ModDate"):
            raise RuntimeError(
                f"Non-deterministic PDF token /{name.decode('ascii')} present in output"
            )
        if name == b"ID":
            nxt = _skip_pdf_ws_and_comments(pdf_bytes, m.end())
            if nxt < len(pdf_bytes) and pdf_bytes[nxt : nxt + 1] == b"[":
                raise RuntimeError("Non-deterministic PDF trailer /ID [...] token present in output")

    low_bytes = pdf_bytes.lower()
    for tok in GENERIC_HOST_BSLASH:
        if tok.encode("ascii") in low_bytes:
            raise RuntimeError(f"Host path fragment {tok!r} present in PDF bytes")
    for tok in GENERIC_HOST_POSIX:
        if tok.encode("ascii") in low_bytes:
            raise RuntimeError(f"POSIX host path fragment {tok!r} present in PDF bytes")


def _query_pdf_page_count(pdf_path: Path, *, check_drive_paths: bool = True) -> int:
    """Inspect PDF page count via pdfinfo and optionally reject drive-letter host paths."""
    pdfinfo_bin = shutil.which("pdfinfo")
    if pdfinfo_bin is None:
        raise RuntimeError("pdfinfo is required to inspect compiled PDF metadata")
    r_info = subprocess.run(
        [pdfinfo_bin, str(pdf_path)],
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if r_info.returncode != 0:
        raise RuntimeError(f"pdfinfo failed: {r_info.stderr}")
    if check_drive_paths and RE_DRIVE_PATH.search(r_info.stdout):
        raise RuntimeError("Drive-letter host path detected in pdfinfo metadata")
    m_pages = re.search(r"^Pages:\s*(\d+)", r_info.stdout, re.M)
    if m_pages is None:
        raise RuntimeError("Could not parse page count from pdfinfo output")
    pages = int(m_pages.group(1))
    if pages <= 0:
        raise RuntimeError(f"Invalid PDF page count: {pages}")
    return pages


def _check_pdf_reproducibility_and_pages(pdf_path: Path) -> int:
    """Reject timestamps, trailer IDs, or host paths inside compiled PDF and return page count."""
    check_pdf_raw_reproducibility(pdf_path.read_bytes())
    return _query_pdf_page_count(pdf_path, check_drive_paths=True)


def _compile_once_dir(
    src_dir: Path,
    work_dir: Path,
    *,
    source_date_epoch: str,
) -> tuple[Path, str, str]:
    """Copy manuscript sources to work_dir and execute deterministic pdflatex + bibtex passes."""
    for item in sorted(src_dir.iterdir()):
        if item.name in SKIP_NAMES:
            continue
        dst = work_dir / item.name
        if item.is_dir():
            shutil.copytree(item, dst)
        elif item.suffix.lower() in (".tex", ".bib", ".sty", ".cls", ".bst"):
            shutil.copy2(item, dst)

    env = os.environ.copy()
    env["SOURCE_DATE_EPOCH"] = source_date_epoch
    env["FORCE_SOURCE_DATE"] = "1"
    env["TZ"] = "UTC"
    env["PYTHONDONTWRITEBYTECODE"] = "1"

    def run_cmd(cmd: list[str]) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            cmd,
            cwd=work_dir,
            env=env,
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )

    pdflatex_cmd = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "paper.tex"]
    r1 = run_cmd(pdflatex_cmd)
    if r1.returncode != 0:
        raise RuntimeError(f"pdflatex pass 1 failed:\n{r1.stdout[-3000:]}\n{r1.stderr}")

    aux_path = work_dir / "paper.aux"
    aux_txt = aux_path.read_text(encoding="utf-8", errors="replace") if aux_path.is_file() else ""
    blg_txt = ""
    if r"\bibdata{" in aux_txt:
        rb = run_cmd(["bibtex", "paper"])
        if rb.returncode != 0:
            raise RuntimeError(f"bibtex failed:\n{rb.stdout}\n{rb.stderr}")
        blg_path = work_dir / "paper.blg"
        blg_txt = (
            blg_path.read_text(encoding="utf-8", errors="replace")
            if blg_path.is_file()
            else ""
        )

    # Minimum 2 post-bibtex passes (3 pdflatex passes total), up to 6 until .aux stabilizes.
    prev_aux = b""
    converged = False
    for pass_idx in range(6):
        rp = run_cmd(pdflatex_cmd)
        if rp.returncode != 0:
            raise RuntimeError(
                f"pdflatex pass {pass_idx + 2} failed:\n{rp.stdout[-3000:]}\n{rp.stderr}"
            )
        cur_aux = aux_path.read_bytes() if aux_path.is_file() else b""
        log_cur = (work_dir / "paper.log").read_text(encoding="utf-8", errors="replace")
        if cur_aux == prev_aux and pass_idx >= 1 and not RE_RERUN.search(log_cur):
            converged = True
            break
        prev_aux = cur_aux
    if not converged:
        raise RuntimeError("pdflatex did not converge (.aux still changing after 6 passes)")

    log_txt = (work_dir / "paper.log").read_text(encoding="utf-8", errors="replace")
    return work_dir / "paper.pdf", log_txt, blg_txt


def _export_logs(work_dir: Path, log_out_raw: Path) -> None:
    """Export paper.log (and paper.blg if present) to validated external paths outside REPO_ROOT (F13)."""
    expanded = log_out_raw.expanduser()
    abs_target = Path(os.path.abspath(expanded))
    if expanded.suffix.lower() == ".log":
        log_dst = _validate_external_output_file(abs_target, "--log-out file")
        blg_raw = abs_target.with_suffix(".blg")
        blg_dst = _validate_external_output_file(blg_raw, "--log-out companion .blg file")
        log_dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(work_dir / "paper.log", log_dst)
        src_blg = work_dir / "paper.blg"
        if src_blg.is_file():
            shutil.copy2(src_blg, blg_dst)
        return

    if expanded.is_symlink() or abs_target.is_symlink():
        raise ValueError(f"--log-out directory target must not be a symlink: {log_out_raw}")
    target = _assert_outside_repo(abs_target, "--log-out destination")
    if target.exists() and not target.is_dir():
        raise ValueError(f"--log-out directory target exists and is not a directory: {target}")
    log_dst = _validate_external_output_file(target / "paper.log", "--log-out target paper.log")
    blg_dst = _validate_external_output_file(target / "paper.blg", "--log-out target paper.blg")
    target.mkdir(parents=True, exist_ok=True)
    for src_name, dst in (("paper.log", log_dst), ("paper.blg", blg_dst)):
        src = work_dir / src_name
        if src.is_file():
            if dst.exists() and os.path.samefile(dst, src):
                raise ValueError(f"--log-out target {src_name} aliases temporary build source")
            shutil.copy2(src, dst)


def _render_pages(
    pdf_path: Path,
    render_dir_raw: Path,
    *,
    dpi: int = 150,
    expected_pages: int | None = None,
) -> int:
    """Render PDF pages in a fresh temp subdir and atomically publish page-NNN.png on full success (CP06)."""
    render_dir = _assert_outside_repo(render_dir_raw, "--render-dir destination")
    if render_dir.exists() and not render_dir.is_dir():
        raise ValueError(f"--render-dir exists and is not a directory: {render_dir}")
    pdftoppm_bin = shutil.which("pdftoppm")
    if pdftoppm_bin is None:
        raise RuntimeError("pdftoppm is required when --render-dir is specified")

    if expected_pages is not None:
        if expected_pages <= 0:
            raise ValueError(f"expected_pages must be positive, got {expected_pages}")
        target_pages = expected_pages
    else:
        target_pages = _query_pdf_page_count(pdf_path, check_drive_paths=False)

    temp_base = _select_external_temp_base()
    with tempfile.TemporaryDirectory(prefix="r29_render_stage_", dir=str(temp_base)) as stage_str:
        stage_dir = _assert_outside_repo(Path(stage_str), "temporary render staging directory")
        prefix = stage_dir / "page"
        r = subprocess.run(
            [pdftoppm_bin, "-png", "-r", str(dpi), str(pdf_path), str(prefix)],
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        if r.returncode != 0:
            raise RuntimeError(f"pdftoppm failed:\n{r.stdout}\n{r.stderr}")

        staged_raw = [
            p for p in stage_dir.iterdir() if p.is_file() and RE_OWNED_PAGE_PNG.match(p.name)
        ]
        if not staged_raw:
            raise RuntimeError("pdftoppm produced zero page-NNN.png images")
        staged_pngs = sorted(staged_raw, key=lambda p: int(p.stem.split("-", 1)[1]))
        staged_indices = [int(p.stem.split("-", 1)[1]) for p in staged_pngs]
        if (
            len(staged_pngs) != target_pages
            or len({p.name for p in staged_pngs}) != target_pages
            or staged_indices != list(range(1, target_pages + 1))
        ):
            raise RuntimeError(
                f"Staged PNG set incomplete or mismatched: got {len(staged_pngs)} pages "
                f"({[p.name for p in staged_pngs]}), expected {target_pages} contiguous pages"
            )
        for src_png in staged_pngs:
            if src_png.stat().st_size <= 0:
                raise RuntimeError(f"Staged empty PNG image: {src_png.name}")

        render_dir.mkdir(parents=True, exist_ok=True)
        existing_owned: list[Path] = []
        for entry in sorted(render_dir.iterdir()):
            if not RE_OWNED_PAGE_PNG.match(entry.name):
                continue
            if entry.is_symlink():
                raise ValueError(
                    f"--render-dir contains forbidden symlinked owned page entry: {entry.name}"
                )
            if entry.is_dir():
                raise ValueError(
                    f"--render-dir contains directory matching owned page pattern: {entry.name}"
                )
            existing_owned.append(entry)
        for old_png in existing_owned:
            _assert_not_samefile_as_repo(old_png, f"--render-dir existing PNG {old_png.name}")
        for src_png in staged_pngs:
            dst_check = render_dir / src_png.name
            if dst_check.is_symlink():
                raise ValueError(
                    f"--render-dir target page destination is a forbidden symlink: {dst_check.name}"
                )
            if dst_check.is_dir():
                raise ValueError(
                    f"--render-dir target page destination is a directory: {dst_check.name}"
                )
            _assert_not_samefile_as_repo(
                dst_check, f"--render-dir target PNG {src_png.name}"
            )

        # CP06 + F11 + F18 + R3-P1-03: Prepare all replacements and back up existing owned pages so commit
        # (including obsolete-page deletion) rolls back atomically; if any restoration step fails, surface the
        # combined rollback diagnostic and retain the backup directory for recovery.
        prepared_pairs: list[tuple[Path, Path]] = []
        created_tmps: list[Path] = []
        replaced_dsts: list[Path] = []
        removed_obsolete: list[Path] = []
        bak_dir = _assert_outside_repo(
            Path(tempfile.mkdtemp(prefix="r29_render_bak_", dir=str(temp_base))),
            "temporary render backup directory",
        )
        retain_backups = False
        try:
            backups: dict[str, Path] = {}
            for old_png in existing_owned:
                bak_file = bak_dir / old_png.name
                shutil.copy2(old_png, bak_file)
                backups[old_png.name] = bak_file

            try:
                for src_png in staged_pngs:
                    dst_png = render_dir / src_png.name
                    tmp_png: Path | None = None
                    try:
                        with tempfile.NamedTemporaryFile(
                            mode="wb",
                            prefix=f".tmp-{src_png.name}-",
                            suffix=".part",
                            dir=str(render_dir),
                            delete=False,
                        ) as tf:
                            tmp_png = Path(tf.name)
                            created_tmps.append(tmp_png)
                        shutil.copy2(src_png, tmp_png)
                        if tmp_png.stat().st_size <= 0:
                            raise RuntimeError(f"Prepared empty replacement PNG for {src_png.name}")
                        prepared_pairs.append((tmp_png, dst_png))
                    except BaseException:
                        if tmp_png is not None and tmp_png.exists():
                            try:
                                tmp_png.unlink()
                            except OSError:
                                pass
                        raise

                # Phase 2: Replace each target page and remove obsolete pages inside one rollback transaction (F11).
                for tmp_png, dst_png in prepared_pairs:
                    os.replace(tmp_png, dst_png)
                    replaced_dsts.append(dst_png)

                new_names = {dst.name for _, dst in prepared_pairs}
                for old_png in existing_owned:
                    if old_png.name not in new_names and old_png.exists():
                        os.unlink(old_png)
                        removed_obsolete.append(old_png)
            except BaseException as commit_exc:
                rollback_errors: list[str] = []
                for obs_png in reversed(removed_obsolete):
                    bak_file = backups.get(obs_png.name)
                    if bak_file is not None and bak_file.is_file():
                        try:
                            shutil.copy2(bak_file, obs_png)
                        except OSError as rb_exc:
                            rollback_errors.append(f"restore obsolete {obs_png.name}: {rb_exc}")
                for dst_png in reversed(replaced_dsts):
                    bak_file = backups.get(dst_png.name)
                    try:
                        if bak_file is not None and bak_file.is_file():
                            shutil.copy2(bak_file, dst_png)
                        elif dst_png.exists():
                            os.unlink(dst_png)
                    except OSError as rb_exc:
                        rollback_errors.append(f"restore {dst_png.name}: {rb_exc}")
                for tmp_p in created_tmps:
                    if tmp_p.exists():
                        try:
                            os.unlink(tmp_p)
                        except OSError as rb_exc:
                            rollback_errors.append(f"cleanup temp {tmp_p.name}: {rb_exc}")
                if rollback_errors:
                    retain_backups = True
                    raise RuntimeError(
                        f"Page-render commit failed ({commit_exc}) and rollback restoration failed "
                        f"({'; '.join(rollback_errors)}); recoverable backups retained in {bak_dir}"
                    ) from commit_exc
                raise
        finally:
            if not retain_backups and bak_dir.exists():
                shutil.rmtree(bak_dir, ignore_errors=False)

        return len(staged_pngs)


def _write_sha256_file(sha256_hex: str, pdf_name: str, sha_out_raw: Path) -> None:
    """Write `<sha256>  <pdf_name>` to a validated external file strictly outside REPO_ROOT (F13)."""
    dst = _validate_external_output_file(sha_out_raw, "--sha256-out destination")
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_bytes(f"{sha256_hex}  {pdf_name}\n".encode("utf-8"))


def build(
    *,
    run_gates: bool = True,
    skip_number_gate: bool = False,
    skip_lint: bool = False,
    lint_script: str | None = None,
    require_linter: bool = False,
    allow_underfull: bool = False,
    log_out: str | None = None,
    render_dir: str | None = None,
    sha256_out: str | None = None,
    source_date_epoch: str = SOURCE_DATE_EPOCH_DEFAULT,
    check_only: bool = False,
) -> tuple[str, int, int]:
    """Compile manuscript twice in isolated temp dirs, run gates, and publish/verify PDF."""
    if check_only and any(x is not None for x in (log_out, render_dir, sha256_out)):
        raise ValueError(
            "--log-out, --render-dir, and --sha256-out cannot be combined with --check-only."
        )
    if skip_lint and require_linter:
        raise ValueError("--skip-lint cannot be combined with --require-linter.")
    if not source_date_epoch.isdigit():
        raise ValueError(f"SOURCE_DATE_EPOCH must be an integer string: {source_date_epoch!r}")

    if log_out is not None:
        _assert_outside_repo(Path(log_out), "--log-out destination")
    if render_dir is not None:
        _assert_outside_repo(Path(render_dir), "--render-dir destination")
    if sha256_out is not None:
        _assert_outside_repo(Path(sha256_out), "--sha256-out destination")

    temp_base = _select_external_temp_base()
    is_dry_run = check_only or (not run_gates)

    if is_dry_run:
        _assert_clean_tree(PAPER_DIR)
    else:
        _clean_stale(PAPER_DIR)
    _check_hygiene_and_preamble(PAPER_DIR)

    if run_gates and not skip_number_gate:
        if not NUM_SCRIPT.is_file():
            raise FileNotFoundError(
                "Missing required number gate paper/verify_paper_numbers.py "
                "(pass --skip-number-gate or --no-gates during initial drafting)."
            )
        rn = subprocess.run(
            [sys.executable, "-B", "-X", "utf8", str(NUM_SCRIPT), "--mutation-test"],
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        if rn.stdout.strip():
            print(rn.stdout.strip())
        if rn.returncode != 0:
            raise RuntimeError(f"Number gate failed:\n{rn.stdout}\n{rn.stderr}")

    with (
        tempfile.TemporaryDirectory(prefix="r29_build1_", dir=str(temp_base)) as d1,
        tempfile.TemporaryDirectory(prefix="r29_build2_", dir=str(temp_base)) as d2,
    ):
        p1 = _assert_outside_repo(Path(d1), "temporary build directory 1")
        p2 = _assert_outside_repo(Path(d2), "temporary build directory 2")

        pdf1, log1, blg1 = _compile_once_dir(
            PAPER_DIR, p1, source_date_epoch=source_date_epoch
        )
        if log_out is not None:
            _export_logs(p1, Path(log_out))
        _check_logs(log1, blg1, allow_underfull=allow_underfull)
        _check_fonts(pdf1)
        pages1 = _check_pdf_reproducibility_and_pages(pdf1)
        pdf1_bytes = pdf1.read_bytes()
        sha1 = hashlib.sha256(pdf1_bytes).hexdigest()

        pdf2, log2, blg2 = _compile_once_dir(
            PAPER_DIR, p2, source_date_epoch=source_date_epoch
        )
        _check_logs(log2, blg2, allow_underfull=allow_underfull)
        pages2 = _check_pdf_reproducibility_and_pages(pdf2)
        sha2 = hashlib.sha256(pdf2.read_bytes()).hexdigest()

        if sha1 != sha2 or pages1 != pages2:
            raise RuntimeError(
                f"Non-deterministic PDF build: {sha1} ({pages1}p) != {sha2} ({pages2}p)"
            )

        # F11: Run prose-lint gate BEFORE publishing rendered pages, SHA-256 file, or PDF.
        if run_gates and skip_lint:
            print(
                "Note: skipping external prose linter (--skip-lint); "
                "log, font, and reproducibility gates remain active."
            )
        elif run_gates:
            resolved_lint = lint_script or os.environ.get("PAPER_LINT_SCRIPT") or None
            if resolved_lint is None:
                if require_linter:
                    raise FileNotFoundError(
                        "External prose linter required (--require-linter) "
                        "but neither --lint-script nor PAPER_LINT_SCRIPT was set."
                    )
                print(
                    "Note: external prose linter not configured "
                    "(pass --lint-script or set PAPER_LINT_SCRIPT); skipping prose lint."
                )
            else:
                linter_path = Path(resolved_lint).expanduser().resolve()
                if not linter_path.is_file():
                    raise FileNotFoundError(
                        f"Configured prose linter not found: {linter_path.name}"
                    )
                lint_cmd = [
                    sys.executable,
                    "-B",
                    "-X",
                    "utf8",
                    str(linter_path),
                    str(PAPER_DIR),
                    "--strict",
                    "--log",
                    str(p1 / "paper.log"),
                    "--pdf",
                    str(pdf1),
                ]
                if (p1 / "paper.blg").is_file():
                    lint_cmd.extend(["--blg", str(p1 / "paper.blg")])
                rl = subprocess.run(
                    lint_cmd,
                    capture_output=True,
                    encoding="utf-8",
                    errors="replace",
                    check=False,
                )
                if rl.stdout.strip():
                    print(rl.stdout.strip())
                if rl.stderr.strip():
                    print(rl.stderr.strip(), file=sys.stderr)
                if rl.returncode != 0:
                    raise RuntimeError(f"External prose linter failed (exit {rl.returncode})")

        if render_dir is not None:
            rendered_count = _render_pages(pdf1, Path(render_dir), expected_pages=pages1)
            if rendered_count != pages1:
                raise RuntimeError(
                    f"Rendered PNG count ({rendered_count}) != PDF page count ({pages1})"
                )
            print(f"Rendered {rendered_count} PNG page images (150 DPI) outside repository.")

        rel_pdf = DEFAULT_PDF.relative_to(REPO_ROOT).as_posix()
        size_bytes = len(pdf1_bytes)

        if sha256_out is not None:
            _write_sha256_file(sha1, DEFAULT_PDF_NAME, Path(sha256_out))

        if check_only:
            if not DEFAULT_PDF.is_file():
                raise FileNotFoundError(f"--check-only failed: missing {rel_pdf}")
            _check_fonts(DEFAULT_PDF)
            existing_sha = hashlib.sha256(DEFAULT_PDF.read_bytes()).hexdigest()
            if existing_sha != sha1:
                raise RuntimeError(
                    f"--check-only parity mismatch: shipped {rel_pdf} ({existing_sha}) "
                    f"!= rebuilt ({sha1})"
                )
            _assert_clean_tree(PAPER_DIR)
            print(
                f"Verified {rel_pdf} matches deterministic build "
                f"(pages={pages1}, bytes={size_bytes}, SHA-256={sha1})"
            )
            return sha1, size_bytes, pages1

        if not run_gates:
            _assert_clean_tree(PAPER_DIR)
            print(
                f"Dry-run build succeeded without gates "
                f"(pages={pages1}, bytes={size_bytes}, SHA-256={sha1}); "
                f"{rel_pdf} left unchanged."
            )
            return sha1, size_bytes, pages1

        # F18: Register exclusive temp pathname immediately inside try/finally before writing.
        staged: Path | None = None
        try:
            with tempfile.NamedTemporaryFile(
                mode="wb",
                prefix=f".{DEFAULT_PDF_NAME}.",
                suffix=".tmp",
                dir=str(PAPER_DIR),
                delete=False,
            ) as tf:
                staged = Path(tf.name)
                tf.write(pdf1_bytes)
            os.replace(staged, DEFAULT_PDF)
        finally:
            if staged is not None and staged.exists():
                try:
                    staged.unlink()
                except OSError:
                    pass
        _clean_stale(PAPER_DIR)
        _assert_clean_tree(PAPER_DIR)
        print(
            f"Published {rel_pdf} "
            f"(pages={pages1}, bytes={size_bytes}, SHA-256={sha1})"
        )
        return sha1, size_bytes, pages1


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description=(
            "Build paper/odd_flat_circuit_complexity_v1_0.pdf deterministically "
            "inside isolated OS temporary directories with strict release gates."
        )
    )
    ap.add_argument(
        "--no-gates",
        action="store_true",
        dest="no_gates",
        help="Skip number and prose-lint gates (read-only dry-run; does not publish or clean).",
    )
    ap.add_argument(
        "--skip-number-gate",
        action="store_true",
        dest="skip_number_gate",
        help="Skip only paper/verify_paper_numbers.py while running all TeX/PDF gates.",
    )
    ap.add_argument(
        "--skip-lint",
        action="store_true",
        dest="skip_lint",
        help="Skip only the optional external prose linter.",
    )
    ap.add_argument(
        "--lint-script",
        default=None,
        help="Optional path to an external prose linter script (overrides PAPER_LINT_SCRIPT).",
    )
    ap.add_argument(
        "--require-linter",
        action="store_true",
        help="Fail closed if no external prose linter is configured.",
    )
    ap.add_argument(
        "--allow-underfull",
        action="store_true",
        help="Permit Underfull \\hbox/\\vbox notices during early draft diagnosis (default: 0 allowed).",
    )
    ap.add_argument(
        "--log-out",
        "--log-copy",
        default=None,
        dest="log_out",
        help=(
            "Optional file (.log) or directory strictly outside the repository root "
            "where paper.log and paper.blg are exported (disallowed under --check-only)."
        ),
    )
    ap.add_argument(
        "--render-dir",
        default=None,
        help=(
            "Optional directory strictly outside the repository root where 150-DPI PNG "
            "page images are rendered via pdftoppm (disallowed under --check-only)."
        ),
    )
    ap.add_argument(
        "--sha256-out",
        default=None,
        help=(
            "Optional file strictly outside the repository root receiving "
            "'<sha256>  odd_flat_circuit_complexity_v1_0.pdf' (disallowed under --check-only)."
        ),
    )
    ap.add_argument(
        "--source-date-epoch",
        default=SOURCE_DATE_EPOCH_DEFAULT,
        help=f"UTC epoch timestamp for deterministic PDF generation (default: {SOURCE_DATE_EPOCH_DEFAULT}).",
    )
    ap.add_argument(
        "--check-only",
        action="store_true",
        help=(
            "Repository-read-only parity check against paper/odd_flat_circuit_complexity_v1_0.pdf "
            "(dual temp-dir build + unconditional SHA-256 comparison)."
        ),
    )
    args = ap.parse_args(argv)
    build(
        run_gates=not args.no_gates,
        skip_number_gate=args.skip_number_gate,
        skip_lint=args.skip_lint,
        lint_script=args.lint_script,
        require_linter=args.require_linter,
        allow_underfull=args.allow_underfull,
        log_out=args.log_out,
        render_dir=args.render_dir,
        sha256_out=args.sha256_out,
        source_date_epoch=args.source_date_epoch,
        check_only=args.check_only,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
