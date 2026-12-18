#!/usr/bin/env python3
"""Pytest positive and negative-control suite for src/verify_release29_gate.py (F01, F07-F18, CP05-CP08).

Pure Python stdlib imports only (zero imports from verify_circuit_complexity).
"""

from __future__ import annotations

import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True

if not __debug__:
    raise RuntimeError(
        "python -O (__debug__ == False) is not permitted for test_release29_gate.py"
    )

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

import verify_release29_gate as vrg  # noqa: E402

SYNTH_THEOREM_MAP: dict[str, str] = {
    "B0_no_exact_dag_all_neut": "OddFlatCircuitComplexity.no_exact_dag_all_neut",
    "LemI1_target_pruning": "OddFlatCircuitComplexity.lemma_I1_target_pruning",
    "LemI2_top_gate_accounting": "OddFlatCircuitComplexity.lemma_I2_top_gate_accounting",
    "LemI3_block_contrib": "OddFlatCircuitComplexity.lemma_I3_block_contrib",
    "LemI4_neutral_contrib": "OddFlatCircuitComplexity.lemma_I4_neutral_contrib",
    "LemI5_cross_joins_ge": "OddFlatCircuitComplexity.lemma_I5_cross_joins_ge",
    "ThmI_exact_unrestricted": "OddFlatCircuitComplexity.theorem_I_exact_unrestricted",
    "ThmJ_complete_exact_leafP": "OddFlatCircuitComplexity.theorem_J_complete_exact_leafP",
    "ThmF_leafP_const_e_exact": "OddFlatCircuitComplexity.theorem_F_leafP_const_e_exact",
    "ThmG_rank_lift": "OddFlatCircuitComplexity.theorem_G_rank_lift_of_join_count",
    "ThmH_optimal_size_log_depth": "OddFlatCircuitComplexity.theorem_H_optimal_size_log_depth",
}

SYNTH_SUPPORTING_INVARIANTS: dict[str, str] = {
    "Carrier_Mk": "OddFlatCircuitComplexity.Mk",
    "DagCore_IsLeafP": "OddFlatCircuitComplexity.Dag.IsLeafP",
    "DagCore_compileDag": "OddFlatCircuitComplexity.compileDag",
}


def _assert_raises_runtime(fn, label: str) -> RuntimeError:
    try:
        fn()
    except RuntimeError as exc:
        return exc
    raise AssertionError(f"Expected RuntimeError for {label}, but call succeeded")


def _make_minimal_pdf(
    body_text: str,
    *,
    author: str = "Independent Researcher",
    include_creation_date: bool = False,
    trailer_id_snippet: bytes = b"",
) -> bytes:
    """Construct a valid minimal 1-page PDF 1.4 in pure stdlib."""
    esc_body = body_text.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")
    esc_author = author.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")
    stream = f"BT /F1 12 Tf 72 720 Td ({esc_body}) Tj ET\n".encode("ascii")
    date_entry = " /CreationDate (D:20261218000000Z)" if include_creation_date else ""
    objs = [
        b"1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n",
        b"2 0 obj\n<< /Type /Pages /Kids [3 0 R] /Count 1 >>\nendobj\n",
        (
            b"3 0 obj\n<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] "
            b"/Resources << /Font << /F1 4 0 R >> >> /Contents 5 0 R >>\nendobj\n"
        ),
        b"4 0 obj\n<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>\nendobj\n",
        f"5 0 obj\n<< /Length {len(stream)} >>\nstream\n".encode("ascii")
        + stream
        + b"endstream\nendobj\n",
        f"6 0 obj\n<< /Author ({esc_author}){date_entry} >>\nendobj\n".encode("ascii"),
    ]
    out = bytearray(b"%PDF-1.4\n")
    offsets = [0]
    for obj in objs:
        offsets.append(len(out))
        out.extend(obj)
    xref_pos = len(out)
    out.extend(f"xref\n0 {len(objs) + 1}\n".encode("ascii"))
    out.extend(b"0000000000 65535 f \n")
    for off in offsets[1:]:
        out.extend(f"{off:010d} 00000 n \n".encode("ascii"))
    out.extend(f"trailer\n<< /Size {len(objs) + 1} /Root 1 0 R /Info 6 0 R ".encode("ascii"))
    if trailer_id_snippet:
        out.extend(trailer_id_snippet + b" ")
    out.extend(f">>\nstartxref\n{xref_pos}\n%%EOF\n".encode("ascii"))
    return bytes(out)


def _create_synthetic_repo(base: Path, *, with_full_lean_and_meta: bool = False) -> Path:
    """Create a self-contained LF-only repository fixture for Release 29 (11 Lean submodules)."""
    repo = base / "repo"
    (repo / "src").mkdir(parents=True)
    (repo / "data").mkdir(parents=True)
    (repo / "tests").mkdir(parents=True)
    (repo / "paper").mkdir(parents=True)
    (repo / "lean" / "OddFlatCircuitComplexity").mkdir(parents=True)

    for fn in (".gitattributes", ".gitignore", "LICENSE", "LICENSE-text"):
        shutil.copy2(REPO_ROOT / fn, repo / fn)
    shutil.copy2(
        REPO_ROOT / "data" / "circuit_complexity_verification.json",
        repo / "data" / "circuit_complexity_verification.json",
    )
    shutil.copy2(
        REPO_ROOT / "src" / "verify_circuit_complexity.py",
        repo / "src" / "verify_circuit_complexity.py",
    )
    shutil.copy2(
        REPO_ROOT / "src" / "verify_release29_gate.py",
        repo / "src" / "verify_release29_gate.py",
    )

    shutil.copy2(REPO_ROOT / "paper" / "refs.bib", repo / "paper" / "refs.bib")

    (repo / "lean" / "lean-toolchain").write_bytes(b"leanprover/lean4:v4.35.0\n")
    (repo / "lean" / "lakefile.toml").write_bytes(
        b'name = "oddflatcircuitcomplexity"\nversion = "1.0.0"\n'
        b'defaultTargets = ["OddFlatCircuitComplexity"]\n\n'
        b'[[lean_lib]]\nname = "OddFlatCircuitComplexity"\n'
    )
    (repo / "lean" / "lake-manifest.json").write_bytes(
        b'{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "oddflatcircuitcomplexity"}\n'
    )

    tmap = vrg.EXPECTED_LEAN_THEOREM_MAP or SYNTH_THEOREM_MAP
    sinv = vrg.EXPECTED_LEAN_SUPPORTING_INVARIANTS or SYNTH_SUPPORTING_INVARIANTS

    imports: list[str] = ["/-! Clean root module (comments mentioning zero sorry are benign). -/"]
    all_thm_shorts = sorted({v.split(".")[-1] for v in tmap.values()})
    thm_short_set = set(all_thm_shorts)
    non_thm_inv_shorts = sorted(
        {v.split(".")[-1] for v in sinv.values() if v.split(".")[-1] not in thm_short_set}
    )

    n_mods = len(vrg.EXPECTED_LEAN_SUBMODULES)
    for idx_m, mod in enumerate(vrg.EXPECTED_LEAN_SUBMODULES):
        imports.append(f"import OddFlatCircuitComplexity.{mod}")
        decls = [f"-- Module {mod} (no sorry)"]
        for idx_t, tshort in enumerate(all_thm_shorts):
            if idx_t % n_mods == idx_m:
                decls.append(f"theorem {tshort} : True := True.intro")
        for idx_i, ishort in enumerate(non_thm_inv_shorts):
            if idx_i % n_mods == idx_m:
                decls.append(f"def {ishort} : Nat := 0")
        (repo / "lean" / "OddFlatCircuitComplexity" / f"{mod}.lean").write_bytes(
            ("\n".join(decls) + "\n").encode("utf-8")
        )
    (repo / "lean" / "OddFlatCircuitComplexity.lean").write_bytes(
        ("\n".join(imports) + "\n").encode("utf-8")
    )

    if with_full_lean_and_meta:
        shutil.copy2(
            REPO_ROOT / "lean" / "axioms_summary.json",
            repo / "lean" / "axioms_summary.json",
        )
        shutil.copy2(
            REPO_ROOT / "lean" / "AXIOMS_REPORT.txt",
            repo / "lean" / "AXIOMS_REPORT.txt",
        )
        shutil.copy2(REPO_ROOT / ".zenodo.json", repo / ".zenodo.json")
        shutil.copy2(REPO_ROOT / "CITATION.cff", repo / "CITATION.cff")
        # Sync synthetic README artifact table rows to current gate pinned constants so tests stay decoupled from mid-flight README edits.
        rm_txt = (REPO_ROOT / "README.md").read_text(encoding="utf-8")
        out_rm_lines: list[str] = []
        pin_map = {
            "paper/odd_flat_circuit_complexity_v1_0.pdf": (vrg.EXPECTED_PAPER_PDF_BYTES, vrg.EXPECTED_PAPER_PDF_SHA256),
            "data/circuit_complexity_verification.json": (vrg.EXPECTED_VERIFICATION_JSON_BYTES, vrg.EXPECTED_VERIFICATION_JSON_SHA256),
            "lean/axioms_summary.json": (vrg.EXPECTED_AXIOMS_SUMMARY_BYTES, vrg.EXPECTED_AXIOMS_SUMMARY_SHA256),
            "lean/AXIOMS_REPORT.txt": (vrg.EXPECTED_AXIOMS_REPORT_BYTES, vrg.EXPECTED_AXIOMS_REPORT_SHA256),
        }
        for ln in rm_txt.splitlines():
            replaced = False
            for art_name, (art_b, art_sha) in pin_map.items():
                if f"`{art_name}`" in ln and ln.strip().startswith("|"):
                    out_rm_lines.append(f"| `{art_name}` | `{art_b:,}` B | `{art_sha}` |")
                    replaced = True
                    break
            if not replaced:
                out_rm_lines.append(ln)
        (repo / "README.md").write_bytes(("\n".join(out_rm_lines) + "\n").encode("utf-8"))
    return repo


def test_python_ast_hygiene_and_opt_flag_rejection() -> None:
    """Verify pure-stdlib AST isolation and python -O rejection across owned scripts."""
    scripts = (
        (REPO_ROOT / "src" / "verify_circuit_complexity.py", None, False),
        (REPO_ROOT / "src" / "verify_release29_gate.py", None, True),
        (REPO_ROOT / "tests" / "test_circuit_complexity.py", {"verify_circuit_complexity", "build_paper"}, False),
        (REPO_ROOT / "tests" / "test_release29_gate.py", {"verify_release29_gate"}, True),
        (REPO_ROOT / "paper" / "build_paper.py", None, True),
    )
    for py_path, allowed_local, forbid_verif in scripts:
        assert py_path.is_file()
        raw = py_path.read_bytes()
        assert not raw.startswith(b"\xef\xbb\xbf") and b"\r" not in raw
        vrg.check_python_ast_hygiene(
            py_path,
            allowed_local=allowed_local,
            forbid_verifier_import=forbid_verif,
            require_debug_guard=True,
        )
        proc = subprocess.run(
            [sys.executable, "-O", "-B", "-X", "utf8", str(py_path), "--help"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        assert proc.returncode != 0


def test_verification_json_f11_unconditional_root_pin_and_mutations(tmp_path: Path) -> None:
    """Verify F11 unconditional SHA pin under --root and internal content mutation rejections."""
    res = vrg.verify_verification_json(REPO_ROOT)
    assert res["bytes"] == vrg.EXPECTED_VERIFICATION_JSON_BYTES
    assert res["sha256"] == vrg.EXPECTED_VERIFICATION_JSON_SHA256

    repo = _create_synthetic_repo(tmp_path)
    jf = repo / "data" / "circuit_complexity_verification.json"
    orig = jf.read_text(encoding="utf-8")

    # F11: Mutating 59470 -> 59469 in an external --root copy MUST fail CLI --skip-replay via pin!
    jf.write_bytes(orig.replace("59470", "59469").encode("utf-8"))
    proc_cli = subprocess.run(
        [
            sys.executable,
            "-B",
            "-X",
            "utf8",
            str(REPO_ROOT / "src" / "verify_release29_gate.py"),
            "--root",
            str(repo),
            "--skip-replay",
            "--allow-missing-metadata",
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    assert proc_cli.returncode != 0, "F11 regression: CLI --root allowed unpinned ledger!"
    _assert_raises_runtime(
        lambda: vrg.verify_verification_json(repo, enforce_pinned_sha=False),
        "59470 -> 59469 count mutation",
    )

    # P1-13: Tampered & impossible in-range benchmark depths MUST fail semantic gate even with enforce_pinned_sha=False!
    for idx_row, key_d, bad_val, desc in (
        (0, "wave_i_s_dag_parallel_depth", 99, "P1-13 tampered benchmark unrestricted depth=99"),
        (0, "wave_i_leaf_p_parallel_depth", 99, "P1-13 tampered benchmark leaf-P depth=99"),
        (0, "wave_i_s_dag_parallel_depth", 2, "P1-13 impossible depth=2 on 1-gate signature b1_h0_c1"),
        (0, "wave_i_leaf_p_parallel_depth", 2, "P1-13 impossible leaf-P depth=2 on 1-gate signature b1_h0_c1"),
        (2, "wave_i_s_dag_parallel_depth", 2, "P1-13 impossible depth=2 at b1_h1_c1 contradicting C_opt >= 1"),
    ):
        mut = json.loads(orig)
        mut["executed_dag_benchmarks"][idx_row][key_d] = bad_val
        jf.write_bytes((json.dumps(mut, indent=2) + "\n").encode("utf-8"))
        _assert_raises_runtime(
            lambda: vrg.verify_verification_json(repo, enforce_pinned_sha=False),
            desc,
        )

    # P1-13: Tampered summary max overheads inconsistent with per-case records MUST fail!
    mut_h = json.loads(orig)
    mut_h["theorem_k_rank_constants_and_frontier"]["theorem_h_parallel_depth"]["max_b1_overhead"] = 2
    jf.write_bytes((json.dumps(mut_h, indent=2) + "\n").encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_verification_json(repo, enforce_pinned_sha=False),
        "P1-13 tampered theorem_h max_b1_overhead",
    )
    mut_hlp = json.loads(orig)
    mut_hlp["theorem_k_rank_constants_and_frontier"]["theorem_h_leaf_p_parallel_depth"]["max_additive_overhead"] = 11
    mut_hlp["headline_counts"]["theorem_h_leaf_p_max_overhead"] = 11
    jf.write_bytes((json.dumps(mut_hlp, indent=2) + "\n").encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_verification_json(repo, enforce_pinned_sha=False),
        "P1-13 tampered theorem_h_leaf_p max_additive_overhead",
    )

    jf.write_bytes(orig.replace("12193", "NaN", 1).encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_verification_json(repo, enforce_pinned_sha=False),
        "NaN JSON constant",
    )

    jf.write_bytes(orig.replace('"status": "PASS",', '"status": "PASS", "elapsed_sec": 1.2,', 1).encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_verification_json(repo, enforce_pinned_sha=False),
        "timing key in JSON",
    )


def test_f09_f10_doi_role_mapping_and_strict_scalar_cff_license(tmp_path: Path) -> None:
    """Verify F09 4-way DOI parity and F10 field-specific DOI roles, blank-line CFF continuation, & README pins."""
    repo = _create_synthetic_repo(tmp_path, with_full_lean_and_meta=True)
    res_ok = vrg.verify_metadata(repo, require_metadata=True, check_readme_pins=True)
    assert res_ok["cross_file_dois_verified"] == 13

    # F10: Swapping R24 (25265560) and R28 (25371940) DOIs in refs.bib MUST fail
    bib_p = repo / "paper" / "refs.bib"
    bib_orig = bib_p.read_text("utf-8")
    bib_swapped = (
        bib_orig.replace("10.5281/zenodo.25265560", "__TMP_R24__")
        .replace("10.5281/zenodo.25371940", "10.5281/zenodo.25265560")
        .replace("__TMP_R24__", "10.5281/zenodo.25371940")
    )
    bib_p.write_bytes(bib_swapped.encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_metadata(repo, require_metadata=True),
        "F10 swapped R24/R28 DOIs in refs.bib",
    )

    # F10 / P1-09: Swapping version (25371940) and concept (25371939) WITHIN Yang2026R28 MUST fail!
    bib_within = (
        bib_orig.replace("10.5281/zenodo.25371940", "__TMP_VER__")
        .replace("10.5281/zenodo.25371939", "10.5281/zenodo.25371940")
        .replace("__TMP_VER__", "10.5281/zenodo.25371939")
    )
    bib_p.write_bytes(bib_within.encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_metadata(repo, require_metadata=True),
        "F10 within-key version/concept DOI swap in refs.bib",
    )
    bib_p.write_bytes(bib_orig.encode("utf-8"))

    # F10 / P1-09: Swapping version/concept DOIs within CITATION.cff reference MUST fail!
    cff_p = repo / "CITATION.cff"
    cff_orig = cff_p.read_text("utf-8")
    cff_within = (
        cff_orig.replace("doi: 10.5281/zenodo.25371940", "doi: __TMP_V__")
        .replace("value: 10.5281/zenodo.25371939", "value: 10.5281/zenodo.25371940")
        .replace("doi: __TMP_V__", "doi: 10.5281/zenodo.25371939")
    )
    cff_p.write_bytes(cff_within.encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_metadata(repo, require_metadata=True),
        "F10 within-reference version/concept swap in CITATION.cff",
    )

    # F09 + F10 + P1-09: CFF license strict single-line scalar checks (incl. blank-line continuation!)
    for bad_lic, desc in (
        ("license: [Apache-2.0]", "flow-list license"),
        ("license:\n  - Apache-2.0\n  - CC-BY-4.0", "block-list license"),
        ("license: Apache-2.0#wrong", "F10 inline hash comment on license"),
        ("license: Apache-2.0\n  extra", "F10 multiline scalar continuation on license"),
        ("license: Apache-2.0\n\n  extra", "P1-09 blank-line scalar continuation on license"),
        ('license: Apache-2.0\n"license": Apache-2.0', "F10 duplicate quoted license key"),
    ):
        cff_p.write_bytes(cff_orig.replace("license: Apache-2.0", bad_lic).encode("utf-8"))
        _assert_raises_runtime(
            lambda: vrg.verify_metadata(repo, require_metadata=True),
            desc,
        )
    cff_p.write_bytes(cff_orig.encode("utf-8"))

    # F10 / P1-09: Tampered README artifact pin, R28 References swap, Post/Rosenberg swap, & href mismatch MUST fail!
    rm_p = repo / "README.md"
    rm_orig = rm_p.read_text("utf-8")
    rm_p.write_bytes(
        rm_orig.replace(vrg.EXPECTED_VERIFICATION_JSON_SHA256, "0" * 64, 1).encode("utf-8")
    )
    _assert_raises_runtime(
        lambda: vrg.verify_metadata(repo, require_metadata=True, check_readme_pins=True),
        "P1-09 tampered README artifact SHA-256 pin",
    )

    # Swap R-#28 version & concept DOIs ONLY on the References bullet (header stays intact!)
    ref_hdr = "## Companion & Classical References"
    hdr_part, ref_part = rm_orig.split(ref_hdr, 1)
    ref_r28_swap = (
        ref_part.replace("10.5281/zenodo.25371940", "__TMP_R28V__")
        .replace("10.5281/zenodo.25371939", "10.5281/zenodo.25371940")
        .replace("__TMP_R28V__", "10.5281/zenodo.25371939")
    )
    rm_p.write_bytes((hdr_part + ref_hdr + ref_r28_swap).encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_metadata(repo, require_metadata=True, check_readme_pins=True),
        "P1-09 README References R-#28 version/concept swap",
    )

    # Swap Post (10.1515/9781400882366) & Rosenberg (10.1002/mana.19700440120) on classical line
    ref_pr_swap = (
        ref_part.replace("10.1515/9781400882366", "__TMP_POST__")
        .replace("10.1002/mana.19700440120", "10.1515/9781400882366")
        .replace("__TMP_POST__", "10.1002/mana.19700440120")
    )
    rm_p.write_bytes((hdr_part + ref_hdr + ref_pr_swap).encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_metadata(repo, require_metadata=True, check_readme_pins=True),
        "P1-09 README Post/Rosenberg DOI swap",
    )

    # Mismatched Markdown display DOI vs href destination
    rm_href_bad = rm_orig.replace(
        "[`10.5281/zenodo.25371940`](https://doi.org/10.5281/zenodo.25371940)",
        "[`10.5281/zenodo.25371940`](https://doi.org/10.5281/zenodo.25371939)",
        1,
    )
    rm_p.write_bytes(rm_href_bad.encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_metadata(repo, require_metadata=True, check_readme_pins=True),
        "P1-09 README Markdown link display/href mismatch",
    )
    rm_p.write_bytes(rm_orig.encode("utf-8"))


def test_f07_f10_cp05_require_lean_complete_audit_and_set_option(tmp_path: Path) -> None:
    """Verify F07/F10/CP05: pinned SHA, mutated axiom list, truncated curated section, profile drift, L05, and set_option."""
    repo = _create_synthetic_repo(tmp_path, with_full_lean_and_meta=True)
    res_ok = vrg.verify_lean_sources(repo, require_lean=True, enforce_pinned_sha=True)
    assert res_ok["lean_files_scanned"] == 12
    assert res_ok["axioms_summary_checked"] is True
    assert res_ok["axioms_summary_sha256"] == vrg.EXPECTED_AXIOMS_SUMMARY_SHA256
    assert res_ok["axioms_report_sha256"] == vrg.EXPECTED_AXIOMS_REPORT_SHA256

    ax_p = repo / "lean" / "axioms_summary.json"
    rep_p = repo / "lean" / "AXIOMS_REPORT.txt"
    ax_orig = ax_p.read_bytes()
    rep_orig = rep_p.read_bytes()
    rep_orig_txt = rep_orig.decode("utf-8")

    # 0. Pinned SHA rejection on benign whitespace/comment mutation under enforce_pinned_sha=True
    rep_p.write_bytes(rep_orig + b"\n")
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True, enforce_pinned_sha=True),
        "Pinned AXIOMS_REPORT.txt SHA-256 mismatch",
    )
    rep_p.write_bytes(rep_orig)

    # 1. F07: Replacing a mapped theorem's axiom list with ['Classical.choice'] in AXIOMS_REPORT.txt MUST fail
    rep_p.write_bytes(
        rep_orig_txt.replace(
            "  ThmI_exact_unrestricted: OddFlatCircuitComplexity.theorem_I_exact_unrestricted (theorem) -> ['propext', 'Quot.sound']",
            "  ThmI_exact_unrestricted: OddFlatCircuitComplexity.theorem_I_exact_unrestricted (theorem) -> ['Classical.choice']",
        ).encode("utf-8")
    )
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True, enforce_pinned_sha=False),
        "F07 Classical.choice in AXIOMS_REPORT.txt mapped theorem",
    )

    # 2. F07: Removing the entire `All curated public theorems:` section from AXIOMS_REPORT.txt MUST fail
    cut_idx = rep_orig_txt.index("All curated public theorems:")
    rep_p.write_bytes(rep_orig_txt[:cut_idx].encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True, enforce_pinned_sha=False),
        "F07 removed All curated public theorems section",
    )

    # 3. F07: Truncating 1 line from `All curated public theorems:` MUST fail
    rep_p.write_bytes("\n".join(rep_orig_txt.splitlines()[:-1]).encode("utf-8") + b"\n")
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True, enforce_pinned_sha=False),
        "F07 truncated curated theorem section by 1 entry",
    )
    rep_p.write_bytes(rep_orig)

    # 4. F07: Shifting total_package_axiom_profile counts (same sum!) MUST fail
    s_shift = json.loads(ax_orig.decode("utf-8"))
    s_shift["total_package_axiom_profile"]["[]"] -= 1
    s_shift["total_package_axiom_profile"]["[propext]"] += 1
    ax_p.write_bytes((json.dumps(s_shift, indent=2) + "\n").encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True, enforce_pinned_sha=False),
        "F07 shifted total_package_axiom_profile split",
    )

    # 4b. L05: Flipping l05_module_kind_verified or source_set_option_count MUST fail
    s_l05 = json.loads(ax_orig.decode("utf-8"))
    s_l05["l05_module_kind_verified"] = False
    ax_p.write_bytes((json.dumps(s_l05, indent=2) + "\n").encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True, enforce_pinned_sha=False),
        "L05 l05_module_kind_verified=False",
    )
    s_opt = json.loads(ax_orig.decode("utf-8"))
    s_opt["source_set_option_count"] = 1
    ax_p.write_bytes((json.dumps(s_opt, indent=2) + "\n").encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True, enforce_pinned_sha=False),
        "F07 source_set_option_count=1",
    )
    ax_p.write_bytes(ax_orig)

    # 5. F07: Appending `set_option maxHeartbeats 999999` to a Lean source MUST fail
    sub_mod = repo / "lean" / "OddFlatCircuitComplexity" / "LeafPExact.lean"
    sub_orig = sub_mod.read_bytes()
    sub_mod.write_bytes(sub_orig + b"set_option maxHeartbeats 999999\n")
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True, enforce_pinned_sha=True),
        "F07 source-level set_option in LeafPExact.lean",
    )
    sub_mod.write_bytes(sub_orig)

    # 6. F10: Removing one of the 11 submodules MUST fail
    sub_mod.unlink()
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True, enforce_pinned_sha=True),
        "F10 missing LeafPExact.lean submodule",
    )
    sub_mod.write_bytes(sub_orig)
    assert vrg.verify_lean_sources(repo, require_lean=True, enforce_pinned_sha=True)["axioms_summary_checked"] is True


def test_real_repo_pinned_round3_digests_and_pdf_pin_rejection(tmp_path: Path) -> None:
    """Verify all 4 pinned Round-3 digests and 11-submodule Lean map on REPO_ROOT plus tampered PDF rejection."""
    j_res = vrg.verify_verification_json(REPO_ROOT, enforce_pinned_sha=True)
    assert j_res["bytes"] == vrg.EXPECTED_VERIFICATION_JSON_BYTES == 72035
    assert j_res["sha256"] == vrg.EXPECTED_VERIFICATION_JSON_SHA256

    l_res = vrg.verify_lean_sources(REPO_ROOT, require_lean=True, enforce_pinned_sha=True)
    assert l_res["lean_files_scanned"] == 12
    assert len(vrg.EXPECTED_LEAN_THEOREM_MAP) == 73
    assert len(vrg.EXPECTED_LEAN_SUPPORTING_INVARIANTS) == 36
    assert l_res["axioms_summary_sha256"] == vrg.EXPECTED_AXIOMS_SUMMARY_SHA256
    assert l_res["axioms_report_sha256"] == vrg.EXPECTED_AXIOMS_REPORT_SHA256

    m_res = vrg.verify_metadata(REPO_ROOT, require_metadata=True, check_readme_pins=True)
    assert m_res["cross_file_dois_verified"] == 13

    h_res = vrg.verify_hygiene(REPO_ROOT, require_pdf=True)
    pdf_rep = h_res["paper_pdf_report"]
    assert pdf_rep is not None
    assert pdf_rep["bytes"] == vrg.EXPECTED_PAPER_PDF_BYTES == 626043
    assert pdf_rep["pages"] == vrg.EXPECTED_PAPER_PDF_PAGES == 44
    assert pdf_rep["sha256"] == vrg.EXPECTED_PAPER_PDF_SHA256
    assert pdf_rep["sha256_matched"] is True

    # Tampered PDF in synthetic repo MUST fail closed under require_pdf=True
    repo = _create_synthetic_repo(tmp_path, with_full_lean_and_meta=False)
    (repo / "paper" / "odd_flat_circuit_complexity_v1_0.pdf").write_bytes(
        _make_minimal_pdf("Tampered PDF body.")
    )
    _assert_raises_runtime(
        lambda: vrg.verify_hygiene(repo, require_pdf=True),
        "Tampered PDF rejected under require_pdf=True",
    )


def test_cr_byte_bom_cache_dir_gfm_and_lean_token_scanners(tmp_path: Path) -> None:
    """Verify CR/BOM/cache/tracked-.lake, GFM unescaped pipes, and all 9 forbidden Lean tokens."""
    repo = _create_synthetic_repo(tmp_path)
    assert vrg.verify_hygiene(repo, require_pdf=False)["cr_bytes"] == 0

    cr_file = repo / "notes.md"
    cr_file.write_bytes(b"# Title\r\nClean line\n")
    _assert_raises_runtime(lambda: vrg.verify_hygiene(repo), "CR byte injection")
    cr_file.unlink()

    bom_file = repo / "bom.txt"
    bom_file.write_bytes(b"\xef\xbb\xbfclean text\n")
    _assert_raises_runtime(lambda: vrg.verify_hygiene(repo), "UTF-8 BOM injection")
    bom_file.unlink()

    lake_cache = repo / "lean" / ".lake" / "build"
    lake_cache.mkdir(parents=True)
    (lake_cache / "Mod.olean").write_bytes(b"\x00\x01")
    assert vrg.verify_hygiene(repo)["cache_dirs"] == 0

    git_bin = shutil.which("git")
    if git_bin is not None:
        subprocess.run([git_bin, "-C", str(repo), "init", "-b", "main"], check=True, capture_output=True)
        subprocess.run(
            [git_bin, "-C", str(repo), "add", "-f", "lean/.lake/build/Mod.olean"],
            check=True,
            capture_output=True,
        )
        _assert_raises_runtime(lambda: vrg.verify_hygiene(repo), "tracked lean/.lake in git ls-files")

    assert vrg.validate_markdown_tables("ok.md", "| A | B |\n|---|---|\n| `\\|R\\|` | `1` |\n") == 1
    _assert_raises_runtime(
        lambda: vrg.validate_markdown_tables("bad.md", "| A | B |\n|---|---|\n| `|R|` | `1` |\n"),
        "unescaped pipe",
    )

    target = repo / "lean" / "OddFlatCircuitComplexity" / "Carrier.lean"
    for snippet in (
        "theorem t : True := by " + "so" + "rry\n",
        "theorem t : True := by " + "ad" + "mit\n",
        "ax" + "iom magic : False\n",
        "un" + "safe def fastEval : Nat := 0\n",
        "theorem t : 1 = 1 := by " + "native_" + "decide\n",
        "#check " + "Classical." + "choice\n",
        "#check Lean." + "ofReduceBool\n",
        "#check Lean." + "trustCompiler\n",
        "set_" + "option maxHeartbeats 400000\n",
    ):
        target.write_bytes(snippet.encode("utf-8"))
        _assert_raises_runtime(
            lambda: vrg.verify_lean_sources(repo, require_lean=False),
            f"Lean forbidden snippet {snippet.strip()!r}",
        )


def test_f12_f14_f17_denylist_redaction_overlap_and_relative_paths(tmp_path: Path) -> None:
    """Verify F12 overlapping denylist redaction, F14 tilde/samefile, and F17 relative ../denylist.txt."""
    repo = _create_synthetic_repo(tmp_path)
    ext_dir = tmp_path / "external_cfg"
    ext_dir.mkdir()

    # F12: Include overlapping generic host-prefix and vendor-word tokens alongside a synthetic token
    overlap_posix = "/us" + "ers/"
    overlap_word = "op" + "us"
    dummy_tok = "__TEST_FORBIDDEN_TOKEN__"
    deny_file = ext_dir / "denylist.txt"
    deny_file.write_bytes(
        f"# test comment\n{overlap_posix}\n{overlap_word}\n{dummy_tok}\n".encode("utf-8")
    )

    # F17: Relative external path ../external_cfg/denylist.txt from inside repo MUST be accepted!
    old_cwd = Path.cwd()
    try:
        os.chdir(repo)
        loaded_rel = vrg.load_denylist_file(Path("../external_cfg/denylist.txt"), repo_root=repo)
        assert loaded_rel == (overlap_posix, overlap_word, dummy_tok.lower())
    finally:
        os.chdir(old_cwd)

    # F12 + P1-11: Overlapping denylist matches AND labels containing denylist tokens MUST be redacted!
    for sample_tok in (overlap_posix, overlap_word, dummy_tok):
        exc = _assert_raises_runtime(
            lambda t=sample_tok: vrg.scan_text_for_forbidden_tokens(
                f"dir/{t}/sample.txt", f"prefix {t} suffix", extra_denylist=loaded_rel
            ),
            f"F12 overlapping denylist {sample_tok!r}",
        )
        assert sample_tok.lower() not in str(exc).lower(), f"F12 regression: echoed {sample_tok!r}!"

    # P1-11: Propagated metadata exception at CLI boundary MUST redact raw, backslash, mixed-sep, and repr()-escaped paths!
    synth_path_tok = "SYNTHETIC_R4_a69_b42/a/b"
    deny_path_file = ext_dir / "denylist_paths.txt"
    deny_path_file.write_bytes(f"{dummy_tok}\n{synth_path_tok}\n".encode("utf-8"))
    meta_repo = _create_synthetic_repo(tmp_path / "cli_redact", with_full_lean_and_meta=True)
    cff_bad = meta_repo / "CITATION.cff"
    cff_bad.write_bytes(
        cff_bad.read_text("utf-8")
        .replace("license: Apache-2.0", "license: [SYNTHETIC_R4_a69_b42\\a\\b]")
        .encode("utf-8")
    )
    proc_redact = subprocess.run(
        [
            sys.executable,
            "-B",
            "-X",
            "utf8",
            str(REPO_ROOT / "src" / "verify_release29_gate.py"),
            "--root",
            str(meta_repo),
            "--skip-replay",
            "--require-metadata",
            "--denylist-file",
            str(deny_path_file),
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    assert proc_redact.returncode != 0
    combined_io = (proc_redact.stdout + proc_redact.stderr).lower()
    assert "synthetic_r4_a69_b42" not in combined_io, (
        f"P1-11 regression: repr-escaped Windows denylist path leaked via CLI: {combined_io!r}"
    )
    # Mixed-separator label redaction directly
    exc_mixed = _assert_raises_runtime(
        lambda: vrg.scan_text_for_forbidden_tokens(
            "SYNTHETIC_R4_a69_b42/a\\b/file.txt",
            "body SYNTHETIC_R4_a69_b42\\a/b",
            extra_denylist=(synth_path_tok.lower(),),
        ),
        "P1-11 mixed-separator label redaction",
    )
    assert "synthetic_r4_a69_b42" not in str(exc_mixed).lower()

    # F14: Tilde-prefixed path consumes expanded external canonical file, not repo decoy `~`
    decoy_tilde_dir = repo / "~"
    decoy_tilde_dir.mkdir()
    (decoy_tilde_dir / "denylist.txt").write_bytes(b"__WRONG_REPO_TILDE_DECOY__\n")
    orig_env = {k: os.environ.get(k) for k in ("HOME", "USERPROFILE")}
    try:
        os.environ["HOME"] = str(ext_dir)
        os.environ["USERPROFILE"] = str(ext_dir)
        os.chdir(repo)
        loaded_tilde = vrg.load_denylist_file(Path("~/denylist.txt"), repo_root=repo)
        assert loaded_tilde == loaded_rel
    finally:
        os.chdir(old_cwd)
        for k, v in orig_env.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
        shutil.rmtree(decoy_tilde_dir)

    # Inside-repo and hard-linked denylist rejected
    inside_deny = repo / "inside_denylist.txt"
    inside_deny.write_bytes(b"__SOME_TOKEN__\n")
    _assert_raises_runtime(
        lambda: vrg.load_denylist_file(inside_deny, repo_root=repo),
        "denylist inside repo root",
    )
    inside_deny.unlink()

    ext_hardlink = ext_dir / "hl_denylist.txt"
    os.link(repo / "LICENSE", ext_hardlink)
    _assert_raises_runtime(
        lambda: vrg.load_denylist_file(ext_hardlink, repo_root=repo),
        "external denylist hard-linked to repo file",
    )


def test_generic_vendor_host_and_f14_pdf_trailer_id_scanners(tmp_path: Path) -> None:
    """Verify vendor/host rejection and F14 comment/hex-escaped PDF /ID[...] detection."""
    for sample in (
        "My" + "Clau" + "de" + "Run",
        "draft " + "g" + "pt-5",
        "draft " + "op" + "us",
        "note " + "as" + "tra",
        "model " + "gem" + "ini",
        "win " + "D:" + "\\etc\\work",
        "posix " + "/us" + "ers/alice/doc",
        "doi " + "<PENDING_" + "ZENODO_TEST>",
        "old " + "2522" + "1840",
    ):
        _assert_raises_runtime(
            lambda s=sample: vrg.scan_text_for_forbidden_tokens("sample", s),
            f"forbidden sample {sample!r}",
        )

    clean_pdf = tmp_path / "clean.pdf"
    clean_pdf.write_bytes(_make_minimal_pdf("Clean theorem text."))
    assert vrg.scan_pdf_file(clean_pdf, require_embedded_fonts=False)["pdfinfo_scanned"] is True

    # F14: compact, multiline, comment-separated, and hex-escaped `/I#44` MUST all fail closed
    for idx, snippet in enumerate(
        (
            b"/ID[<0123><0123>]",
            b"/ID\n  [<abcd><abcd>]",
            b"/ID% comment\n[<abcd><abcd>]",
            b"/I#44 [<abcd><abcd>]",
            b"/I#44% comment\r\n[<abcd><abcd>]",
        )
    ):
        id_pdf = tmp_path / f"trailer_id_{idx}.pdf"
        id_pdf.write_bytes(_make_minimal_pdf("Clean body.", trailer_id_snippet=snippet))
        _assert_raises_runtime(
            lambda p=id_pdf: vrg.scan_pdf_file(p, require_embedded_fonts=False, forbid_timestamps=True),
            f"F14 PDF trailer ID variant #{idx}",
        )


def _load_script_module(mod_name: str, script_path: Path):
    spec = importlib.util.spec_from_file_location(mod_name, script_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def test_f11_rollback_cp06_cp07_canonical_redirect_and_cp08_walk_onerror(
    tmp_path: Path,
) -> None:
    """Regressions for F11 (mid-commit os.replace rollback), CP06, CP07, and CP08."""
    bp_mod = _load_script_module("_bp_f11_cp06_r29_test", REPO_ROOT / "paper" / "build_paper.py")
    render_dir = tmp_path / "ext_renders"
    render_dir.mkdir()
    (render_dir / "page-01.png").write_bytes(b"EXISTING_P1")
    (render_dir / "page-02.png").write_bytes(b"EXISTING_P2")
    (render_dir / "page-notes.png").write_bytes(b"EXISTING_NOTES")
    dummy_pdf = tmp_path / "two_page.pdf"
    dummy_pdf.write_bytes(b"%PDF-1.4\n%%EOF\n")

    orig_bp_run = bp_mod.subprocess.run
    orig_bp_which = bp_mod.shutil.which
    orig_bp_replace = bp_mod.os.replace
    orig_bp_unlink = bp_mod.os.unlink
    orig_is_symlink_bp = Path.is_symlink
    try:
        bp_mod.shutil.which = lambda cmd: (
            f"/usr/bin/{cmd}" if cmd in ("pdftoppm", "pdfinfo") else orig_bp_which(cmd)
        )

        def _full_stage(cmd, **kwargs):
            if Path(cmd[0]).name.startswith("pdfinfo"):
                return subprocess.CompletedProcess(cmd, 0, stdout="Pages:          2\n", stderr="")
            prefix = Path(cmd[-1])
            (prefix.parent / "page-01.png").write_bytes(b"NEW_P1")
            (prefix.parent / "page-02.png").write_bytes(b"NEW_P2")
            return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

        bp_mod.subprocess.run = _full_stage

        # P1-10 / F11: Symlinked owned page file MUST be rejected BEFORE any replacement!
        p1_norm = os.path.normcase(str(render_dir / "page-01.png"))
        Path.is_symlink = lambda self, t=p1_norm: (  # type: ignore[method-assign]
            True if os.path.normcase(str(self)) == t else orig_is_symlink_bp(self)
        )
        try:
            bp_mod._render_pages(dummy_pdf, render_dir, expected_pages=2)
        except ValueError:
            pass
        else:
            raise AssertionError("P1-10 regression: symlinked owned page-01.png accepted")
        finally:
            Path.is_symlink = orig_is_symlink_bp  # type: ignore[method-assign]
        assert (render_dir / "page-01.png").read_bytes() == b"EXISTING_P1"
        assert (render_dir / "page-02.png").read_bytes() == b"EXISTING_P2"

        # F11: Fail on the 2nd os.replace -> page-01.png MUST roll back to EXISTING_P1!
        replace_calls = {"n": 0}

        def _fail_second_replace(src, dst):
            replace_calls["n"] += 1
            if replace_calls["n"] == 2:
                raise OSError("simulated mid-commit failure on page 2")
            return orig_bp_replace(src, dst)

        bp_mod.os.replace = _fail_second_replace
        try:
            bp_mod._render_pages(dummy_pdf, render_dir, expected_pages=2)
        except OSError:
            pass
        else:
            raise AssertionError("Expected OSError on 2nd os.replace")
        assert (render_dir / "page-01.png").read_bytes() == b"EXISTING_P1", "F11 rollback failed!"
        assert (render_dir / "page-02.png").read_bytes() == b"EXISTING_P2"
        assert (render_dir / "page-notes.png").read_bytes() == b"EXISTING_NOTES"
        assert not [p.name for p in render_dir.iterdir() if p.name.startswith(".tmp-")]

        # P1-10 / F11: Fail when unlinking obsolete page-03.png -> ALL pages (01, 02, 03) roll back!
        (render_dir / "page-03.png").write_bytes(b"OBSOLETE_P3")
        bp_mod.os.replace = orig_bp_replace

        def _fail_obsolete_unlink(path):
            if Path(path).name == "page-03.png":
                raise OSError("simulated obsolete page unlink failure")
            return orig_bp_unlink(path)

        bp_mod.os.unlink = _fail_obsolete_unlink
        try:
            bp_mod._render_pages(dummy_pdf, render_dir, expected_pages=2)
        except OSError:
            pass
        else:
            raise AssertionError("P1-10 regression: obsolete page unlink failure was not raised")
        finally:
            bp_mod.os.unlink = orig_bp_unlink
        assert (render_dir / "page-01.png").read_bytes() == b"EXISTING_P1", "P1-10 obsolete-page rollback failed on p1!"
        assert (render_dir / "page-02.png").read_bytes() == b"EXISTING_P2", "P1-10 obsolete-page rollback failed on p2!"
        assert (render_dir / "page-03.png").read_bytes() == b"OBSOLETE_P3"
        assert (render_dir / "page-notes.png").read_bytes() == b"EXISTING_NOTES"

        # R3-P1-03: If rollback restoration ALSO fails, surface combined diagnostic AND retain backup dir!
        orig_bp_copy2 = bp_mod.shutil.copy2

        def _fail_restore_p1(src, dst, *args, **kwargs):
            if Path(dst).parent == render_dir and Path(dst).name == "page-01.png":
                raise OSError("simulated rollback copy2 failure on page-01.png")
            return orig_bp_copy2(src, dst, *args, **kwargs)

        bp_mod.os.unlink = _fail_obsolete_unlink
        bp_mod.shutil.copy2 = _fail_restore_p1
        retained_bak_dir: Path | None = None
        try:
            bp_mod._render_pages(dummy_pdf, render_dir, expected_pages=2)
        except RuntimeError as rb_err:
            msg = str(rb_err)
            assert "rollback restoration failed" in msg and "recoverable backups retained in " in msg
            retained_bak_dir = Path(msg.rsplit("recoverable backups retained in ", 1)[1].strip())
            assert retained_bak_dir.is_dir()
            assert (retained_bak_dir / "page-01.png").read_bytes() == b"EXISTING_P1"
            assert (retained_bak_dir / "page-03.png").read_bytes() == b"OBSOLETE_P3"
        else:
            raise AssertionError("R3-P1-03 regression: rollback restoration failure was silently discarded")
        finally:
            bp_mod.os.unlink = orig_bp_unlink
            bp_mod.shutil.copy2 = orig_bp_copy2
            if retained_bak_dir is not None and retained_bak_dir.exists():
                shutil.rmtree(retained_bak_dir)
        # Restore page-01.png cleanly for the final positive shrink test
        (render_dir / "page-01.png").write_bytes(b"EXISTING_P1")

        # Successful 3->2 page shrink replaces 01..02 and removes obsolete page-03.png cleanly
        assert bp_mod._render_pages(dummy_pdf, render_dir, expected_pages=2) == 2
        assert (render_dir / "page-01.png").read_bytes() == b"NEW_P1"
        assert (render_dir / "page-02.png").read_bytes() == b"NEW_P2"
        assert not (render_dir / "page-03.png").exists()
        assert (render_dir / "page-notes.png").read_bytes() == b"EXISTING_NOTES"
    finally:
        bp_mod.subprocess.run = orig_bp_run
        bp_mod.shutil.which = orig_bp_which
        bp_mod.os.replace = orig_bp_replace
        bp_mod.os.unlink = orig_bp_unlink
        Path.is_symlink = orig_is_symlink_bp  # type: ignore[method-assign]

    # CP07: src/verify_circuit_complexity.py redirected canonical ledger rejected
    vcc_mod = _load_script_module(
        "_vcc_cp07_r29_test", REPO_ROOT / "src" / "verify_circuit_complexity.py"
    )
    repo = _create_synthetic_repo(tmp_path)
    canon_path = repo / "data" / "circuit_complexity_verification.json"
    readme_path = repo / "README.md"
    readme_path.write_bytes(b"# Companion Release 29 synthetic README\n")
    assert (
        vcc_mod.validate_out_destination(canon_path, repo_root=repo)
        == repo.resolve(strict=True) / "data" / "circuit_complexity_verification.json"
    )
    orig_is_symlink = Path.is_symlink
    try:
        for sym_target in (canon_path, repo / "data"):
            sym_norm = os.path.normcase(str(sym_target))
            Path.is_symlink = lambda self, t=sym_norm: (  # type: ignore[method-assign]
                True if os.path.normcase(str(self)) == t else orig_is_symlink(self)
            )
            try:
                vcc_mod.validate_out_destination(canon_path, repo_root=repo)
                raise AssertionError(f"CP07 regression: symlinked {sym_target.name} accepted")
            except ValueError:
                pass
    finally:
        Path.is_symlink = orig_is_symlink  # type: ignore[method-assign]

    # CP08: os.walk onerror fails closed on PermissionError
    ext_cfg = tmp_path / "cp08_ext"
    ext_cfg.mkdir()
    deny_path = ext_cfg / "deny.txt"
    deny_path.write_bytes(b"__CP08_TEST_TOKEN__\n")
    orig_walk = os.walk
    try:
        def _perm_error_walk(top, topdown=True, onerror=None, followlinks=False):
            for dirpath, dirnames, filenames in orig_walk(
                top, topdown=topdown, onerror=onerror, followlinks=followlinks
            ):
                if Path(dirpath).name == "data":
                    err = PermissionError(13, "Permission denied", dirpath)
                    if onerror is not None:
                        onerror(err)
                    continue
                yield dirpath, dirnames, filenames

        os.walk = _perm_error_walk
        _assert_raises_runtime(
            lambda: vrg.load_denylist_file(deny_path, repo_root=repo),
            "CP08 PermissionError during os.walk in load_denylist_file",
        )
        _assert_raises_runtime(
            lambda: vrg.verify_hygiene(repo),
            "CP08 PermissionError during os.walk in verify_hygiene",
        )
    finally:
        os.walk = orig_walk
