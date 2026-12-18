#!/usr/bin/env python3
"""Positional numerical, formula, theorem, and table verification gate for Companion Release 29.

Uses only the Python standard library and binds printed tables, continuation headers,
full normalized theorem displays, comparison operators, hypothesis blocks, per-key
bibliography DOI assignments, Lean 4 declaration rows, and finite verification cells
positionally to independently recomputed exact integer formulas as well as
``data/circuit_complexity_verification.json`` and ``lean/axioms_summary.json``.
The ``--mutation-test`` option monkeypatches the in-memory file reader (never writing
any mutated file) to confirm that cell swaps, row swaps, header swaps, module swaps,
DOI swaps, inequality flips, and parameter perturbations all fail closed.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

if not __debug__:
    raise RuntimeError(
        "python -O (__debug__ == False) is not permitted for verify_paper_numbers.py"
    )

PAPER_DIR = Path(__file__).resolve().parent
REPO_ROOT = PAPER_DIR.parent
DATA_JSON = REPO_ROOT / "data" / "circuit_complexity_verification.json"
LEAN_JSON = REPO_ROOT / "lean" / "axioms_summary.json"
LEAN_REPORT = REPO_ROOT / "lean" / "AXIOMS_REPORT.txt"
LEAN_SRC_DIR = REPO_ROOT / "lean" / "OddFlatCircuitComplexity"

SUPERSEDED_R21_V100 = "2522" + "1840"
PENDING_TOKEN = "<PENDING_" + "ZENODO_"

MANUSCRIPT_FILES: tuple[str, ...] = (
    "paper.tex",
    "refs.bib",
    "sections/01_introduction.tex",
    "sections/02_preliminaries.tex",
    "sections/03_unrestricted_dags.tex",
    "sections/04_leaf_p_dags.tex",
    "sections/05_rank_and_constants.tex",
    "sections/05b_parallel_depth.tex",
    "sections/06_open_problems.tex",
    "sections/07_appendix_artifacts.tex",
)

EXPECTED_BIB_KEY_DOIS: tuple[tuple[str, str, str | None], ...] = (
    ("BakerPixley1975", "10.1007/BF01187059", None),
    ("Post1941", "10.1515/9781400882366", None),
    ("Rosenberg1970", "10.1002/mana.19700440120", None),
    ("Yang2026R03", "10.5281/zenodo.21800031", None),
    ("Yang2026R06", "10.5281/zenodo.21866741", None),
    ("Yang2026R07", "10.5281/zenodo.21868044", None),
    ("Yang2026R13", "10.5281/zenodo.21887403", None),
    ("Yang2026R14", "10.5281/zenodo.22069704", None),
    ("Yang2026R20", "10.5281/zenodo.25179277", "10.5281/zenodo.25179276"),
    ("Yang2026R24", "10.5281/zenodo.25265560", None),
    ("Yang2026R28", "10.5281/zenodo.25371940", "10.5281/zenodo.25371939"),
)


def _read_text(rel_path: str) -> str:
    """Read raw UTF-8 bytes without universal-newline translation (F24)."""
    return (PAPER_DIR / rel_path).read_bytes().decode("utf-8")


def _norm_ws(s: str) -> str:
    return re.sub(r"\s+", " ", s.strip())


def _fmt_tex_int(val: int) -> str:
    return f"{val:,}".replace(",", "{,}")


def _compute_circuit_bounds(
    b: int, h: int, blocks: tuple[int, ...]
) -> tuple[int, int, int, int, int, int, int, int]:
    """Return (m, n, r28_lb, r28_gen_ub, wi_gen, r28_lp_ub, wi_lp_exact, wi_lpe_exact)."""
    assert len(blocks) == b and b >= 1 and h >= 0
    m = sum(blocks)
    n = m + h
    r28_lb = max(n - 1, b * b)
    if b == 1:
        c0 = blocks[0]
        r28_gen_ub = n if h == 0 else (n + 1 if c0 == 1 else n + 3)
        wi_gen = n if h == 0 else (n + 1 if c0 == 1 else n + 2)
        r28_lp_ub = 2 * n - 1 if h == 0 else (n + 2 if c0 == 1 else n + c0 + 3)
        return m, n, r28_lb, r28_gen_ub, wi_gen, r28_lp_ub, r28_lp_ub, r28_lp_ub
    r28_gen_ub = 3 * b * b + n - 1
    r28_lp_ub = 4 * b * b + 2 * m + h - 2 * b - 1
    if b == 2:
        wi_gen = n + 7
        if h == 0:
            wi_lp = 2 * m + 8 + (1 if m == 2 else 0)
            wi_lpe = 2 * m + 6 + (1 if m == 2 else 0)
        else:
            wi_lp = 2 * m + h + 7
            wi_lpe = wi_lp
    else:
        wi_gen = 2 * b * b + n - b + (1 if h >= 1 else 0)
        b0 = 2 * b * b + 2 * (m - b)
        if h == 0:
            wi_lp = b0 + 2 - (1 if m > b else 0)
        else:
            wi_lp = b0 + h + 2
        wi_lpe = wi_lp
    return m, n, r28_lb, r28_gen_ub, wi_gen, r28_lp_ub, wi_lp, wi_lpe


def _skip_brace_group(text: str, pos: int, label: str) -> int:
    if pos >= len(text) or text[pos] != "{":
        raise AssertionError(f"Missing column spec brace in {label}")
    depth = 0
    while pos < len(text):
        ch = text[pos]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return pos + 1
        pos += 1
    raise AssertionError(f"Unclosed column spec brace in {label}")


def _split_rows(segment: str) -> list[str]:
    """Split LaTeX tabular rows on top-level '\\\\' (ignoring nested braces)."""
    rows: list[str] = []
    buf: list[str] = []
    depth = 0
    i = 0
    n = len(segment)
    while i < n:
        ch = segment[i]
        if ch == "{":
            depth += 1
            buf.append(ch)
            i += 1
        elif ch == "}":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
        elif depth == 0 and ch == "\\" and i + 1 < n and segment[i + 1] == "\\":
            rows.append("".join(buf))
            buf.clear()
            i += 2
        else:
            buf.append(ch)
            i += 1
    tail = "".join(buf).strip()
    if tail:
        rows.append(tail)
    return rows


def _split_cells(row: str) -> list[str]:
    """Split a LaTeX tabular row on top-level '&'."""
    cells: list[str] = []
    buf: list[str] = []
    depth = 0
    for i, ch in enumerate(row):
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth = max(0, depth - 1)
        if depth == 0 and ch == "&" and (i == 0 or row[i - 1] != "\\"):
            cells.append("".join(buf))
            buf.clear()
        else:
            buf.append(ch)
    cells.append("".join(buf))
    return cells


def _extract_table_by_label(tex: str, label: str) -> tuple[list[str], list[list[str]]]:
    """Extract (header_cells, body_rows) for a table or longtable carrying \\label{label}."""
    needle = f"\\label{{{label}}}"
    for m_env in re.finditer(
        r"\\begin\{(table|longtable)\}.*?\\end\{\1\}", tex, re.S
    ):
        kind = m_env.group(1)
        block = m_env.group(0)
        if needle not in block:
            continue
        if kind == "table":
            m_tab = re.search(r"\\begin\{tabular\}", block)
            if m_tab is None:
                raise AssertionError(f"Missing tabular inside table {label}")
            pos = _skip_brace_group(block, m_tab.end(), label)
            end_idx = block.find(r"\end{tabular}", pos)
            if end_idx < 0:
                raise AssertionError(f"Missing \\end{{tabular}} inside table {label}")
            body = block[pos:end_idx]
            m_top = re.search(r"\\toprule(.*?)\\midrule", body, re.S)
            m_mid = re.search(r"\\midrule(.*?)\\bottomrule", body, re.S)
            if m_top is None or m_mid is None:
                raise AssertionError(f"Missing booktabs rules inside table {label}")
            header_raw = m_top.group(1).strip()
            body_raw = m_mid.group(1)
            cont_headers: list[str] = []
        else:
            start_tag = r"\begin{longtable}"
            pos = block.find(start_tag) + len(start_tag)
            pos = _skip_brace_group(block, pos, label)
            end_idx = block.find(r"\end{longtable}", pos)
            if end_idx < 0:
                raise AssertionError(f"Missing \\end{{longtable}} inside {label}")
            body = block[pos:end_idx]
            fh_idx = body.find(r"\endfirsthead")
            lf_idx = body.find(r"\endlastfoot")
            if fh_idx < 0 or lf_idx < 0:
                raise AssertionError(
                    f"Missing \\endfirsthead or \\endlastfoot in longtable {label}"
                )
            head_part = body[:fh_idx]
            m_top = re.search(r"\\toprule(.*?)\\midrule", head_part, re.S)
            if m_top is None:
                raise AssertionError(f"Missing \\toprule/\\midrule in longtable {label}")
            header_raw = m_top.group(1).strip()
            eh_idx = body.find(r"\endhead", fh_idx + len(r"\endfirsthead"))
            if eh_idx < 0:
                raise AssertionError(f"Missing \\endhead in longtable {label}")
            cont_part = body[fh_idx + len(r"\endfirsthead") : eh_idx]
            if f"Table~\\ref{{{label}}} (continued)" not in cont_part:
                raise AssertionError(
                    f"Missing continuation caption in longtable {label}"
                )
            m_ctop = re.search(r"\\toprule(.*?)\\midrule", cont_part, re.S)
            if m_ctop is None:
                raise AssertionError(
                    f"Missing continuation \\toprule/\\midrule in longtable {label}"
                )
            cont_raw = m_ctop.group(1).strip()
            if cont_raw.endswith(r"\\"):
                cont_raw = cont_raw[:-2].strip()
            cont_headers = [_norm_ws(c) for c in _split_cells(cont_raw)]
            body_raw = body[lf_idx + len(r"\endlastfoot") :]

        if header_raw.endswith(r"\\"):
            header_raw = header_raw[:-2].strip()
        headers = [_norm_ws(c) for c in _split_cells(header_raw)]
        if kind == "longtable" and cont_headers != headers:
            raise AssertionError(
                f"longtable {label} continuation header mismatch: "
                f"{cont_headers!r} != {headers!r}"
            )
        rows: list[list[str]] = []
        for line in _split_rows(body_raw):
            cleaned = re.sub(r"\\addlinespace(?:\[[^\]]*\])?", "", line)
            cleaned = cleaned.replace(r"\midrule", "").strip()
            if not cleaned:
                continue
            rows.append([_norm_ws(c) for c in _split_cells(cleaned)])
        return headers, rows
    raise AssertionError(f"Table with {needle} not found")


def _extract_env_by_label(tex: str, env: str, label: str) -> str:
    """Extract normalized text of the \\begin{env}...\\label{label}...\\end{env} block."""
    needle = f"\\label{{{label}}}"
    pat = re.compile(
        rf"\\begin\{{{re.escape(env)}\}}.*?\\end\{{{re.escape(env)}\}}", re.S
    )
    for m in pat.finditer(tex):
        if needle in m.group(0):
            return _norm_ws(m.group(0))
    raise AssertionError(f"Environment {env!r} with {needle} not found")


def _assert_exact_substrings(text: str, label: str, fragments: list[str]) -> None:
    """Assert every normalized fragment occurs verbatim in strict order inside text (F06)."""
    pos = 0
    for idx, frag in enumerate(fragments):
        norm_f = _norm_ws(frag)
        hit = text.find(norm_f, pos)
        if hit < 0:
            raise AssertionError(
                f"[{label}] Missing or out-of-order exact fragment #{idx}: {norm_f!r}"
            )
        pos = hit + len(norm_f)


def _clean_tex_ident_list(cell: str) -> tuple[str, ...]:
    """Extract ordered literal Lean identifiers from a \\texttt{...} cell."""
    out: list[str] = []
    for m in re.finditer(r"\\texttt\{([^}]*)\}", cell):
        ident = re.sub(r"\\allowbreak\s*", "", m.group(1)).replace(r"\_", "_").strip()
        if ident:
            out.append(ident)
    return tuple(out)


def _check_hygiene_and_bib() -> None:
    for rel in MANUSCRIPT_FILES:
        txt = _read_text(rel)
        if "\r" in txt:
            raise AssertionError(f"CR byte detected in {rel}")
        if txt.startswith("\ufeff"):
            raise AssertionError(f"UTF-8 BOM detected in {rel}")
        if SUPERSEDED_R21_V100 in txt:
            raise AssertionError(f"Superseded Release #21 v1.0.0 DOI in {rel}")
        if PENDING_TOKEN in txt:
            raise AssertionError(f"Unresolved pending DOI placeholder in {rel}")

    bib_txt = _read_text("refs.bib")
    entries = list(re.finditer(r"@\w+\{([^,\s]+),(.*?)(?=\n@\w+\{|\Z)", bib_txt, re.S))
    found_keys = [m.group(1) for m in entries]
    expected_keys = [k for k, _, _ in EXPECTED_BIB_KEY_DOIS]
    if found_keys != expected_keys:
        raise AssertionError(f"refs.bib key mismatch: {found_keys!r} != {expected_keys!r}")
    for m, (exp_key, exp_doi, exp_concept) in zip(entries, EXPECTED_BIB_KEY_DOIS, strict=True):
        body = m.group(2)
        m_doi = re.search(r"\bdoi\s*=\s*\{([^}]+)\}", body)
        if m_doi is None or m_doi.group(1).strip() != exp_doi:
            raise AssertionError(
                f"refs.bib per-key DOI mismatch for {exp_key}: "
                f"{m_doi.group(1).strip() if m_doi else None!r} != {exp_doi!r}"
            )
        if exp_concept is not None and f"concept DOI {exp_concept}" not in body:
            raise AssertionError(
                f"refs.bib missing concept DOI {exp_concept} in {exp_key}"
            )
    if "Direct {All-Strata} Normal Form, Exact Counting, and the Odd Flat Carrier Assembly Theorem" not in bib_txt:
        raise AssertionError("Archived v1.0.0 title for Yang2026R20 missing in refs.bib")


def _check_overview_table(intro_tex: str) -> None:
    headers, rows = _extract_table_by_label(intro_tex, "tab:overview")
    expected_headers = [
        "Regime",
        r"Baseline $\SDAG$~\cite{Yang2026R28}",
        r"Exact $\SDAG$",
        r"Baseline $\SDAGp$~\cite{Yang2026R28}",
        r"Exact $\SDAGp$",
        r"Exact $\SDAGpeOnly$",
    ]
    if headers != expected_headers:
        raise AssertionError(
            f"tab:overview header mismatch: {headers!r} != {expected_headers!r}"
        )
    expected_rows: list[list[str]] = [
        [r"$b=1, h=0$", r"$[\max(n-1,1),\, n]$", r"$n$", r"$[\max(n-1,1),\, 2n-1]$", r"$2n - 1$", r"$2n - 1$"],
        [r"$b=1, h\ge 1, c_0=1$", r"$[n-1,\, n+1]$", r"$n + 1$", r"$[n-1,\, n+2]$", r"$n + 2$", r"$n + 2$"],
        [r"$b=1, h\ge 1, c_0\ge 2$", r"$[n-1,\, n+3]$", r"$n + 2$", r"$[n-1,\, n+c_0+3]$", r"$n + c_0 + 3$", r"$n + c_0 + 3$"],
        [r"$b=2, h=0, m=2$", r"$[4,\, 13]$", r"$9$", r"$[4,\, 15]$", r"$13$", r"$11$"],
        [r"$b=2, h=0, m\ge 3$", r"$\stack{[\max(m-1,4),}{m+11]}$", r"$m + 7$", r"$\stack{[\max(m-1,4),}{2m+11]}$", r"$2m + 8$", r"$2m + 6$"],
        [r"$b=2, h\ge 1$", r"$\stack{[\max(n-1,4),}{n+11]}$", r"$n + 7$", r"$\stack{[\max(n-1,4),}{2m+h+11]}$", r"$2m + h + 7$", r"$2m + h + 7$"],
        [r"$b\ge 3, h=0$", r"$\stack{[\max(n-1,b^2),}{3b^2+n-1]}$", r"$2b^2 + n - b$", r"$\stack{[\max(n-1,b^2),}{4b^2+2m-2b-1]}$", r"$B_0 + 2 - [m > b]$", r"$B_0 + 2 - [m > b]$"],
        [r"$b\ge 3, h\ge 1$", r"$\stack{[\max(n-1,b^2),}{3b^2+n-1]}$", r"$2b^2 + n - b + 1$", r"$\stack{[\max(n-1,b^2),}{4b^2+2m+h-2b-1]}$", r"$B_0 + h + 2$", r"$B_0 + h + 2$"],
    ]
    if rows != expected_rows:
        raise AssertionError(
            f"tab:overview mismatch (got {len(rows)} rows, expected {len(expected_rows)}): {rows!r}"
        )


BENCHMARK_SPECS: tuple[tuple[int, int, tuple[int, ...]], ...] = (
    (1, 0, (1,)),
    (1, 0, (3,)),
    (1, 1, (1,)),
    (1, 2, (1,)),
    (1, 1, (2,)),
    (1, 2, (3,)),
    (2, 0, (1, 1)),
    (2, 0, (2, 1)),
    (2, 0, (2, 2)),
    (2, 1, (1, 1)),
    (2, 2, (1, 1)),
    (2, 1, (2, 1)),
    (3, 0, (1, 1, 1)),
    (3, 0, (2, 1, 1)),
    (3, 1, (1, 1, 1)),
    (3, 1, (2, 1, 1)),
    (4, 0, (1, 1, 1, 1)),
    (4, 1, (1, 1, 1, 1)),
    (4, 1, (2, 1, 1, 1)),
    (5, 0, (1, 1, 1, 1, 1)),
)


def _check_benchmark_table(leafp_tex: str, data_json: dict | None) -> None:
    headers, rows = _extract_table_by_label(leafp_tex, "tab:benchmarks")
    expected_headers = [
        "$b$",
        "$h$",
        "$m$",
        "$n$",
        "Block sizes $(c_i)$",
        r"Baseline $\SDAG$",
        r"Exact $\SDAG$",
        r"Baseline $\SDAGp$",
        r"Exact $\SDAGp$",
        r"Exact $\SDAGpeOnly$",
    ]
    if headers != expected_headers:
        raise AssertionError(
            f"tab:benchmarks header mismatch: {headers!r} != {expected_headers!r}"
        )
    if len(rows) != len(BENCHMARK_SPECS):
        raise AssertionError(
            f"tab:benchmarks row count {len(rows)} != {len(BENCHMARK_SPECS)}"
        )
    for idx, (got, (b, h, blocks)) in enumerate(
        zip(rows, BENCHMARK_SPECS, strict=True)
    ):
        m, n, r28_lb, r28_g, wi_g, r28_lp, wi_lp, wi_lpe = _compute_circuit_bounds(
            b, h, blocks
        )
        block_str = "$(" + ", ".join(str(x) for x in blocks) + ")$"
        exp = [
            f"${b}$",
            f"${h}$",
            f"${m}$",
            f"${n}$",
            block_str,
            f"$[{r28_lb}, {r28_g}]$",
            f"${wi_g}$",
            f"$[{r28_lb}, {r28_lp}]$",
            f"${wi_lp}$",
            f"${wi_lpe}$",
        ]
        if got != exp:
            raise AssertionError(
                f"tab:benchmarks row {idx} (b={b}, h={h}, c={blocks}) mismatch: {got!r} != {exp!r}"
            )

    if data_json is not None:
        json_rows = data_json["executed_dag_benchmarks"]
        if len(json_rows) != len(BENCHMARK_SPECS):
            raise AssertionError(
                f"JSON executed_dag_benchmarks count {len(json_rows)} != {len(BENCHMARK_SPECS)}"
            )
        for idx, (jr, (b, h, blocks)) in enumerate(
            zip(json_rows, BENCHMARK_SPECS, strict=True)
        ):
            m, n, r28_lb, r28_g, wi_g, r28_lp, wi_lp, wi_lpe = _compute_circuit_bounds(
                b, h, blocks
            )
            got_tuple = (
                jr["b"],
                jr["h"],
                tuple(jr["blocks"]),
                jr["m"],
                jr["n"],
                jr["r28_t6_lb"],
                jr["r28_t6_ub_general"],
                jr["wave_i_s_dag_exact"],
                jr["r28_t6_ub_leaf_p"],
                jr["wave_i_leaf_p_lb"],
                jr["wave_i_leaf_p_ub"],
                jr["wave_i_leaf_p_const_e_exact"],
            )
            exp_tuple = (b, h, blocks, m, n, r28_lb, r28_g, wi_g, r28_lp, wi_lp, wi_lp, wi_lpe)
            if got_tuple != exp_tuple:
                raise AssertionError(
                    f"JSON executed_dag_benchmarks[{idx}] mismatch: {got_tuple!r} != {exp_tuple!r}"
                )


def _check_constants_table(rank_tex: str) -> None:
    headers, rows = _extract_table_by_label(rank_tex, "tab:constants")
    expected_headers = [
        "Circuit model",
        r"Constants $\mathcal{C}$",
        "Regime",
        "Exact relation to constant-free size",
    ]
    if headers != expected_headers:
        raise AssertionError(
            f"tab:constants header mismatch: {headers!r} != {expected_headers!r}"
        )
    expected_rows = [
        [
            r"Unrestricted ($\SDAG$)",
            r"$\{\bot, \top\}$",
            r"All $b \ge 1, h \ge 0$",
            r"$\SDAGbt(k, g) = \SDAG(k, g)$ (zero reduction)",
        ],
        [
            r"Unrestricted ($\SDAG$)",
            r"$\{\bot, \top, e\}$",
            r"All $b \ge 1, h \ge 0$",
            r"$\SDAGe(k, g) = \SDAG(k, g)$ (zero reduction)",
        ],
        [
            r"Leaf-only-$P$ ($\SDAGp$)",
            r"$\{\bot, \top\}$",
            r"All $b \ge 1, h \ge 0$",
            r"$\SDAGpbt(k, g) = \SDAGp(k, g)$ (zero reduction)",
        ],
        [
            r"Leaf-only-$P$ ($\SDAGp$)",
            r"$\{e\}$ or $\{\bot, \top, e\}$",
            r"$b = 2, h = 0$",
            r"$\SDAGpeOnly(k, g) = 2m + 6 + [\,m = 2\,]$ (saves $2$ gates)",
        ],
        [
            r"Leaf-only-$P$ ($\SDAGp$)",
            r"$\{e\}$ or $\{\bot, \top, e\}$",
            r"All other $(b, h)$",
            r"$\SDAGpeOnly(k, g) = \SDAGp(k, g)$ (zero reduction)",
        ],
    ]
    if rows != expected_rows:
        raise AssertionError(f"tab:constants mismatch: {rows!r} != {expected_rows!r}")


EXPECTED_LEAN_MAP_ROWS: tuple[tuple[str, str, tuple[str, ...]], ...] = (
    (r"Def.~\ref{def:carrier}", "Carrier", ("Mk",)),
    (r"Def.~\ref{def:cells}", "Cells", ("Cell",)),
    (
        r"Defs.~\ref{def:dag}--\ref{def:exact-guard}",
        "DagCore",
        ("Dag", "Dag.IsLeafP", "IsExactGuardDag", "IsExactGuardDagPin", "compileDag"),
    ),
    (r"Lem.~\ref{lem:standing} ($b = 0$)", "DagCore", ("no_exact_dag_all_neut",)),
    (
        r"Lems.~\ref{lem:I1}--\ref{lem:I2}",
        "TargetPruning",
        (
            "dIntDag",
            "eBDag",
            "crossDag",
            "aClsDag",
            "aBDag",
            "lemma_I1_target_pruning",
            "lemma_I1_target_pruning_strict_of_not_pruned",
            "lemma_I2_top_gate_accounting",
            "lemma_I2_excess_zero_iff",
        ),
    ),
    (
        r"Lem.~\ref{lem:I5}",
        "TargetPruning",
        ("lemma_I5_cross_bucket_ge_one", "lemma_I5_cross_joins_ge"),
    ),
    (
        r"Lems.~\ref{lem:I3}--\ref{lem:I4}",
        "UnrestrictedLower",
        (
            "blockComponentCount",
            "neutralSignedUF",
            "neutralTreeComponentCount",
            "lemma_I3_block_contrib",
            "lemma_I4_neutral_contrib",
        ),
    ),
    (
        r"Lem.~\ref{lem:I6}, Thm.~\ref{thm:I} (LB)",
        "UnrestrictedLower",
        (
            "exactUnrestrictedDagSize",
            "lemma_I6_last_join_h0",
            "lemma_I6_first_internal_join_b2_h0",
            "lemma_I6_b2_h0_lower",
            "lemma_I6_b1_lower",
            "theorem_I_lower_pin",
            "theorem_I_lower",
        ),
    ),
    (
        r"Cons.~\ref{con:I-b1}--\ref{con:I-even}, Thm.~\ref{thm:I}",
        "UnrestrictedUpper",
        (
            "theorem_I_upper_b1",
            "theorem_I_upper_mixed",
            "theorem_I_upper_even_b_ge3",
            "theorem_I_exact_unrestricted",
        ),
    ),
    (
        r"Lems.~\ref{lem:J1}, \ref{lem:J2}",
        "LeafPLower",
        (
            "exactLeafPB1Size",
            "eBSignDag",
            "lemma_J1_block_contrib_leafP",
            "lemma_J2_eBSign_pos",
            "lemma_J2_b1_neutral_leafP",
            "theorem_J_b1_lower_pin",
        ),
    ),
    (
        r"Lem.~\ref{lem:J3}, Thm.~\ref{thm:J} (LB)",
        "LeafPLower",
        (
            "exactLeafPB2H0Size",
            "crossOrientDag",
            "lemma_J3_four_oriented_cross",
            "lemma_J3_b2_h0_lower",
            "theorem_J_b2_h_ge1_lower",
            "theorem_J_b_ge3_h0_lower",
            "theorem_J_b_ge3_h_ge1_lower",
        ),
    ),
    (
        r"Cons.~\ref{con:J-b1}--\ref{con:J1} (and earlier upper)",
        "LeafPUpper",
        (
            "theorem_J_upper_b1",
            "theorem_J_upper_b2_h0",
            "theorem_J_upper_b2_h_ge1_and_N1",
            "theorem_J_upper_b_ge3_and_N1",
        ),
    ),
    (
        r"Thm.~\ref{thm:J} (earlier base bounds)",
        "LeafPUpper",
        (
            "theorem_J_b1_exact",
            "theorem_J_b2_h0_exact",
            "theorem_J_b2_h_ge1_bounds",
            "theorem_J_b_ge3_h0_bounds",
            "theorem_J_b_ge3_h_ge1_bounds",
        ),
    ),
    (
        r"Thm.~\ref{thm:G} (base rank)",
        "ConstantsAndRank",
        (
            "theorem_K1_ambient_rank_monotonicity",
            "theorem_K1_unrestricted_rank_indep",
            "theorem_K1_leafP_rank_indep_b1",
            "theorem_K1_leafP_rank_indep_b2_h0",
        ),
    ),
    (
        r"Thm.~\ref{thm:K}(i)",
        "ConstantsAndRank",
        (
            "DagConst",
            "IsExactGuardDagConst",
            "elimBotTop_of_nonconst",
            "theorem_K2_const_bot_top_elim",
            "theorem_K2_threshold_iff",
        ),
    ),
    (
        r"Thm.~\ref{thm:K}(ii) (and earlier $12 < 13$ sep.)",
        "ConstantsAndRank",
        (
            "DagExt",
            "DagExt.EOnly",
            "IsExactGuardDagExt",
            "buildK3SepDag",
            "elimBotTopDagExt",
            "theorem_K3_const_e_invariance_unrestricted",
            "theorem_K3_const_e_invariance_leafP_b1",
            "theorem_K3_leafP_const_e_b2_h0_separation",
        ),
    ),
    (
        r"Lems.~\ref{lem:A}--\ref{lem:B}",
        "LeafPExact",
        (
            "lemma_A_joint_signed_block_connectivity",
            "lemma_B_isolated_last_join",
            "lemma_B_isolated_penultimate_join",
        ),
    ),
    (
        r"Thms.~\ref{thm:C}--\ref{thm:E}",
        "LeafPExact",
        (
            "theorem_C_leafP_mixed_lower_pin",
            "theorem_C_leafP_mixed_lower",
            "theorem_D_leafP_even_b_ge3_lower_pin",
            "theorem_D_leafP_even_b_ge3_lower",
            "theorem_E_leafP_b2_mixed_lower_pin",
            "theorem_E_leafP_b2_mixed_lower",
        ),
    ),
    (
        r"Cons.~\ref{con:C2}--\ref{con:C1}, Thm.~\ref{thm:J}, Prop.~\ref{prop:N1}",
        "LeafPExact",
        (
            "exactLeafPDagSize",
            "buildC1Gates",
            "buildC2Gates",
            "theorem_C1_leafP_b_ge3_exact_upper",
            "theorem_C2_leafP_b2_mixed_upper",
            "theorem_J_complete_exact_leafP",
        ),
    ),
    (
        r"Con.~\ref{con:C3}, Thm.~\ref{thm:F}",
        "RankAndDepth",
        (
            "exactLeafPEConstSize",
            "buildC3Dag",
            "theorem_C3_leafP_const_e_upper",
            "theorem_F_leafP_const_e_exact",
        ),
    ),
    (
        r"Thm.~\ref{thm:G}, Cor.~\ref{cor:G-univ}",
        "RankAndDepth",
        (
            "theorem_G_rank_lift_of_join_count",
            "theorem_G_optimal_leafP_rank_universal",
            "theorem_G_leafP_rank_indep_all",
            "isTargetPruned_of_optimal_unrestricted",
            "isTargetPruned_of_optimal_leafP",
        ),
    ),
    (
        r"Lem.~\ref{lem:H-kraft} (pruned/opt.\ LB, Kraft), Con.~\ref{con:H-par}, Thm.~\ref{thm:H}",
        "RankAndDepth",
        (
            "dagDepth",
            "ceilLog2",
            "pushMeetWKraft",
            "buildParallelMixedGates",
            "theorem_H_optimal_depth_lower_unrestricted",
            "theorem_H_optimal_depth_lower_leafP",
            "theorem_H_unrestricted_c_opt_ge_one",
            "theorem_H_optimal_size_log_depth",
        ),
    ),
    (
        r"Con.~\ref{con:H-leafp}, Thm.~\ref{thm:H-leafp}",
        "RankAndDepth",
        (
            "buildParallelLeafPC1Gates",
            "theorem_H_leafP_b_ge3",
            "theorem_H_leafP_optimal_size_log_depth",
        ),
    ),
)


def _check_lean_tables_and_prose(app_tex: str, lean_json: dict | None) -> None:
    headers, rows = _extract_table_by_label(app_tex, "tab:lean-map")
    expected_headers = ["Manuscript result", "Submodule", "Lean~4 declarations"]
    if headers != expected_headers:
        raise AssertionError(
            f"tab:lean-map header mismatch: {headers!r} != {expected_headers!r}"
        )
    if len(rows) != len(EXPECTED_LEAN_MAP_ROWS):
        raise AssertionError(
            f"tab:lean-map row count {len(rows)} != {len(EXPECTED_LEAN_MAP_ROWS)}"
        )

    printed_decls: list[str] = []
    for idx, (got, (exp_res, exp_mod, exp_decls)) in enumerate(
        zip(rows, EXPECTED_LEAN_MAP_ROWS, strict=True)
    ):
        if len(got) != 3:
            raise AssertionError(f"tab:lean-map row {idx} has {len(got)} columns != 3")
        if got[0] != exp_res:
            raise AssertionError(
                f"tab:lean-map row {idx} result mismatch: {got[0]!r} != {exp_res!r}"
            )
        if _clean_tex_ident_list(got[1]) != (exp_mod,):
            raise AssertionError(
                f"tab:lean-map row {idx} submodule mismatch: {_clean_tex_ident_list(got[1])!r} != {(exp_mod,)!r}"
            )
        got_decls = _clean_tex_ident_list(got[2])
        if got_decls != exp_decls:
            raise AssertionError(
                f"tab:lean-map row {idx} declarations mismatch: {got_decls!r} != {exp_decls!r}"
            )
        printed_decls.extend(got_decls)

    if len(printed_decls) != len(set(printed_decls)):
        raise AssertionError("Duplicate declaration printed in tab:lean-map")

    if lean_json is not None:
        ns_prefix = f"{lean_json['library']}."
        expected_set = {
            v.removeprefix(ns_prefix) for v in lean_json["theorem_map"].values()
        } | {
            v.removeprefix(ns_prefix)
            for v in lean_json["supporting_invariants"].values()
        }
        if set(printed_decls) != expected_set:
            missing = sorted(expected_set - set(printed_decls))
            extra = sorted(set(printed_decls) - expected_set)
            raise AssertionError(
                f"tab:lean-map set mismatch vs axioms_summary.json: "
                f"missing={missing!r}, extra={extra!r}"
            )
        for _, mod_name, decls in EXPECTED_LEAN_MAP_ROWS:
            src_path = LEAN_SRC_DIR / f"{mod_name}.lean"
            if not src_path.is_file():
                raise AssertionError(f"Missing Lean submodule file: {src_path.name}")
            src_txt = src_path.read_text(encoding="utf-8")
            for decl in decls:
                short_name = decl.split(".")[-1]
                pat = re.compile(
                    rf"(?m)^(?:(?:private|protected|noncomputable)\s+)*"
                    rf"(?:theorem|def|inductive|structure|abbrev)\s+"
                    rf"(?:{re.escape(decl)}|{re.escape(short_name)})\b"
                )
                if pat.search(src_txt) is None:
                    raise AssertionError(
                        f"Declaration {decl!r} not defined in {mod_name}.lean"
                    )

        m_headers, m_rows = _extract_table_by_label(app_tex, "tab:lean-modules")
        exp_m_headers = [
            "Submodule",
            "Total decls",
            "Non-internal",
            "Curated public",
            "Curated theorems",
        ]
        if m_headers != exp_m_headers:
            raise AssertionError(
                f"tab:lean-modules header mismatch: {m_headers!r} != {exp_m_headers!r}"
            )
        per_mod = lean_json["per_module_counts"]
        if len(m_rows) != len(per_mod) + 1:
            raise AssertionError(
                f"tab:lean-modules row count {len(m_rows)} != {len(per_mod) + 1}"
            )
        for idx, (got, entry) in enumerate(zip(m_rows[:-1], per_mod, strict=True)):
            mod_short = entry["module"].removeprefix(ns_prefix)
            exp = [
                rf"\texttt{{{mod_short}}}",
                f"${_fmt_tex_int(entry['total_decls'])}$",
                f"${_fmt_tex_int(entry['non_internal_decls'])}$",
                f"${_fmt_tex_int(entry['curated_public_decls'])}$",
                f"${_fmt_tex_int(entry['curated_public_theorems'])}$",
            ]
            if got != exp:
                raise AssertionError(
                    f"tab:lean-modules row {idx} ({mod_short}) mismatch: {got!r} != {exp!r}"
                )
        exp_tot = [
            "Total",
            f"${_fmt_tex_int(lean_json['total_package_decls'])}$",
            f"${_fmt_tex_int(lean_json['non_internal_decls'])}$",
            f"${_fmt_tex_int(lean_json['curated_public_decls'])}$",
            f"${_fmt_tex_int(lean_json['curated_public_theorems'])}$",
        ]
        if m_rows[-1] != exp_tot:
            raise AssertionError(
                f"tab:lean-modules Total row mismatch: {m_rows[-1]!r} != {exp_tot!r}"
            )

        lean_lines = sum(
            len(p.read_text(encoding="utf-8").splitlines())
            for p in sorted((REPO_ROOT / "lean").rglob("*.lean"))
        )
        tp = lean_json["total_package_axiom_profile"]
        np = lean_json["non_internal_axiom_profile"]
        cp = lean_json["curated_axiom_profile"]
        ctp = lean_json["curated_theorem_axiom_profile"]
        norm_app = _norm_ws(app_tex)
        _assert_exact_substrings(
            norm_app,
            "app:lean-prose",
            [
                lean_json["lean_commit"],
                f"${lean_json['module_count']}$ submodules (${lean_json['lean_source_files']}$ \\texttt{{.lean}} files, ${_fmt_tex_int(lean_lines)}$ lines total)",
                r"$0$ errors, $0$ compiler warnings, $0$ \texttt{sorry} or \texttt{admit} warnings, and $0$ \texttt{set\_\allowbreak option} directives",
                f"${lean_json['theorem_map_count']}$ entries of \\texttt{{theorem\\_\\allowbreak map}} and all ${len(lean_json['supporting_invariants'])}$ entries",
                lean_json["lean_platform"].replace("_", r"\_"),
                f"${_fmt_tex_int(lean_json['total_package_decls'])}$ total package declarations (${_fmt_tex_int(lean_json['total_package_theorems'])}$ theorems)",
                f"${_fmt_tex_int(tp['[]'])}$ in \\texttt{{[]}}, ${_fmt_tex_int(tp['[propext]'])}$ in \\texttt{{[propext]}}, ${_fmt_tex_int(tp['[Quot.sound]'])}$ in \\texttt{{[Quot.sound]}}, and ${_fmt_tex_int(tp['[propext, Quot.sound]'])}$ in \\texttt{{[propext, Quot.sound]}}",
                f"${_fmt_tex_int(lean_json['non_internal_decls'])}$ non-internal declarations (${_fmt_tex_int(lean_json['non_internal_theorems'])}$ theorems)",
                f"${_fmt_tex_int(np['[]'])}$ in \\texttt{{[]}}, ${_fmt_tex_int(np['[propext]'])}$ in \\texttt{{[propext]}}, ${_fmt_tex_int(np['[Quot.sound]'])}$ in \\texttt{{[Quot.sound]}}, and ${_fmt_tex_int(np['[propext, Quot.sound]'])}$ in \\texttt{{[propext, Quot.sound]}}",
                f"${_fmt_tex_int(lean_json['curated_public_decls'])}$ curated public declarations (${_fmt_tex_int(lean_json['curated_public_theorems'])}$ theorems)",
                f"${_fmt_tex_int(cp['[]'])}$ in \\texttt{{[]}}, ${_fmt_tex_int(cp['[propext]'])}$ in \\texttt{{[propext]}}, ${_fmt_tex_int(cp['[Quot.sound]'])}$ in \\texttt{{[Quot.sound]}}, and ${_fmt_tex_int(cp['[propext, Quot.sound]'])}$ in \\texttt{{[propext, Quot.sound]}}",
                f"${_fmt_tex_int(ctp['[]'])}$, ${_fmt_tex_int(ctp['[propext]'])}$, ${_fmt_tex_int(ctp['[Quot.sound]'])}$, ${_fmt_tex_int(ctp['[propext, Quot.sound]'])}$",
                f"${lean_json['forbidden_axioms_found']}$ forbidden axioms",
                r"\texttt{l05\_\allowbreak module\_\allowbreak kind\_\allowbreak verified: true}",
                f"\\texttt{{source\\_\\allowbreak set\\_\\allowbreak option\\_\\allowbreak count: {lean_json['source_set_option_count']}}}",
                f"${_fmt_tex_int(lean_json['reachable_package_decls_count'])}$ package declarations reachable",
                f"${lean_json['partial_decl_count']}$ non-reachable compiler-generated partial helpers",
                f"${_fmt_tex_int(LEAN_JSON.stat().st_size)}$ bytes",
                f"${_fmt_tex_int(LEAN_REPORT.stat().st_size)}$ bytes, ${len(LEAN_REPORT.read_text(encoding='utf-8').splitlines())}$ lines",
                "Six negative-control mutants",
            ],
        )


def _check_python_table_and_prose(app_tex: str, data_json: dict | None) -> None:
    headers, rows = _extract_table_by_label(app_tex, "tab:py-checks")
    expected_headers = ["Check", "Executed count", "Outcome"]
    if headers != expected_headers:
        raise AssertionError(
            f"tab:py-checks header mismatch: {headers!r} != {expected_headers!r}"
        )
    if len(rows) != 12:
        raise AssertionError(f"tab:py-checks row count {len(rows)} != 12")
    if data_json is None:
        return

    hc = data_json["headline_counts"]
    ti = data_json["theorem_i_unrestricted_dags"]
    tj = data_json["theorem_j_leaf_p_dags"]
    n1 = data_json["negative_result_n1_cross_buckets"]
    tk = data_json["theorem_k_rank_constants_and_frontier"]
    f3 = tk["theorem_f_c3_const_e_exact"]
    tg = tk["theorem_g_rank_lifting"]
    th = tk["theorem_h_parallel_depth"]
    th_lp = tk["theorem_h_leaf_p_parallel_depth"]
    copt = tk["theorem_h_c_opt_ge_one"]
    fg = tk["formula_grid_r28_vs_wave_i"]
    h_ex = sum(1 for c in th["cases"] if c["mode"] == "exhaustive_rn")
    h_st = len(th["cases"]) - h_ex
    b_lo, b_hi = fg["b_range"]
    h_lo, h_hi = fg["h_range"]
    bm_vars = hc["executed_dag_benchmark_variants_per_row"]
    bm_total = bm_vars * hc["executed_dag_benchmark_evaluations_per_variant"]

    # Bind ALL 3 columns (Check, Executed count, Outcome) of every row per F06 / P1-08
    expected_cell_checks: list[tuple[str, list[str], list[str], list[str]]] = [
        (
            "tab:py-checks[0]",
            [
                r"Theorem~\ref{thm:I} unrestricted DAGs",
                r"$b \in \{1, \dots, 5\}$, $h \in \{0, \dots, 3\}$, $k \in \{b, b+1\}$ plus $(b = 1, c_0 = 2, h = 1, k = 3)$",
            ],
            [
                f"${ti['exhaustive_cases']}$ exhaustive cases (${_fmt_tex_int(ti['exhaustive_rn_evaluations'])}$ $R_k^n$ evals)",
                f"${ti['structured_cases']}$ structured cases (${_fmt_tex_int(ti['structured_state_evaluations'])}$ state evals)",
                f"${ti['boundary_bot_checks']}$ $\\bot^n$ checks",
            ],
            [f"${ti['failures']}$ failures, exact gate counts match Theorem~\\ref{{thm:I}}"],
        ),
        (
            "tab:py-checks[1]",
            [
                r"Theorem~\ref{thm:J} $\leafP$ DAGs",
                r"Constructions~\ref{con:J-b1}--\ref{con:C1}, same parameter range plus Remark~\ref{rem:j2-split}",
            ],
            [
                f"${tj['exhaustive_cases']}$ exhaustive cases (${_fmt_tex_int(tj['exhaustive_rn_evaluations'])}$ $R_k^n$ evals)",
                f"${tj['structured_cases']}$ structured cases (${_fmt_tex_int(tj['structured_state_evaluations'])}$ state evals)",
                f"${tj['boundary_bot_checks']}$ $\\bot^n$ checks",
                f"${hc['j2_direct_split_counterexample_choices']}$ split-CE checks",
            ],
            [f"${tj['failures']}$ failures, $\\leafP$ verified on all circuits", f"all ${hc['j2_direct_split_counterexample_choices']}$ choices"],
        ),
        (
            "tab:py-checks[2]",
            [r"Proposition~\ref{prop:N1} target-pruned cross-bucket audits"],
            [
                f"${n1['total_audits']}$ audits",
                f"${n1['c2_audits_count']}$ for C2 at $b = 2$, $h = 1, 2, 3$",
                f"${n1['c1_audits_count']}$ for C1 across $b = 3, \\dots, 8$",
            ],
            ["All $b(b - 1)$ signed cross buckets have exact surviving size $1$"],
        ),
        (
            "tab:py-checks[3]",
            [r"Lemma~\ref{lem:standing} ($b = 0$ impossibility)"],
            [f"${hc['b0_impossibility_dag_cases']}$ DAG cases (${hc['b0_impossibility_scalar_evaluations']}$ scalar evals at $e^n$ and $\\bot^n$)"],
            ["$D(e^n) = e$ and $D(\\bot^n) = \\bot$ on all cases"],
        ),
        (
            "tab:py-checks[4]",
            [r"Theorem~\ref{thm:K}(i) ($\{\bot, \top\}$ elimination)"],
            [f"${hc['k2_constant_elim_dags']}$ DAGs (${_fmt_tex_int(hc['k2_constant_elim_mk_evaluations'])}$ $M_k^n$ evals)"],
            ["$0$ discrepancies, structural constant removal and $\\leafP$ preservation verified"],
        ),
        (
            "tab:py-checks[5]",
            [
                r"Theorem~\ref{thm:F} (Construction~\ref{con:C3} $e$-only $\leafP$ at $b = 2, h = 0$, $m \in \{2, 3, 4\}$, $k \in \{2, 3, 4\}$)",
            ],
            [f"${f3['cases_verified']}$ exhaustive cases (${_fmt_tex_int(f3['exhaustive_rn_evaluations'])}$ $R_k^m$ evals) plus ${f3['boundary_bot_checks']}$ $\\bot^m$ checks"],
            ["$0$ failures, $e$-only and boundary-safe, exact sizes $11, 12, 14$"],
        ),
        (
            "tab:py-checks[6]",
            [r"Theorem~\ref{thm:G} rank-lifting reductions"],
            [f"${_fmt_tex_int(tg['bad_words_checked'])}$ bad words, ${_fmt_tex_int(tg['elementary_reductions_checked'])}$ elementary orbit reductions"],
            [f"At most ${tg['max_nonbottom_reductions_observed']}$ bad-to-nonbottom reduction per word ($0$ violations)"],
        ),
        (
            "tab:py-checks[7]",
            [r"Theorem~\ref{thm:H} unrestricted parallel optimal-size depth (Construction~\ref{con:H-par} and rebalanced cyclic)"],
            [
                f"${th['cases_verified']}$ cases (${h_ex}$ exhaustive with ${_fmt_tex_int(th['exhaustive_rn_evaluations'])}$ $R_k^n$ evals",
                f"${h_st}$ structured with ${_fmt_tex_int(th['structured_state_evaluations'])}$ state evals",
                f"${th['cases_verified']}$ $\\bot^n$ checks)",
            ],
            [
                f"$0$ failures, exact Theorem~\\ref{{thm:I}} size, max overhead ${th['max_b1_overhead']}$ ($b = 1$), ${th['max_mixed_overhead']}$ (mixed), and ${th['max_even_overhead']}$ (even)",
            ],
        ),
        (
            "tab:py-checks[8]",
            [r"Theorem~\ref{thm:H} $C_{\mathrm{opt}} \ge 1$ lower bound ($b = c_0 = h = 1$, $k = 1$)"],
            [
                f"${copt['distinct_depth1_functions']}$ depth-$1$ functions, ${_fmt_tex_int(copt['depth_le2_size_le3_candidates_exhausted'])}$ size-$\\le 3$ depth-$\\le 2$ candidates exhausted, ${copt['depth3_witness_exhaustive_evals']}$ witness evals",
            ],
            [r"$0$ size-$3$ depth-$\le 2$ guards, size-$3$ depth-$3$ witness verified"],
        ),
        (
            "tab:py-checks[9]",
            [r"Theorem~\ref{thm:H-leafp} parallel optimal-size $\leafP$ depth (Construction~\ref{con:H-leafp} and balanced $b \le 2$)"],
            [
                f"${th_lp['cases_verified']}$ cases (${_fmt_tex_int(th_lp['exhaustive_rn_evaluations'])}$ exhaustive, ${_fmt_tex_int(th_lp['structured_state_evaluations'])}$ structured, ${th_lp['cases_verified']}$ $\\bot^n$ checks) plus ${th_lp['asymptotic_cases_verified']}$ skewed asymptotic cases",
            ],
            [
                f"$0$ failures, exact Theorem~\\ref{{thm:J}} size, max overhead ${th_lp['max_additive_overhead']} \\le 14$, target-pruned, $b(b - 1)$ singleton cross buckets on C1/C2 ($b \\ge 3$ or $b = 2, h \\ge 1$) and $(2, 2)$ at $b = 2, h = 0$",
            ],
        ),
        (
            "tab:py-checks[10]",
            [
                f"Formula-grid check (Prop.~\\ref{{prop:r28}} vs.\\ Thms.~\\ref{{thm:I}}, \\ref{{thm:J}}, \\ref{{thm:F}}, ${b_lo} \\le b \\le {b_hi}$, ${h_lo} \\le h \\le {h_hi}$)",
            ],
            [f"${fg['configs_verified']}$ grid configurations"],
            [f"Max gaps ${fg['max_unrestricted_gap']}$ (unrestricted), ${fg['max_leaf_p_gap_h0']}$ ($\\leafP$, $h = 0$), and ${fg['max_leaf_p_gap_h_ge1']}$ ($\\leafP$, $h \\ge 1$)"],
        ),
        (
            "tab:py-checks[11]",
            [f"Executed DAG benchmarks (all ${hc['executed_dag_benchmark_count']}$ rows of Table~\\ref{{tab:benchmarks}}, all ${bm_vars}$ variants)"],
            [f"${hc['executed_dag_benchmark_count']}$ signatures, ${bm_vars}$ variants, ${_fmt_tex_int(hc['executed_dag_benchmark_evaluations_per_variant'])}$ evals per variant (${_fmt_tex_int(bm_total)}$ total)"],
            [f"$0$ failures, all ${hc['executed_dag_benchmark_pruned_dags_audited']}$ benchmark DAGs target-pruned, exact match to Table~\\ref{{tab:benchmarks}} and depth bounds"],
        ),
    ]
    for (row_label, c0_frags, c1_frags, c2_frags), row in zip(expected_cell_checks, rows, strict=True):
        if len(row) != 3:
            raise AssertionError(f"{row_label} column count {len(row)} != 3")
        _assert_exact_substrings(row[0], f"{row_label}.check", c0_frags)
        _assert_exact_substrings(row[1], f"{row_label}.count", c1_frags)
        _assert_exact_substrings(row[2], f"{row_label}.outcome", c2_frags)

    norm_app = _norm_ws(app_tex)
    _assert_exact_substrings(
        norm_app,
        "app:python-prose",
        [
            f"schema version \\texttt{{{data_json['schema_version']}}}, status \\texttt{{{data_json['status']}}}, ${_fmt_tex_int(DATA_JSON.stat().st_size)}$ bytes",
            f"${_fmt_tex_int(hc['total_exhaustive_rn_evaluations'])}$ total",
            f"${_fmt_tex_int(hc['total_structured_state_evaluations'])}$ total",
            f"${hc['total_boundary_bot_checks']}$ evaluations at $\\bot^n$",
            f"All ${hc['executed_dag_benchmark_count']}$ formula-derived signatures in Table~\\ref{{tab:benchmarks}}",
            f"executing all ${bm_vars}$ circuit variants",
            f"with target-pruning verified on all ${hc['executed_dag_benchmark_pruned_dags_audited']}$ benchmark DAGs",
            f"${_fmt_tex_int(hc['executed_dag_benchmark_evaluations_per_variant'])}$ evaluations per variant (${_fmt_tex_int(bm_total)}$ benchmark evaluations total)",
        ],
    )


def _check_theorem_displays_and_hypotheses() -> None:
    """Bind full normalized theorem statements, operators, and hypotheses (F06)."""
    paper_tex = _norm_ws(_read_text("paper.tex"))
    intro_tex = _norm_ws(_read_text("sections/01_introduction.tex"))
    prelim_tex = _read_text("sections/02_preliminaries.tex")
    unres_tex = _read_text("sections/03_unrestricted_dags.tex")
    leafp_tex = _read_text("sections/04_leaf_p_dags.tex")
    rank_tex = _read_text("sections/05_rank_and_constants.tex")
    depth_tex = _read_text("sections/05b_parallel_depth.tex")
    open_tex = _read_text("sections/06_open_problems.tex")

    _assert_exact_substrings(
        paper_tex,
        "paper:abstract",
        [
            "height-two flat lattice on $2k + 3$ elements",
            "$\\SDAG(k, g)$ equals $n$ ($b = 1, h = 0$), $n + 1$ ($b = 1, h \\ge 1, c_0 = 1$), $n + 2$ ($b = 1, h \\ge 1, c_0 \\ge 2$), $n + 7$ ($b = 2$), $2b^2 + n - b$ ($b \\ge 3, h = 0$), and $2b^2 + n - b + 1$ ($b \\ge 3, h \\ge 1$)",
            "$2m + 8 + [m = 2]$ for $(b = 2, h = 0)$, $2m + h + 7$ for $(b = 2, h \\ge 1)$, $B_0 + 2 - [m > b]$ for $(b \\ge 3, h = 0)$, and $B_0 + h + 2$ for $(b \\ge 3, h \\ge 1)$",
            "$\\SDAGpe(k, g) = \\SDAGpeOnly(k, g)$ drops by exactly $2$ gates throughout $(b = 2, h = 0)$ to $2m + 6 + [m = 2]$ (boundary-safe, $11$ gates at $m = 2$)",
            "target-pruned circuit with $b \\ge 2$ and at most $(b + 1)^2 - 2$ joins",
            "$\\lceil \\log_2(S + 1) \\rceil \\le \\Dopt(k, g) \\le \\lceil \\log_2(S + 1) \\rceil + 8$ (with additive constant $C_{\\mathrm{opt}} \\ge 1$)",
            "$\\lceil \\log_2(S^{\\leafP} + 1) \\rceil \\le \\Doptp(k, g) \\le \\lceil \\log_2(S^{\\leafP} + 1) \\rceil + 14$",
        ],
    )
    _assert_exact_substrings(
        intro_tex,
        "sec:intro",
        [
            r"\cite[Theorem~6.2(ii)]{Yang2026R28}",
            r"\max(n - 1, b^2) \;\le\; \SDAG(k, g) \;\le\; 3b^2 + n - 1, \qquad \SDAGp(k, g) \;\le\; 4b^2 + 2m + h - 2b - 1",
            r"\cite[Open Problem~7.1]{Yang2026R28}",
            r"B_0(b, m) \;:=\; 2b^2 + 2(m - b), \qquad D_0(b, m, h) \;:=\; B_0(b, m) + h - 1 + 2\,[h \ge 1],",
            r"$\mu_i + 2d_i \ge 2c_i$ whenever $b \ge 2$ or $(b = 1 \text{ and } c_0 \ge 2)$",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(prelim_tex, "proposition", "prop:r28"),
        "prop:r28",
        [
            r"Let $k \ge b \ge 1$ and $g \in \Cell(k, n)$ have block sizes $c_0, \dots, c_{b-1} \ge 1$, support size $m = \sum_{i=0}^{b-1} c_i$, and $h = n - m \ge 0$ neutral coordinates.",
            r"For every $b \ge 1$, $\max(n - 1, b^2) \le \SDAG(k, g) \le \SDAGp(k, g)$.",
            r"$\SDAG(k, g) \le n$ and $\SDAGp(k, g) \le 2n - 1$ when $h = 0$",
            r"$\SDAG(k, g) \le n + 1$ and $\SDAGp(k, g) \le n + 2$ when $h \ge 1$ and $c_0 = 1$",
            r"$\SDAG(k, g) \le n + 3$ and $\SDAGp(k, g) \le n + c_0 + 3$ when $h \ge 1$ and $c_0 \ge 2$",
            r"For $b \ge 2$, $\SDAG(k, g) \le 3b^2 + n - 1$ and $\SDAGp(k, g) \le 4b^2 + 2m + h - 2b - 1$.",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(unres_tex, "theorem", "thm:I"),
        "thm:I",
        [
            r"Let $k \ge b \ge 1$ and $n \ge 1$, and let $g \in \Cell(k, n)$ have $b$ occupied orbit blocks $C_0, \dots, C_{b-1}$ of sizes $c_0, \dots, c_{b-1} \ge 1$ summing to $m$, together with $h = n - m \ge 0$ neutral coordinates.",
            r"\SDAG(k, g) \;=\; \begin{cases} n, & b = 1,\; h = 0, \\ n + 1, & b = 1,\; h \ge 1,\; c_0 = 1, \\ n + 2, & b = 1,\; h \ge 1,\; c_0 \ge 2, \\ n + 7, & b = 2, \\ 2b^2 + n - b, & b \ge 3,\; h = 0, \\ 2b^2 + n - b + 1, & b \ge 3,\; h \ge 1. \end{cases}",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(unres_tex, "lemma", "lem:I2"),
        "lem:I2",
        [
            r"2\Mtt + \Mta \;=\; (J + \Mtt - 1) + \Ftop,",
            r"S(D') \;=\; J + \Mtt + \Mta + A \;=\; 2J - 1 + A + \Ftop \;\ge\; 2J - 1 + A.",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(unres_tex, "lemma", "lem:I3"),
        "lem:I3",
        [
            r"either $b \ge 2$ or $(b = 1 \text{ and } c_0 \ge 2)$",
            r"\mu_i \;\ge\; c_i - t_i, \qquad d_i \;\ge\; 2t_i - 1 \;\ge\; 1, \qquad \mu_i + 2d_i \;\ge\; c_i + 3t_i - 2 \;\ge\; c_i + 1.",
            r"Whenever $d_i \ge 2$, one has $\mu_i + 2d_i \ge c_i + 3$.",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(unres_tex, "lemma", "lem:I4"),
        "lem:I4",
        [
            r"have $h \ge 1$ neutral coordinates.",
            r"\mu_B + 2 E_{\mathrm{join}} \;\ge\; h + 2.",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(unres_tex, "lemma", "lem:I5"),
        "lem:I5",
        [
            r"Let $k \ge b \ge 2$, $n \ge b$, and $g \in \Cell(k, n)$.",
            r"Consequently $J_{\mathrm{cross}} \ge b(b - 1)$.",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(unres_tex, "lemma", "lem:I6"),
        "lem:I6",
        [
            r"\emph{Last-join sharpening ($b \ge 2$, $h = 0$).} $\SDAG(k, g) \ge 2b^2 + n - b$.",
            r"\emph{First-internal-join sharpening ($b = 2$, $h = 0$).} Every target-pruned DAG $D'$ for $g$ has some block $i \in \{0, 1\}$ with $d_i \ge 2$, and consequently $\SDAG(k, g) \ge n + 7$.",
            r"$\SDAG(k, g) \ge n$ when $h = 0$, $\SDAG(k, g) \ge n + 1$ when $h \ge 1$ and $c_0 = 1$, and $\SDAG(k, g) \ge n + 2$ when $h \ge 1$ and $c_0 \ge 2$.",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(leafp_tex, "theorem", "thm:J"),
        "thm:J",
        [
            r"Let $k \ge b \ge 1$, $n \ge 1$, and $g \in \Cell(k, n)$ have occupied block sizes $c_0, \dots, c_{b-1} \ge 1$ summing to $m$ and $h = n - m \ge 0$ neutral coordinates.",
            r"\SDAGp(k, g) \;=\; \begin{cases} 2n - 1, & b = 1,\; h = 0, \\ n + 2, & b = 1,\; h \ge 1,\; c_0 = 1, \\ n + c_0 + 3, & b = 1,\; h \ge 1,\; c_0 \ge 2, \\ 2m + 8 + [\,m = 2\,], & b = 2,\; h = 0, \\ 2m + h + 7, & b = 2,\; h \ge 1, \\ B_0(b, m) + 2 - [\,m > b\,], & b \ge 3,\; h = 0, \\ B_0(b, m) + h + 2, & b \ge 3,\; h \ge 1. \end{cases}",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(leafp_tex, "lemma", "lem:J1"),
        "lem:J1",
        [
            r"either $b \ge 2$ or $(b = 1 \text{ and } c_0 \ge 2)$",
            r"\mu_i^+ + d_i \;\ge\; c_i, \qquad \mu_i^- + d_i \;\ge\; c_i, \qquad \mu_i + 2d_i \;\ge\; 2c_i.",
            r"Equality $\mu_i + 2d_i = 2c_i$ forces $d_i = 1$",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(leafp_tex, "lemma", "lem:A"),
        "lem:A",
        [
            r"Under the hypotheses of Lemma~\ref{lem:J1} ($b \ge 2$, or $b = 1$ with $c_0 \ge 2$), every occupied block $i \in \{0, \dots, b - 1\}$ in a target-pruned $\leafP$ DAG $D'$ (with or without constant-$e$ wires) satisfies",
            r"\mu_i + d_i \;\ge\; 2c_i - 1.",
            r"\delta_i \;\ge\; d_i - 1, \qquad\text{and}\qquad c_i = 1 \;\Longrightarrow\; \delta_i \;\ge\; 2(d_i - 1).",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(leafp_tex, "lemma", "lem:B"),
        "lem:B",
        [
            r"Let $D'$ be a target-pruned $\leafP$ DAG for $g \in \Cell(k, n)$ (with or without constant-$e$ wires).",
            r"every target-$\top$ gate not depending on $q$ evaluates to $\top$ at $x'$, and for every other surviving join gate $j \ne q$, each input arm of $j$ not depending on $q$ evaluates to a carrier atom in $R_k$ at $x'$ and whenever neither input arm of $j$ depends on $q$ one has $j(x') = \top$.",
            r"An isolated join $q$ cannot be the last surviving join of $D'$ in topological order, regardless of $\Ftop$.",
            r"then some target-$\top$ gate at or downstream of $q$ has excess fan-out (in particular, $\Ftop \ge 1$).",
            r"A unique surviving neutral join ($E_{\mathrm{join}} = 1$) when $h \ge 1$",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(leafp_tex, "lemma", "lem:J2"),
        "lem:J2",
        [
            r"Let $k \ge 1$, $b = 1$, $c_0 \ge 1$, and $h \ge 1$. Every target-pruned $\leafP$ DAG $D'$ for $g \in \Cell(k, c_0 + h)$ satisfies $E_{\mathrm{join}} \ge 2$ and",
            r"\mu_B + 2 E_{\mathrm{join}} \;\ge\; h + 4.",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(leafp_tex, "lemma", "lem:J3"),
        "lem:J3",
        [
            r"Let $k \ge 2$, $b = 2$, $h = 0$, and $g \in \Cell(k, m)$.",
            r"\SDAGp(k, g) \;\ge\; 2m + 8 + [\,m = 2\,].",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(leafp_tex, "theorem", "thm:C"),
        "thm:C",
        [
            r"For every $k \ge b \ge 2$, $h \ge 1$, and $g \in \Cell(k, m + h)$",
            r"S(D) \;\ge\; D_0(b, m, h) + 1 \;=\; B_0(b, m) + h + 2.",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(leafp_tex, "theorem", "thm:D"),
        "thm:D",
        [
            r"For every $k \ge b \ge 3$, $h = 0$, and $g \in \Cell(k, m)$",
            r"\SDAGp(k, g) \;\ge\; D_0(b, m, 0) + 3 - [\,m > b\,] \;=\; B_0(b, m) + 2 - [\,m > b\,].",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(leafp_tex, "theorem", "thm:E"),
        "thm:E",
        [
            r"For every $k \ge 2$, $b = 2$, $h \ge 1$, and $g \in \Cell(k, m + h)$",
            r"S(D) \;\ge\; D_0(2, m, h) + 2 \;=\; 2m + h + 7.",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(leafp_tex, "proposition", "prop:N1"),
        "prop:N1",
        [
            r"For every ambient rank $k \ge b \ge 2$ and every cell $g \in \Cell(k, n)$ with either $(b = 2 \text{ and } h \ge 1)$ or $(b \ge 3 \text{ and } h \ge 0)$",
            r"target-pruned, size-optimal $\leafP$ exact guard DAG",
            r"$b(b - 1)$ of $b(b - 1)$ buckets have size $1$, and $0$ have size $\ge 2$",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(rank_tex, "theorem", "thm:K"),
        "thm:K",
        [
            r"Let $k \ge b \ge 1$, $n \ge 1$, and $g \in \Cell(k, n)$ have block sizes $c_0, \dots, c_{b-1} \ge 1$ summing to $m$ and $h = n - m \ge 0$ neutral coordinates.",
            r"\SDAGbt(k, g) \;=\; \SDAG(k, g), \qquad \SDAGpbt(k, g) \;=\; \SDAGp(k, g), \\ \SDAGpe(k, g) \;=\; \SDAGpeOnly(k, g).",
            r"\SDAGe(k, g) \;=\; \SDAG(k, g).",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(rank_tex, "theorem", "thm:F"),
        "thm:F",
        [
            r"For every ambient rank $k \ge b \ge 1$, every arity $n \ge 1$, and every cell $g \in \Cell(k, n)$,",
            r"\SDAGpe(k, g) \;=\; \SDAGpeOnly(k, g) \;=\; \begin{cases} 2m + 6 + [\,m = 2\,], & b = 2,\; h = 0, \\ \SDAGp(k, g), & \text{otherwise.} \end{cases}",
            r"attaining $11 < 13$ at $m = 2$ and $2m + 6 < 2m + 8$ for $m \ge 3$",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(rank_tex, "theorem", "thm:G"),
        "thm:G",
        [
            r"Let $b \ge 2$, $n \ge b$, and let $D$ be a target-pruned DAG",
            r"J \;\le\; (b + 1)^2 - 2",
            r"for the embedded cell $g \in \Cell(k, n)$ over $M_k$ for every ambient rank $k \ge b$.",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(rank_tex, "corollary", "cor:G-univ"),
        "cor:G-univ",
        [
            r"For every cell $g$ with $(b = 2, h \ge 1)$ or $(b \ge 3, h \ge 0)$, every size-optimal $\leafP$ exact guard DAG $D$ for $g$ at minimal rank $b$ is target-pruned, satisfies $J(D) \le (b + 1)^2 - 2$, and is therefore an exact guard DAG for $g$ at every ambient rank $k \ge b$.",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(depth_tex, "theorem", "thm:H"),
        "thm:H",
        [
            r"For every ambient rank $k \ge b \ge 1$, every arity $n \ge 1$, and every cell $g \in \Cell(k, n)$ with $S := \SDAG(k, g)$, every size-optimal exact guard DAG $D$ for $g$ satisfies $\mathrm{depth}(D) \ge \lceil \log_2(S + 1) \rceil$,",
            r"\lceil \log_2(S + 1) \rceil \;\le\; \Dopt(k, g) \;\le\; \lceil \log_2(S + 1) \rceil + 8.",
            r"$\Dopt(k, g) \le \lceil \log_2(S + 1) \rceil + 3$ when $b = 1$, and $\Dopt(k, g) \le \lceil \log_2(S + 1) \rceil + 5$ when $(b \ge 2, h \ge 1)$ or $(b = 2, h = 0)$.",
            r"when $b = 1$, $c_0 = 1$, and $h = 1$ ($S = 3$), every size-$3$ exact guard DAG satisfies $\mathrm{depth}(D) \ge 3 = \lceil \log_2(S + 1) \rceil + 1$, so the uniform optimal-size additive depth overhead satisfies $C_{\mathrm{opt}} \ge 1$.",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(depth_tex, "theorem", "thm:H-leafp"),
        "thm:H-leafp",
        [
            r"For every ambient rank $k \ge b \ge 1$, every arity $n \ge 1$, and every cell $g \in \Cell(k, n)$ with $S^{\leafP} := \SDAGp(k, g)$, every size-optimal $\leafP$ exact guard DAG $D$ for $g$ satisfies $\mathrm{depth}(D) \ge \lceil \log_2(S^{\leafP} + 1) \rceil$,",
            r"\lceil \log_2(S^{\leafP} + 1) \rceil \;\le\; \Doptp(k, g) \;\le\; \lceil \log_2(S^{\leafP} + 1) \rceil + 14.",
            r"whose $b(b - 1)$ signed cross buckets all have exact surviving size $1$.",
        ],
    )
    _assert_exact_substrings(
        _extract_env_by_label(open_tex, "openproblem", "op:depth"),
        "op:depth",
        [
            r"$\lceil \log_2(S + 1) \rceil \le \Dopt(k, g) \le \lceil \log_2(S + 1) \rceil + 8$",
            r"$\lceil \log_2(S^{\leafP} + 1) \rceil \le \Doptp(k, g) \le \lceil \log_2(S^{\leafP} + 1) \rceil + 14$",
            r"$C_{\mathrm{opt}} \in \{1, \dots, 8\}$ and $C_{\mathrm{opt}}^{\leafP} \in \{0, \dots, 14\}$",
        ],
    )


def verify_all(*, require_jsons: bool = True) -> None:
    """Run all positional numerical, table, theorem, and Lean/Python cross-checks."""
    _check_hygiene_and_bib()

    data_json: dict | None = None
    if DATA_JSON.is_file():
        data_json = json.loads(DATA_JSON.read_text(encoding="utf-8"))
    elif require_jsons:
        raise FileNotFoundError(f"Missing required verification JSON: {DATA_JSON.name}")

    lean_json: dict | None = None
    if LEAN_JSON.is_file():
        lean_json = json.loads(LEAN_JSON.read_text(encoding="utf-8"))
    elif require_jsons:
        raise FileNotFoundError(f"Missing required Lean axiom summary: {LEAN_JSON.name}")

    _check_overview_table(_read_text("sections/01_introduction.tex"))
    _check_benchmark_table(_read_text("sections/04_leaf_p_dags.tex"), data_json)
    _check_constants_table(_read_text("sections/05_rank_and_constants.tex"))
    app_tex = _read_text("sections/07_appendix_artifacts.tex")
    _check_lean_tables_and_prose(app_tex, lean_json)
    _check_python_table_and_prose(app_tex, data_json)
    _check_theorem_displays_and_hypotheses()


def run_mutation_tests() -> int:
    """Monkeypatch _read_text in memory (zero disk writes) and verify every mutation fails."""
    global _read_text
    originals = {rel: (PAPER_DIR / rel).read_bytes().decode("utf-8") for rel in MANUSCRIPT_FILES}

    def _sub_once(rel: str, old: str, new: str) -> dict[str, str]:
        src = originals[rel]
        if old not in src:
            raise RuntimeError(f"Mutation setup failed: target {old!r} not found in {rel}")
        mutated = dict(originals)
        mutated[rel] = src.replace(old, new, 1)
        return mutated

    def _swap_lines(rel: str, a: str, b: str) -> dict[str, str]:
        src = originals[rel]
        if a not in src or b not in src:
            raise RuntimeError(f"Swap setup failed in {rel}")
        placeholder = "__SWAP_SENTINEL_R29__"
        mutated = dict(originals)
        mutated[rel] = src.replace(a, placeholder, 1).replace(b, a, 1).replace(placeholder, b, 1)
        return mutated

    mutations: list[tuple[str, dict[str, str]]] = [
        # Hygiene & bibliography mutations (incl. F10, F24)
        ("cr_byte_in_paper", _sub_once("paper.tex", "\n", "\r\n")),
        ("bom_in_intro", _sub_once("sections/01_introduction.tex", r"\section", "\ufeff\\section")),
        ("superseded_r21_doi", _sub_once("refs.bib", "25371940", SUPERSEDED_R21_V100)),
        ("pending_placeholder", _sub_once("sections/07_appendix_artifacts.tex", "25371940", PENDING_TOKEN + "R29>")),
        ("bib_r20_archived_title", _sub_once("refs.bib", "Direct {All-Strata} Normal Form", "All-Strata Normal Form")),
        ("bib_key_rename", _sub_once("refs.bib", "Yang2026R28,", "Yang2026R28X,")),
        ("bib_r24_r28_doi_swap_F10", _swap_lines("refs.bib", "10.5281/zenodo.25265560", "10.5281/zenodo.25371940")),
        # F01 locator & baseline mutations
        ("intro_r28_locator_F01", _sub_once("sections/01_introduction.tex", "Theorem~6.2(ii)", "Theorem~5.2(ii)")),
        ("intro_r28_open_F01", _sub_once("sections/01_introduction.tex", "Open Problem~7.1", "Open Problem~6.1")),
        ("benchmarks_row1_lb_F01", _sub_once("sections/04_leaf_p_dags.tex", r"$1$ & $0$ & $1$ & $1$ & $(1)$ & $[1, 1]$", r"$1$ & $0$ & $1$ & $1$ & $(1)$ & $[0, 1]$")),
        # F06 required theorem/operator/hypothesis/cell regressions
        ("thm_I_n7_to_2n7_F06", _sub_once("sections/03_unrestricted_dags.tex", "n + 7, & b = 2,", "2n + 7, & b = 2,")),
        ("thm_I_eq_to_lt_F06", _sub_once("sections/03_unrestricted_dags.tex", r"\SDAG(k, g) \;=\; \begin{cases}", r"\SDAG(k, g) \;<\; \begin{cases}")),
        ("thm_I_c_ge1_to_ge0_F06", _sub_once("sections/03_unrestricted_dags.tex", r"c_{b-1} \ge 1", r"c_{b-1} \ge 0")),
        ("thm_J_h0_to_h1_F06", _sub_once("sections/04_leaf_p_dags.tex", r"2m + 8 + [\,m = 2\,], & b = 2,\; h = 0,", r"2m + 8 + [\,m = 2\,], & b = 2,\; h = 1,")),
        ("thm_F_eq_to_ge_F06", _sub_once("sections/05_rank_and_constants.tex", r"\SDAGpeOnly(k, g) \;=\; \begin{cases}", r"\SDAGpeOnly(k, g) \;\ge\; \begin{cases}")),
        ("app_bot_to_top_F06", _sub_once("sections/07_appendix_artifacts.tex", r"evaluations at $\bot^n$", r"evaluations at $\top^n$")),
        # tab:overview mutations
        ("overview_header_swap", _sub_once("sections/01_introduction.tex", r"Exact $\SDAGp$ & Exact $\SDAGpeOnly$", r"Exact $\SDAGpeOnly$ & Exact $\SDAGp$")),
        ("overview_b2_h0_m2_lpe", _sub_once("sections/01_introduction.tex", r"$13$ & $11$ \\", r"$13$ & $12$ \\")),
        ("overview_b2_hge1_lp", _sub_once("sections/01_introduction.tex", r"$2m + h + 7$ & $2m + h + 7$", r"$2m + h + 8$ & $2m + h + 7$")),
        ("overview_bge3_h0_lp", _sub_once("sections/01_introduction.tex", r"$B_0 + 2 - [m > b]$ & $B_0 + 2 - [m > b]$", r"$B_0 + 4$ & $B_0 + 2 - [m > b]$")),
        (
            "overview_row_swap",
            _swap_lines(
                "sections/01_introduction.tex",
                r"$b=1, h=0$ & $[\max(n-1,1),\, n]$ & $n$ & $[\max(n-1,1),\, 2n-1]$ & $2n - 1$ & $2n - 1$ \\",
                r"$b=1, h\ge 1, c_0=1$ & $[n-1,\, n+1]$ & $n + 1$ & $[n-1,\, n+2]$ & $n + 2$ & $n + 2$ \\",
            ),
        ),
        # tab:benchmarks mutations
        ("benchmarks_header_swap", _sub_once("sections/04_leaf_p_dags.tex", r"Exact $\SDAGp$ & Exact $\SDAGpeOnly$", r"Exact $\SDAGpeOnly$ & Exact $\SDAGp$")),
        ("benchmarks_b2_h0_11_lpe", _sub_once("sections/04_leaf_p_dags.tex", r"$2$ & $0$ & $2$ & $2$ & $(1, 1)$ & $[4, 13]$ & $9$ & $[4, 15]$ & $13$ & $11$ \\", r"$2$ & $0$ & $2$ & $2$ & $(1, 1)$ & $[4, 13]$ & $9$ & $[4, 15]$ & $13$ & $12$ \\")),
        ("benchmarks_b2_h1_11_lp", _sub_once("sections/04_leaf_p_dags.tex", r"$2$ & $1$ & $2$ & $3$ & $(1, 1)$ & $[4, 14]$ & $10$ & $[4, 16]$ & $12$ & $12$ \\", r"$2$ & $1$ & $2$ & $3$ & $(1, 1)$ & $[4, 14]$ & $10$ & $[4, 16]$ & $13$ & $12$ \\")),
        ("benchmarks_b3_h0_111_lp", _sub_once("sections/04_leaf_p_dags.tex", r"$3$ & $0$ & $3$ & $3$ & $(1, 1, 1)$ & $[9, 29]$ & $18$ & $[9, 35]$ & $20$ & $20$ \\", r"$3$ & $0$ & $3$ & $3$ & $(1, 1, 1)$ & $[9, 29]$ & $18$ & $[9, 35]$ & $21$ & $20$ \\")),
        ("benchmarks_b4_h1_2111_lp", _sub_once("sections/04_leaf_p_dags.tex", r"$4$ & $1$ & $5$ & $6$ & $(2, 1, 1, 1)$ & $[16, 53]$ & $35$ & $[16, 66]$ & $37$ & $37$ \\", r"$4$ & $1$ & $5$ & $6$ & $(2, 1, 1, 1)$ & $[16, 53]$ & $35$ & $[16, 66]$ & $38$ & $37$ \\")),
        (
            "benchmarks_row_swap",
            _swap_lines(
                "sections/04_leaf_p_dags.tex",
                r"$5$ & $0$ & $5$ & $5$ & $(1, 1, 1, 1, 1)$ & $[25, 79]$ & $50$ & $[25, 99]$ & $52$ & $52$ \\",
                r"$4$ & $0$ & $4$ & $4$ & $(1, 1, 1, 1)$ & $[16, 51]$ & $32$ & $[16, 63]$ & $34$ & $34$ \\",
            ),
        ),
        # tab:constants mutations
        ("constants_header_swap", _sub_once("sections/05_rank_and_constants.tex", r"Circuit model & Constants $\mathcal{C}$", r"Constants $\mathcal{C}$ & Circuit model")),
        ("constants_c3_savings", _sub_once("sections/05_rank_and_constants.tex", r"(saves $2$ gates)", r"(saves $1$ gate)")),
        # tab:lean-map longtable mutations
        ("lean_map_firsthead_perturb", _sub_once("sections/07_appendix_artifacts.tex", "Manuscript result & Submodule & Lean~4 declarations \\\\\n\\midrule\n\\endfirsthead", "Manuscript result & Module & Lean~4 declarations \\\\\n\\midrule\n\\endfirsthead")),
        ("lean_map_conthead_perturb", _sub_once("sections/07_appendix_artifacts.tex", "Manuscript result & Submodule & Lean~4 declarations \\\\\n\\midrule\n\\endhead", "Manuscript result & Module & Lean~4 declarations \\\\\n\\midrule\n\\endhead")),
        ("lean_map_contcaption_drop", _sub_once("sections/07_appendix_artifacts.tex", r"Table~\ref{tab:lean-map} (continued)", r"Table~\ref{tab:lean-map}")),
        ("lean_map_module_swap", _sub_once("sections/07_appendix_artifacts.tex", r"Lem.~\ref{lem:I5} & \texttt{TargetPruning}", r"Lem.~\ref{lem:I5} & \texttt{UnrestrictedLower}")),
        ("lean_map_decl_order_swap", _sub_once("sections/07_appendix_artifacts.tex", r"\texttt{lemma\_\allowbreak I3\_\allowbreak block\_\allowbreak contrib}, \texttt{lemma\_\allowbreak I4\_\allowbreak neutral\_\allowbreak contrib}", r"\texttt{lemma\_\allowbreak I4\_\allowbreak neutral\_\allowbreak contrib}, \texttt{lemma\_\allowbreak I3\_\allowbreak block\_\allowbreak contrib}")),
        ("lean_map_decl_drop", _sub_once("sections/07_appendix_artifacts.tex", r", \texttt{theorem\_\allowbreak K3\_\allowbreak leafP\_\allowbreak const\_\allowbreak e\_\allowbreak b2\_\allowbreak h0\_\allowbreak separation}", "")),
        # tab:lean-modules mutations
        ("lean_modules_header_swap", _sub_once("sections/07_appendix_artifacts.tex", "Total decls & Non-internal", "Non-internal & Total decls")),
        ("lean_modules_cell_perturb", _sub_once("sections/07_appendix_artifacts.tex", r"\texttt{LeafPUpper} & $657$", r"\texttt{LeafPUpper} & $656$")),
        ("lean_modules_leafpexact_perturb", _sub_once("sections/07_appendix_artifacts.tex", r"\texttt{LeafPExact} & $1{,}517$", r"\texttt{LeafPExact} & $1{,}516$")),
        ("lean_modules_rankdepth_perturb", _sub_once("sections/07_appendix_artifacts.tex", r"\texttt{RankAndDepth} & $1{,}816$", r"\texttt{RankAndDepth} & $1{,}815$")),
        ("lean_modules_total_perturb", _sub_once("sections/07_appendix_artifacts.tex", r"Total & $6{,}447$", r"Total & $6{,}446$")),
        ("lean_prose_set_option_perturb", _sub_once("sections/07_appendix_artifacts.tex", r"\texttt{source\_\allowbreak set\_\allowbreak option\_\allowbreak count: 0}", r"\texttt{source\_\allowbreak set\_\allowbreak option\_\allowbreak count: 1}")),
        ("lean_map_leafpexact_drop", _sub_once("sections/07_appendix_artifacts.tex", r", \texttt{theorem\_\allowbreak J\_\allowbreak complete\_\allowbreak exact\_\allowbreak leafP}", "")),
        ("lean_map_rankdepth_drop", _sub_once("sections/07_appendix_artifacts.tex", r", \texttt{theorem\_\allowbreak H\_\allowbreak leafP\_\allowbreak optimal\_\allowbreak size\_\allowbreak log\_\allowbreak depth}", "")),
        # tab:py-checks & Appendix A prose mutations (incl. P1-08 Seat-2 regressions A:103, A:111)
        ("py_checks_header_swap", _sub_once("sections/07_appendix_artifacts.tex", "Check & Executed count & Outcome", "Check & Outcome & Executed count")),
        ("py_checks_thmi_h_range_P108", _sub_once("sections/07_appendix_artifacts.tex", r"$h \in \{0, \dots, 3\}$", r"$h \in \{0, \dots, 2\}$")),
        ("py_checks_grid_b_range_P108", _sub_once("sections/07_appendix_artifacts.tex", r"$1 \le b \le 12$", r"$1 \le b \ge 12$")),
        ("py_checks_thmi_evals", _sub_once("sections/07_appendix_artifacts.tex", "$12{,}193$", "$12{,}194$")),
        ("py_checks_thmj_evals", _sub_once("sections/07_appendix_artifacts.tex", "$19{,}298$", "$19{,}299$")),
        ("py_checks_c3_evals", _sub_once("sections/07_appendix_artifacts.tex", "$1{,}998$", "$1{,}997$")),
        ("py_checks_thmg_reds", _sub_once("sections/07_appendix_artifacts.tex", "$13{,}488$", "$13{,}487$")),
        ("py_checks_thmh_evals", _sub_once("sections/07_appendix_artifacts.tex", "$12{,}986$", "$12{,}985$")),
        ("py_checks_copt_cands", _sub_once("sections/07_appendix_artifacts.tex", "$19{,}584$", "$19{,}583$")),
        ("py_checks_leafp_overhead", _sub_once("sections/07_appendix_artifacts.tex", r"max overhead $10 \le 14$", r"max overhead $11 \le 14$")),
        ("py_checks_n1_c2_h_P108", _sub_once("sections/07_appendix_artifacts.tex", r"$h = 1, 2, 3$", r"$h = 1, 2, 4$")),
        ("py_checks_n1_c1_b_P108", _sub_once("sections/07_appendix_artifacts.tex", r"$b = 3, \dots, 8$", r"$b = 3, \dots, 9$")),
        ("py_checks_bench_evals", _sub_once("sections/07_appendix_artifacts.tex", "$228{,}166$ evals per variant", "$682{,}888$ evals per variant")),
        ("app_python_json_bytes", _sub_once("sections/07_appendix_artifacts.tex", "$72{,}035$ bytes", "$72{,}034$ bytes")),
        # Round-2, Round-3, & Round-4 Theorems A-H, P1-08, & Lemma mutations
        ("lem_A_c0_ge2_P108", _sub_once("sections/04_leaf_p_dags.tex", r"or $b = 1$ with $c_0 \ge 2$", r"or $b = 1$ with $c_0 \ge 1$")),
        ("lem_A_joint_bound", _sub_once("sections/04_leaf_p_dags.tex", r"\mu_i + d_i \;\ge\; 2c_i - 1.", r"\mu_i + d_i \;\ge\; 2c_i - 2.")),
        ("lem_B_leafp_hyp_P108", _sub_once("sections/04_leaf_p_dags.tex", r"Let $D'$ be a target-pruned $\leafP$ DAG for $g \in \Cell(k, n)$", r"Let $D'$ be a target-pruned DAG for $g \in \Cell(k, n)$")),
        ("lem_B_ftop_ge1_P108", _sub_once("sections/04_leaf_p_dags.tex", r"(in particular, $\Ftop \ge 1$).", r"(in particular, $\Ftop \ge 0$).")),
        ("lem_B_h_ge1_P108", _sub_once("sections/04_leaf_p_dags.tex", r"A unique surviving neutral join ($E_{\mathrm{join}} = 1$) when $h \ge 1$", r"A unique surviving neutral join ($E_{\mathrm{join}} = 1$) when $h \ge 0$")),
        ("lem_J2_h_ge1_P108", _sub_once("sections/04_leaf_p_dags.tex", r"Let $k \ge 1$, $b = 1$, $c_0 \ge 1$, and $h \ge 1$.", r"Let $k \ge 1$, $b = 1$, $c_0 \ge 1$, and $h \ge 0$.")),
        ("lem_J2_h_plus_4_P108", _sub_once("sections/04_leaf_p_dags.tex", r"\mu_B + 2 E_{\mathrm{join}} \;\ge\; h + 4.", r"\mu_B + 2 E_{\mathrm{join}} \;\ge\; h + 5.")),
        ("thm_C_mixed_bound", _sub_once("sections/04_leaf_p_dags.tex", r"D_0(b, m, h) + 1 \;=\; B_0(b, m) + h + 2.", r"D_0(b, m, h) + 2 \;=\; B_0(b, m) + h + 2.")),
        ("thm_D_even_bound", _sub_once("sections/04_leaf_p_dags.tex", r"B_0(b, m) + 2 - [\,m > b\,].", r"B_0(b, m) + 3 - [\,m > b\,].")),
        ("thm_E_b2_mixed", _sub_once("sections/04_leaf_p_dags.tex", r"D_0(2, m, h) + 2 \;=\; 2m + h + 7.", r"D_0(2, m, h) + 2 \;=\; 2m + h + 8.")),
        ("prop_N1_rank_ge_P108", _sub_once("sections/04_leaf_p_dags.tex", r"For every ambient rank $k \ge b \ge 2$ and every cell $g \in \Cell(k, n)$", r"For every ambient rank $k = b \ge 2$ and every cell $g \in \Cell(k, n)$")),
        ("prop_N1_all_buckets", _sub_once("sections/04_leaf_p_dags.tex", r"$b(b - 1)$ of $b(b - 1)$ buckets have size $1$", r"$b(b - 1) - 1$ of $b(b - 1)$ buckets have size $1$")),
        ("thm_K_c_ge1_P108", _sub_once("sections/05_rank_and_constants.tex", r"block sizes $c_0, \dots, c_{b-1} \ge 1$", r"block sizes $c_0, \dots, c_{b-1} \ge 0$")),
        ("thm_F_b_ge1_P108", _sub_once("sections/05_rank_and_constants.tex", r"For every ambient rank $k \ge b \ge 1$, every arity $n \ge 1$, and every cell $g \in \Cell(k, n)$,", r"For every ambient rank $k \ge b \ge 2$, every arity $n \ge 1$, and every cell $g \in \Cell(k, n)$,")),
        ("thm_F_m2_11_13", _sub_once("sections/05_rank_and_constants.tex", r"attaining $11 < 13$ at $m = 2$", r"attaining $12 < 13$ at $m = 2$")),
        ("thm_G_rank_ge_P108", _sub_once("sections/05_rank_and_constants.tex", r"over $M_k$ for every ambient rank $k \ge b$.", r"over $M_k$ for every ambient rank $k = b$.")),
        ("thm_G_join_thresh", _sub_once("sections/05_rank_and_constants.tex", r"J \;\le\; (b + 1)^2 - 2", r"J \;\le\; (b + 1)^2 - 1")),
        ("thm_H_depth_add8", _sub_once("sections/05b_parallel_depth.tex", r"\lceil \log_2(S + 1) \rceil + 8.", r"\lceil \log_2(S + 1) \rceil + 9.")),
        ("thm_H_depth_add5", _sub_once("sections/05b_parallel_depth.tex", r"\lceil \log_2(S + 1) \rceil + 5$", r"\lceil \log_2(S + 1) \rceil + 6$")),
        ("thm_H_copt_ge1", _sub_once("sections/05b_parallel_depth.tex", r"$C_{\mathrm{opt}} \ge 1$.", r"$C_{\mathrm{opt}} \ge 0$.")),
        ("thm_H_leafp_add14", _sub_once("sections/05b_parallel_depth.tex", r"\lceil \log_2(S^{\leafP} + 1) \rceil + 14.", r"\lceil \log_2(S^{\leafP} + 1) \rceil + 15.")),
        ("open_depth_range", _sub_once("sections/06_open_problems.tex", r"C_{\mathrm{opt}} \in \{1, \dots, 8\}", r"C_{\mathrm{opt}} \in \{0, \dots, 8\}")),
        ("open_depth_leafp_range", _sub_once("sections/06_open_problems.tex", r"C_{\mathrm{opt}}^{\leafP} \in \{0, \dots, 14\}", r"C_{\mathrm{opt}}^{\leafP} \in \{0, \dots, 8\}")),
    ]

    orig_reader = _read_text
    passed = 0
    try:
        for name, mutated_map in mutations:
            def _patched_reader(rel_path: str, m: dict[str, str] = mutated_map) -> str:
                return m[rel_path]

            _read_text = _patched_reader
            try:
                verify_all(require_jsons=True)
            except AssertionError:
                passed += 1
            else:
                raise RuntimeError(f"Mutation {name!r} unexpectedly PASSED verify_all()")
    finally:
        _read_text = orig_reader
    return passed


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Positional number, table, theorem, and Lean/Python verification gate for Companion Release 29."
    )
    ap.add_argument(
        "--mutation-test",
        action="store_true",
        help="Run the in-memory regression mutation suite after verifying the clean manuscript.",
    )
    args = ap.parse_args(argv)
    verify_all(require_jsons=True)
    if args.mutation_test:
        caught = run_mutation_tests()
        print(
            f"verify_paper_numbers: PASS (all tables, headers, theorem displays, Lean/Python maps verified; "
            f"{caught}/{caught} in-memory mutations caught)."
        )
    else:
        print("verify_paper_numbers: PASS (all tables, headers, theorem displays, Lean/Python maps verified).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
