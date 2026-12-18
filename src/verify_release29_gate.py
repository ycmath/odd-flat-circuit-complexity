#!/usr/bin/env python3
"""Independent release gate for Companion Release 29 (odd-flat-circuit-complexity, v1.0.0).

Pure Python stdlib only, with ZERO imports from ``verify_circuit_complexity``.
Refuses ``python -O`` and writes no bytecode or cache directories.
Strictly P0-1 compliant: uses ONLY generic public hygiene patterns built from split
literals plus an optional external ``--denylist-file PATH`` verified strictly outside
the repository root via canonical ``Path.resolve()`` and ``os.path.samefile`` (failing
closed on ``OSError``, checking private entries before generic patterns, and never
echoing denylist entries or overlapping generic tokens when a denylist is active).
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Sequence

sys.dont_write_bytecode = True

if not __debug__:
    raise RuntimeError(
        "python -O (__debug__ == False) is not permitted for verify_release29_gate.py"
    )

ROOT = Path(__file__).resolve().parents[1]
SRC_SCRIPT_REL = Path("src") / "verify_circuit_complexity.py"
FROZEN_JSON_REL = Path("data") / "circuit_complexity_verification.json"
PAPER_PDF_REL = Path("paper") / "odd_flat_circuit_complexity_v1_0.pdf"
PAPER_BIB_REL = Path("paper") / "refs.bib"

EXPECTED_VERIFICATION_JSON_BYTES = 72035
EXPECTED_VERIFICATION_JSON_SHA256 = (
    "c9b6cb1bcc13636a9a27a0a9f5a0afa2800e12d58f9511e3bf018105dc6cf9ea"
)
# Backwards-compatible aliases
EXPECTED_FROZEN_JSON_BYTES = EXPECTED_VERIFICATION_JSON_BYTES
EXPECTED_FROZEN_JSON_SHA256 = EXPECTED_VERIFICATION_JSON_SHA256

EXPECTED_PAPER_PDF_BYTES = 626043
EXPECTED_PAPER_PDF_PAGES = 44
EXPECTED_PAPER_PDF_SHA256 = (
    "105165922efb83ea903a06afdaa662166328be72b8afb2dc0ca3f41c1b8ee7f8"
)

EXPECTED_AXIOMS_SUMMARY_BYTES = 14228
EXPECTED_AXIOMS_SUMMARY_SHA256 = (
    "9c77b6879d0631894d61e47de71e542d5bbff02ad91f13530bf379b98fc66264"
)
EXPECTED_AXIOMS_REPORT_BYTES = 47648
EXPECTED_AXIOMS_REPORT_SHA256 = (
    "5717981636a7767efa97a7d5cde9a3675a14a83fdaae4c8da547ccdc2e64abd6"
)

EXPECTED_LEAN_VERSION = "4.35.0"
EXPECTED_LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"

CONTINUES_R28_DOI = "10.5281/zenodo.25371940"
R28_CONCEPT_DOI = "10.5281/zenodo.25371939"
R20_VERSION_DOI = "10.5281/zenodo.25179277"
R20_CONCEPT_DOI = "10.5281/zenodo.25179276"
SUPERSEDED_R21_V100_ID = "2522" + "1840"

# F10: Field-specific per-entry DOI roles (primary doi field, optional concept DOI in note/identifiers).
EXPECTED_BIB_ENTRY_ROLES: dict[str, tuple[str, str | None]] = {
    "BakerPixley1975": ("10.1007/BF01187059", None),
    "Post1941": ("10.1515/9781400882366", None),
    "Rosenberg1970": ("10.1002/mana.19700440120", None),
    "Yang2026R03": ("10.5281/zenodo.21800031", None),
    "Yang2026R06": ("10.5281/zenodo.21866741", None),
    "Yang2026R07": ("10.5281/zenodo.21868044", None),
    "Yang2026R13": ("10.5281/zenodo.21887403", None),
    "Yang2026R14": ("10.5281/zenodo.22069704", None),
    "Yang2026R20": ("10.5281/zenodo.25179277", "10.5281/zenodo.25179276"),
    "Yang2026R24": ("10.5281/zenodo.25265560", None),
    "Yang2026R28": ("10.5281/zenodo.25371940", "10.5281/zenodo.25371939"),
}
EXPECTED_BIB_KEY_DOIS: dict[str, frozenset[str]] = {
    k: frozenset({p} | ({c} if c is not None else set()))
    for k, (p, c) in EXPECTED_BIB_ENTRY_ROLES.items()
}
# Exact (title_marker, primary_doi, optional_concept_doi) inventory for CITATION.cff & README.md role parity (F10).
EXPECTED_REFERENCE_ROLES: tuple[tuple[str, str, str | None], ...] = (
    ("Raw-Leaf Formula Complexity of Exact Guards on Odd Flat Carriers", "10.5281/zenodo.25371940", "10.5281/zenodo.25371939"),
    ("Exact Clone Counting on Odd Flat Carriers and the Covering One-Hot Law", "10.5281/zenodo.25265560", None),
    ("Direct All-Strata Normal Form, Exact Counting, and the Odd Flat Carrier Assembly Theorem", "10.5281/zenodo.25179277", "10.5281/zenodo.25179276"),
    ("The One-Hot Law and the Assembly Dichotomy on Odd Flat Carriers", "10.5281/zenodo.22069704", None),
    ("Clone Counting on Flat Carriers: Corrections and the Per-Signature Theory", "10.5281/zenodo.21887403", None),
    ("Exact Selector Counting on the Odd Flat Carrier", "10.5281/zenodo.21868044", None),
    ("The Resolved-Face Crown of the Dual-Rail Carrier", "10.5281/zenodo.21866741", None),
    ("Finite-Energy Epistemic Logic with Conservative Pointed Extension and Negation Geometry", "10.5281/zenodo.21800031", None),
    ("Baker", "10.1007/BF01187059", None),
    ("Post", "10.1515/9781400882366", None),
    ("Rosenberg", "10.1002/mana.19700440120", None),
)

ZENODO_DOI_RE = re.compile(r"10\.5281/zenodo\.\d+")
GENERAL_DOI_RE = re.compile(r"10\.\d{4,9}/[A-Za-z0-9._;()/:+-]+")
PENDING_PLACEHOLDER_RE = re.compile("<PENDING_" + r"ZENODO_[^>]*>", re.IGNORECASE)
RE_PDF_NAME_TOKEN = re.compile(rb"/([^\x00\t\n\f\r ()<>\[\]{}/%]+)")
RE_PDF_HEX_ESC = re.compile(rb"#([0-9A-Fa-f]{2})")
PDF_WS_BYTES = frozenset(b"\x00\t\n\f\r ")

# 11 submodules + root OddFlatCircuitComplexity.lean = 12 .lean files (Round 2 complete package)
EXPECTED_LEAN_SUBMODULES: tuple[str, ...] = (
    "Carrier",
    "Cells",
    "DagCore",
    "TargetPruning",
    "UnrestrictedLower",
    "UnrestrictedUpper",
    "LeafPLower",
    "LeafPUpper",
    "ConstantsAndRank",
    "LeafPExact",
    "RankAndDepth",
)
ALLOWED_AXIOM_NAMES = frozenset({"propext", "Quot.sound"})
ALLOWED_AXIOM_PROFILE_KEYS = frozenset(
    {
        "[]",
        "[propext]",
        "[Quot.sound]",
        "[propext, Quot.sound]",
        "[Quot.sound, propext]",
    }
)

# Pinned Round-3 11-submodule Lean 4.35.0 audit inventory (zero mathlib, 0 warnings, {propext, Quot.sound} only).
EXPECTED_LEAN_POPULATIONS: tuple[int, int, int, int, int, int] = (
    6447,
    4942,
    1466,
    678,
    887,
    481,
)
EXPECTED_LEAN_REACHABLE_PKG = 5643
EXPECTED_LEAN_PARTIAL_TOTAL = 38
EXPECTED_LEAN_PROFILES: dict[str, dict[str, int]] = {
    "total_package_axiom_profile": {
        "[Quot.sound]": 2,
        "[]": 1538,
        "[propext, Quot.sound]": 4331,
        "[propext]": 576,
    },
    "non_internal_axiom_profile": {
        "[Quot.sound]": 2,
        "[]": 710,
        "[propext, Quot.sound]": 563,
        "[propext]": 191,
    },
    "curated_axiom_profile": {
        "[Quot.sound]": 1,
        "[]": 376,
        "[propext, Quot.sound]": 371,
        "[propext]": 139,
    },
    "theorem_axiom_profile": {
        "[Quot.sound]": 1,
        "[]": 83,
        "[propext, Quot.sound]": 281,
        "[propext]": 116,
    },
}
EXPECTED_LEAN_PER_MODULE_COUNTS: dict[str, tuple[int, int, int, int]] = {
    "OddFlatCircuitComplexity.Carrier": (398, 265, 170, 121),
    "OddFlatCircuitComplexity.Cells": (272, 144, 101, 56),
    "OddFlatCircuitComplexity.DagCore": (249, 167, 124, 55),
    "OddFlatCircuitComplexity.TargetPruning": (248, 89, 52, 22),
    "OddFlatCircuitComplexity.UnrestrictedLower": (389, 154, 78, 45),
    "OddFlatCircuitComplexity.UnrestrictedUpper": (231, 36, 17, 10),
    "OddFlatCircuitComplexity.LeafPLower": (199, 64, 24, 16),
    "OddFlatCircuitComplexity.LeafPUpper": (657, 52, 17, 15),
    "OddFlatCircuitComplexity.ConstantsAndRank": (471, 207, 146, 49),
    "OddFlatCircuitComplexity.LeafPExact": (1517, 157, 77, 57),
    "OddFlatCircuitComplexity.RankAndDepth": (1816, 131, 81, 35),
}
EXPECTED_LEAN_SUPPORTING_INVARIANTS: dict[str, str] = {
    "Carrier_Mk": "OddFlatCircuitComplexity.Mk",
    "Cells_Cell": "OddFlatCircuitComplexity.Cell",
    "DagCore_Dag": "OddFlatCircuitComplexity.Dag",
    "DagCore_IsLeafP": "OddFlatCircuitComplexity.Dag.IsLeafP",
    "DagCore_IsExactGuardDag": "OddFlatCircuitComplexity.IsExactGuardDag",
    "DagCore_IsExactGuardDagPin": "OddFlatCircuitComplexity.IsExactGuardDagPin",
    "DagCore_compileDag": "OddFlatCircuitComplexity.compileDag",
    "TargetPruning_dIntDag": "OddFlatCircuitComplexity.dIntDag",
    "TargetPruning_eBDag": "OddFlatCircuitComplexity.eBDag",
    "TargetPruning_crossDag": "OddFlatCircuitComplexity.crossDag",
    "TargetPruning_aClsDag": "OddFlatCircuitComplexity.aClsDag",
    "TargetPruning_aBDag": "OddFlatCircuitComplexity.aBDag",
    "Unrestricted_exactSize": "OddFlatCircuitComplexity.exactUnrestrictedDagSize",
    "UnrestrictedLower_blockComponentCount": "OddFlatCircuitComplexity.blockComponentCount",
    "UnrestrictedLower_neutralSignedUF": "OddFlatCircuitComplexity.neutralSignedUF",
    "UnrestrictedLower_neutralTreeComponentCount": "OddFlatCircuitComplexity.neutralTreeComponentCount",
    "LeafP_exactB1Size": "OddFlatCircuitComplexity.exactLeafPB1Size",
    "LeafP_exactB2H0Size": "OddFlatCircuitComplexity.exactLeafPB2H0Size",
    "LeafP_eBSignDag": "OddFlatCircuitComplexity.eBSignDag",
    "LeafP_crossOrientDag": "OddFlatCircuitComplexity.crossOrientDag",
    "Constants_DagConst": "OddFlatCircuitComplexity.DagConst",
    "Constants_IsExactGuardDagConst": "OddFlatCircuitComplexity.IsExactGuardDagConst",
    "Constants_DagExt": "OddFlatCircuitComplexity.DagExt",
    "Constants_DagExt_EOnly": "OddFlatCircuitComplexity.DagExt.EOnly",
    "Constants_IsExactGuardDagExt": "OddFlatCircuitComplexity.IsExactGuardDagExt",
    "Constants_buildK3SepDag": "OddFlatCircuitComplexity.buildK3SepDag",
    "LeafPExact_exactLeafPDagSize": "OddFlatCircuitComplexity.exactLeafPDagSize",
    "LeafPExact_buildC1Gates": "OddFlatCircuitComplexity.buildC1Gates",
    "LeafPExact_buildC2Gates": "OddFlatCircuitComplexity.buildC2Gates",
    "RankAndDepth_exactLeafPEConstSize": "OddFlatCircuitComplexity.exactLeafPEConstSize",
    "RankAndDepth_buildC3Dag": "OddFlatCircuitComplexity.buildC3Dag",
    "RankAndDepth_dagDepth": "OddFlatCircuitComplexity.dagDepth",
    "RankAndDepth_ceilLog2": "OddFlatCircuitComplexity.ceilLog2",
    "RankAndDepth_pushMeetWKraft": "OddFlatCircuitComplexity.pushMeetWKraft",
    "RankAndDepth_buildParallelMixedGates": "OddFlatCircuitComplexity.buildParallelMixedGates",
    "RankAndDepth_buildParallelLeafPC1Gates": "OddFlatCircuitComplexity.buildParallelLeafPC1Gates",
}
EXPECTED_LEAN_THEOREM_MAP: dict[str, str] = {
    "B0_no_exact_dag_all_neut": "OddFlatCircuitComplexity.no_exact_dag_all_neut",
    "LemI1_target_pruning": "OddFlatCircuitComplexity.lemma_I1_target_pruning",
    "LemI1_target_pruning_strict": "OddFlatCircuitComplexity.lemma_I1_target_pruning_strict_of_not_pruned",
    "LemI2_top_gate_accounting": "OddFlatCircuitComplexity.lemma_I2_top_gate_accounting",
    "LemI2_excess_zero_iff": "OddFlatCircuitComplexity.lemma_I2_excess_zero_iff",
    "LemI3_block_contrib": "OddFlatCircuitComplexity.lemma_I3_block_contrib",
    "LemI4_neutral_contrib": "OddFlatCircuitComplexity.lemma_I4_neutral_contrib",
    "LemI5_cross_bucket_ge_one": "OddFlatCircuitComplexity.lemma_I5_cross_bucket_ge_one",
    "LemI5_cross_joins_ge": "OddFlatCircuitComplexity.lemma_I5_cross_joins_ge",
    "LemI6_last_join_h0": "OddFlatCircuitComplexity.lemma_I6_last_join_h0",
    "LemI6_first_internal_join_b2_h0": "OddFlatCircuitComplexity.lemma_I6_first_internal_join_b2_h0",
    "LemI6_b2_h0_lower": "OddFlatCircuitComplexity.lemma_I6_b2_h0_lower",
    "LemI6_b1_lower": "OddFlatCircuitComplexity.lemma_I6_b1_lower",
    "ThmI_lower_pin": "OddFlatCircuitComplexity.theorem_I_lower_pin",
    "ThmI_lower": "OddFlatCircuitComplexity.theorem_I_lower",
    "ThmI_upper_b1": "OddFlatCircuitComplexity.theorem_I_upper_b1",
    "ThmI_upper_mixed": "OddFlatCircuitComplexity.theorem_I_upper_mixed",
    "ThmI_upper_even_b_ge3": "OddFlatCircuitComplexity.theorem_I_upper_even_b_ge3",
    "ThmI_exact_unrestricted": "OddFlatCircuitComplexity.theorem_I_exact_unrestricted",
    "LemJ1_block_contrib_leafP": "OddFlatCircuitComplexity.lemma_J1_block_contrib_leafP",
    "LemJ2_eBSign_pos": "OddFlatCircuitComplexity.lemma_J2_eBSign_pos",
    "LemJ2_b1_neutral_leafP": "OddFlatCircuitComplexity.lemma_J2_b1_neutral_leafP",
    "ThmJ_b1_lower_pin": "OddFlatCircuitComplexity.theorem_J_b1_lower_pin",
    "LemJ3_four_oriented_cross": "OddFlatCircuitComplexity.lemma_J3_four_oriented_cross",
    "LemJ3_b2_h0_lower": "OddFlatCircuitComplexity.lemma_J3_b2_h0_lower",
    "ThmJ_b2_h_ge1_lower": "OddFlatCircuitComplexity.theorem_J_b2_h_ge1_lower",
    "ThmJ_b_ge3_h0_lower": "OddFlatCircuitComplexity.theorem_J_b_ge3_h0_lower",
    "ThmJ_b_ge3_h_ge1_lower": "OddFlatCircuitComplexity.theorem_J_b_ge3_h_ge1_lower",
    "ThmJ_upper_b1": "OddFlatCircuitComplexity.theorem_J_upper_b1",
    "ThmJ_upper_b2_h0": "OddFlatCircuitComplexity.theorem_J_upper_b2_h0",
    "ThmJ_upper_b2_h_ge1_and_N1": "OddFlatCircuitComplexity.theorem_J_upper_b2_h_ge1_and_N1",
    "ThmJ_upper_b_ge3_and_N1": "OddFlatCircuitComplexity.theorem_J_upper_b_ge3_and_N1",
    "ThmJ1_b1_exact": "OddFlatCircuitComplexity.theorem_J_b1_exact",
    "ThmJ2_b2_h0_exact": "OddFlatCircuitComplexity.theorem_J_b2_h0_exact",
    "ThmJ3_b2_h_ge1_bounds": "OddFlatCircuitComplexity.theorem_J_b2_h_ge1_bounds",
    "ThmJ4_b_ge3_h0_bounds": "OddFlatCircuitComplexity.theorem_J_b_ge3_h0_bounds",
    "ThmJ5_b_ge3_h_ge1_bounds": "OddFlatCircuitComplexity.theorem_J_b_ge3_h_ge1_bounds",
    "ThmK1_ambient_rank_monotonicity": "OddFlatCircuitComplexity.theorem_K1_ambient_rank_monotonicity",
    "ThmK1_unrestricted_rank_indep": "OddFlatCircuitComplexity.theorem_K1_unrestricted_rank_indep",
    "ThmK1_leafP_rank_indep_b1": "OddFlatCircuitComplexity.theorem_K1_leafP_rank_indep_b1",
    "ThmK1_leafP_rank_indep_b2_h0": "OddFlatCircuitComplexity.theorem_K1_leafP_rank_indep_b2_h0",
    "ThmK2_elimBotTop_of_nonconst": "OddFlatCircuitComplexity.elimBotTop_of_nonconst",
    "ThmK2_const_bot_top_elim": "OddFlatCircuitComplexity.theorem_K2_const_bot_top_elim",
    "ThmK2_threshold_iff": "OddFlatCircuitComplexity.theorem_K2_threshold_iff",
    "ThmK3_elimBotTopDagExt": "OddFlatCircuitComplexity.elimBotTopDagExt",
    "ThmK3_const_e_invariance_unrestricted": "OddFlatCircuitComplexity.theorem_K3_const_e_invariance_unrestricted",
    "ThmK3_const_e_invariance_leafP_b1": "OddFlatCircuitComplexity.theorem_K3_const_e_invariance_leafP_b1",
    "ThmK3_leafP_const_e_b2_h0_separation": "OddFlatCircuitComplexity.theorem_K3_leafP_const_e_b2_h0_separation",
    "LemA_joint_signed_block_connectivity": "OddFlatCircuitComplexity.lemma_A_joint_signed_block_connectivity",
    "LemB_isolated_last_join": "OddFlatCircuitComplexity.lemma_B_isolated_last_join",
    "LemB_isolated_penultimate_join": "OddFlatCircuitComplexity.lemma_B_isolated_penultimate_join",
    "ThmC_leafP_mixed_lower_pin": "OddFlatCircuitComplexity.theorem_C_leafP_mixed_lower_pin",
    "ThmC_leafP_mixed_lower": "OddFlatCircuitComplexity.theorem_C_leafP_mixed_lower",
    "ThmD_leafP_even_b_ge3_lower_pin": "OddFlatCircuitComplexity.theorem_D_leafP_even_b_ge3_lower_pin",
    "ThmD_leafP_even_b_ge3_lower": "OddFlatCircuitComplexity.theorem_D_leafP_even_b_ge3_lower",
    "ConsC1_leafP_b_ge3_exact_upper": "OddFlatCircuitComplexity.theorem_C1_leafP_b_ge3_exact_upper",
    "ConsC2_leafP_b2_mixed_upper": "OddFlatCircuitComplexity.theorem_C2_leafP_b2_mixed_upper",
    "ThmE_leafP_b2_mixed_lower_pin": "OddFlatCircuitComplexity.theorem_E_leafP_b2_mixed_lower_pin",
    "ThmE_leafP_b2_mixed_lower": "OddFlatCircuitComplexity.theorem_E_leafP_b2_mixed_lower",
    "ThmJ_complete_exact_leafP": "OddFlatCircuitComplexity.theorem_J_complete_exact_leafP",
    "ConsC3_leafP_const_e_upper": "OddFlatCircuitComplexity.theorem_C3_leafP_const_e_upper",
    "ThmF_leafP_const_e_exact": "OddFlatCircuitComplexity.theorem_F_leafP_const_e_exact",
    "ThmG_rank_lift_of_join_count": "OddFlatCircuitComplexity.theorem_G_rank_lift_of_join_count",
    "ThmG_optimal_leafP_rank_universal": "OddFlatCircuitComplexity.theorem_G_optimal_leafP_rank_universal",
    "ThmG_leafP_rank_indep_all": "OddFlatCircuitComplexity.theorem_G_leafP_rank_indep_all",
    "ThmG_optimal_isTargetPruned_unrestricted": "OddFlatCircuitComplexity.isTargetPruned_of_optimal_unrestricted",
    "ThmG_optimal_isTargetPruned_leafP": "OddFlatCircuitComplexity.isTargetPruned_of_optimal_leafP",
    "ThmH_optimal_depth_lower_unrestricted": "OddFlatCircuitComplexity.theorem_H_optimal_depth_lower_unrestricted",
    "ThmH_optimal_depth_lower_leafP": "OddFlatCircuitComplexity.theorem_H_optimal_depth_lower_leafP",
    "ThmH_unrestricted_c_opt_ge_one": "OddFlatCircuitComplexity.theorem_H_unrestricted_c_opt_ge_one",
    "ThmH_optimal_size_log_depth": "OddFlatCircuitComplexity.theorem_H_optimal_size_log_depth",
    "ThmH_leafP_b_ge3": "OddFlatCircuitComplexity.theorem_H_leafP_b_ge3",
    "ThmH_leafP_optimal_size_log_depth": "OddFlatCircuitComplexity.theorem_H_leafP_optimal_size_log_depth",
}

STATIC_ROOT_FILES: tuple[str, ...] = (
    ".gitattributes",
    ".gitignore",
    "LICENSE",
    "LICENSE-text",
)
STAGING_METADATA_FILES: tuple[str, ...] = (
    ".zenodo.json",
    "CITATION.cff",
    "README.md",
)

FORBIDDEN_CACHE_DIRS = frozenset(
    {"__pycache__", ".pytest_cache", ".ruff_cache", "target", ".lake", "build"}
)
BINARY_SKIP_EXTS = frozenset(
    {".pdf", ".png", ".jpg", ".jpeg", ".gif", ".gz", ".zip", ".olean", ".ilean", ".trace"}
)
FORBIDDEN_ARTIFACT_EXTS = frozenset(
    {
        ".pyc",
        ".pyo",
        ".exe",
        ".pdb",
        ".obj",
        ".dll",
        ".so",
        ".dylib",
        ".olean",
        ".ilean",
        ".trace",
        ".aux",
        ".bbl",
        ".blg",
        ".fdb_latexmk",
        ".fls",
        ".log",
        ".out",
        ".toc",
        ".tmp",
        ".part",
    }
)
FORBIDDEN_ARTIFACT_SUFFIXES = (".synctex.gz",)

FORBIDDEN_TIMING_KEYS = frozenset(
    {
        "elapsed",
        "elapsed_sec",
        "elapsed_ms",
        "duration",
        "duration_sec",
        "runtime",
        "timestamp",
        "time",
        "utc",
        "verified_utc",
        "generated_at",
        "created_at",
        "hostname",
        "host",
        "cwd",
    }
)

FORBIDDEN_DRIVE_PATH_RE = re.compile(r"(?<![A-Za-z0-9_])[A-Za-z]:[/\\](?=[A-Za-z0-9._~$-])")

GENERIC_HOST_TOKENS_BSLASH: tuple[str, ...] = tuple(
    a + b
    for a, b in (
        ("d:", "\\etc"),
        ("c:", "\\users"),
        (".gem", "ini"),
    )
)
GENERIC_HOST_TOKENS_POSIX: tuple[str, ...] = tuple(
    a + b
    for a, b in (
        ("/us", "ers/"),
        ("/ho", "me/"),
    )
)

FORBIDDEN_VENDOR_SUBSTRS: tuple[str, ...] = tuple(
    a + b
    for a, b in (
        ("open", "ai"),
        ("anthro", "pic"),
        ("clau", "de"),
        ("chat", "g" + "pt"),
        ("cod", "ex"),
        ("gem", "ini"),
        ("deep", "mind"),
        ("deep", "seek"),
        ("cop", "ilot"),
        ("anti", "gravity"),
        ("qw", "en"),
        ("g", "pt"),
    )
)

FORBIDDEN_VENDOR_WORD_RE = re.compile(
    r"(?<![A-Za-z])(?:"
    + "|".join(
        a + b
        for a, b in (
            ("op", "us"),
            ("son", "net"),
            ("hai", "ku"),
            ("as", "tra"),
            ("ba", "rd"),
            ("gr", "ok"),
            ("ll", "m"),
            ("lla", "ma"),
            ("mis", "tral"),
        )
    )
    + r")(?![A-Za-z])",
    re.IGNORECASE,
)

# F07: Forbid source-level set_option alongside all soundness/axiom escape hatches.
LEAN_FORBIDDEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom ", re.compile(r"\baxiom\b")),
    ("unsafe ", re.compile(r"\bunsafe\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("Classical.choice", re.compile(r"\bClassical\.choice\b")),
    ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
    ("trustCompiler", re.compile(r"\btrustCompiler\b")),
    ("set_option", re.compile(r"\bset_option\b")),
)


def _require(cond: bool, msg: str = "Release 29 gate check failed") -> None:
    if not cond:
        raise RuntimeError(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def strict_json_loads(path: Path) -> Any:
    """Parse UTF-8 JSON strictly, rejecting NaN/Infinity constants."""

    def _bad_const(val: str) -> Any:
        raise RuntimeError(f"Non-finite JSON constant {val!r} in {path.name}")

    return json.loads(path.read_text(encoding="utf-8"), parse_constant=_bad_const)


def _raise_walk_error(exc: OSError) -> None:
    """Fail closed on any directory-traversal OSError/PermissionError (CP08)."""
    raise RuntimeError(
        f"Directory traversal failed during repository validation ({exc.__class__.__name__})"
    ) from exc


def _path_exists_fail_closed(path: Path, label: str) -> bool:
    """Check whether path exists, failing closed on PermissionError or non-ENOENT OSError."""
    try:
        os.stat(path)
        return True
    except FileNotFoundError:
        return False
    except OSError as exc:
        raise RuntimeError(
            f"Filesystem stat failed for {label} ({exc.__class__.__name__})"
        ) from exc


def _iter_repo_files(repo_root: Path) -> list[Path]:
    out: list[Path] = []
    lean_resolved = (repo_root / "lean").resolve()
    for dirpath, dirnames, filenames in os.walk(repo_root, onerror=_raise_walk_error):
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


def _safe_samefile(a: Path, b: Path, label: str) -> bool:
    """Compare filesystem identity fail-closed: any OSError aborts validation."""
    try:
        return os.path.samefile(a, b)
    except OSError as exc:
        raise RuntimeError(f"Filesystem identity check failed for {label}") from exc


def ensure_strictly_outside_repo(
    path: Path,
    repo_root: Path,
    label: str,
    *,
    must_exist: bool = False,
) -> Path:
    """Expand & absolutize (F17), resolve canonically, fail closed on OSError/walk error (CP08), reject repo aliases."""
    try:
        repo_resolved = repo_root.resolve(strict=True)
        expanded = path.expanduser()
        abs_path = Path(os.path.abspath(expanded))
        resolved = abs_path.resolve(strict=must_exist)
    except OSError as exc:
        raise RuntimeError(f"Failed to resolve {label}: {path.name}") from exc

    _require(
        resolved != repo_resolved and repo_resolved not in resolved.parents,
        f"{label} must lie strictly outside repository root",
    )
    for anc in (abs_path, *abs_path.parents, resolved, *resolved.parents):
        if _path_exists_fail_closed(anc, label):
            _require(
                not _safe_samefile(anc, repo_resolved, label),
                f"{label} aliases repository root via filesystem link",
            )
    if must_exist or _path_exists_fail_closed(resolved, label):
        for rf in _iter_repo_files(repo_resolved):
            rel = rf.relative_to(repo_resolved).as_posix()
            _require(
                not _safe_samefile(resolved, rf, label),
                f"{label} shares os.path.samefile identity with repository file {rel}",
            )
    return resolved


def load_denylist_file(path: Path, repo_root: Path = ROOT) -> tuple[str, ...]:
    """Validate canonical external denylist file and consume that exact returned Path (F14)."""
    canonical = ensure_strictly_outside_repo(
        path, repo_root, "--denylist-file", must_exist=True
    )
    _require(canonical.is_file(), "--denylist-file does not refer to a regular file")
    raw = canonical.read_bytes()
    _require(not raw.startswith(b"\xef\xbb\xbf"), "UTF-8 BOM not permitted in --denylist-file")
    text = raw.decode("utf-8")
    tokens: list[str] = []
    for line in text.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        tokens.append(stripped.lower())
    return tuple(tokens)


def _check_no_timing_keys(obj: Any, path_prefix: str = "") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            kl = str(k).lower()
            full = f"{path_prefix}.{k}" if path_prefix else str(k)
            _require(
                kl not in FORBIDDEN_TIMING_KEYS,
                f"Non-deterministic timing/host key {full!r} found in JSON",
            )
            _check_no_timing_keys(v, full)
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            _check_no_timing_keys(item, f"{path_prefix}[{idx}]")


def _sanitize_for_denylist(text: str, extra_denylist: Sequence[str]) -> str:
    """Replace denylist tokens across raw, mixed-separator, and repr/JSON-escaped forms with [REDACTED] (F12/P1-11)."""
    if not extra_denylist or not text:
        return text
    sanitized = text
    # Sort longest-first so compound paths/tokens are redacted cleanly before shorter sub-tokens.
    for tok in sorted({t for t in extra_denylist if t}, key=len, reverse=True):
        # Match arbitrary single/mixed/escaped path separators (/, \, \\, \\\\) between segments.
        parts = re.split(r"[/\\]+", tok)
        if len(parts) > 1:
            sep_pat = r"(?:[/\\]|\\\\)+"
            flex_pat = sep_pat.join(re.escape(p) for p in parts)
            sanitized = re.sub(flex_pat, "[REDACTED]", sanitized, flags=re.IGNORECASE)
        raw_variants = {tok, tok.replace("/", "\\"), tok.replace("\\", "/"), repr(tok)[1:-1]}
        for var in sorted(raw_variants, key=len, reverse=True):
            if var:
                sanitized = re.sub(re.escape(var), "[REDACTED]", sanitized, flags=re.IGNORECASE)
    return sanitized


def scan_text_for_forbidden_tokens(
    label: str,
    text: str,
    *,
    extra_denylist: Sequence[str] = (),
) -> None:
    """Scan private denylist FIRST (F12), then generic vendor/host/placeholder rules with redaction."""
    low = text.lower()
    low_bslash = low.replace("/", "\\")
    low_posix = low.replace("\\", "/")
    redact = len(extra_denylist) > 0
    safe_label = _sanitize_for_denylist(label, extra_denylist) if redact else label

    # F12: Always run external denylist before generic patterns and never echo matched text or unsafe labels.
    for idx, tok in enumerate(extra_denylist, start=1):
        tl = tok.lower()
        if tl and (tl in low or tl in low_bslash or tl in low_posix):
            raise RuntimeError(f"External denylist entry #{idx} matched in {safe_label}")

    for tok in FORBIDDEN_VENDOR_SUBSTRS:
        if tok in low:
            if redact:
                raise RuntimeError(f"Disallowed vendor/model substring matched in {safe_label} (redacted)")
            raise RuntimeError(f"Disallowed vendor/model substring {tok!r} in {safe_label}")
    m_word = FORBIDDEN_VENDOR_WORD_RE.search(text)
    if m_word is not None:
        if redact:
            raise RuntimeError(f"Disallowed vendor/model token matched in {safe_label} (redacted)")
        raise RuntimeError(f"Disallowed vendor/model token {m_word.group(0)!r} in {safe_label}")
    m_drv = FORBIDDEN_DRIVE_PATH_RE.search(text)
    if m_drv is not None:
        if redact:
            raise RuntimeError(f"Drive-letter host path matched in {safe_label} (redacted)")
        raise RuntimeError(f"Drive-letter host path {m_drv.group(0)!r} in {safe_label}")
    for tok in GENERIC_HOST_TOKENS_BSLASH:
        if tok in low_bslash:
            if redact:
                raise RuntimeError(f"Host-path token matched in {safe_label} (redacted)")
            raise RuntimeError(f"Host-path token {tok!r} in {safe_label}")
    for tok in GENERIC_HOST_TOKENS_POSIX:
        if tok in low_posix:
            if redact:
                raise RuntimeError(f"POSIX host-path token matched in {safe_label} (redacted)")
            raise RuntimeError(f"POSIX host-path token {tok!r} in {safe_label}")
    m_pend = PENDING_PLACEHOLDER_RE.search(text)
    if m_pend is not None:
        if redact:
            raise RuntimeError(f"Unpublished DOI placeholder matched in {safe_label} (redacted)")
        raise RuntimeError(f"Unpublished DOI placeholder {m_pend.group(0)!r} in {safe_label}")
    if SUPERSEDED_R21_V100_ID in text:
        raise RuntimeError(f"Superseded R-#21 v1.0.0 DOI found in {safe_label}")


def validate_markdown_tables(label: str, md_text: str) -> int:
    """Reject unescaped vertical bars inside GFM tables (handling escaped backslashes \\\\|)."""
    in_fence = False
    expected_pipes: int | None = None
    tables_checked = 0
    for lineno, line in enumerate(md_text.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("```"):
            in_fence = not in_fence
            expected_pipes = None
            continue
        if in_fence:
            continue
        if stripped.startswith("|") and stripped.endswith("|"):
            pipes = len(re.findall(r"(?<!\\)(?:\\\\)*\|", stripped))
            if expected_pipes is None:
                expected_pipes = pipes
                tables_checked += 1
            else:
                _require(
                    pipes == expected_pipes,
                    f"{label} line {lineno}: GFM table unescaped pipe count {pipes} != header {expected_pipes}",
                )
        else:
            expected_pipes = None
    return tables_checked


def check_python_ast_hygiene(
    py_path: Path,
    *,
    allowed_local: set[str] | None = None,
    forbid_verifier_import: bool = False,
    require_debug_guard: bool = True,
) -> None:
    """Verify pure-stdlib imports, optional verifier isolation, and mandatory -O guard."""
    src_txt = py_path.read_text(encoding="utf-8")
    tree = ast.parse(src_txt, filename=py_path.name)
    stdlib_names = set(getattr(sys, "stdlib_module_names", set()))
    allowed = stdlib_names | (allowed_local or set())
    forbidden_local = {"src", "verify_circuit_complexity"} if forbid_verifier_import else set()

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                _require(
                    top not in forbidden_local,
                    f"Forbidden verifier import {alias.name!r} in {py_path.name}",
                )
                _require(top in allowed, f"Non-stdlib import {alias.name!r} in {py_path.name}")
        elif isinstance(node, ast.ImportFrom):
            _require(node.level == 0, f"Relative import not permitted in {py_path.name}")
            if node.module:
                top = node.module.split(".")[0]
                _require(
                    top not in forbidden_local,
                    f"Forbidden verifier import {node.module!r} in {py_path.name}",
                )
                _require(top in allowed, f"Non-stdlib import {node.module!r} in {py_path.name}")

    if require_debug_guard:
        has_guard = any(
            isinstance(node, ast.If)
            and isinstance(node.test, ast.UnaryOp)
            and isinstance(node.test.op, ast.Not)
            and isinstance(node.test.operand, ast.Name)
            and node.test.operand.id == "__debug__"
            and any(isinstance(stmt, ast.Raise) for stmt in node.body)
            for node in tree.body
        )
        _require(has_guard, f"Missing top-level `if not __debug__: raise ...` guard in {py_path.name}")


# ---------------------------------------------------------------------------
# 1. Verification JSON Schema (2.0), Unconditional Pin (F11), Independent Math Checks, & Replay
# ---------------------------------------------------------------------------


def _indep_exact_s_dag(b: int, c0: int, m: int, h: int) -> int:
    n = m + h
    if b == 1:
        return n if h == 0 else (n + 1 if c0 == 1 else n + 2)
    if b == 2:
        return n + 7
    return 2 * b * b + n - b + (1 if h >= 1 else 0)


def _indep_exact_leaf_p(b: int, c0: int, m: int, h: int) -> int:
    n = m + h
    if b == 1:
        return (2 * n - 1) if h == 0 else ((n + 2) if c0 == 1 else (n + c0 + 3))
    if b == 2:
        if h == 0:
            return 13 if m == 2 else 2 * m + 8
        return 2 * m + h + 7
    return 2 * b * b + 2 * (m - b) + h + 2 - (1 if (h == 0 and m > b) else 0)


def _indep_exact_leaf_p_const_e(b: int, c0: int, m: int, h: int) -> int:
    if b == 2 and h == 0:
        return 11 if m == 2 else 2 * m + 6
    return _indep_exact_leaf_p(b, c0, m, h)


def _indep_ceil_log2(x: int) -> int:
    _require(x >= 1, f"_indep_ceil_log2 requires x >= 1, got {x}")
    return (x - 1).bit_length()


def _indep_r28_t6(b: int, c0: int, m: int, h: int) -> tuple[int, int, int]:
    """Independent Release #28 Theorem 6.2(ii) baseline bounds with uniform max(n - 1, b^2) (F01)."""
    n = m + h
    lb = max(n - 1, b * b)
    if b == 1:
        if h == 0:
            return (lb, n, 2 * n - 1)
        if c0 == 1:
            return (lb, n + 1, n + 2)
        return (lb, n + 3, n + c0 + 3)
    return (lb, 3 * b * b + n - 1, 4 * b * b + 2 * m + h - 2 * b - 1)


def verify_verification_json(
    root: Path = ROOT,
    *,
    enforce_pinned_sha: bool = True,
) -> dict[str, Any]:
    """Validate data/circuit_complexity_verification.json (schema 2.0) with unconditional pin (F11)."""
    json_path = root / FROZEN_JSON_REL
    _require(json_path.is_file(), f"Missing frozen verification JSON: {FROZEN_JSON_REL.as_posix()}")
    raw = json_path.read_bytes()
    _require(not raw.startswith(b"\xef\xbb\xbf"), "UTF-8 BOM in circuit_complexity_verification.json")
    _require(b"\r" not in raw, "CR byte(s) in circuit_complexity_verification.json")
    digest = sha256_bytes(raw)

    if enforce_pinned_sha:
        _require(
            len(raw) == EXPECTED_VERIFICATION_JSON_BYTES,
            f"Frozen JSON size mismatch: {len(raw)} != {EXPECTED_VERIFICATION_JSON_BYTES}",
        )
        _require(
            digest == EXPECTED_VERIFICATION_JSON_SHA256,
            f"Frozen JSON SHA-256 mismatch: {digest} != {EXPECTED_VERIFICATION_JSON_SHA256}",
        )

    data = strict_json_loads(json_path)
    _check_no_timing_keys(data)
    scan_text_for_forbidden_tokens(FROZEN_JSON_REL.as_posix(), raw.decode("utf-8"))

    _require(data.get("schema_version") == "2.0", "Expected schema_version == '2.0'")
    _require(data.get("release") == "odd-flat-circuit-complexity", "Unexpected release name")
    _require(data.get("companion_release") == 29, "Expected companion_release == 29")
    _require(data.get("version") == "1.0.0", "Expected version == '1.0.0'")
    _require(data.get("status") == "PASS", "Expected status == 'PASS'")

    cont = data.get("continues_release", {})
    _require(
        cont.get("number") == 28
        and cont.get("version") == "1.0.0"
        and cont.get("version_doi") == CONTINUES_R28_DOI
        and cont.get("concept_doi") == R28_CONCEPT_DOI,
        "continues_release metadata mismatch",
    )

    hc = data["headline_counts"]
    ti = data["theorem_i_unrestricted_dags"]
    tj = data["theorem_j_leaf_p_dags"]
    n1 = data["negative_result_n1_cross_buckets"]
    tk = data["theorem_k_rank_constants_and_frontier"]
    benches = data["executed_dag_benchmarks"]

    _require(ti["finite_checks_passed"] is True and ti["failures"] == 0, "Theorem I failure")
    _require(
        tj["finite_checks_passed"] is True
        and tj["all_constructions_is_leaf_p"] is True
        and tj["failures"] == 0,
        "Theorem J failure",
    )
    _require(
        tj["j2_direct_split_counterexample"]["counterexample_verified"] is True
        and tj["j2_direct_split_counterexample"]["nonfixed_choices_checked"] == hc["j2_direct_split_counterexample_choices"] == 18,
        "J2 split counterexample mismatch",
    )
    _require(
        n1["heuristic_refuted"] is True
        and n1["all_buckets_size_1_achieved"] is True
        and n1["total_audits"] == hc["negative_n1_bucket_audits"] == 21,
        "N1 audit count mismatch",
    )

    # Independent Theorem I & Theorem J case verification
    ti_ex_sum = sum(c["evaluations"] for c in ti["cases"] if c["mode"] == "exhaustive_rn")
    ti_st_sum = sum(c["evaluations"] for c in ti["cases"] if c["mode"] == "structured_states")
    _require(
        ti_ex_sum == ti["exhaustive_rn_evaluations"] == hc["theorem_i_exhaustive_rn_evaluations"] == 12193,
        "Theorem I exhaustive sum mismatch",
    )
    _require(
        ti_st_sum == ti["structured_state_evaluations"] == hc["theorem_i_structured_state_evaluations"] == 1028627,
        "Theorem I structured sum mismatch",
    )
    for c in ti["cases"]:
        bl = c["blocks"]
        _require(c["size"] == _indep_exact_s_dag(len(bl), bl[0], sum(bl), c["h"]), f"Thm I size mismatch: {c}")

    tj_ex_sum = sum(c["evaluations"] for c in tj["cases"] if c["mode"] == "exhaustive_rn")
    tj_st_sum = sum(c["evaluations"] for c in tj["cases"] if c["mode"] == "structured_states")
    _require(
        tj_ex_sum == tj["exhaustive_rn_evaluations"] == hc["theorem_j_exhaustive_rn_evaluations"] == 19298,
        "Theorem J exhaustive sum mismatch",
    )
    _require(
        tj_st_sum == tj["structured_state_evaluations"] == hc["theorem_j_structured_state_evaluations"] == 1029131,
        "Theorem J structured sum mismatch",
    )
    for c in tj["cases"]:
        bl = c["blocks"]
        exp_lp = _indep_exact_leaf_p(len(bl), bl[0], sum(bl), c["h"])
        _require(c["is_leaf_p"] is True and c["size"] == exp_lp, f"Thm J exact size mismatch: {c}")

    # Negative Result N1: ALL buckets size 1 on C2 (3 audits) and C1 (18 audits), target-pruned, J <= (b+1)^2 - 2
    _require(len(n1["c2_audits"]) == 3 and len(n1["c1_audits"]) == 18, "N1 sub-audit lengths mismatch")
    for rec in n1["c2_audits"] + n1["c1_audits"]:
        b_v = rec["b"]
        tot_b = b_v * (b_v - 1)
        _require(
            rec["is_target_pruned"] is True
            and rec["total_signed_cross_buckets"] == tot_b
            and rec["buckets_of_size_1"] == tot_b
            and rec["buckets_of_size_ge2"] == 0
            and rec["multi_join_buckets"] == []
            and rec["join_count"] <= (b_v + 1) ** 2 - 2,
            f"N1 pruned bucket record mismatch: {rec}",
        )

    # Theorem K, F (C3), G, H, and formula grid
    _require(
        tk["b0_impossibility"]["dag_cases"] == hc["b0_impossibility_dag_cases"] == 60
        and tk["b0_impossibility"]["scalar_evaluations"] == hc["b0_impossibility_scalar_evaluations"] == 120,
        "b=0 count mismatch",
    )
    exp_k2_evals = 2 * (20 * (5**2) + 10 * (5**3))
    _require(
        tk["k2_bot_top_elimination"]["dags_checked"] == hc["k2_constant_elim_dags"] == 60
        and tk["k2_bot_top_elimination"]["all_structural_const_free"] is True
        and tk["k2_bot_top_elimination"]["mk_evaluations"] == hc["k2_constant_elim_mk_evaluations"] == exp_k2_evals == 3500,
        "Theorem K2 count mismatch",
    )
    c3 = tk["theorem_f_c3_const_e_exact"]
    exp_c3_evals = (5**2 + 7**2 + 9**2) + (5**3 + 7**3) + (5**3) + (5**4) + (5**4)
    _require(
        c3["cases_verified"] == hc["theorem_f_c3_cases"] == 8
        and c3["all_e_only"] is True
        and c3["all_boundary_bot_safe"] is True
        and c3["exhaustive_rn_evaluations"] == hc["theorem_f_c3_exhaustive_rn_evaluations"] == exp_c3_evals == 1998,
        "Theorem F (C3) mismatch",
    )
    for row in c3["cases"]:
        m_v = row["m"]
        _require(
            row["const_e_leaf_p_exact"] == (11 if m_v == 2 else 2 * m_v + 6)
            and row["constant_free_leaf_p_exact"] == (13 if m_v == 2 else 2 * m_v + 8)
            and row["e_only"] is True
            and row["boundary_bot_safe"] is True,
            f"C3 case mismatch: {row}",
        )

    tg = tk["theorem_g_rank_lifting"]
    _require(
        tg["finite_checks_passed"] is True
        and tg["bad_words_checked"] == hc["theorem_g_bad_words_checked"] == 1200
        and tg["elementary_reductions_checked"] == hc["theorem_g_elementary_reductions_checked"] == 13488
        and tg["max_nonbottom_reductions_observed"] == 1,
        "Theorem G mismatch",
    )

    th = tk["theorem_h_parallel_depth"]
    _require(
        th["finite_checks_passed"] is True
        and th["cases_verified"] == hc["theorem_h_parallel_cases"] == len(th["cases"]) == 16
        and th["exhaustive_rn_evaluations"] == hc["theorem_h_exhaustive_rn_evaluations"] == 12986
        and th["structured_state_evaluations"] == hc["theorem_h_structured_state_evaluations"] == 210782
        and th["max_b1_overhead"] <= 3
        and th["max_mixed_overhead"] <= 5
        and th["max_even_overhead"] <= 8,
        "Theorem H mismatch",
    )
    obs_b1_ov: list[int] = []
    obs_mixed_ov: list[int] = []
    obs_even_ov: list[int] = []
    for row_h in th["cases"]:
        bl = row_h["blocks"]
        b_h, h_h = len(bl), row_h["h"]
        s_h = _indep_exact_s_dag(b_h, bl[0], sum(bl), h_h)
        lb_h = _indep_ceil_log2(s_h + 1)
        min_d_h = lb_h + (1 if (b_h == 1 and bl[0] == 1 and h_h == 1) else 0)
        cap_h = 3 if b_h == 1 else (5 if (b_h == 2 or h_h >= 1) else 8)
        max_d_h = min(s_h, lb_h + cap_h)
        _require(
            row_h["size"] == s_h
            and row_h["ceil_log2_s_plus_1"] == lb_h
            and min_d_h <= row_h["depth"] <= max_d_h
            and row_h["additive_overhead"] == row_h["depth"] - lb_h,
            f"P1-13 Theorem H case depth/size mismatch: {row_h}",
        )
        if b_h == 1:
            obs_b1_ov.append(row_h["additive_overhead"])
        elif b_h == 2 or h_h >= 1:
            obs_mixed_ov.append(row_h["additive_overhead"])
        else:
            obs_even_ov.append(row_h["additive_overhead"])
    _require(
        max(obs_b1_ov) == th["max_b1_overhead"]
        and max(obs_mixed_ov) == th["max_mixed_overhead"]
        and max(obs_even_ov) == th["max_even_overhead"],
        "P1-13 Theorem H summary max overheads mismatch per-case maxima",
    )

    th_lp = tk["theorem_h_leaf_p_parallel_depth"]
    _require(
        th_lp["finite_checks_passed"] is True
        and th_lp["c1_c2_all_singleton_buckets_verified"] is True
        and th_lp["j1_b2_h0_buckets_2_2_verified"] is True
        and th_lp["cases_verified"] == hc["theorem_h_leaf_p_parallel_cases"] == len(th_lp["cases"]) == 16
        and th_lp["asymptotic_cases_verified"] == hc["theorem_h_leaf_p_asymptotic_cases"] == len(th_lp["asymptotic_cases"]) == 8
        and th_lp["exhaustive_rn_evaluations"] == hc["theorem_h_leaf_p_exhaustive_rn_evaluations"] == 12986
        and th_lp["structured_state_evaluations"] == hc["theorem_h_leaf_p_structured_state_evaluations"] == 210782
        and th_lp["max_additive_overhead"] == hc["theorem_h_leaf_p_max_overhead"]
        and th_lp["max_additive_overhead"] <= 14,
        "Theorem H parallel leaf-P mismatch",
    )
    obs_lp_ovs: list[int] = []
    for row_lp in th_lp["cases"]:
        bl = row_lp["blocks"]
        b_l, h_l = len(bl), row_lp["h"]
        s_l = _indep_exact_leaf_p(b_l, bl[0], sum(bl), h_l)
        lb_l = _indep_ceil_log2(s_l + 1)
        _require(
            row_lp["size"] == s_l
            and row_lp["is_leaf_p"] is True
            and row_lp["is_target_pruned"] is True
            and row_lp["ceil_log2_s_plus_1"] == lb_l
            and lb_l <= row_lp["depth"] <= min(s_l, lb_l + 14)
            and row_lp["additive_overhead"] == row_lp["depth"] - lb_l,
            f"P1-14 parallel leaf-P case mismatch: {row_lp}",
        )
        if b_l >= 3 or (b_l == 2 and h_l >= 1):
            _require(
                row_lp["cross_bucket_regime"] == "c1_c2_all_singleton"
                and row_lp["buckets_of_size_1"] == b_l * (b_l - 1)
                and row_lp["multi_join_buckets"] == [],
                f"R3-P1-01 C1/C2 singleton bucket mismatch: {row_lp}",
            )
        elif b_l == 2 and h_l == 0:
            _require(
                row_lp["cross_bucket_regime"] == "j1_b2_h0_pair_2_2"
                and row_lp["buckets_of_size_1"] == 0
                and row_lp["multi_join_buckets"] == ["(0,1,0)=2", "(0,1,1)=2"],
                f"R3-P1-01 b=2,h=0 (2,2) bucket mismatch: {row_lp}",
            )
        else:
            _require(
                row_lp["cross_bucket_regime"] == "b1_no_cross_buckets"
                and row_lp["buckets_of_size_1"] is None,
                f"R3-P1-01 b=1 cross bucket field mismatch: {row_lp}",
            )
        obs_lp_ovs.append(row_lp["additive_overhead"])
    for row_as in th_lp["asymptotic_cases"]:
        lb_a = _indep_ceil_log2(row_as["size"] + 1)
        _require(
            row_as["ceil_log2_s_plus_1"] == lb_a
            and lb_a <= row_as["depth"] <= min(row_as["size"], lb_a + 14)
            and row_as["additive_overhead"] == row_as["depth"] - lb_a
            and row_as["buckets_of_size_1"] == row_as["b"] * (row_as["b"] - 1),
            f"P1-14 asymptotic parallel leaf-P mismatch: {row_as}",
        )
        obs_lp_ovs.append(row_as["additive_overhead"])
    _require(
        max(obs_lp_ovs) == th_lp["max_additive_overhead"],
        f"P1-13 parallel leaf-P summary max_additive_overhead {th_lp['max_additive_overhead']} != recomputed {max(obs_lp_ovs)}",
    )

    c_opt = tk["theorem_h_c_opt_ge_one"]
    _require(
        c_opt["finite_checks_passed"] is True
        and c_opt["optimal_size"] == 3
        and c_opt["ceil_log2_s_plus_1"] == 2
        and c_opt["min_depth_achieved"] == 3
        and c_opt["implied_c_opt_lower_bound"] == 1
        and c_opt["depth_le2_size_le3_candidates_exhausted"]
        == hc["c_opt_ge_one_depth_le2_candidates_exhausted"]
        == 19584
        and c_opt["depth3_witness_exhaustive_evals"] == 9,
        "C_opt >= 1 witness mismatch",
    )

    fg = tk["formula_grid_r28_vs_wave_i"]
    _require(
        fg["configs_verified"] == hc["formula_grid_configs_verified"] == 12 * 11 * 2 == 264
        and fg["max_unrestricted_gap"] == 0
        and fg["max_leaf_p_gap_h0"] == 0
        and fg["max_leaf_p_gap_h_ge1"] == 0,
        "Formula grid summary mismatch",
    )

    # All 20 executed benchmark rows (F01: row 1 R28 LB=1; P1-07/R3-P1-02: 5 pruned variants; P1-13: structural depth bounds!)
    _require(len(benches) == hc["executed_dag_benchmark_count"] == 20, "Benchmark count mismatch")
    _require(hc["executed_dag_benchmark_variants_per_row"] == 5, "Benchmark variants_per_row != 5")
    _require(hc["executed_dag_benchmark_pruned_dags_audited"] == 100, "R3-P1-02 pruned DAG audit count != 100")
    bench_sum = 0
    for row in benches:
        bl = row["blocks"]
        b_v, h_v, m_v, n_v = row["b"], row["h"], row["m"], row["n"]
        _require(b_v == len(bl) and m_v == sum(bl) and n_v == m_v + h_v, f"Invalid benchmark params: {row}")
        r28_lb, r28_ug, r28_ulp = _indep_r28_t6(b_v, bl[0], m_v, h_v)
        s_ex = _indep_exact_s_dag(b_v, bl[0], m_v, h_v)
        lp_ex = _indep_exact_leaf_p(b_v, bl[0], m_v, h_v)
        lpe_ex = _indep_exact_leaf_p_const_e(b_v, bl[0], m_v, h_v)
        d_lb_gen = _indep_ceil_log2(s_ex + 1)
        d_min_gen = d_lb_gen + (1 if (b_v == 1 and bl[0] == 1 and h_v == 1) else 0)
        d_cap_gen = 3 if b_v == 1 else (5 if (b_v == 2 or h_v >= 1) else 8)
        d_max_gen = min(s_ex, d_lb_gen + d_cap_gen)
        d_lb_lp = _indep_ceil_log2(lp_ex + 1)
        d_max_lp = min(lp_ex, d_lb_lp + 14)
        d_gen = row.get("wave_i_s_dag_parallel_depth")
        d_lp = row.get("wave_i_leaf_p_parallel_depth")
        _require(
            isinstance(d_gen, int)
            and not isinstance(d_gen, bool)
            and d_min_gen <= d_gen <= d_max_gen,
            f"P1-13 benchmark unrestricted parallel depth out of structural bounds in {row['label']}: {d_gen} not in [{d_min_gen}, {d_max_gen}]",
        )
        _require(
            isinstance(d_lp, int)
            and not isinstance(d_lp, bool)
            and d_lb_lp <= d_lp <= d_max_lp,
            f"P1-13/P1-14 benchmark leaf-P parallel depth out of structural bounds in {row['label']}: {d_lp} not in [{d_lb_lp}, {d_max_lp}]",
        )
        _require(
            row.get("all_five_variants_target_pruned") is True,
            f"R3-P1-02 benchmark row missing all_five_variants_target_pruned=True: {row['label']}",
        )
        _require(
            row.get("variants_evaluated")
            == [
                "theorem_i_unrestricted",
                "theorem_j_leaf_p",
                "theorem_f_leaf_p_const_e",
                "theorem_h_parallel_unrestricted",
                "theorem_h_parallel_leaf_p",
            ],
            f"P1-07 benchmark variants_evaluated mismatch in {row['label']}: {row.get('variants_evaluated')!r}",
        )
        _require(
            row["r28_t6_lb"] == r28_lb
            and row["r28_t6_ub_general"] == r28_ug
            and row["r28_t6_ub_leaf_p"] == r28_ulp
            and row["wave_i_s_dag_exact"] == s_ex
            and row["wave_i_leaf_p_lb"] == lp_ex
            and row["wave_i_leaf_p_ub"] == lp_ex
            and row["wave_i_leaf_p_exact"] is True
            and row["wave_i_leaf_p_gap"] == 0
            and row["wave_i_leaf_p_const_e_exact"] == lpe_ex,
            f"Benchmark formula mismatch in {row}",
        )
        bench_sum += row["executed_dag_evaluations_per_variant"]
    _require(
        bench_sum == hc["executed_dag_benchmark_evaluations_per_variant"] == 228166,
        "Benchmark evaluation sum mismatch",
    )
    _require(
        hc["total_exhaustive_rn_evaluations"]
        == ti_ex_sum + tj_ex_sum + exp_c3_evals + th["exhaustive_rn_evaluations"] + th_lp["exhaustive_rn_evaluations"] + 9
        == 59470
        and hc["total_structured_state_evaluations"]
        == ti_st_sum + tj_st_sum + th["structured_state_evaluations"] + th_lp["structured_state_evaluations"]
        == 2479322
        and hc["total_boundary_bot_checks"] == 140,
        "Aggregate evaluation total mismatch",
    )

    return {
        "bytes": len(raw),
        "sha256": digest,
        "executed_dag_benchmarks_verified": len(benches),
    }


def verify_live_replay(root: Path = ROOT) -> dict[str, Any]:
    """Run src/verify_circuit_complexity.py in an isolated temp dir and verify exact byte parity."""
    src_script = root / SRC_SCRIPT_REL
    frozen_json = root / FROZEN_JSON_REL
    _require(src_script.is_file(), f"Missing {SRC_SCRIPT_REL.as_posix()}")
    _require(frozen_json.is_file(), f"Missing {FROZEN_JSON_REL.as_posix()}")
    frozen_before = frozen_json.read_bytes()

    with tempfile.TemporaryDirectory(prefix="r29_gate_replay_") as tmp_str:
        tmp_dir = ensure_strictly_outside_repo(
            Path(tmp_str), root, "replay temp directory", must_exist=True
        )
        out_file = tmp_dir / "replay_circuit_complexity.json"
        proc = subprocess.run(
            [sys.executable, "-B", "-X", "utf8", str(src_script), "--out", str(out_file)],
            cwd=str(tmp_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        _require(
            proc.returncode == 0,
            f"verify_circuit_complexity.py replay failed (exit {proc.returncode}):\n{proc.stderr}",
        )
        _require(out_file.is_file(), "Replay did not produce output JSON")
        replay_bytes = out_file.read_bytes()
        _require(
            replay_bytes == frozen_before,
            "Replay JSON bytes differ from frozen data/circuit_complexity_verification.json",
        )
        replay_obj = strict_json_loads(out_file)
        _check_no_timing_keys(replay_obj)
        out_file.unlink()
        temp_cleaned = not out_file.exists()

    _require(
        frozen_json.read_bytes() == frozen_before,
        "Frozen JSON was unexpectedly mutated during replay",
    )
    return {
        "replay_exit_code": 0,
        "byte_identical": True,
        "sha256": sha256_bytes(frozen_before),
        "temp_cleaned": temp_cleaned,
    }


# ---------------------------------------------------------------------------
# 2. Lean 4 Source & Complete Schema-2.0 Axiom-Audit Gate (F07, F10, CP05)
# ---------------------------------------------------------------------------


def strip_lean_comments(lean_src: str) -> str:
    """Strip Lean line comments (-- ...) and nested block comments (/- ... -/), preserving strings."""
    out: list[str] = []
    n = len(lean_src)
    i = 0
    block_depth = 0
    in_string = False

    while i < n:
        ch = lean_src[i]
        nxt = lean_src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
                out.append(" ")
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue

        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(lean_src[i + 1])
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue

        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue

        if ch == "-" and nxt == "-":
            while i < n and lean_src[i] != "\n":
                i += 1
            continue

        out.append(ch)
        i += 1

    _require(block_depth == 0, "Unclosed Lean block comment /- ... -/")
    return "".join(out)


def scan_lean_file_for_forbidden_constructs(rel_label: str, lean_text: str) -> str:
    """Reject forbidden Lean tokens (incl. set_option per F07) in comment-stripped source."""
    code_only = strip_lean_comments(lean_text)
    for token_label, pattern in LEAN_FORBIDDEN_PATTERNS:
        m = pattern.search(code_only)
        if m is not None:
            raise RuntimeError(
                f"Forbidden Lean token {token_label!r} ({m.group(0)!r}) found in {rel_label}"
            )
    return code_only


def _validate_axiom_profile_dict(profile: Any, expected_total: int, label: str) -> None:
    _require(isinstance(profile, dict) and len(profile) > 0, f"Missing/empty {label}")
    total = 0
    for k, v in profile.items():
        _require(
            k in ALLOWED_AXIOM_PROFILE_KEYS,
            f"Disallowed axiom combination {k!r} in {label}",
        )
        _require(
            isinstance(v, int) and not isinstance(v, bool) and v >= 0,
            f"Invalid count {v!r} for {k!r} in {label}",
        )
        total += v
    _require(
        total == expected_total,
        f"{label} sum {total} != expected total {expected_total}",
    )


def _parse_report_axiom_list(raw_list_str: str, label: str) -> list[str]:
    """Parse Python-style axiom list string like `[]` or `['propext', 'Quot.sound']` and enforce ceiling (F07)."""
    try:
        parsed = ast.literal_eval(raw_list_str.strip())
    except (SyntaxError, ValueError) as exc:
        raise RuntimeError(f"Malformed axiom list {raw_list_str!r} in {label}") from exc
    _require(isinstance(parsed, list), f"Axiom list must be a list in {label}: {raw_list_str!r}")
    out: list[str] = []
    for item in parsed:
        _require(isinstance(item, str), f"Non-string axiom {item!r} in {label}")
        _require(
            item in ALLOWED_AXIOM_NAMES,
            f"Forbidden axiom {item!r} in AXIOMS_REPORT.txt ({label})",
        )
        out.append(item)
    return out


def _canonical_axiom_profile_key(axioms: Sequence[str]) -> str:
    ordered = sorted(
        axioms,
        key=lambda ax: (0, ax) if ax == "propext" else ((1, ax) if ax == "Quot.sound" else (2, ax)),
    )
    return "[" + ", ".join(ordered) + "]"


def _parse_report_profile_block(
    rep_lines: Sequence[str], header: str
) -> dict[str, int]:
    """Parse a 2-space-indented `Axiom profile (...):` block from AXIOMS_REPORT.txt (F07)."""
    try:
        idx = list(rep_lines).index(header)
    except ValueError as exc:
        raise RuntimeError(f"AXIOMS_REPORT.txt missing required header {header!r}") from exc
    out: dict[str, int] = {}
    line_re = re.compile(r"^  (\[[^\]]*\]):\s+(\d+)\s*$")
    for ln in rep_lines[idx + 1 :]:
        if not ln.strip():
            break
        m = line_re.match(ln)
        _require(m is not None, f"Malformed profile line under {header!r}: {ln!r}")
        assert m is not None
        key, val = m.group(1), int(m.group(2))
        _require(key in ALLOWED_AXIOM_PROFILE_KEYS, f"Disallowed profile key {key!r} under {header!r}")
        _require(key not in out, f"Duplicate profile key {key!r} under {header!r}")
        out[key] = val
    _require(len(out) > 0, f"Empty profile block under {header!r}")
    return out


def verify_lean_sources(
    root: Path = ROOT,
    *,
    require_lean: bool = False,
    enforce_pinned_sha: bool = True,
) -> dict[str, Any]:
    """Scan lean/OddFlatCircuitComplexity* sources and enforce full F07/F10/CP05 audit checks."""
    lean_dir = root / "lean"
    root_mod = lean_dir / "OddFlatCircuitComplexity.lean"
    pkg_dir = lean_dir / "OddFlatCircuitComplexity"

    target_files: list[Path] = []
    if lean_dir.is_dir():
        if root_mod.is_file():
            target_files.append(root_mod)
        if pkg_dir.is_dir():
            target_files.extend(sorted(pkg_dir.rglob("*.lean")))
        for extra in sorted(lean_dir.glob("OddFlatCircuitComplexity*.lean")):
            if extra not in target_files:
                target_files.append(extra)

    stripped_by_rel: dict[str, str] = {}
    for lp in target_files:
        rel = lp.relative_to(root).as_posix()
        raw = lp.read_bytes()
        _require(not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM in {rel}")
        _require(b"\r" not in raw, f"CR byte(s) in {rel}")
        stripped_by_rel[rel] = scan_lean_file_for_forbidden_constructs(rel, raw.decode("utf-8"))

    ax_json_path = lean_dir / "axioms_summary.json"
    ax_txt_path = lean_dir / "AXIOMS_REPORT.txt"
    axioms_summary_checked = False
    axioms_summary_sha256: str | None = None
    axioms_report_sha256: str | None = None

    if require_lean:
        _require(lean_dir.is_dir(), "Missing lean/ directory (--require-lean)")
        tc = lean_dir / "lean-toolchain"
        lf = lean_dir / "lakefile.toml"
        lm = lean_dir / "lake-manifest.json"
        _require(tc.is_file(), "Missing lean/lean-toolchain (--require-lean)")
        _require(
            tc.read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.35.0",
            "lean/lean-toolchain must equal 'leanprover/lean4:v4.35.0'",
        )
        _require(lf.is_file(), "Missing lean/lakefile.toml (--require-lean)")
        lf_txt = lf.read_text(encoding="utf-8")
        _require("mathlib" not in lf_txt.lower(), "mathlib is forbidden in lean/lakefile.toml")
        _require("[[require]]" not in lf_txt, "External [[require]] dependencies forbidden in lakefile.toml")
        _require(
            "oddflatcircuitcomplexity" in lf_txt and "OddFlatCircuitComplexity" in lf_txt,
            "Package/library identity missing from lean/lakefile.toml",
        )

        # Empty lake-manifest.json dependency check (F10)
        _require(lm.is_file(), "Missing lean/lake-manifest.json (--require-lean)")
        lm_obj = strict_json_loads(lm)
        _require(
            lm_obj.get("packages") == [],
            f"lean/lake-manifest.json must declare zero external packages, got {lm_obj.get('packages')!r}",
        )

        # Root module + exact 11 expected submodules = 12 .lean files
        _require(root_mod.is_file(), "Missing root module lean/OddFlatCircuitComplexity.lean (--require-lean)")
        _require(pkg_dir.is_dir(), "Missing directory lean/OddFlatCircuitComplexity/ (--require-lean)")
        actual_submods = tuple(
            sorted(p.relative_to(pkg_dir).as_posix() for p in pkg_dir.rglob("*.lean"))
        )
        expected_submod_files = tuple(sorted(f"{m}.lean" for m in EXPECTED_LEAN_SUBMODULES))
        _require(
            actual_submods == expected_submod_files,
            f"Submodule set mismatch in lean/OddFlatCircuitComplexity/: {actual_submods} != {expected_submod_files}",
        )
        root_code = stripped_by_rel["lean/OddFlatCircuitComplexity.lean"]
        for m_name in EXPECTED_LEAN_SUBMODULES:
            _require(
                re.search(rf"\bimport\s+OddFlatCircuitComplexity\.{re.escape(m_name)}\b", root_code)
                is not None,
                f"Root OddFlatCircuitComplexity.lean does not import OddFlatCircuitComplexity.{m_name}",
            )

        _require(ax_txt_path.is_file(), "Missing lean/AXIOMS_REPORT.txt (--require-lean)")
        _require(ax_json_path.is_file(), "Missing lean/axioms_summary.json (--require-lean)")

        ax_json_raw = ax_json_path.read_bytes()
        axioms_summary_sha256 = sha256_bytes(ax_json_raw)
        if enforce_pinned_sha:
            _require(
                len(ax_json_raw) == EXPECTED_AXIOMS_SUMMARY_BYTES,
                f"lean/axioms_summary.json byte count {len(ax_json_raw)} != pinned {EXPECTED_AXIOMS_SUMMARY_BYTES}",
            )
            _require(
                axioms_summary_sha256 == EXPECTED_AXIOMS_SUMMARY_SHA256,
                f"lean/axioms_summary.json SHA-256 mismatch: {axioms_summary_sha256} != {EXPECTED_AXIOMS_SUMMARY_SHA256}",
            )

        summary = strict_json_loads(ax_json_path)
        _require(summary.get("schema_version") == "2.0", "axioms_summary schema_version must be '2.0'")
        _require(summary.get("package") == "oddflatcircuitcomplexity", "axioms_summary package mismatch")
        _require(summary.get("library") == "OddFlatCircuitComplexity", "axioms_summary library mismatch")
        _require(summary.get("lean_version") == EXPECTED_LEAN_VERSION, "axioms_summary lean_version mismatch")
        _require(summary.get("lean_commit") == EXPECTED_LEAN_COMMIT, "axioms_summary lean_commit mismatch")
        allowed_ax_raw = summary.get("allowed_axioms")
        _require(
            isinstance(allowed_ax_raw, list)
            and len(allowed_ax_raw) > 0
            and set(allowed_ax_raw) <= ALLOWED_AXIOM_NAMES,
            f"Unexpected allowed_axioms in axioms_summary.json: {allowed_ax_raw!r}",
        )

        expected_mod_list = [f"OddFlatCircuitComplexity.{m}" for m in EXPECTED_LEAN_SUBMODULES]
        reported_mods = summary.get("modules")
        _require(
            isinstance(reported_mods, list)
            and set(reported_mods) == set(expected_mod_list)
            and summary.get("module_count") == len(EXPECTED_LEAN_SUBMODULES) == len(reported_mods),
            f"axioms_summary modules/module_count mismatch: {reported_mods!r}",
        )

        def _req_pos_int(key: str, *, allow_zero: bool = False) -> int:
            val = summary.get(key)
            ok = isinstance(val, int) and not isinstance(val, bool) and (val >= 0 if allow_zero else val > 0)
            _require(ok, f"Missing/invalid integer {key} in axioms_summary.json: {val!r}")
            assert isinstance(val, int)
            return val

        tot_pkg = _req_pos_int("total_package_decls")
        tot_thms = _req_pos_int("total_package_theorems")
        non_int = _req_pos_int("non_internal_decls")
        non_int_thms = _req_pos_int("non_internal_theorems")
        cur_pub = _req_pos_int("curated_public_decls")
        cur_thms = _req_pos_int("curated_public_theorems")
        partial_tot = _req_pos_int("partial_decl_count", allow_zero=True)
        reach_pkg = _req_pos_int("reachable_package_decls_count")

        if enforce_pinned_sha:
            _require(
                (tot_pkg, tot_thms, non_int, non_int_thms, cur_pub, cur_thms)
                == EXPECTED_LEAN_POPULATIONS,
                f"axioms_summary 3-population counts {(tot_pkg, tot_thms, non_int, non_int_thms, cur_pub, cur_thms)} "
                f"!= pinned {EXPECTED_LEAN_POPULATIONS}",
            )
            _require(
                reach_pkg == EXPECTED_LEAN_REACHABLE_PKG,
                f"axioms_summary reachable_package_decls_count {reach_pkg} != pinned {EXPECTED_LEAN_REACHABLE_PKG}",
            )
            _require(
                partial_tot == EXPECTED_LEAN_PARTIAL_TOTAL,
                f"axioms_summary partial_decl_count {partial_tot} != pinned {EXPECTED_LEAN_PARTIAL_TOTAL}",
            )
        _require(
            tot_pkg >= non_int >= cur_pub and tot_thms >= non_int_thms >= cur_thms,
            "Invalid declaration population hierarchy in axioms_summary.json",
        )
        _require(
            tot_pkg >= tot_thms and non_int >= non_int_thms and cur_pub >= cur_thms,
            "Population theorem count exceeds declaration count in axioms_summary.json",
        )
        _require(1 <= reach_pkg <= tot_pkg, f"Invalid reachable_package_decls_count {reach_pkg}")

        for zero_field in (
            "forbidden_axioms_found",
            "unsafe_count",
            "opaque_count",
            "custom_axiom_count",
            "extern_count",
            "implemented_by_count",
            "reachable_partial_count",
            "source_set_option_count",
        ):
            _require(
                summary.get(zero_field) == 0,
                f"axioms_summary {zero_field} must equal 0, got {summary.get(zero_field)!r}",
            )
        _require(
            summary.get("all_mapped_are_theorems") is True,
            "axioms_summary must certify all_mapped_are_theorems == true",
        )
        _require(
            summary.get("l05_module_kind_verified") is True,
            "axioms_summary must certify l05_module_kind_verified == true",
        )

        # F07 + CP05: Require all four population axiom profiles and exact sums (and pinned dicts).
        prof_specs = (
            ("total_package_axiom_profile", tot_pkg, "Axiom profile (all package declarations):"),
            ("non_internal_axiom_profile", non_int, "Axiom profile (non-internal declarations):"),
            ("curated_axiom_profile", cur_pub, "Axiom profile (curated public declarations):"),
            ("theorem_axiom_profile", cur_thms, "Axiom profile (curated public theorems):"),
        )
        for pkey, ptotal, _ in prof_specs:
            _require(pkey in summary, f"Missing {pkey}")
            _validate_axiom_profile_dict(summary[pkey], ptotal, pkey)
            if enforce_pinned_sha and pkey in EXPECTED_LEAN_PROFILES:
                _require(
                    summary[pkey] == EXPECTED_LEAN_PROFILES[pkey],
                    f"{pkey} {summary[pkey]} != pinned {EXPECTED_LEAN_PROFILES[pkey]}",
                )
        if "curated_theorem_axiom_profile" in summary:
            _require(
                summary["curated_theorem_axiom_profile"] == summary["theorem_axiom_profile"],
                "curated_theorem_axiom_profile != theorem_axiom_profile",
            )

        # F07: Validate per_module_counts in axioms_summary.json
        pmc = summary.get("per_module_counts")
        _require(isinstance(pmc, list) and len(pmc) == len(EXPECTED_LEAN_SUBMODULES), "Missing/invalid per_module_counts")
        assert isinstance(pmc, list)
        pmc_map: dict[str, tuple[int, int, int, int]] = {}
        for rec in pmc:
            _require(isinstance(rec, dict), "Malformed per_module_counts entry")
            mod_name = rec.get("module")
            _require(isinstance(mod_name, str) and mod_name in expected_mod_list, f"Unknown module {mod_name!r}")
            assert isinstance(mod_name, str)
            vals = (
                rec.get("total_decls"),
                rec.get("non_internal_decls"),
                rec.get("curated_public_decls"),
                rec.get("curated_public_theorems"),
            )
            _require(
                all(isinstance(v, int) and not isinstance(v, bool) and v >= 0 for v in vals),
                f"Invalid per_module_counts integers for {mod_name}: {vals!r}",
            )
            pmc_map[mod_name] = (int(vals[0]), int(vals[1]), int(vals[2]), int(vals[3]))  # type: ignore[arg-type]
        _require(len(pmc_map) == len(EXPECTED_LEAN_SUBMODULES), "Duplicate/missing module in per_module_counts")
        _require(
            (
                sum(v[0] for v in pmc_map.values()),
                sum(v[1] for v in pmc_map.values()),
                sum(v[2] for v in pmc_map.values()),
                sum(v[3] for v in pmc_map.values()),
            )
            == (tot_pkg, non_int, cur_pub, cur_thms),
            "per_module_counts sums mismatch 3-population totals in axioms_summary.json",
        )
        if enforce_pinned_sha:
            _require(
                pmc_map == EXPECTED_LEAN_PER_MODULE_COUNTS,
                f"per_module_counts {pmc_map} != pinned {EXPECTED_LEAN_PER_MODULE_COUNTS}",
            )

        # CP05: Validate theorem_map and supporting_invariants
        tmap = summary.get("theorem_map")
        _require(isinstance(tmap, dict) and len(tmap) > 0, "axioms_summary theorem_map must be a non-empty dict")
        assert isinstance(tmap, dict)
        if enforce_pinned_sha:
            _require(tmap == EXPECTED_LEAN_THEOREM_MAP, "axioms_summary theorem_map mismatch pinned inventory")
        _require(summary.get("theorem_map_count") == len(tmap), "axioms_summary theorem_map_count mismatch")

        sinv = summary.get("supporting_invariants")
        _require(isinstance(sinv, dict) and len(sinv) > 0, "axioms_summary supporting_invariants must be non-empty")
        assert isinstance(sinv, dict)
        if enforce_pinned_sha:
            _require(
                sinv == EXPECTED_LEAN_SUPPORTING_INVARIANTS,
                "axioms_summary supporting_invariants mismatch pinned inventory",
            )

        all_lean_code = "\n".join(stripped_by_rel.values())
        for key_id, full_decl in tmap.items():
            _require(
                isinstance(full_decl, str) and full_decl.startswith("OddFlatCircuitComplexity."),
                f"Invalid mapped theorem path {full_decl!r} for {key_id!r}",
            )
            short_name = full_decl.split(".")[-1]
            _require(
                re.search(
                    rf"\b(?:theorem|lemma)\s+(?:[A-Za-z0-9_]+\.)*{re.escape(short_name)}\b",
                    all_lean_code,
                )
                is not None,
                f"Mapped theorem {full_decl} ({key_id}) missing or not declared as theorem/lemma in Lean sources",
            )
        for inv_id, full_inv in sinv.items():
            _require(
                isinstance(full_inv, str) and full_inv.startswith("OddFlatCircuitComplexity."),
                f"Invalid supporting invariant path {full_inv!r} for {inv_id!r}",
            )
            inv_short = full_inv.split(".")[-1]
            _require(
                re.search(
                    rf"\b(?:def|abbrev|inductive|structure|theorem|lemma)\s+(?:[A-Za-z0-9_]+\.)*{re.escape(inv_short)}\b",
                    all_lean_code,
                )
                is not None,
                f"Supporting invariant {full_inv} ({inv_id}) not found in Lean sources",
            )

        # F07 + CP05: Complete parse of AXIOMS_REPORT.txt (headers, 4 profiles, per-module, invariants, mapped, ALL curated theorems)
        report_raw = ax_txt_path.read_bytes()
        axioms_report_sha256 = sha256_bytes(report_raw)
        if enforce_pinned_sha:
            _require(
                len(report_raw) == EXPECTED_AXIOMS_REPORT_BYTES,
                f"lean/AXIOMS_REPORT.txt byte count {len(report_raw)} != pinned {EXPECTED_AXIOMS_REPORT_BYTES}",
            )
            _require(
                axioms_report_sha256 == EXPECTED_AXIOMS_REPORT_SHA256,
                f"lean/AXIOMS_REPORT.txt SHA-256 mismatch: {axioms_report_sha256} != {EXPECTED_AXIOMS_REPORT_SHA256}",
            )
        _require(
            not report_raw.startswith(b"\xef\xbb\xbf") and b"\r" not in report_raw,
            "BOM/CR in AXIOMS_REPORT.txt",
        )
        report_txt = report_raw.decode("utf-8")

        def _match_line(pattern: str, label: str) -> re.Match[str]:
            m = re.search(pattern, report_txt, re.M)
            _require(m is not None, f"AXIOMS_REPORT.txt missing/malformed {label}")
            assert m is not None
            return m

        _require(
            _match_line(r"^Lean version:\s*(\S+)\s*$", "Lean version header").group(1) == EXPECTED_LEAN_VERSION,
            "AXIOMS_REPORT.txt Lean version mismatch",
        )
        _require(
            _match_line(r"^Lean commit:\s*([0-9a-f]{40})\s*$", "Lean commit header").group(1) == EXPECTED_LEAN_COMMIT,
            "AXIOMS_REPORT.txt Lean commit mismatch",
        )
        _require(
            int(
                _match_line(
                    r"^Submodules checked:\s*(\d+)\s*\(plus root OddFlatCircuitComplexity\)\s*$",
                    "Submodules checked line",
                ).group(1)
            )
            == len(EXPECTED_LEAN_SUBMODULES),
            "AXIOMS_REPORT.txt submodule count mismatch",
        )

        m_tot = _match_line(r"^Total package declarations audited:\s*(\d+)\s*\((\d+)\s+theorems\)\s*$", "Total line")
        _require((int(m_tot.group(1)), int(m_tot.group(2))) == (tot_pkg, tot_thms), "AXIOMS_REPORT total mismatch")
        m_non = _match_line(r"^Non-internal public declarations \([^)]*\):\s*(\d+)\s*\((\d+)\s+theorems\)\s*$", "Non-internal line")
        _require((int(m_non.group(1)), int(m_non.group(2))) == (non_int, non_int_thms), "AXIOMS_REPORT non-internal mismatch")
        m_cur = _match_line(r"^Curated public declarations \([^)]*\):\s*(\d+)\s*\((\d+)\s+theorems\)\s*$", "Curated line")
        _require((int(m_cur.group(1)), int(m_cur.group(2))) == (cur_pub, cur_thms), "AXIOMS_REPORT curated mismatch")
        _require(
            int(_match_line(r"^Forbidden/unexpected axiom or kernel violations:\s*(\d+)\s*$", "violations line").group(1)) == 0,
            "AXIOMS_REPORT.txt reports non-zero violations",
        )
        m_flags = _match_line(
            r"^unsafe=(\d+)\s+opaque=(\d+)\s+axiom=(\d+)\s+extern=(\d+)\s+"
            r"implemented_by=(\d+)\s+partial_total=(\d+)\s+reachable_pkg=(\d+)\s+"
            r"reachable_partial=(\d+)\s*$",
            "kernel violation flags line",
        )
        _require(
            tuple(int(m_flags.group(i)) for i in range(1, 9)) == (0, 0, 0, 0, 0, partial_tot, reach_pkg, 0),
            "AXIOMS_REPORT.txt kernel flags mismatch axioms_summary.json",
        )
        n_map = len(tmap)
        m_all_thm = _match_line(
            r"^All mapped theorem_map targets have theorem kind:\s*(True|False)\s*\((\d+)/(\d+)\)\s*$",
            "all-mapped theorem kind line",
        )
        _require(
            m_all_thm.group(1) == "True" and int(m_all_thm.group(2)) == n_map and int(m_all_thm.group(3)) == n_map,
            "AXIOMS_REPORT.txt theorem_map theorem-kind summary mismatch",
        )
        m_l05 = _match_line(
            r"^L05 originating module & kind verified:\s*(True|False)\s*"
            r"\((\d+)\s+headline\s+\+\s+(\d+)\s+supporting,\s+set_option=(\d+)\)\s*$",
            "L05 verification summary line",
        )
        _require(
            m_l05.group(1) == "True"
            and int(m_l05.group(2)) == n_map
            and int(m_l05.group(3)) == len(sinv)
            and int(m_l05.group(4)) == 0,
            "AXIOMS_REPORT.txt L05 summary mismatch",
        )

        rep_lines = report_txt.splitlines()

        # F07: Exact 4-profile parity between axioms_summary.json and AXIOMS_REPORT.txt
        for pkey, _, hdr in prof_specs:
            rep_prof = _parse_report_profile_block(rep_lines, hdr)
            _require(
                rep_prof == summary[pkey],
                f"AXIOMS_REPORT.txt {hdr!r} ({rep_prof}) != axioms_summary.json {pkey} ({summary[pkey]})",
            )

        # F07: Exact per-module counts parity between axioms_summary.json and AXIOMS_REPORT.txt
        pm_hdr = "Per-module counts (total / non-internal / curated / curated-theorems):"
        try:
            pm_idx = rep_lines.index(pm_hdr)
        except ValueError as exc:
            raise RuntimeError(f"AXIOMS_REPORT.txt missing {pm_hdr!r}") from exc
        pm_re = re.compile(r"^  (OddFlatCircuitComplexity\.\S+):\s+(\d+)\s*/\s*(\d+)\s*/\s*(\d+)\s*/\s*(\d+)\s*$")
        rep_pmc: dict[str, tuple[int, int, int, int]] = {}
        for ln in rep_lines[pm_idx + 1 :]:
            if not ln.strip():
                break
            m = pm_re.match(ln)
            _require(m is not None, f"Malformed per-module line in AXIOMS_REPORT.txt: {ln!r}")
            assert m is not None
            rep_pmc[m.group(1)] = (int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5)))
        _require(rep_pmc == pmc_map, "AXIOMS_REPORT.txt per-module counts mismatch axioms_summary.json")

        try:
            inv_hdr_idx = rep_lines.index("Supporting invariant declarations:")
            thm_hdr_idx = rep_lines.index("Headline theorem map:")
            cur_hdr_idx = rep_lines.index("All curated public theorems:")
        except ValueError as exc:
            raise RuntimeError(
                "AXIOMS_REPORT.txt missing required section header (Supporting invariant declarations / "
                "Headline theorem map / All curated public theorems)"
            ) from exc
        _require(inv_hdr_idx < thm_hdr_idx < cur_hdr_idx, "AXIOMS_REPORT.txt section ordering invalid")

        entry_re = re.compile(r"^  (\S+):\s+(\S+)\s+\(([a-zA-Z_]+)\)\s+->\s+(\[.*\])\s*$")
        parsed_invs: dict[str, tuple[str, str]] = {}
        for ln in rep_lines[inv_hdr_idx + 1 : thm_hdr_idx]:
            if not ln.strip():
                break
            me = entry_re.match(ln)
            _require(me is not None, f"Malformed supporting-invariant line in AXIOMS_REPORT.txt: {ln!r}")
            assert me is not None
            k_id, d_name, d_kind, ax_raw = me.group(1), me.group(2), me.group(3), me.group(4)
            _parse_report_axiom_list(ax_raw, f"supporting_invariant {k_id}")
            _require(k_id not in parsed_invs, f"Duplicate invariant key {k_id!r} in AXIOMS_REPORT.txt")
            parsed_invs[k_id] = (d_name, d_kind)
        _require(
            {k: v[0] for k, v in parsed_invs.items()} == sinv,
            "AXIOMS_REPORT.txt supporting invariants mismatch axioms_summary.json",
        )

        parsed_thms: dict[str, tuple[str, str]] = {}
        for ln in rep_lines[thm_hdr_idx + 1 : cur_hdr_idx]:
            if not ln.strip():
                break
            me = entry_re.match(ln)
            _require(me is not None, f"Malformed theorem-map line in AXIOMS_REPORT.txt: {ln!r}")
            assert me is not None
            k_id, d_name, d_kind, ax_raw = me.group(1), me.group(2), me.group(3), me.group(4)
            _parse_report_axiom_list(ax_raw, f"theorem_map {k_id}")
            _require(k_id not in parsed_thms, f"Duplicate theorem-map key {k_id!r} in AXIOMS_REPORT.txt")
            _require(
                d_kind == "theorem",
                f"AXIOMS_REPORT.txt mapped target {k_id} -> {d_name} has non-theorem kind {d_kind!r}",
            )
            parsed_thms[k_id] = (d_name, d_kind)
        _require(
            {k: v[0] for k, v in parsed_thms.items()} == tmap,
            "AXIOMS_REPORT.txt headline theorem map mismatch axioms_summary.json",
        )

        # F07: Parse EVERY curated public theorem line and cross-check count + exact axiom-profile histogram!
        cur_entry_re = re.compile(r"^  (OddFlatCircuitComplexity\.\S+)\s+:\s+(\[.*\])\s*$")
        cur_seen: set[str] = set()
        cur_hist: Counter[str] = Counter()
        for ln in rep_lines[cur_hdr_idx + 1 :]:
            if not ln.strip():
                continue
            mc = cur_entry_re.match(ln)
            _require(mc is not None, f"Malformed curated theorem line in AXIOMS_REPORT.txt: {ln!r}")
            assert mc is not None
            cname, ax_raw = mc.group(1), mc.group(2)
            _require(cname not in cur_seen, f"Duplicate curated theorem {cname!r} in AXIOMS_REPORT.txt")
            axs = _parse_report_axiom_list(ax_raw, f"curated theorem {cname}")
            cur_seen.add(cname)
            cur_hist[_canonical_axiom_profile_key(axs)] += 1
        _require(
            len(cur_seen) == cur_thms,
            f"AXIOMS_REPORT.txt curated theorem count {len(cur_seen)} != expected {cur_thms}",
        )
        _require(
            dict(cur_hist) == summary["theorem_axiom_profile"],
            f"AXIOMS_REPORT.txt curated theorem histogram {dict(cur_hist)} != theorem_axiom_profile {summary['theorem_axiom_profile']}",
        )
        axioms_summary_checked = True
    elif ax_json_path.is_file():
        summary = strict_json_loads(ax_json_path)
        _require(
            summary.get("forbidden_axioms_found") == 0,
            f"Forbidden axioms reported in lean/axioms_summary.json: {summary.get('forbidden_axioms_found')}",
        )
        axioms_summary_checked = True

    return {
        "lean_files_scanned": len(target_files),
        "axioms_summary_checked": axioms_summary_checked,
        "axioms_summary_sha256": axioms_summary_sha256,
        "axioms_report_sha256": axioms_report_sha256,
    }


# ---------------------------------------------------------------------------
# 3. Root Metadata, Per-Key DOI Binding, 4-Way Parity, & Strict Scalar CFF License (F09, F10)
# ---------------------------------------------------------------------------


def extract_all_dois(text: str) -> set[str]:
    """Extract all 10.NNNN/... DOIs from text, trimming trailing punctuation/delimiters."""
    cleaned: set[str] = set()
    for raw_m in GENERAL_DOI_RE.findall(text):
        d = raw_m.rstrip(".,;)]}>\"'`}")
        if d:
            cleaned.add(d)
    return cleaned


def validate_bib_key_doi_mapping(bib_text: str) -> set[str]:
    """Parse paper/refs.bib entries by key and enforce exact 11-key inventory & field-specific DOI roles (F10)."""
    entry_starts = list(re.finditer(r"(?m)^@\w+\s*\{\s*([^,\s]+)\s*,", bib_text))
    _require(len(entry_starts) > 0, "No BibTeX entries found in paper/refs.bib")
    seen_keys: set[str] = set()
    all_dois: set[str] = set()
    doi_field_re = re.compile(r'(?mi)^\s*doi\s*=\s*[\{"]([^\}"]+)[\}"]')
    note_field_re = re.compile(r'(?mi)^\s*note\s*=\s*[\{"]([^\}"]+)[\}"]')
    for idx, m in enumerate(entry_starts):
        key = m.group(1)
        _require(key not in seen_keys, f"Duplicate BibTeX key {key!r} in paper/refs.bib")
        seen_keys.add(key)
        end = entry_starts[idx + 1].start() if idx + 1 < len(entry_starts) else len(bib_text)
        body = bib_text[m.start() : end]
        entry_dois = extract_all_dois(body)
        _require(
            key in EXPECTED_BIB_ENTRY_ROLES,
            f"Unexpected BibTeX key {key!r} in paper/refs.bib",
        )
        exp_primary, exp_concept = EXPECTED_BIB_ENTRY_ROLES[key]
        m_doi = doi_field_re.search(body)
        _require(m_doi is not None, f"BibTeX key {key!r} missing doi field")
        assert m_doi is not None
        got_primary = m_doi.group(1).strip()
        _require(
            got_primary == exp_primary,
            f"BibTeX key {key!r} primary doi field mismatch: got {got_primary!r}, expected {exp_primary!r}",
        )
        if exp_concept is not None:
            m_note = note_field_re.search(body)
            _require(m_note is not None, f"BibTeX key {key!r} missing note field for concept DOI")
            assert m_note is not None
            note_dois = extract_all_dois(m_note.group(1))
            _require(
                note_dois == {exp_concept},
                f"BibTeX key {key!r} note concept DOI mismatch: got {sorted(note_dois)}, expected [{exp_concept!r}]",
            )
            _require(
                entry_dois == {exp_primary, exp_concept},
                f"BibTeX key {key!r} total DOI set mismatch: {sorted(entry_dois)}",
            )
        else:
            _require(
                entry_dois == {exp_primary},
                f"BibTeX key {key!r} DOI mismatch: got {sorted(entry_dois)}, expected [{exp_primary!r}]",
            )
        all_dois.update(entry_dois)
    _require(
        seen_keys == set(EXPECTED_BIB_ENTRY_ROLES.keys()),
        f"paper/refs.bib key inventory mismatch: got {sorted(seen_keys)}, expected {sorted(EXPECTED_BIB_ENTRY_ROLES.keys())}",
    )
    return all_dois


def validate_cff_scalar_license(cff_text: str) -> None:
    """Enforce strict canonical single-line top-level scalar `license: Apache-2.0` (F09, F10)."""
    lines = cff_text.splitlines()
    license_lines: list[tuple[int, str]] = []
    for idx, line in enumerate(lines):
        if re.match(r"^(?:license|\"license\"|'license')\s*:", line):
            license_lines.append((idx, line))
    _require(
        len(license_lines) == 1,
        f"CITATION.cff must contain exactly one top-level 'license:' key, found {len(license_lines)}",
    )
    idx0, lic_line = license_lines[0]
    _require(
        re.fullmatch(r'license:\s+(?:Apache-2\.0|"Apache-2\.0"|\'Apache-2\.0\')\s*', lic_line)
        is not None,
        f"CITATION.cff top-level license must be canonical single-line scalar 'Apache-2.0', got {lic_line!r}",
    )
    # F10: Reject both immediate AND blank-line-separated indented scalar continuations!
    for nxt in lines[idx0 + 1 :]:
        if not nxt.strip() or nxt.lstrip().startswith("#"):
            continue
        _require(
            not re.match(r"^\s+\S", nxt),
            f"CITATION.cff top-level license must not be followed by indented continuation/list: {nxt!r}",
        )
        break


def validate_cff_reference_roles(cff_text: str) -> None:
    """Enforce exact 11-entry CITATION.cff references with field-specific primary & concept DOIs (F10)."""
    m_refs = re.search(r"(?m)^references:\s*$", cff_text)
    _require(m_refs is not None, "CITATION.cff missing top-level references: block")
    assert m_refs is not None
    refs_body = cff_text[m_refs.end() :]
    m_next_top = re.search(r"(?m)^[A-Za-z0-9_-]+\s*:", refs_body)
    if m_next_top is not None:
        refs_body = refs_body[: m_next_top.start()]
    blocks = re.split(r"(?m)^  - ", refs_body)
    entries = [b for b in blocks[1:] if b.strip()]
    _require(
        len(entries) == len(EXPECTED_REFERENCE_ROLES),
        f"CITATION.cff reference count {len(entries)} != {len(EXPECTED_REFERENCE_ROLES)}",
    )
    matched_markers: set[str] = set()
    for ent in entries:
        m_pdoi = re.search(r"(?m)^\s+doi:\s*(\S+)\s*$", ent)
        _require(m_pdoi is not None, f"CITATION.cff reference entry missing doi field:\n{ent[:120]}")
        assert m_pdoi is not None
        got_pdoi = m_pdoi.group(1).strip().strip("\"'")
        c_vals = [
            mv.group(1).strip().strip("\"'")
            for mv in re.finditer(r"(?m)^\s+value:\s*(\S+)\s*$", ent)
        ]
        found = None
        for marker, exp_p, exp_c in EXPECTED_REFERENCE_ROLES:
            if marker in ent:
                found = (marker, exp_p, exp_c)
                break
        _require(found is not None, f"CITATION.cff reference entry does not match expected inventory:\n{ent[:120]}")
        assert found is not None
        marker, exp_p, exp_c = found
        _require(marker not in matched_markers, f"Duplicate CITATION.cff reference for {marker!r}")
        matched_markers.add(marker)
        _require(
            got_pdoi == exp_p,
            f"CITATION.cff reference {marker!r} primary doi mismatch: got {got_pdoi!r}, expected {exp_p!r}",
        )
        if exp_c is not None:
            _require(
                c_vals == [exp_c],
                f"CITATION.cff reference {marker!r} concept identifier mismatch: got {c_vals!r}, expected [{exp_c!r}]",
            )
        else:
            _require(
                c_vals == [],
                f"CITATION.cff reference {marker!r} unexpected identifier values: {c_vals!r}",
            )
    _require(
        len(matched_markers) == len(EXPECTED_REFERENCE_ROLES),
        "CITATION.cff reference role inventory incomplete",
    )


def validate_readme_roles_and_artifact_pins(
    rm_txt: str, *, check_artifact_pins: bool = True
) -> None:
    """Enforce README.md per-reference DOI roles, Markdown link destination parity, & artifact pins (F10/P1-09)."""
    # 1. Every Markdown DOI link [`DOI`](https://doi.org/DOI) MUST match display DOI == href target DOI!
    md_doi_link_re = re.compile(
        r"\[`?(10\.\d{4,9}/[A-Za-z0-9._;()/:+-]+?)`?\]\(https?://doi\.org/(10\.\d{4,9}/[A-Za-z0-9._;()/:+-]+?)\)"
    )
    doi_links = md_doi_link_re.findall(rm_txt)
    _require(len(doi_links) > 0, "README.md missing Markdown DOI links")
    for disp_doi, href_doi in doi_links:
        _require(
            disp_doi == href_doi,
            f"P1-09 README.md Markdown DOI link display/href mismatch: {disp_doi!r} != {href_doi!r}",
        )

    # 2. EVERY line mentioning both R-#28 version & concept DOIs (or R-#20) MUST place version before concept!
    r28_pair_lines = [
        ln for ln in rm_txt.splitlines() if CONTINUES_R28_DOI in ln and R28_CONCEPT_DOI in ln
    ]
    _require(
        len(r28_pair_lines) >= 2,
        "README.md must pair R-#28 version & concept DOIs in header and References",
    )
    for ln in r28_pair_lines:
        _require(
            re.search(
                r"10\.5281/zenodo\.25371940[^\n]*concept[^\n]*10\.5281/zenodo\.25371939",
                ln,
                re.IGNORECASE,
            )
            is not None,
            f"P1-09 README.md R-#28 version/concept DOI role inversion on line: {ln[:120]!r}",
        )
    r20_pair_lines = [
        ln for ln in rm_txt.splitlines() if R20_VERSION_DOI in ln and R20_CONCEPT_DOI in ln
    ]
    _require(len(r20_pair_lines) >= 1, "README.md must pair R-#20 version & concept DOIs")
    for ln in r20_pair_lines:
        _require(
            re.search(
                r"10\.5281/zenodo\.25179277[^\n]*concept[^\n]*10\.5281/zenodo\.25179276",
                ln,
                re.IGNORECASE,
            )
            is not None,
            f"P1-09 README.md R-#20 version/concept DOI role inversion on line: {ln[:120]!r}",
        )

    # 3. Parse `## Companion & Classical References` into individual sub-clauses (splitting `;` on classical line)
    #    and enforce EXACT 1-to-1 per-clause DOI sets so swapping Post/Rosenberg or any two refs fails closed!
    m_ref_sec = re.search(r"(?m)^## Companion & Classical References\s*$", rm_txt)
    _require(m_ref_sec is not None, "README.md missing '## Companion & Classical References' section")
    assert m_ref_sec is not None
    ref_sec = rm_txt[m_ref_sec.end() :]
    m_next_sec = re.search(r"(?m)^## ", ref_sec)
    if m_next_sec is not None:
        ref_sec = ref_sec[: m_next_sec.start()]

    ref_clauses: list[str] = []
    for ln in ref_sec.splitlines():
        st = ln.strip()
        if not st.startswith("- "):
            continue
        if ";" in st and ("Post" in st or "Rosenberg" in st or "Baker" in st):
            ref_clauses.extend(part.strip() for part in st.split(";") if part.strip())
        else:
            ref_clauses.append(st)

    for marker, exp_p, exp_c in EXPECTED_REFERENCE_ROLES:
        exp_set = {exp_p, exp_c} if exp_c is not None else {exp_p}
        hits = [cl for cl in ref_clauses if marker in cl]
        _require(
            len(hits) == 1,
            f"P1-09 README.md References section must contain exactly one clause for {marker!r}, found {len(hits)}",
        )
        clause = hits[0]
        got_set = extract_all_dois(clause)
        _require(
            got_set == exp_set,
            f"P1-09 README.md reference clause for {marker!r} DOI mismatch: got {sorted(got_set)}, expected {sorted(exp_set)}",
        )
        if exp_c is not None:
            _require(
                re.search(
                    re.escape(exp_p) + r"[^\n]*concept[^\n]*" + re.escape(exp_c),
                    clause,
                    re.IGNORECASE,
                )
                is not None,
                f"P1-09 README.md reference clause for {marker!r} inverted version/concept DOI roles",
            )

    if check_artifact_pins:
        expected_pins = (
            ("paper/odd_flat_circuit_complexity_v1_0.pdf", EXPECTED_PAPER_PDF_BYTES, EXPECTED_PAPER_PDF_SHA256),
            ("data/circuit_complexity_verification.json", EXPECTED_VERIFICATION_JSON_BYTES, EXPECTED_VERIFICATION_JSON_SHA256),
            ("lean/axioms_summary.json", EXPECTED_AXIOMS_SUMMARY_BYTES, EXPECTED_AXIOMS_SUMMARY_SHA256),
            ("lean/AXIOMS_REPORT.txt", EXPECTED_AXIOMS_REPORT_BYTES, EXPECTED_AXIOMS_REPORT_SHA256),
        )
        for art_name, art_bytes, art_sha in expected_pins:
            art_lines = [ln for ln in rm_txt.splitlines() if f"`{art_name}`" in ln and ln.strip().startswith("|")]
            _require(
                len(art_lines) == 1,
                f"README.md must contain exactly one pinned-artifact table row for `{art_name}`, found {len(art_lines)}",
            )
            row_ln = art_lines[0]
            fmt_bytes = f"{art_bytes:,}"
            _require(
                f"`{fmt_bytes}`" in row_ln and f"`{art_sha}`" in row_ln,
                f"README.md pinned artifact row for `{art_name}` mismatches expected bytes ({fmt_bytes}) or SHA-256 ({art_sha})",
            )


def verify_metadata(
    root: Path = ROOT,
    *,
    require_metadata: bool = False,
    check_readme_pins: bool = True,
) -> dict[str, Any]:
    """Verify static root files, per-key BibTeX DOI roles, 4-way DOI parity, and strict scalar CFF (F09, F10)."""
    for fn in STATIC_ROOT_FILES:
        fp = root / fn
        _require(fp.is_file(), f"Missing required root file: {fn}")
        raw = fp.read_bytes()
        _require(not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM in {fn}")
        _require(b"\r" not in raw, f"CR byte(s) in {fn}")

    lic_apache = (root / "LICENSE").read_text(encoding="utf-8")
    lic_cc = (root / "LICENSE-text").read_text(encoding="utf-8")
    _require("Apache License" in lic_apache and "Version 2.0" in lic_apache, "Invalid LICENSE")
    _require(
        "Creative Commons" in lic_cc and "Attribution 4.0 International" in lic_cc,
        "Invalid LICENSE-text",
    )

    gitattr = (root / ".gitattributes").read_text(encoding="utf-8")
    _require("eol=lf" in gitattr and "*.pdf binary" in gitattr, "Incomplete .gitattributes")

    bib_path = root / PAPER_BIB_REL
    _require(bib_path.is_file(), "Missing required paper/refs.bib")
    bib_txt = bib_path.read_text(encoding="utf-8")
    _require(SUPERSEDED_R21_V100_ID not in bib_txt, "Superseded R-#21 v1.0.0 DOI in paper/refs.bib")
    _require(PENDING_PLACEHOLDER_RE.search(bib_txt) is None, "Pending DOI placeholder in paper/refs.bib")
    bib_dois = validate_bib_key_doi_mapping(bib_txt)
    _require(
        bib_dois == extract_all_dois(bib_txt),
        "Unattributed DOI found outside BibTeX entries in paper/refs.bib",
    )
    _require(
        CONTINUES_R28_DOI in bib_dois and R28_CONCEPT_DOI in bib_dois,
        f"paper/refs.bib must include Release #28 DOIs {CONTINUES_R28_DOI} and {R28_CONCEPT_DOI}",
    )

    missing_staging: list[str] = []
    present_staging: list[str] = []
    for fn in STAGING_METADATA_FILES:
        fp = root / fn
        if not fp.is_file():
            missing_staging.append(fn)
        else:
            present_staging.append(fn)
            raw = fp.read_bytes()
            _require(not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM in {fn}")
            _require(b"\r" not in raw, f"CR byte(s) in {fn}")

    if require_metadata and missing_staging:
        raise RuntimeError(
            f"Missing required release metadata file(s) (--require-metadata): {missing_staging}"
        )

    doi_sets: dict[str, set[str]] = {"paper/refs.bib": bib_dois}

    if ".zenodo.json" in present_staging:
        zen_path = root / ".zenodo.json"
        zen_raw = zen_path.read_text(encoding="utf-8")
        zen = strict_json_loads(zen_path)
        _require(zen.get("upload_type") == "software", "Expected upload_type 'software' in .zenodo.json")
        _require(zen.get("version") == "1.0.0", "Expected version '1.0.0' in .zenodo.json")
        _require(zen.get("license") == "apache-2.0", "Expected license 'apache-2.0' in .zenodo.json")
        _require("Companion Release 29" in zen.get("title", ""), "Missing 'Companion Release 29' in .zenodo.json title")
        creators = zen.get("creators", [])
        _require(len(creators) == 1, "Expected 1 creator in .zenodo.json")
        _require(creators[0].get("name") == "Yang, Won Chul", "Creator name mismatch in .zenodo.json")
        _require(creators[0].get("orcid") == "0009-0004-6447-2688", "Creator ORCID mismatch in .zenodo.json")
        _require(creators[0].get("affiliation") == "Independent Researcher", "Creator affiliation mismatch")
        rels = zen.get("related_identifiers", [])
        _require(isinstance(rels, list) and len(rels) > 0, "Empty related_identifiers in .zenodo.json")
        rel_ids = [str(r.get("identifier", "")) for r in rels]
        _require(len(rel_ids) == len(set(rel_ids)), "Duplicate DOI in .zenodo.json related_identifiers")
        _require(
            any(
                r.get("identifier") == CONTINUES_R28_DOI and r.get("relation") == "continues"
                for r in rels
            ),
            f".zenodo.json related_identifiers must declare 'continues' on {CONTINUES_R28_DOI}",
        )
        _require(
            any(
                r.get("identifier") == R28_CONCEPT_DOI and r.get("relation") == "references"
                for r in rels
            ),
            f".zenodo.json related_identifiers must declare 'references' (not 'continues') on concept DOI {R28_CONCEPT_DOI}",
        )
        _require(
            re.search(
                r"10\.5281/zenodo\.25371940[^\n]*concept[^\n]*10\.5281/zenodo\.25371939",
                zen.get("description", ""),
                re.IGNORECASE,
            )
            is not None,
            ".zenodo.json description must distinguish version DOI 25371940 from concept DOI 25371939",
        )
        zen_all_dois = extract_all_dois(zen_raw)
        _require(
            zen_all_dois == set(rel_ids),
            f".zenodo.json inline DOIs differ from related_identifiers: {sorted(zen_all_dois ^ set(rel_ids))}",
        )
        _require(PENDING_PLACEHOLDER_RE.search(zen_raw) is None, "Pending DOI placeholder in .zenodo.json")
        _require(SUPERSEDED_R21_V100_ID not in zen_raw, "Superseded R-#21 v1.0.0 DOI in .zenodo.json")
        doi_sets[".zenodo.json"] = set(rel_ids)

    if "CITATION.cff" in present_staging:
        cff_txt = (root / "CITATION.cff").read_text(encoding="utf-8")
        validate_cff_scalar_license(cff_txt)
        validate_cff_reference_roles(cff_txt)
        for req_tok in (
            "cff-version: 1.2.0",
            "family-names: Yang",
            "given-names: Won Chul",
            "0009-0004-6447-2688",
            "https://github.com/ycmath/odd-flat-circuit-complexity",
            CONTINUES_R28_DOI,
        ):
            _require(req_tok in cff_txt, f"Missing {req_tok!r} in CITATION.cff")
        _require(PENDING_PLACEHOLDER_RE.search(cff_txt) is None, "Pending DOI placeholder in CITATION.cff")
        _require(SUPERSEDED_R21_V100_ID not in cff_txt, "Superseded R-#21 v1.0.0 DOI in CITATION.cff")
        doi_sets["CITATION.cff"] = extract_all_dois(cff_txt)

    if "README.md" in present_staging:
        rm_txt = (root / "README.md").read_text(encoding="utf-8")
        validate_markdown_tables("README.md", rm_txt)
        validate_readme_roles_and_artifact_pins(rm_txt, check_artifact_pins=check_readme_pins)
        for req_tok in (
            "Companion Release 29",
            "Apache-2.0",
            "CC BY 4.0",
            CONTINUES_R28_DOI,
        ):
            _require(req_tok in rm_txt, f"Missing {req_tok!r} in README.md")
        _require(PENDING_PLACEHOLDER_RE.search(rm_txt) is None, "Pending DOI placeholder in README.md")
        _require(SUPERSEDED_R21_V100_ID not in rm_txt, "Superseded R-#21 v1.0.0 DOI in README.md")
        doi_sets["README.md"] = extract_all_dois(rm_txt)

    for src_name, dset in doi_sets.items():
        if src_name == "paper/refs.bib":
            continue
        _require(
            dset == bib_dois,
            f"Cross-file DOI set mismatch between {src_name} ({sorted(dset)}) "
            f"and paper/refs.bib ({sorted(bib_dois)})",
        )
    if len(doi_sets) > 1 and R20_VERSION_DOI in bib_dois:
        _require(
            R20_CONCEPT_DOI in bib_dois,
            f"Release 20 concept DOI {R20_CONCEPT_DOI} must accompany {R20_VERSION_DOI}",
        )

    return {
        "static_root_files_verified": len(STATIC_ROOT_FILES),
        "staging_metadata_verified": present_staging,
        "staging_metadata_missing": missing_staging,
        "cross_file_dois_verified": len(bib_dois),
    }


# ---------------------------------------------------------------------------
# 4. Zero-Exemption Hygiene, Tracked-Cache Audit, & Comment/Hex-Aware PDF Scan (F14)
# ---------------------------------------------------------------------------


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
        elif b == 0x25:
            pos += 1
            while pos < n and pdf_bytes[pos] not in (0x0A, 0x0D):
                pos += 1
        else:
            break
    return pos


def check_pdf_bytes_determinism(pdf_raw: bytes, label: str) -> None:
    """Reject /CreationDate, /ModDate, and comment/hex-escaped /ID [...] tokens (F14)."""
    for m in RE_PDF_NAME_TOKEN.finditer(pdf_raw):
        name = _decode_pdf_name(m.group(1))
        if name in (b"CreationDate", b"ModDate"):
            raise RuntimeError(
                f"Non-deterministic PDF token /{name.decode('ascii')} in {label}"
            )
        if name == b"ID":
            nxt = _skip_pdf_ws_and_comments(pdf_raw, m.end())
            if nxt < len(pdf_raw) and pdf_raw[nxt : nxt + 1] == b"[":
                raise RuntimeError(f"Non-deterministic PDF trailer /ID [...] token in {label}")


def check_pdf_fonts(pdf_path: Path, *, require_embedded_fonts: bool = True) -> int:
    pdffonts_bin = shutil.which("pdffonts")
    _require(pdffonts_bin is not None, "pdffonts is required to inspect PDF fonts")
    assert pdffonts_bin is not None
    proc = subprocess.run(
        [pdffonts_bin, str(pdf_path)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    _require(proc.returncode == 0, f"pdffonts failed on {pdf_path.name}: {proc.stderr}")
    lines = [ln for ln in proc.stdout.splitlines()[2:] if ln.strip()]
    if require_embedded_fonts:
        _require(len(lines) > 0, f"pdffonts reported zero font entries for {pdf_path.name}")
    for ln in lines:
        _require("Type 3" not in ln, f"Type 3 bitmap font detected in {pdf_path.name}: {ln}")
        cols = ln.split()
        _require(
            len(cols) >= 6 and cols[-5] in ("yes", "no"),
            f"Unparseable pdffonts row: {ln}",
        )
        if require_embedded_fonts:
            _require(cols[-5] == "yes", f"Non-embedded font in {pdf_path.name}: {ln}")
    return len(lines)


def scan_pdf_file(
    pdf_path: Path,
    *,
    expected_sha256: str | None = None,
    expected_bytes: int | None = None,
    expected_pages: int | None = None,
    extra_denylist: Sequence[str] = (),
    require_embedded_fonts: bool = True,
    forbid_timestamps: bool = True,
) -> dict[str, Any]:
    """Scan a PDF's raw bytes (incl. F14 comment/hex /ID), text layer, metadata, fonts, and SHA-256."""
    _require(pdf_path.is_file(), f"Missing PDF file: {pdf_path.name}")
    pdf_raw = pdf_path.read_bytes()
    pdf_bytes = len(pdf_raw)
    _require(pdf_bytes > 0, f"Empty PDF file: {pdf_path.name}")
    pdf_sha256 = sha256_bytes(pdf_raw)

    if expected_bytes is not None:
        _require(
            pdf_bytes == expected_bytes,
            f"PDF byte count mismatch for {pdf_path.name}: {pdf_bytes} != {expected_bytes}",
        )

    if expected_sha256 is not None:
        _require(
            expected_sha256 != "PENDING_PDF_BUILD"
            and len(expected_sha256) == 64
            and all(c in "0123456789abcdef" for c in expected_sha256),
            f"EXPECTED_PAPER_PDF_SHA256 is unpinned or malformed: {expected_sha256!r}",
        )
        _require(
            pdf_sha256 == expected_sha256,
            f"PDF SHA-256 mismatch for {pdf_path.name}: {pdf_sha256} != {expected_sha256}",
        )

    if forbid_timestamps:
        check_pdf_bytes_determinism(pdf_raw, pdf_path.name)

    pdftotext_bin = shutil.which("pdftotext")
    _require(pdftotext_bin is not None, "pdftotext is required to scan PDF text layer")
    assert pdftotext_bin is not None
    proc_txt = subprocess.run(
        [pdftotext_bin, str(pdf_path), "-"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    _require(proc_txt.returncode == 0, f"pdftotext failed on {pdf_path.name}")
    pdf_txt = proc_txt.stdout
    _require(len(pdf_txt.strip()) > 0, f"Empty text layer extracted from {pdf_path.name}")
    scan_text_for_forbidden_tokens(
        f"{pdf_path.name} (pdftotext)", pdf_txt, extra_denylist=extra_denylist
    )

    pdfinfo_bin = shutil.which("pdfinfo")
    _require(pdfinfo_bin is not None, "pdfinfo is required to scan PDF metadata")
    assert pdfinfo_bin is not None
    proc_info = subprocess.run(
        [pdfinfo_bin, str(pdf_path)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    _require(proc_info.returncode == 0, f"pdfinfo failed on {pdf_path.name}")
    info_txt = proc_info.stdout
    _require(len(info_txt.strip()) > 0, f"Empty pdfinfo output for {pdf_path.name}")
    scan_text_for_forbidden_tokens(
        f"{pdf_path.name} (pdfinfo)", info_txt, extra_denylist=extra_denylist
    )
    m_pages = re.search(r"(?m)^Pages:\s+(\d+)\s*$", info_txt)
    pages_val = int(m_pages.group(1)) if m_pages is not None else None
    if expected_pages is not None:
        _require(
            pages_val == expected_pages,
            f"PDF page count mismatch for {pdf_path.name}: {pages_val} != {expected_pages}",
        )

    fonts_checked = check_pdf_fonts(pdf_path, require_embedded_fonts=require_embedded_fonts)
    return {
        "bytes": pdf_bytes,
        "pages": pages_val,
        "sha256": pdf_sha256,
        "text_chars": len(pdf_txt.strip()),
        "fonts_checked": fonts_checked,
        "pdfinfo_scanned": True,
        "sha256_matched": expected_sha256 is not None,
    }


def _git_tracked_files(root: Path) -> set[str]:
    git_dir = root / ".git"
    git_bin = shutil.which("git")
    if not git_dir.exists() or git_bin is None:
        return set()
    proc = subprocess.run(
        [git_bin, "-C", str(root), "ls-files"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    _require(proc.returncode == 0, f"git ls-files failed: {proc.stderr}")
    return {ln.strip() for ln in proc.stdout.splitlines() if ln.strip()}


def verify_hygiene(
    root: Path = ROOT,
    *,
    require_pdf: bool = False,
    extra_denylist: Sequence[str] = (),
    expected_pdf_sha256: str = EXPECTED_PAPER_PDF_SHA256,
) -> dict[str, Any]:
    """Run zero-exemption LF/BOM/vendor/path/GFM/AST scan and fail-closed PDF scan."""
    tracked = _git_tracked_files(root)
    for rel_trk in sorted(tracked):
        parts = Path(rel_trk).parts
        _require(".lake" not in parts, f"Forbidden .lake path tracked in git ls-files: {rel_trk}")
        for comp in parts[:-1]:
            _require(
                comp not in FORBIDDEN_CACHE_DIRS,
                f"Forbidden cache directory tracked in git ls-files: {rel_trk}",
            )

    text_files_scanned = 0
    md_files_scanned = 0
    py_files_audited = 0
    lean_dir_resolved = (root / "lean").resolve()

    for dirpath, dirnames, filenames in os.walk(root, onerror=_raise_walk_error):
        dp = Path(dirpath)
        kept_dirs: list[str] = []
        for d in sorted(dirnames):
            if d == ".git":
                continue
            if d == ".lake" and dp.resolve() == lean_dir_resolved:
                _require(
                    not any(t.startswith("lean/.lake/") for t in tracked),
                    "Forbidden lean/.lake entries tracked in git ls-files",
                )
                continue
            _require(
                d not in FORBIDDEN_CACHE_DIRS,
                f"Forbidden cache/build directory in repository tree: {(dp / d).relative_to(root).as_posix()}",
            )
            kept_dirs.append(d)
        dirnames[:] = kept_dirs

        for fn in sorted(filenames):
            fp = dp / fn
            rel = fp.relative_to(root).as_posix()
            fn_low = fn.lower()
            _require(
                fp.suffix.lower() not in FORBIDDEN_ARTIFACT_EXTS
                and not any(fn_low.endswith(suf) for suf in FORBIDDEN_ARTIFACT_SUFFIXES),
                f"Forbidden binary/bytecode/TeX/Lean build artifact: {rel}",
            )
            if fp.suffix.lower() in BINARY_SKIP_EXTS:
                continue

            raw = fp.read_bytes()
            _require(not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM detected in {rel}")
            _require(b"\r" not in raw, f"CR byte(s) detected in {rel}")
            try:
                txt = raw.decode("utf-8")
            except UnicodeDecodeError as exc:
                raise RuntimeError(f"Non-UTF-8 file in repository: {rel}") from exc

            scan_text_for_forbidden_tokens(rel, txt, extra_denylist=extra_denylist)
            if fp.suffix.lower() == ".md":
                validate_markdown_tables(rel, txt)
                md_files_scanned += 1
            if fp.suffix.lower() == ".py":
                allowed_loc: set[str] | None = None
                forbid_verif = False
                if fp.name == "verify_release29_gate.py":
                    forbid_verif = True
                elif fp.name == "test_release29_gate.py":
                    allowed_loc = {"verify_release29_gate"}
                    forbid_verif = True
                elif fp.name == "test_circuit_complexity.py":
                    allowed_loc = {"verify_circuit_complexity", "build_paper"}
                elif fp.parent.name in ("paper", "lean"):
                    forbid_verif = True
                check_python_ast_hygiene(
                    fp,
                    allowed_local=allowed_loc,
                    forbid_verifier_import=forbid_verif,
                    require_debug_guard=True,
                )
                py_files_audited += 1
            text_files_scanned += 1

    pdf_path = root / PAPER_PDF_REL
    pdf_present = pdf_path.is_file()
    if require_pdf:
        _require(pdf_present, f"Missing required {PAPER_PDF_REL.as_posix()} (--require-pdf)")

    pdf_report: dict[str, Any] | None = None
    if pdf_present:
        pdf_report = scan_pdf_file(
            pdf_path,
            expected_sha256=expected_pdf_sha256 if require_pdf else None,
            expected_bytes=EXPECTED_PAPER_PDF_BYTES if require_pdf else None,
            expected_pages=EXPECTED_PAPER_PDF_PAGES if require_pdf else None,
            extra_denylist=extra_denylist,
            require_embedded_fonts=True,
            forbid_timestamps=True,
        )

    return {
        "text_files_scanned": text_files_scanned,
        "md_files_scanned": md_files_scanned,
        "py_files_audited": py_files_audited,
        "exempted_files": 0,
        "extra_denylist_tokens": len(extra_denylist),
        "cr_bytes": 0,
        "utf8_bom_files": 0,
        "cache_dirs": 0,
        "vendor_clean": True,
        "host_paths_clean": True,
        "paper_pdf_present": pdf_present,
        "paper_pdf_report": pdf_report,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Independent release gate for Companion Release 29 (odd-flat-circuit-complexity)."
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=ROOT,
        help="Repository root directory to audit (pinned ledger SHA-256 remains enforced).",
    )
    parser.add_argument(
        "--require-pdf",
        action="store_true",
        help="Fail closed if paper/odd_flat_circuit_complexity_v1_0.pdf is missing or EXPECTED_PAPER_PDF_SHA256 is unpinned/mismatched.",
    )
    parser.add_argument(
        "--require-metadata",
        action="store_true",
        help="Fail closed if .zenodo.json, CITATION.cff, or README.md is missing.",
    )
    parser.add_argument(
        "--allow-missing-metadata",
        action="store_true",
        help="Explicit pre-staging flag allowing missing .zenodo.json/CITATION.cff/README.md.",
    )
    parser.add_argument(
        "--require-lean",
        action="store_true",
        help="Fail closed unless root, all 11 submodules, empty lake-manifest, and full schema-2.0 axiom audit pass.",
    )
    parser.add_argument(
        "--skip-replay",
        action="store_true",
        help="Skip live subprocess replay of src/verify_circuit_complexity.py.",
    )
    parser.add_argument(
        "--denylist-file",
        type=Path,
        default=None,
        help="Optional external file (strictly outside repo root) of newline-separated substrings to reject.",
    )
    args = parser.parse_args(argv)

    if args.require_metadata and args.allow_missing_metadata:
        raise ValueError("--require-metadata cannot be combined with --allow-missing-metadata")

    target_root = args.root.expanduser().resolve(strict=True)
    extra_denylist: tuple[str, ...] = ()
    if args.denylist_file is not None:
        extra_denylist = load_denylist_file(args.denylist_file, repo_root=target_root)

    t0 = time.perf_counter()
    try:
        # F11: enforce_pinned_sha=True unconditionally on all public CLI invocations.
        json_res = verify_verification_json(target_root, enforce_pinned_sha=True)
        replay_res = {"skipped": True} if args.skip_replay else verify_live_replay(target_root)
        lean_res = verify_lean_sources(target_root, require_lean=args.require_lean)
        meta_res = verify_metadata(target_root, require_metadata=args.require_metadata)
        hyg_res = verify_hygiene(
            target_root,
            require_pdf=args.require_pdf,
            extra_denylist=extra_denylist,
        )
    except Exception as exc:
        if extra_denylist:
            # F12: Sanitize ALL propagated exceptions at the CLI boundary so no denylist token can ever leak.
            safe_msg = _sanitize_for_denylist(str(exc), extra_denylist)
            print(f"ERROR ({exc.__class__.__name__}): {safe_msg}", file=sys.stderr)
            return 1
        raise

    summary = {
        "release": "odd-flat-circuit-complexity",
        "companion_release": 29,
        "version": "1.0.0",
        "status": "PASS",
        "verification_json": json_res,
        "replay": replay_res,
        "lean": lean_res,
        "metadata": meta_res,
        "hygiene": hyg_res,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
    }
    out_json = json.dumps(summary, indent=2)
    if extra_denylist:
        out_json = _sanitize_for_denylist(out_json, extra_denylist)
    print(out_json)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
