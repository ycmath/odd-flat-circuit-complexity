#!/usr/bin/env python3
"""Exhaustive kernel axiom and soundness audit for OddFlatCircuitComplexity.

Feeds a Lean 4 meta-script directly to `lake env lean --stdin` (never writing
any temporary file inside the repository), audits EVERY package-origin constant
(including private and compiler-generated declarations) under the ceiling
`{propext, Quot.sound}`, checks zero `sorryAx`, `Classical.choice`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `opaque`, custom `axiom`,
`extern`, `implemented_by`, and zero logically reachable `partial` definitions
from the curated public declarations or `theorem_map`, enforces per-entry
originating module and declaration kind (`L05`) for every entry in
`theorem_map` and `supporting_invariants` (with uniqueness and disjointness
checks), scans all 12 `.lean` sources for zero `set_option` directives (`F07`),
and reports all three declaration populations (`total_package_decls`,
`non_internal_decls`, `curated_public_decls`).

Supports portable `--check` parity (comparing `lean_version` and `lean_commit`
independently of `lean_platform`, while enforcing exact LF bytes with zero CR
normalization when the platform matches or under `--strict-bytes`).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

if not __debug__:
    raise RuntimeError("check_axioms.py must be executed without -O optimization")

ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound"})
FORBIDDEN_AXIOMS = frozenset(
    {"sorryAx", "Classical.choice", "Lean.ofReduceBool", "Lean.trustCompiler"}
)

ROOT_MODULE = "OddFlatCircuitComplexity"
MODULES = [
    "OddFlatCircuitComplexity.Carrier",
    "OddFlatCircuitComplexity.Cells",
    "OddFlatCircuitComplexity.DagCore",
    "OddFlatCircuitComplexity.TargetPruning",
    "OddFlatCircuitComplexity.UnrestrictedLower",
    "OddFlatCircuitComplexity.UnrestrictedUpper",
    "OddFlatCircuitComplexity.LeafPLower",
    "OddFlatCircuitComplexity.LeafPUpper",
    "OddFlatCircuitComplexity.ConstantsAndRank",
    "OddFlatCircuitComplexity.LeafPExact",
    "OddFlatCircuitComplexity.RankAndDepth",
]

# L05: Per-entry (qualified_name, expected_originating_module, expected_kind).
THEOREM_MAP_SPEC: dict[str, tuple[str, str, str]] = {
    "B0_no_exact_dag_all_neut": (
        "OddFlatCircuitComplexity.no_exact_dag_all_neut",
        "OddFlatCircuitComplexity.DagCore",
        "theorem",
    ),
    "LemI1_target_pruning": (
        "OddFlatCircuitComplexity.lemma_I1_target_pruning",
        "OddFlatCircuitComplexity.TargetPruning",
        "theorem",
    ),
    "LemI1_target_pruning_strict": (
        "OddFlatCircuitComplexity.lemma_I1_target_pruning_strict_of_not_pruned",
        "OddFlatCircuitComplexity.TargetPruning",
        "theorem",
    ),
    "LemI2_top_gate_accounting": (
        "OddFlatCircuitComplexity.lemma_I2_top_gate_accounting",
        "OddFlatCircuitComplexity.TargetPruning",
        "theorem",
    ),
    "LemI2_excess_zero_iff": (
        "OddFlatCircuitComplexity.lemma_I2_excess_zero_iff",
        "OddFlatCircuitComplexity.TargetPruning",
        "theorem",
    ),
    "LemI3_block_contrib": (
        "OddFlatCircuitComplexity.lemma_I3_block_contrib",
        "OddFlatCircuitComplexity.UnrestrictedLower",
        "theorem",
    ),
    "LemI4_neutral_contrib": (
        "OddFlatCircuitComplexity.lemma_I4_neutral_contrib",
        "OddFlatCircuitComplexity.UnrestrictedLower",
        "theorem",
    ),
    "LemI5_cross_bucket_ge_one": (
        "OddFlatCircuitComplexity.lemma_I5_cross_bucket_ge_one",
        "OddFlatCircuitComplexity.TargetPruning",
        "theorem",
    ),
    "LemI5_cross_joins_ge": (
        "OddFlatCircuitComplexity.lemma_I5_cross_joins_ge",
        "OddFlatCircuitComplexity.TargetPruning",
        "theorem",
    ),
    "LemI6_last_join_h0": (
        "OddFlatCircuitComplexity.lemma_I6_last_join_h0",
        "OddFlatCircuitComplexity.UnrestrictedLower",
        "theorem",
    ),
    "LemI6_first_internal_join_b2_h0": (
        "OddFlatCircuitComplexity.lemma_I6_first_internal_join_b2_h0",
        "OddFlatCircuitComplexity.UnrestrictedLower",
        "theorem",
    ),
    "LemI6_b2_h0_lower": (
        "OddFlatCircuitComplexity.lemma_I6_b2_h0_lower",
        "OddFlatCircuitComplexity.UnrestrictedLower",
        "theorem",
    ),
    "LemI6_b1_lower": (
        "OddFlatCircuitComplexity.lemma_I6_b1_lower",
        "OddFlatCircuitComplexity.UnrestrictedLower",
        "theorem",
    ),
    "ThmI_lower_pin": (
        "OddFlatCircuitComplexity.theorem_I_lower_pin",
        "OddFlatCircuitComplexity.UnrestrictedLower",
        "theorem",
    ),
    "ThmI_lower": (
        "OddFlatCircuitComplexity.theorem_I_lower",
        "OddFlatCircuitComplexity.UnrestrictedLower",
        "theorem",
    ),
    "ThmI_upper_b1": (
        "OddFlatCircuitComplexity.theorem_I_upper_b1",
        "OddFlatCircuitComplexity.UnrestrictedUpper",
        "theorem",
    ),
    "ThmI_upper_mixed": (
        "OddFlatCircuitComplexity.theorem_I_upper_mixed",
        "OddFlatCircuitComplexity.UnrestrictedUpper",
        "theorem",
    ),
    "ThmI_upper_even_b_ge3": (
        "OddFlatCircuitComplexity.theorem_I_upper_even_b_ge3",
        "OddFlatCircuitComplexity.UnrestrictedUpper",
        "theorem",
    ),
    "ThmI_exact_unrestricted": (
        "OddFlatCircuitComplexity.theorem_I_exact_unrestricted",
        "OddFlatCircuitComplexity.UnrestrictedUpper",
        "theorem",
    ),
    "LemJ1_block_contrib_leafP": (
        "OddFlatCircuitComplexity.lemma_J1_block_contrib_leafP",
        "OddFlatCircuitComplexity.LeafPLower",
        "theorem",
    ),
    "LemJ2_eBSign_pos": (
        "OddFlatCircuitComplexity.lemma_J2_eBSign_pos",
        "OddFlatCircuitComplexity.LeafPLower",
        "theorem",
    ),
    "LemJ2_b1_neutral_leafP": (
        "OddFlatCircuitComplexity.lemma_J2_b1_neutral_leafP",
        "OddFlatCircuitComplexity.LeafPLower",
        "theorem",
    ),
    "ThmJ_b1_lower_pin": (
        "OddFlatCircuitComplexity.theorem_J_b1_lower_pin",
        "OddFlatCircuitComplexity.LeafPLower",
        "theorem",
    ),
    "LemJ3_four_oriented_cross": (
        "OddFlatCircuitComplexity.lemma_J3_four_oriented_cross",
        "OddFlatCircuitComplexity.LeafPLower",
        "theorem",
    ),
    "LemJ3_b2_h0_lower": (
        "OddFlatCircuitComplexity.lemma_J3_b2_h0_lower",
        "OddFlatCircuitComplexity.LeafPLower",
        "theorem",
    ),
    "ThmJ_b2_h_ge1_lower": (
        "OddFlatCircuitComplexity.theorem_J_b2_h_ge1_lower",
        "OddFlatCircuitComplexity.LeafPLower",
        "theorem",
    ),
    "ThmJ_b_ge3_h0_lower": (
        "OddFlatCircuitComplexity.theorem_J_b_ge3_h0_lower",
        "OddFlatCircuitComplexity.LeafPLower",
        "theorem",
    ),
    "ThmJ_b_ge3_h_ge1_lower": (
        "OddFlatCircuitComplexity.theorem_J_b_ge3_h_ge1_lower",
        "OddFlatCircuitComplexity.LeafPLower",
        "theorem",
    ),
    "ThmJ_upper_b1": (
        "OddFlatCircuitComplexity.theorem_J_upper_b1",
        "OddFlatCircuitComplexity.LeafPUpper",
        "theorem",
    ),
    "ThmJ_upper_b2_h0": (
        "OddFlatCircuitComplexity.theorem_J_upper_b2_h0",
        "OddFlatCircuitComplexity.LeafPUpper",
        "theorem",
    ),
    "ThmJ_upper_b2_h_ge1_and_N1": (
        "OddFlatCircuitComplexity.theorem_J_upper_b2_h_ge1_and_N1",
        "OddFlatCircuitComplexity.LeafPUpper",
        "theorem",
    ),
    "ThmJ_upper_b_ge3_and_N1": (
        "OddFlatCircuitComplexity.theorem_J_upper_b_ge3_and_N1",
        "OddFlatCircuitComplexity.LeafPUpper",
        "theorem",
    ),
    "ThmJ1_b1_exact": (
        "OddFlatCircuitComplexity.theorem_J_b1_exact",
        "OddFlatCircuitComplexity.LeafPUpper",
        "theorem",
    ),
    "ThmJ2_b2_h0_exact": (
        "OddFlatCircuitComplexity.theorem_J_b2_h0_exact",
        "OddFlatCircuitComplexity.LeafPUpper",
        "theorem",
    ),
    "ThmJ3_b2_h_ge1_bounds": (
        "OddFlatCircuitComplexity.theorem_J_b2_h_ge1_bounds",
        "OddFlatCircuitComplexity.LeafPUpper",
        "theorem",
    ),
    "ThmJ4_b_ge3_h0_bounds": (
        "OddFlatCircuitComplexity.theorem_J_b_ge3_h0_bounds",
        "OddFlatCircuitComplexity.LeafPUpper",
        "theorem",
    ),
    "ThmJ5_b_ge3_h_ge1_bounds": (
        "OddFlatCircuitComplexity.theorem_J_b_ge3_h_ge1_bounds",
        "OddFlatCircuitComplexity.LeafPUpper",
        "theorem",
    ),
    "ThmK1_ambient_rank_monotonicity": (
        "OddFlatCircuitComplexity.theorem_K1_ambient_rank_monotonicity",
        "OddFlatCircuitComplexity.ConstantsAndRank",
        "theorem",
    ),
    "ThmK1_unrestricted_rank_indep": (
        "OddFlatCircuitComplexity.theorem_K1_unrestricted_rank_indep",
        "OddFlatCircuitComplexity.ConstantsAndRank",
        "theorem",
    ),
    "ThmK1_leafP_rank_indep_b1": (
        "OddFlatCircuitComplexity.theorem_K1_leafP_rank_indep_b1",
        "OddFlatCircuitComplexity.ConstantsAndRank",
        "theorem",
    ),
    "ThmK1_leafP_rank_indep_b2_h0": (
        "OddFlatCircuitComplexity.theorem_K1_leafP_rank_indep_b2_h0",
        "OddFlatCircuitComplexity.ConstantsAndRank",
        "theorem",
    ),
    "ThmK2_elimBotTop_of_nonconst": (
        "OddFlatCircuitComplexity.elimBotTop_of_nonconst",
        "OddFlatCircuitComplexity.ConstantsAndRank",
        "theorem",
    ),
    "ThmK2_const_bot_top_elim": (
        "OddFlatCircuitComplexity.theorem_K2_const_bot_top_elim",
        "OddFlatCircuitComplexity.ConstantsAndRank",
        "theorem",
    ),
    "ThmK2_threshold_iff": (
        "OddFlatCircuitComplexity.theorem_K2_threshold_iff",
        "OddFlatCircuitComplexity.ConstantsAndRank",
        "theorem",
    ),
    "ThmK3_elimBotTopDagExt": (
        "OddFlatCircuitComplexity.elimBotTopDagExt",
        "OddFlatCircuitComplexity.ConstantsAndRank",
        "theorem",
    ),
    "ThmK3_const_e_invariance_unrestricted": (
        "OddFlatCircuitComplexity.theorem_K3_const_e_invariance_unrestricted",
        "OddFlatCircuitComplexity.ConstantsAndRank",
        "theorem",
    ),
    "ThmK3_const_e_invariance_leafP_b1": (
        "OddFlatCircuitComplexity.theorem_K3_const_e_invariance_leafP_b1",
        "OddFlatCircuitComplexity.ConstantsAndRank",
        "theorem",
    ),
    "ThmK3_leafP_const_e_b2_h0_separation": (
        "OddFlatCircuitComplexity.theorem_K3_leafP_const_e_b2_h0_separation",
        "OddFlatCircuitComplexity.ConstantsAndRank",
        "theorem",
    ),
    # Round 2: Exact leaf-P closure (LeafPExact)
    "LemA_joint_signed_block_connectivity": (
        "OddFlatCircuitComplexity.lemma_A_joint_signed_block_connectivity",
        "OddFlatCircuitComplexity.LeafPExact",
        "theorem",
    ),
    "LemB_isolated_last_join": (
        "OddFlatCircuitComplexity.lemma_B_isolated_last_join",
        "OddFlatCircuitComplexity.LeafPExact",
        "theorem",
    ),
    "LemB_isolated_penultimate_join": (
        "OddFlatCircuitComplexity.lemma_B_isolated_penultimate_join",
        "OddFlatCircuitComplexity.LeafPExact",
        "theorem",
    ),
    "ThmC_leafP_mixed_lower_pin": (
        "OddFlatCircuitComplexity.theorem_C_leafP_mixed_lower_pin",
        "OddFlatCircuitComplexity.LeafPExact",
        "theorem",
    ),
    "ThmC_leafP_mixed_lower": (
        "OddFlatCircuitComplexity.theorem_C_leafP_mixed_lower",
        "OddFlatCircuitComplexity.LeafPExact",
        "theorem",
    ),
    "ThmD_leafP_even_b_ge3_lower_pin": (
        "OddFlatCircuitComplexity.theorem_D_leafP_even_b_ge3_lower_pin",
        "OddFlatCircuitComplexity.LeafPExact",
        "theorem",
    ),
    "ThmD_leafP_even_b_ge3_lower": (
        "OddFlatCircuitComplexity.theorem_D_leafP_even_b_ge3_lower",
        "OddFlatCircuitComplexity.LeafPExact",
        "theorem",
    ),
    "ConsC1_leafP_b_ge3_exact_upper": (
        "OddFlatCircuitComplexity.theorem_C1_leafP_b_ge3_exact_upper",
        "OddFlatCircuitComplexity.LeafPExact",
        "theorem",
    ),
    "ConsC2_leafP_b2_mixed_upper": (
        "OddFlatCircuitComplexity.theorem_C2_leafP_b2_mixed_upper",
        "OddFlatCircuitComplexity.LeafPExact",
        "theorem",
    ),
    "ThmE_leafP_b2_mixed_lower_pin": (
        "OddFlatCircuitComplexity.theorem_E_leafP_b2_mixed_lower_pin",
        "OddFlatCircuitComplexity.LeafPExact",
        "theorem",
    ),
    "ThmE_leafP_b2_mixed_lower": (
        "OddFlatCircuitComplexity.theorem_E_leafP_b2_mixed_lower",
        "OddFlatCircuitComplexity.LeafPExact",
        "theorem",
    ),
    "ThmJ_complete_exact_leafP": (
        "OddFlatCircuitComplexity.theorem_J_complete_exact_leafP",
        "OddFlatCircuitComplexity.LeafPExact",
        "theorem",
    ),
    # Round 2: Constant-e exact, ambient-rank universality, and log-depth optimality (RankAndDepth)
    "ConsC3_leafP_const_e_upper": (
        "OddFlatCircuitComplexity.theorem_C3_leafP_const_e_upper",
        "OddFlatCircuitComplexity.RankAndDepth",
        "theorem",
    ),
    "ThmF_leafP_const_e_exact": (
        "OddFlatCircuitComplexity.theorem_F_leafP_const_e_exact",
        "OddFlatCircuitComplexity.RankAndDepth",
        "theorem",
    ),
    "ThmG_rank_lift_of_join_count": (
        "OddFlatCircuitComplexity.theorem_G_rank_lift_of_join_count",
        "OddFlatCircuitComplexity.RankAndDepth",
        "theorem",
    ),
    "ThmG_optimal_leafP_rank_universal": (
        "OddFlatCircuitComplexity.theorem_G_optimal_leafP_rank_universal",
        "OddFlatCircuitComplexity.RankAndDepth",
        "theorem",
    ),
    "ThmG_leafP_rank_indep_all": (
        "OddFlatCircuitComplexity.theorem_G_leafP_rank_indep_all",
        "OddFlatCircuitComplexity.RankAndDepth",
        "theorem",
    ),
    "ThmG_optimal_isTargetPruned_unrestricted": (
        "OddFlatCircuitComplexity.isTargetPruned_of_optimal_unrestricted",
        "OddFlatCircuitComplexity.RankAndDepth",
        "theorem",
    ),
    "ThmG_optimal_isTargetPruned_leafP": (
        "OddFlatCircuitComplexity.isTargetPruned_of_optimal_leafP",
        "OddFlatCircuitComplexity.RankAndDepth",
        "theorem",
    ),
    "ThmH_optimal_depth_lower_unrestricted": (
        "OddFlatCircuitComplexity.theorem_H_optimal_depth_lower_unrestricted",
        "OddFlatCircuitComplexity.RankAndDepth",
        "theorem",
    ),
    "ThmH_optimal_depth_lower_leafP": (
        "OddFlatCircuitComplexity.theorem_H_optimal_depth_lower_leafP",
        "OddFlatCircuitComplexity.RankAndDepth",
        "theorem",
    ),
    "ThmH_unrestricted_c_opt_ge_one": (
        "OddFlatCircuitComplexity.theorem_H_unrestricted_c_opt_ge_one",
        "OddFlatCircuitComplexity.RankAndDepth",
        "theorem",
    ),
    "ThmH_optimal_size_log_depth": (
        "OddFlatCircuitComplexity.theorem_H_optimal_size_log_depth",
        "OddFlatCircuitComplexity.RankAndDepth",
        "theorem",
    ),
    "ThmH_leafP_b_ge3": (
        "OddFlatCircuitComplexity.theorem_H_leafP_b_ge3",
        "OddFlatCircuitComplexity.RankAndDepth",
        "theorem",
    ),
    "ThmH_leafP_optimal_size_log_depth": (
        "OddFlatCircuitComplexity.theorem_H_leafP_optimal_size_log_depth",
        "OddFlatCircuitComplexity.RankAndDepth",
        "theorem",
    ),
}

SUPPORTING_INVARIANTS_SPEC: dict[str, tuple[str, str, str]] = {
    "Carrier_Mk": (
        "OddFlatCircuitComplexity.Mk",
        "OddFlatCircuitComplexity.Carrier",
        "inductive",
    ),
    "Cells_Cell": (
        "OddFlatCircuitComplexity.Cell",
        "OddFlatCircuitComplexity.Cells",
        "inductive",
    ),
    "DagCore_Dag": (
        "OddFlatCircuitComplexity.Dag",
        "OddFlatCircuitComplexity.DagCore",
        "inductive",
    ),
    "DagCore_IsLeafP": (
        "OddFlatCircuitComplexity.Dag.IsLeafP",
        "OddFlatCircuitComplexity.DagCore",
        "def",
    ),
    "DagCore_IsExactGuardDag": (
        "OddFlatCircuitComplexity.IsExactGuardDag",
        "OddFlatCircuitComplexity.DagCore",
        "def",
    ),
    "DagCore_IsExactGuardDagPin": (
        "OddFlatCircuitComplexity.IsExactGuardDagPin",
        "OddFlatCircuitComplexity.DagCore",
        "def",
    ),
    "DagCore_compileDag": (
        "OddFlatCircuitComplexity.compileDag",
        "OddFlatCircuitComplexity.DagCore",
        "def",
    ),
    "TargetPruning_dIntDag": (
        "OddFlatCircuitComplexity.dIntDag",
        "OddFlatCircuitComplexity.TargetPruning",
        "def",
    ),
    "TargetPruning_eBDag": (
        "OddFlatCircuitComplexity.eBDag",
        "OddFlatCircuitComplexity.TargetPruning",
        "def",
    ),
    "TargetPruning_crossDag": (
        "OddFlatCircuitComplexity.crossDag",
        "OddFlatCircuitComplexity.TargetPruning",
        "def",
    ),
    "TargetPruning_aClsDag": (
        "OddFlatCircuitComplexity.aClsDag",
        "OddFlatCircuitComplexity.TargetPruning",
        "def",
    ),
    "TargetPruning_aBDag": (
        "OddFlatCircuitComplexity.aBDag",
        "OddFlatCircuitComplexity.TargetPruning",
        "def",
    ),
    "Unrestricted_exactSize": (
        "OddFlatCircuitComplexity.exactUnrestrictedDagSize",
        "OddFlatCircuitComplexity.UnrestrictedLower",
        "def",
    ),
    "UnrestrictedLower_blockComponentCount": (
        "OddFlatCircuitComplexity.blockComponentCount",
        "OddFlatCircuitComplexity.UnrestrictedLower",
        "def",
    ),
    "UnrestrictedLower_neutralSignedUF": (
        "OddFlatCircuitComplexity.neutralSignedUF",
        "OddFlatCircuitComplexity.UnrestrictedLower",
        "def",
    ),
    "UnrestrictedLower_neutralTreeComponentCount": (
        "OddFlatCircuitComplexity.neutralTreeComponentCount",
        "OddFlatCircuitComplexity.UnrestrictedLower",
        "def",
    ),
    "LeafP_exactB1Size": (
        "OddFlatCircuitComplexity.exactLeafPB1Size",
        "OddFlatCircuitComplexity.LeafPLower",
        "def",
    ),
    "LeafP_exactB2H0Size": (
        "OddFlatCircuitComplexity.exactLeafPB2H0Size",
        "OddFlatCircuitComplexity.LeafPLower",
        "def",
    ),
    "LeafP_eBSignDag": (
        "OddFlatCircuitComplexity.eBSignDag",
        "OddFlatCircuitComplexity.LeafPLower",
        "def",
    ),
    "LeafP_crossOrientDag": (
        "OddFlatCircuitComplexity.crossOrientDag",
        "OddFlatCircuitComplexity.LeafPLower",
        "def",
    ),
    "Constants_DagConst": (
        "OddFlatCircuitComplexity.DagConst",
        "OddFlatCircuitComplexity.ConstantsAndRank",
        "inductive",
    ),
    "Constants_IsExactGuardDagConst": (
        "OddFlatCircuitComplexity.IsExactGuardDagConst",
        "OddFlatCircuitComplexity.ConstantsAndRank",
        "def",
    ),
    "Constants_DagExt": (
        "OddFlatCircuitComplexity.DagExt",
        "OddFlatCircuitComplexity.ConstantsAndRank",
        "inductive",
    ),
    "Constants_DagExt_EOnly": (
        "OddFlatCircuitComplexity.DagExt.EOnly",
        "OddFlatCircuitComplexity.ConstantsAndRank",
        "def",
    ),
    "Constants_IsExactGuardDagExt": (
        "OddFlatCircuitComplexity.IsExactGuardDagExt",
        "OddFlatCircuitComplexity.ConstantsAndRank",
        "def",
    ),
    "Constants_buildK3SepDag": (
        "OddFlatCircuitComplexity.buildK3SepDag",
        "OddFlatCircuitComplexity.ConstantsAndRank",
        "def",
    ),
    "LeafPExact_exactLeafPDagSize": (
        "OddFlatCircuitComplexity.exactLeafPDagSize",
        "OddFlatCircuitComplexity.LeafPExact",
        "def",
    ),
    "LeafPExact_buildC1Gates": (
        "OddFlatCircuitComplexity.buildC1Gates",
        "OddFlatCircuitComplexity.LeafPExact",
        "def",
    ),
    "LeafPExact_buildC2Gates": (
        "OddFlatCircuitComplexity.buildC2Gates",
        "OddFlatCircuitComplexity.LeafPExact",
        "def",
    ),
    "RankAndDepth_exactLeafPEConstSize": (
        "OddFlatCircuitComplexity.exactLeafPEConstSize",
        "OddFlatCircuitComplexity.RankAndDepth",
        "def",
    ),
    "RankAndDepth_buildC3Dag": (
        "OddFlatCircuitComplexity.buildC3Dag",
        "OddFlatCircuitComplexity.RankAndDepth",
        "def",
    ),
    "RankAndDepth_dagDepth": (
        "OddFlatCircuitComplexity.dagDepth",
        "OddFlatCircuitComplexity.RankAndDepth",
        "def",
    ),
    "RankAndDepth_ceilLog2": (
        "OddFlatCircuitComplexity.ceilLog2",
        "OddFlatCircuitComplexity.RankAndDepth",
        "def",
    ),
    "RankAndDepth_pushMeetWKraft": (
        "OddFlatCircuitComplexity.pushMeetWKraft",
        "OddFlatCircuitComplexity.RankAndDepth",
        "def",
    ),
    "RankAndDepth_buildParallelMixedGates": (
        "OddFlatCircuitComplexity.buildParallelMixedGates",
        "OddFlatCircuitComplexity.RankAndDepth",
        "def",
    ),
    "RankAndDepth_buildParallelLeafPC1Gates": (
        "OddFlatCircuitComplexity.buildParallelLeafPC1Gates",
        "OddFlatCircuitComplexity.RankAndDepth",
        "def",
    ),
}

THEOREM_MAP: dict[str, str] = {k: v[0] for k, v in THEOREM_MAP_SPEC.items()}
SUPPORTING_INVARIANTS: dict[str, str] = {
    k: v[0] for k, v in SUPPORTING_INVARIANTS_SPEC.items()
}

LEAN_INSPECTOR = r"""import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import OddFlatCircuitComplexity

open Lean

private def isTargetModule (m : Name) : Bool :=
  match m.components with
  | `OddFlatCircuitComplexity :: _ => true
  | _ => false

private def isGeneratedHelper (n : Name) : Bool :=
  match n with
  | .str _ s =>
      s.startsWith "_cstage" || s.startsWith "_rarg" || s.startsWith "match_" ||
      s.startsWith "proof_" || s.startsWith "eq_" || s.endsWith ".match_1"
  | _ => false

private def kindStr : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quot"

private def isPartialInfo : ConstantInfo → Bool
  | .defnInfo d => d.safety == .partial
  | _ => false

private def b01 (b : Bool) : String := if b then "1" else "0"

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let modNames := env.header.moduleNames
  let mut rows : Array (String × String × String × String × String × String × String × String × String × String) := #[]
  let mut pkgNames : Std.HashSet Name := {}
  let mut roots : Array Name := #[]
  for (name, cinfo) in env.constants.map₁.toList do
    let some midx := env.getModuleIdxFor? name | continue
    let mname := modNames[midx.toNat]!
    if !isTargetModule mname then continue
    pkgNames := pkgNames.insert name
    let isPart := isPartialInfo cinfo
    let isPriv := isPrivateName name
    let isInt := name.isInternal
    let isCur := (!isPriv) && (!isInt) && (!isGeneratedHelper name)
    if isCur then roots := roots.push name
    let isUns := cinfo.isUnsafe
    let isExt := Lean.isExtern env name
    let isImp := (Lean.Compiler.getImplementedBy? env name).isSome
    let raw ← Lean.collectAxioms name
    let axs := raw.toList.map (·.toString) |>.mergeSort (· < ·)
    let joined := String.intercalate "," axs
    rows := rows.push (mname.toString, kindStr cinfo, name.toString,
      b01 isPriv, b01 isInt, b01 isCur, b01 isUns, b01 isPart, b01 (isExt || isImp),
      s!"{b01 isExt}:{b01 isImp}:{joined}")
  let mappedRoots : List Name := [__THEOREM_MAP_ROOTS__]
  for mr in mappedRoots do
    roots := roots.push mr
  -- Check logical reachability of any partial package constant from curated and mapped roots,
  -- traversing both types and bodies of all ConstantInfo variants (including theorems).
  let mut visited : Std.HashSet Name := {}
  let mut visitedPkg : Std.HashSet Name := {}
  let mut stack : List Name := roots.toList
  let mut reachPartial : Array Name := #[]
  while !stack.isEmpty do
    match stack with
    | [] => break
    | cur :: rest =>
        stack := rest
        if visited.contains cur then continue
        visited := visited.insert cur
        if let some ci := env.find? cur then
          if pkgNames.contains cur then
            visitedPkg := visitedPkg.insert cur
            if isPartialInfo ci then
              reachPartial := reachPartial.push cur
            for dep in ci.getUsedConstantsAsSet do
              if !visited.contains dep then stack := dep :: stack
  rows := rows.qsort fun a b =>
    if a.1 != b.1 then a.1 < b.1 else a.2.2.1 < b.2.2.1
  for (m, k, n, pr, it, cu, un, pa, _, rest) in rows do
    IO.println s!"DECL\t{m}\t{k}\t{n}\t{pr}\t{it}\t{cu}\t{un}\t{pa}\t{rest}"
  for p in reachPartial do
    IO.println s!"RPARTIAL\t{p}"
  IO.println s!"RPKGCOUNT\t{visitedPkg.size}"
"""

VERSION_RE = re.compile(
    r"^Lean \(version (?P<ver>[^,]+),\s*(?P<plat>[^,]+),\s*commit (?P<commit>[0-9a-fA-F]+),\s*(?P<mode>[^)]+)\)$"
)
SET_OPTION_RE = re.compile(r"\bset_option\b")


def strip_lean_comments(src: str) -> str:
    """Strip nested `/- ... -/` block comments and `-- ...` line comments from Lean 4 source."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            else:
                if ch == '"':
                    in_str = False
                i += 1
        else:
            if ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            elif ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def scan_source_set_options(lean_dir: Path) -> list[str]:
    """Scan all expected `.lean` files (root + 11 submodules) for forbidden `set_option`."""
    expected_files = [lean_dir / f"{ROOT_MODULE}.lean"] + [
        lean_dir / Path(*mod.split(".")).with_suffix(".lean") for mod in MODULES
    ]
    hits: list[str] = []
    for path in expected_files:
        if not path.is_file():
            raise RuntimeError(f"Expected Lean source file missing: {path.name}")
        raw = path.read_bytes()
        if b"\r" in raw:
            raise RuntimeError(f"CR byte found in Lean source: {path.name}")
        if raw.startswith(b"\xef\xbb\xbf"):
            raise RuntimeError(f"UTF-8 BOM found in Lean source: {path.name}")
        code_only = strip_lean_comments(raw.decode("utf-8"))
        for m in SET_OPTION_RE.finditer(code_only):
            hits.append(f"{path.name}:offset={m.start()}")
    return hits


def validate_spec_integrity() -> None:
    """Enforce L05 map uniqueness, disjointness, and module membership before inspecting."""
    mod_set = set(MODULES)
    thm_names = [q for q, _, _ in THEOREM_MAP_SPEC.values()]
    inv_names = [q for q, _, _ in SUPPORTING_INVARIANTS_SPEC.values()]
    if len(thm_names) != len(set(thm_names)):
        dups = [k for k, c in Counter(thm_names).items() if c > 1]
        raise RuntimeError(f"L05: Duplicate declaration names in THEOREM_MAP_SPEC: {dups}")
    if len(inv_names) != len(set(inv_names)):
        dups = [k for k, c in Counter(inv_names).items() if c > 1]
        raise RuntimeError(
            f"L05: Duplicate declaration names in SUPPORTING_INVARIANTS_SPEC: {dups}"
        )
    overlap = sorted(set(thm_names) & set(inv_names))
    if overlap:
        raise RuntimeError(
            f"L05: THEOREM_MAP_SPEC and SUPPORTING_INVARIANTS_SPEC overlap: {overlap}"
        )
    for label, (qname, exp_mod, exp_kind) in THEOREM_MAP_SPEC.items():
        if exp_mod not in mod_set:
            raise RuntimeError(f"L05: Unknown expected module {exp_mod!r} for {label} ({qname})")
        if exp_kind != "theorem":
            raise RuntimeError(
                f"L05: THEOREM_MAP_SPEC entry {label} ({qname}) must require theorem kind"
            )
    for label, (qname, exp_mod, exp_kind) in SUPPORTING_INVARIANTS_SPEC.items():
        if exp_mod not in mod_set:
            raise RuntimeError(f"L05: Unknown expected module {exp_mod!r} for {label} ({qname})")
        if exp_kind not in ("def", "inductive", "theorem"):
            raise RuntimeError(f"L05: Invalid expected kind {exp_kind!r} for {label} ({qname})")


def parse_lean_version(raw: str) -> tuple[str, str, str, str]:
    m = VERSION_RE.match(raw.strip())
    if not m:
        return (raw.strip(), "unknown", "unknown", "unknown")
    return (m.group("ver"), m.group("plat"), m.group("commit"), m.group("mode"))


def run_inspector(
    lean_dir: Path,
) -> tuple[tuple[str, str, str, str], list[dict[str, object]], list[str], int]:
    ver_proc = subprocess.run(
        ["lake", "env", "lean", "--version"],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    )
    ver_info = parse_lean_version(ver_proc.stdout.strip().splitlines()[0])

    mapped_roots_lean = ", ".join(
        f"`{qname}"
        for qname in sorted(set(THEOREM_MAP.values()) | set(SUPPORTING_INVARIANTS.values()))
    )
    inspector_src = LEAN_INSPECTOR.replace("__THEOREM_MAP_ROOTS__", mapped_roots_lean)
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=inspector_src,
        cwd=lean_dir,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Lean axiom inspector failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
        )
    rows: list[dict[str, object]] = []
    reach_partial: list[str] = []
    reach_pkg_count: int | None = None
    for line in proc.stdout.splitlines():
        if line.startswith("RPARTIAL\t"):
            reach_partial.append(line.split("\t", 1)[1].strip())
            continue
        if line.startswith("RPKGCOUNT\t"):
            reach_pkg_count = int(line.split("\t", 1)[1].strip())
            continue
        if not line.startswith("DECL\t"):
            continue
        parts = line.split("\t", 9)
        _, mod, kind, name, pr, it, cu, un, pa, rest = parts
        ext_s, imp_s, ax_str = rest.split(":", 2)
        axioms = [a for a in ax_str.split(",") if a]
        rows.append(
            {
                "module": mod,
                "kind": kind,
                "name": name,
                "is_private": pr == "1",
                "is_internal": it == "1",
                "is_curated": cu == "1",
                "is_unsafe": un == "1",
                "is_partial": pa == "1",
                "is_extern": ext_s == "1",
                "is_implemented_by": imp_s == "1",
                "axioms": axioms,
            }
        )
    if reach_pkg_count is None:
        raise RuntimeError("Lean axiom inspector did not emit RPKGCOUNT")
    rows.sort(key=lambda r: (str(r["module"]), str(r["name"])))
    reach_partial.sort()
    return ver_info, rows, reach_partial, reach_pkg_count


def _axiom_sort_key(ax: str) -> tuple[int, str]:
    if ax == "propext":
        return (0, ax)
    if ax == "Quot.sound":
        return (1, ax)
    return (2, ax)


def build_outputs(
    ver_info: tuple[str, str, str, str],
    rows: list[dict[str, object]],
    reach_partial: list[str],
    reach_pkg_count: int,
    set_option_hits: list[str],
) -> tuple[dict[str, object], str, list[dict[str, object]]]:
    lean_version, lean_platform, lean_commit, lean_mode = ver_info
    violations: list[dict[str, object]] = []
    total_profile: Counter[str] = Counter()
    non_int_profile: Counter[str] = Counter()
    cur_profile: Counter[str] = Counter()
    cur_thm_profile: Counter[str] = Counter()

    tot_by_mod: Counter[str] = Counter()
    ni_by_mod: Counter[str] = Counter()
    cur_by_mod: Counter[str] = Counter()
    cur_thm_by_mod: Counter[str] = Counter()

    row_by_name: dict[str, dict[str, object]] = {}
    unsafe_count = 0
    opaque_count = 0
    custom_axiom_count = 0
    extern_count = 0
    implemented_by_count = 0
    partial_total_count = 0
    total_theorems = 0
    non_internal_decls = 0
    non_internal_theorems = 0
    curated_decls = 0
    curated_theorems = 0

    for r in rows:
        name = str(r["name"])
        mod = str(r["module"])
        kind = str(r["kind"])
        axs = sorted(list(r["axioms"]), key=_axiom_sort_key)  # type: ignore[arg-type]
        r["axioms"] = axs
        row_by_name[name] = r
        key = "[" + ", ".join(axs) + "]"

        tot_by_mod[mod] += 1
        total_profile[key] += 1
        if kind == "theorem":
            total_theorems += 1
        if bool(r["is_unsafe"]):
            unsafe_count += 1
        if kind == "opaque":
            opaque_count += 1
        if kind == "axiom":
            custom_axiom_count += 1
        if bool(r["is_extern"]):
            extern_count += 1
        if bool(r["is_implemented_by"]):
            implemented_by_count += 1
        if bool(r["is_partial"]):
            partial_total_count += 1

        is_ni = (not bool(r["is_private"])) and (not bool(r["is_internal"]))
        if is_ni:
            non_internal_decls += 1
            ni_by_mod[mod] += 1
            non_int_profile[key] += 1
            if kind == "theorem":
                non_internal_theorems += 1

        if bool(r["is_curated"]):
            curated_decls += 1
            cur_by_mod[mod] += 1
            cur_profile[key] += 1
            if kind == "theorem":
                curated_theorems += 1
                cur_thm_by_mod[mod] += 1
                cur_thm_profile[key] += 1

        bad = [a for a in axs if a not in ALLOWED_AXIOMS or a in FORBIDDEN_AXIOMS]
        if (
            kind in ("axiom", "opaque")
            or bool(r["is_unsafe"])
            or bool(r["is_extern"])
            or bool(r["is_implemented_by"])
            or bad
        ):
            violations.append(
                {
                    "module": mod,
                    "kind": kind,
                    "name": name,
                    "axioms": axs,
                    "bad": bad,
                }
            )

    if set_option_hits:
        raise RuntimeError(f"F07/L05: Forbidden set_option found in Lean sources: {set_option_hits}")

    # L05: Enforce presence, originating module, and declaration kind for every mapped theorem.
    missing_map = {k: v for k, v in THEOREM_MAP.items() if v not in row_by_name}
    if missing_map:
        raise RuntimeError(f"Missing mapped headline declarations: {missing_map}")

    bad_thm_spec = {}
    for label, (qname, exp_mod, exp_kind) in THEOREM_MAP_SPEC.items():
        row = row_by_name[qname]
        if row["module"] != exp_mod or row["kind"] != exp_kind:
            bad_thm_spec[label] = {
                "name": qname,
                "expected": (exp_mod, exp_kind),
                "actual": (row["module"], row["kind"]),
            }
    if bad_thm_spec:
        raise RuntimeError(f"L05: Mapped headline theorem module/kind mismatch: {bad_thm_spec}")

    # L05: Enforce presence, originating module, and declaration kind for every supporting invariant.
    missing_inv = {k: v for k, v in SUPPORTING_INVARIANTS.items() if v not in row_by_name}
    if missing_inv:
        raise RuntimeError(f"Missing supporting invariant declarations: {missing_inv}")

    bad_inv_spec = {}
    for label, (qname, exp_mod, exp_kind) in SUPPORTING_INVARIANTS_SPEC.items():
        row = row_by_name[qname]
        if row["module"] != exp_mod or row["kind"] != exp_kind:
            bad_inv_spec[label] = {
                "name": qname,
                "expected": (exp_mod, exp_kind),
                "actual": (row["module"], row["kind"]),
            }
    if bad_inv_spec:
        raise RuntimeError(f"L05: Supporting invariant module/kind mismatch: {bad_inv_spec}")

    per_module = [
        {
            "module": m,
            "total_decls": tot_by_mod[m],
            "non_internal_decls": ni_by_mod[m],
            "curated_public_decls": cur_by_mod[m],
            "curated_public_theorems": cur_thm_by_mod[m],
        }
        for m in MODULES
    ]

    summary: dict[str, object] = {
        "schema_version": "2.0",
        "package": "oddflatcircuitcomplexity",
        "library": ROOT_MODULE,
        "root_module": ROOT_MODULE,
        "lean_version": lean_version,
        "lean_commit": lean_commit,
        "lean_platform": lean_platform,
        "lean_release_mode": lean_mode,
        "allowed_axioms": ["propext", "Quot.sound"],
        "module_count": len(MODULES),
        "lean_source_files": len(MODULES) + 1,
        "modules": MODULES,
        "population_note": (
            "All total_package_decls (every constant originating from the 11 submodules "
            "and root, including private and compiler-generated helpers) are audited. "
            "non_internal_decls restricts to !isPrivateName && !Name.isInternal. "
            "curated_public_decls is a presentation subset excluding compiler-generated "
            "eq_/match_/proof_/_cstage/_rarg helpers."
        ),
        "total_package_decls": len(rows),
        "total_package_theorems": total_theorems,
        "non_internal_decls": non_internal_decls,
        "non_internal_theorems": non_internal_theorems,
        "curated_public_decls": curated_decls,
        "curated_public_theorems": curated_theorems,
        "public_decls_checked": curated_decls,
        "public_theorems": curated_theorems,
        "per_module_counts": per_module,
        "total_package_axiom_profile": dict(sorted(total_profile.items())),
        "total_axiom_profile": dict(sorted(total_profile.items())),
        "non_internal_axiom_profile": dict(sorted(non_int_profile.items())),
        "curated_axiom_profile": dict(sorted(cur_profile.items())),
        "curated_theorem_axiom_profile": dict(sorted(cur_thm_profile.items())),
        "axiom_profile": dict(sorted(cur_profile.items())),
        "theorem_axiom_profile": dict(sorted(cur_thm_profile.items())),
        "forbidden_axioms_found": len(violations),
        "unsafe_count": unsafe_count,
        "opaque_count": opaque_count,
        "custom_axiom_count": custom_axiom_count,
        "extern_count": extern_count,
        "implemented_by_count": implemented_by_count,
        "partial_decl_count": partial_total_count,
        "reachable_package_decls_count": reach_pkg_count,
        "reachable_partial_count": len(reach_partial),
        "source_set_option_count": len(set_option_hits),
        "l05_module_kind_verified": True,
        "all_mapped_are_theorems": True,
        "theorem_map_count": len(THEOREM_MAP),
        "supporting_invariants": SUPPORTING_INVARIANTS,
        "theorem_map": THEOREM_MAP,
    }

    lines = [
        "OddFlatCircuitComplexity -- Exhaustive Kernel Axiom Audit Report",
        f"Lean version: {lean_version}",
        f"Lean commit: {lean_commit}",
        f"Lean platform: {lean_platform}",
        f"Lean release mode: {lean_mode}",
        f"Submodules checked: {len(MODULES)} (plus root {ROOT_MODULE})",
        f"Total package declarations audited: {len(rows)} ({total_theorems} theorems)",
        f"Non-internal public declarations (!isPrivate && !isInternal): {non_internal_decls} ({non_internal_theorems} theorems)",
        f"Curated public declarations (presentation subset): {curated_decls} ({curated_theorems} theorems)",
        f"Forbidden/unexpected axiom or kernel violations: {len(violations)}",
        f"unsafe={unsafe_count} opaque={opaque_count} axiom={custom_axiom_count} extern={extern_count} implemented_by={implemented_by_count} partial_total={partial_total_count} reachable_pkg={reach_pkg_count} reachable_partial={len(reach_partial)}",
        f"All mapped theorem_map targets have theorem kind: True ({len(THEOREM_MAP)}/{len(THEOREM_MAP)})",
        f"L05 originating module & kind verified: True ({len(THEOREM_MAP)} headline + {len(SUPPORTING_INVARIANTS)} supporting, set_option={len(set_option_hits)})",
        "",
        "Allowed axiom ceiling: {propext, Quot.sound}",
        "Axiom profile (all package declarations):",
    ]
    for k, v in sorted(total_profile.items()):
        lines.append(f"  {k}: {v}")
    lines.append("")
    lines.append("Axiom profile (non-internal declarations):")
    for k, v in sorted(non_int_profile.items()):
        lines.append(f"  {k}: {v}")
    lines.append("")
    lines.append("Axiom profile (curated public declarations):")
    for k, v in sorted(cur_profile.items()):
        lines.append(f"  {k}: {v}")
    lines.append("")
    lines.append("Axiom profile (curated public theorems):")
    for k, v in sorted(cur_thm_profile.items()):
        lines.append(f"  {k}: {v}")
    lines.append("")
    lines.append("Per-module counts (total / non-internal / curated / curated-theorems):")
    for m in MODULES:
        lines.append(
            f"  {m}: {tot_by_mod[m]} / {ni_by_mod[m]} / {cur_by_mod[m]} / {cur_thm_by_mod[m]}"
        )
    lines.append("")
    lines.append("Supporting invariant declarations:")
    for label, qname in SUPPORTING_INVARIANTS.items():
        r = row_by_name[qname]
        lines.append(f"  {label}: {qname} ({r['kind']}) -> {r['axioms']}")
    lines.append("")
    lines.append("Headline theorem map:")
    for label, qname in THEOREM_MAP.items():
        r = row_by_name[qname]
        lines.append(f"  {label}: {qname} ({r['kind']}) -> {r['axioms']}")
    lines.append("")
    lines.append("All curated public theorems:")
    for r in rows:
        if bool(r["is_curated"]) and r["kind"] == "theorem":
            lines.append(f"  {r['name']} : {r['axioms']}")
    if violations:
        lines.append("")
        lines.append("VIOLATIONS:")
        for v in violations:
            lines.append(f"  {v}")
    if reach_partial:
        lines.append("")
        lines.append("REACHABLE PARTIAL DEFS:")
        for p in reach_partial:
            lines.append(f"  {p}")
    report_text = "\n".join(lines) + "\n"
    return summary, report_text, violations


def _strip_platform_line(text: str) -> str:
    return "\n".join(ln for ln in text.split("\n") if not ln.startswith("Lean platform: "))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--lean-dir",
        type=Path,
        default=Path(__file__).resolve().parent,
        help="Path to Lean package directory (default: directory of this script).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify existing AXIOMS_REPORT.txt and axioms_summary.json match without writing.",
    )
    parser.add_argument(
        "--strict-bytes",
        action="store_true",
        help="Require exact byte-for-byte match (including lean_platform) in --check mode.",
    )
    args = parser.parse_args()
    lean_dir = args.lean_dir.resolve()
    if not (lean_dir / "lakefile.toml").is_file():
        raise RuntimeError("lakefile.toml not found in --lean-dir")

    validate_spec_integrity()
    set_option_hits = scan_source_set_options(lean_dir)
    ver_info, rows, reach_partial, reach_pkg_count = run_inspector(lean_dir)
    summary, report_text, violations = build_outputs(
        ver_info, rows, reach_partial, reach_pkg_count, set_option_hits
    )
    json_bytes = (json.dumps(summary, indent=2, ensure_ascii=True) + "\n").encode("utf-8")
    report_bytes = report_text.encode("utf-8")

    report_path = lean_dir / "AXIOMS_REPORT.txt"
    json_path = lean_dir / "axioms_summary.json"

    if args.check:
        disk_report = report_path.read_bytes()
        disk_json = json_path.read_bytes()
        if b"\r" in disk_report or b"\r" in disk_json:
            raise RuntimeError("CR byte detected in frozen Lean audit report/JSON (LF-only required)")
        if disk_report.startswith(b"\xef\xbb\xbf") or disk_json.startswith(b"\xef\xbb\xbf"):
            raise RuntimeError("UTF-8 BOM detected in frozen Lean audit report/JSON")
        disk_summary = json.loads(disk_json.decode("utf-8"))
        same_platform = disk_summary.get("lean_platform") == summary["lean_platform"]
        if args.strict_bytes or same_platform:
            if disk_report != report_bytes:
                raise RuntimeError("AXIOMS_REPORT.txt does not match byte-for-byte")
            if disk_json != json_bytes:
                raise RuntimeError("axioms_summary.json does not match byte-for-byte")
        else:
            d_cmp = {k: v for k, v in disk_summary.items() if k != "lean_platform"}
            s_cmp = {k: v for k, v in summary.items() if k != "lean_platform"}
            if d_cmp != s_cmp:
                raise RuntimeError("axioms_summary.json differs on portable fields")
            if _strip_platform_line(disk_report.decode("utf-8")) != _strip_platform_line(
                report_text
            ):
                raise RuntimeError("AXIOMS_REPORT.txt differs on portable lines")
    else:
        report_path.write_bytes(report_bytes)
        json_path.write_bytes(json_bytes)

    print(
        f"OK: total={summary['total_package_decls']} "
        f"non_internal={summary['non_internal_decls']} "
        f"curated={summary['curated_public_decls']} "
        f"curated_theorems={summary['curated_public_theorems']} "
        f"mapped={summary['theorem_map_count']} "
        f"violations={len(violations)} "
        f"reachable_pkg={summary['reachable_package_decls_count']} "
        f"reachable_partial={len(reach_partial)}"
    )
    if violations or reach_partial:
        print(
            f"FAIL: {len(violations)} violation(s), {len(reach_partial)} reachable partial(s)",
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == "__main__":
    os.environ.setdefault("PYTHONUTF8", "1")
    sys.exit(main())
