#!/usr/bin/env python3
"""Positive and negative-control pytest suite for src/verify_circuit_complexity.py and paper/build_paper.py."""

from __future__ import annotations

import os
from pathlib import Path
import sys

sys.dont_write_bytecode = True

if not __debug__:
    raise RuntimeError(
        "python -O (__debug__ == False) is not permitted for test_circuit_complexity.py"
    )

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
PAPER_DIR = REPO_ROOT / "paper"
for _p in (str(SRC_DIR), str(PAPER_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import build_paper as bp  # noqa: E402
import verify_circuit_complexity as vcc  # noqa: E402


def test_theorem_i_and_r28_f01_baseline_positive() -> None:
    """Verify exact sizes across all 4 Theorem I regimes and F01 uniform max(n-1, b^2) R28 baseline."""
    # F01: Release #28 Theorem 6.2(ii) lower bound is max(n - 1, b^2) for all b >= 1 ([1, 1] at b=m=n=1)
    assert vcc.r28_t6_bounds(1, 1, 1, 0) == (1, 1, 1)

    for c0, h, k, exp_sz in ((1, 0, 2, 1), (2, 0, 2, 2), (1, 1, 2, 3), (2, 1, 2, 5)):
        dag, out = vcc.build_theorem_i_dag([c0], h)
        assert len(dag.gates) == exp_sz
        assert dag.is_constant_free(out)
        assert vcc.eval_exhaustive_rn(dag, out, [c0], h, k) == (2 * k + 1) ** (c0 + h)

    for blocks, h, k in (([1, 1], 0, 2), ([2, 1], 0, 2), ([1, 1], 1, 2)):
        dag, out = vcc.build_theorem_i_dag(blocks, h)
        assert len(dag.gates) == sum(blocks) + h + 7
        assert vcc.eval_exhaustive_rn(dag, out, blocks, h, k) == (2 * k + 1) ** (sum(blocks) + h)

    dag_e, out_e = vcc.build_theorem_i_dag([1, 1, 1], 0)
    assert len(dag_e.gates) == 18
    assert vcc.eval_structured_states(dag_e, out_e, [1, 1, 1], 0, 3, include_inconsistent=False) == 7**3


def test_theorem_j_exact_c1_c2_and_n1_all_single_buckets() -> None:
    """Verify complete exact Theorem J (b=1, J1, C2, C1) and N1 all-single-gate cross buckets."""
    # b = 1 exact
    for c0, h, exp_sz in ((2, 0, 3), (1, 2, 5), (2, 1, 8)):
        dag, out = vcc.build_theorem_j_dag([c0], h)
        assert dag.is_leaf_p(out) and len(dag.gates) == exp_sz
        assert vcc.eval_exhaustive_rn(dag, out, [c0], h, 2) == 5 ** (c0 + h)

    # Construction J1: b = 2, h = 0 (13 for m = 2; 2m + 8 split for m >= 3)
    for blocks, exp_sz in (([1, 1], 13), ([2, 1], 14), ([1, 2], 14), ([2, 2], 16)):
        dag, out = vcc.build_theorem_j_dag(blocks, 0)
        assert dag.is_leaf_p(out) and len(dag.gates) == exp_sz
        assert vcc.eval_exhaustive_rn(dag, out, blocks, 0, 2) == 5 ** sum(blocks)

    # Construction C2: exact b = 2, h >= 1 (2m + h + 7: 12 gates at (2, 1, (1, 1)), 14 at (2, 1, (2, 1)))
    dag_c2, out_c2 = vcc.build_c2_dag([1, 1], 1)
    assert dag_c2.is_leaf_p(out_c2) and len(dag_c2.gates) == 12
    assert vcc.eval_exhaustive_rn(dag_c2, out_c2, [1, 1], 1, 2) == 5**3
    n1_c2 = vcc._audit_cross_buckets(dag_c2, out_c2, [1, 1], 1)
    assert n1_c2["is_target_pruned"] is True
    assert n1_c2["buckets_of_size_1"] == 2 and n1_c2["buckets_of_size_ge2"] == 0

    # Construction C1: exact b = 3 (20 singleton h=0, 21 split h=0, 21 mixed h=1), ALL 6/6 buckets == 1
    for blocks, h, exp_sz in (([1, 1, 1], 0, 20), ([2, 1, 1], 0, 21), ([1, 1, 1], 1, 21)):
        dag_c1, out_c1 = vcc.build_c1_dag(blocks, h)
        assert dag_c1.is_leaf_p(out_c1) and len(dag_c1.gates) == exp_sz
        assert vcc.eval_structured_states(dag_c1, out_c1, blocks, h, 3, include_inconsistent=(sum(blocks) > 3)) > 0
        n1_c1 = vcc._audit_cross_buckets(dag_c1, out_c1, blocks, h)
        assert n1_c1["is_target_pruned"] is True
        assert n1_c1["buckets_of_size_1"] == 6 and n1_c1["buckets_of_size_ge2"] == 0
        assert n1_c1["join_count"] <= (3 + 1) ** 2 - 2

    # Direct J2 split counterexample
    ce = vcc._verify_j2_direct_split_counterexample()
    assert ce["counterexample_verified"] is True and ce["nonfixed_choices_checked"] == 18


def test_theorem_f_c3_theorem_g_and_theorem_h_positive() -> None:
    """Verify Theorem F (C3 11/12-gate EOnly), Theorem G rank lifting, and Theorem H log-depth."""
    # Theorem F / C3: 11 gates at m = 2, 12 at m = 3, EOnly & boundary-safe
    for blocks, exp_sz, ks in (([1, 1], 11, (2, 3, 4)), ([2, 1], 12, (2, 3))):
        dag_c3, out_c3 = vcc.build_c3_const_e_dag(blocks)
        assert len(dag_c3.gates) == exp_sz and dag_c3.is_leaf_p(out_c3) and dag_c3.is_e_only(out_c3)
        for k in ks:
            assert vcc.eval_exhaustive_rn(dag_c3, out_c3, blocks, 0, k) == (2 * k + 1) ** sum(blocks)

    # Theorem H: parallel size-optimal b=1 (+3), mixed/b=2 (+5), and Kraft cyclic even (+8)
    for blocks, h, k, slack in (
        ([3], 0, 2, 3),
        ([1], 2, 2, 3),
        ([2, 1], 1, 2, 5),
        ([1, 1, 1], 1, 3, 5),
        ([1, 1, 1], 0, 3, 8),
    ):
        dag_h, out_h, depth = vcc.build_theorem_h_parallel_dag(blocks, h)
        lb = vcc.ceil_log2(len(dag_h.gates) + 1)
        assert lb <= depth <= lb + slack
        assert vcc.eval_exhaustive_rn(dag_h, out_h, blocks, h, k) == (2 * k + 1) ** (sum(blocks) + h)

    # P1-14: Parallelized size-optimal leaf-P across ALL regimes (depth <= ceil_log2(S+1) + 14) + skewed asymptotic
    for blocks, h, k in (
        ([2], 1, 2),
        ([2, 1], 0, 2),
        ([1, 1], 1, 2),
        ([1, 1, 1], 0, 3),
        ([2, 1, 1], 0, 3),
        ([1, 1, 1], 1, 3),
    ):
        dag_lp, out_lp, dep_lp = vcc.build_theorem_h_leafp_parallel_dag(blocks, h)
        lb_lp = vcc.ceil_log2(len(dag_lp.gates) + 1)
        assert dag_lp.is_leaf_p(out_lp) and dag_lp.is_constant_free(out_lp)
        assert lb_lp <= dep_lp <= lb_lp + 14
        if len(blocks) >= 3 or (len(blocks) == 2 and h >= 1):
            ba = vcc._audit_cross_buckets(dag_lp, out_lp, blocks, h)
            assert ba["buckets_of_size_1"] == len(blocks) * (len(blocks) - 1)
        assert vcc.eval_exhaustive_rn(dag_lp, out_lp, blocks, h, k) == (2 * k + 1) ** (sum(blocks) + h)

    dag_skew, out_skew, dep_skew = vcc.build_theorem_h_leafp_parallel_dag([500, 1, 1], 0)
    assert dep_skew - vcc.ceil_log2(len(dag_skew.gates) + 1) <= 14
    assert vcc._audit_cross_buckets(dag_skew, out_skew, [500, 1, 1], 0)["buckets_of_size_1"] == 6

    # P1-14: Exhaustive C_opt >= 1 witness at (b=1, c0=1, h=1)
    c_opt = vcc._verify_c_opt_ge_one()
    assert c_opt["finite_checks_passed"] is True
    assert c_opt["implied_c_opt_lower_bound"] == 1
    assert c_opt["depth_le2_size_le3_candidates_exhausted"] == 19584


def test_negative_controls_with_verified_scalar_witnesses_f23() -> None:
    """Dropped-clause and wrong-gate negative controls with exact verified witnesses (F20, F23)."""
    ct2 = vcc.get_carrier(2)
    a0 = vcc.atom_val(0, False)
    pa0 = vcc.atom_val(0, True)
    a1 = vcc.atom_val(1, False)

    # 1. Theorem I b = 2, h = 0: dropping cross join (u_0 v u_1) fails on same-sign merge (a_0, a_0) -> TOP
    bad1 = vcc.DagBuilder(2)
    u0, u1 = bad1.inp(0, False), bad1.inp(1, False)
    t0 = bad1.join(u0, bad1.flip_ref(u0))
    a_1 = bad1.meet(u1, t0)
    t1 = bad1.join(a_1, bad1.flip_ref(a_1))
    w_bad = bad1.meet_all([bad1.flip_ref(u0), t1, bad1.join(u0, bad1.flip_ref(u1))])
    out_bad1 = bad1.join(w_bad, bad1.flip_ref(w_bad))
    assert vcc.expected_guard_val(ct2, [1, 1], 0, (a0, a0)) == vcc.BOT
    assert bad1.eval(ct2, (a0, a0), out_bad1) == ct2.top

    # 2. Construction J1 (b = 2, h = 0, m = 2): omitting c_neg = (Px v Py) fails on (a_0, a_0).
    # F23 exact trace: at (a_0, a_0), A = B = C = TOP while c_pos = a_0, so G = TOP ^ a_0 = a_0 != BOT.
    bad_j1 = vcc.DagBuilder(2)
    x0, px0 = bad_j1.inp(0, False), bad_j1.inp(0, True)
    x1, px1 = bad_j1.inp(1, False), bad_j1.inp(1, True)
    u_g = bad_j1.join(x0, px0)
    q_g = bad_j1.meet(px1, u_g)
    v_g = bad_j1.join(x1, q_g)
    s_g = bad_j1.meet(px0, v_g)
    a_g = bad_j1.join(x0, s_g)
    b_g = bad_j1.join(x1, s_g)
    c_g = bad_j1.join(x0, q_g)
    c_pos = bad_j1.join(x0, x1)
    out_bad_j1 = bad_j1.meet_all([a_g, b_g, c_g, c_pos])
    res_j1, trace_j1 = bad_j1.eval_with_trace(ct2, (a0, a0), out_bad_j1)
    assert trace_j1[a_g[1]] == ct2.top and trace_j1[b_g[1]] == ct2.top and trace_j1[c_g[1]] == ct2.top
    assert trace_j1[c_pos[1]] == a0 and res_j1 == a0
    assert vcc.expected_guard_val(ct2, [1, 1], 0, (a0, a0)) == vcc.BOT

    # 3. Construction C2 (b = 2, h = 1): replacing H = E v Q with TOP v Q ignores the neutral block,
    # falsely accepting non-neutral word (a_0, a_1, a_0) with output TOP != BOT (F23 exact description).
    bad_c2 = vcc.DagBuilder(3)
    z0, nz0 = bad_c2.inp(0, False), bad_c2.inp(0, True)
    z1, nz1 = bad_c2.inp(1, False), bad_c2.inp(1, True)
    c_g = bad_c2.meet(bad_c2.join(z0, z1), bad_c2.join(z0, nz1))
    q_g = bad_c2.meet(nz0, c_g)
    h_bad = bad_c2.join(bad_c2.const_wire("top"), q_g)
    t_g = bad_c2.join(z1, bad_c2.meet(nz1, h_bad))
    m_g = bad_c2.meet(h_bad, t_g)
    out_bad_c2 = bad_c2.join(bad_c2.meet(z0, m_g), bad_c2.meet(nz0, m_g))
    assert vcc.expected_guard_val(ct2, [1, 1], 1, (a0, a1, a0)) == vcc.BOT
    assert bad_c2.eval(ct2, (a0, a1, a0), out_bad_c2) == ct2.top

    # 4. C3 11-gate witness + P1-12 executed drop-H mutant: omitting H = D v e breaks (a_0, a_0) -> a_0 != BOT
    c3_ok, c3_out = vcc.build_c3_const_e_dag([1, 1])
    assert c3_ok.eval(ct2, (a0, pa0), c3_out) == vcc.BOT
    assert c3_ok.eval(ct2, (a0, a0), c3_out) == vcc.BOT

    bad_c3 = vcc.DagBuilder(2)
    x_g, l_ref = bad_c3.inp(0, False), bad_c3.inp(0, True)
    y_g, n_g = bad_c3.inp(1, False), bad_c3.inp(1, True)
    c_g3 = bad_c3.join(x_g, n_g)
    a_g3 = bad_c3.meet(l_ref, c_g3)
    u_g3 = bad_c3.join(x_g, a_g3)
    b_g3 = bad_c3.meet(y_g, u_g3)
    v_g3 = bad_c3.join(b_g3, n_g)
    s_g3 = bad_c3.meet(x_g, v_g3)
    t_g3 = bad_c3.join(s_g3, b_g3)
    d_g3 = bad_c3.meet(l_ref, t_g3)
    w_g3 = bad_c3.join(s_g3, d_g3)  # H = D v e omitted; output W directly
    assert vcc.expected_guard_val(ct2, [1, 1], 0, (a0, a0)) == vcc.BOT
    assert bad_c3.eval(ct2, (a0, a0), w_g3) == a0

    # 5. Flipping an internal gate wire violates IsLeafP
    dag_lp, out_lp = vcc.build_c2_dag([1, 1], 1)
    assert dag_lp.is_leaf_p(out_lp)
    assert not dag_lp.is_leaf_p(dag_lp.flip_ref(out_lp))


def test_f08_f09_f16_pruning_elim_and_dag_validation_regressions() -> None:
    """Regressions for F08 (non-pruned join), F09 (identity eliminate_bot_top), and F16 (malformed DAG)."""
    # F08: Appending redundant absorbed branch G' = G v ((X ^ Z) ^ G) to C2 MUST fail _audit_cross_buckets!
    dag_c2, out_c2 = vcc.build_c2_dag([1, 1], 1)
    x_red = dag_c2.join(dag_c2.inp(0, False), dag_c2.inp(1, False))
    z_red = dag_c2.meet(dag_c2.inp(0, False), dag_c2.inp(0, True))
    out_nonpruned = dag_c2.join(out_c2, dag_c2.meet(dag_c2.meet(x_red, z_red), out_c2))
    try:
        vcc._audit_cross_buckets(dag_c2, out_nonpruned, [1, 1], 1)
    except AssertionError as exc:
        assert "IsTargetPruned" in str(exc)
    else:
        raise AssertionError("F08 regression: non-pruned redundant join passed _audit_cross_buckets")

    # F09 + P1-12: Identity map keeping .const('bot') in a gate operand MUST fail verify_k2_elimination_structural!
    ct1 = vcc.get_carrier(1)
    dag_k2 = vcc.DagBuilder(2)
    u0 = dag_k2.join(dag_k2.inp(0, False), dag_k2.const_wire("bot"))
    out_k2 = dag_k2.join(u0, dag_k2.inp(1, False))
    try:
        vcc.verify_k2_elimination_structural(dag_k2, out_k2, dag_k2, out_k2, ct1)
    except AssertionError as exc:
        assert "F09" in str(exc)
    else:
        raise AssertionError("F09 regression: identity K2 map with residual bot constant passed")
    elim_dag, elim_out = vcc.eliminate_bot_top(dag_k2, out_k2)
    vcc.verify_k2_elimination_structural(dag_k2, out_k2, elim_dag, elim_out, ct1)

    # F16: Malformed self-referential gate g0 = g0 v x0 MUST fail validate(), eval(), and compile_fast()
    bad_dag = vcc.DagBuilder(1)
    bad_dag.gates.append((True, ("gate", 0, False), ("inp", 0, False)))
    for fn in (
        lambda: bad_dag.validate(("gate", 0, False)),
        lambda: bad_dag.eval(ct1, (2,), ("gate", 0, False)),
        lambda: bad_dag.compile_fast(ct1, ("gate", 0, False)),
    ):
        try:
            fn()
            raise AssertionError("F16 regression: self-referential gate accepted")
        except ValueError:
            pass


def test_f13_f14_f17_f18_builder_and_verifier_path_hardening(tmp_path: Path) -> None:
    """Regressions for F13 (dangling .blg symlink), F14 (/ID% & /I#44), F17 (../file.json), F18 (write fail)."""
    # F13: Derived .blg symlink (even dangling) MUST be rejected by build_paper._export_logs
    work_dir = tmp_path / "work"
    work_dir.mkdir()
    (work_dir / "paper.log").write_bytes(b"clean log\n")
    (work_dir / "paper.blg").write_bytes(b"clean blg\n")
    ext_dir = tmp_path / "ext_logs"
    ext_dir.mkdir()
    log_target = ext_dir / "out.log"
    blg_target = ext_dir / "out.blg"

    orig_is_symlink = Path.is_symlink
    blg_norm = os.path.normcase(str(blg_target.resolve(strict=False)))
    try:
        Path.is_symlink = lambda self: (  # type: ignore[method-assign]
            True if os.path.normcase(os.path.abspath(self)) == blg_norm else orig_is_symlink(self)
        )
        try:
            bp._export_logs(work_dir, log_target)
            raise AssertionError("F13 regression: symlinked companion .blg accepted by _export_logs")
        except ValueError:
            pass
    finally:
        Path.is_symlink = orig_is_symlink  # type: ignore[method-assign]

    # F14: build_paper.check_pdf_raw_reproducibility catches comment & hex-escaped /ID and /CreationDate
    bp.check_pdf_raw_reproducibility(b"%PDF-1.4\n/Identity /IDTree\n%%EOF\n")
    for bad_pdf in (
        b"%PDF-1.4\n/ID[<0123><0123>]\n%%EOF\n",
        b"%PDF-1.4\n/ID\n  [<abcd><abcd>]\n%%EOF\n",
        b"%PDF-1.4\n/ID% comment\n[<abcd><abcd>]\n%%EOF\n",
        b"%PDF-1.4\n/I#44 [<abcd><abcd>]\n%%EOF\n",
        b"%PDF-1.4\n/I#44% comment\r\n[<abcd><abcd>]\n%%EOF\n",
        b"%PDF-1.4\n/Creation#44ate (D:20261218000000Z)\n%%EOF\n",
    ):
        try:
            bp.check_pdf_raw_reproducibility(bad_pdf)
            raise AssertionError(f"F14 regression: missed non-deterministic PDF bytes {bad_pdf!r}")
        except RuntimeError:
            pass

    # F17: Relative external path ../f17_out.json from REPO_ROOT MUST be accepted (not treated as repo alias!)
    old_cwd = Path.cwd()
    try:
        os.chdir(REPO_ROOT)
        rel_ext = Path("../f17_rel_probe.json")
        resolved_vcc = vcc.validate_out_destination(rel_ext, repo_root=REPO_ROOT)
        assert resolved_vcc == (REPO_ROOT.parent / "f17_rel_probe.json").resolve()
        resolved_bp = bp._assert_outside_repo(rel_ext, "F17 relative test")
        assert resolved_bp == (REPO_ROOT.parent / "f17_rel_probe.json").resolve()
    finally:
        os.chdir(old_cwd)

    # F18: Short-write failure inside _atomic_write_exclusive leaves ZERO .tmp artifacts behind!
    f18_dir = tmp_path / "f18_write"
    f18_dir.mkdir()
    target_f18 = f18_dir / "ledger.json"

    class _FailingPayload:
        def __bytes__(self) -> bytes:
            raise OSError("simulated short write")

    orig_ntf = vcc.tempfile.NamedTemporaryFile

    class _FailingWriteWrapper:
        def __init__(self, inner) -> None:
            self._inner = inner
            self.name = inner.name

        def __enter__(self):
            return self

        def write(self, data: bytes) -> int:
            self._inner.write(data[:4])
            raise OSError("simulated disk full during write")

        def __exit__(self, exc_type, exc, tb):
            self._inner.close()
            return False

    try:
        vcc.tempfile.NamedTemporaryFile = lambda *a, **kw: _FailingWriteWrapper(orig_ntf(*a, **kw))  # type: ignore[assignment]
        try:
            vcc._atomic_write_exclusive(target_f18, b'{"ok": true}\n')
            raise AssertionError("Expected OSError from failing write")
        except OSError:
            pass
    finally:
        vcc.tempfile.NamedTemporaryFile = orig_ntf  # type: ignore[assignment]
    assert list(f18_dir.iterdir()) == [], f"F18 regression: leftover temp files {list(f18_dir.iterdir())}"
