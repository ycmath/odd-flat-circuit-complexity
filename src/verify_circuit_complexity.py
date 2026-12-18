#!/usr/bin/env python3
"""Exact pure-stdlib verification suite for Companion Release 29 (odd-flat-circuit-complexity).

Independently constructs, structurally validates, prunes/audits, and evaluates straight-line
binary-gate DAGs on the odd flat carrier algebras (M_k, meet, join, P), continuing Companion
Release 28 (ycmath/odd-flat-guard-complexity v1.0.0, 10.5281/zenodo.25371940):

1. Theorem I (Exact Unrestricted Binary-Gate DAG Complexity S_DAG(k, g)):
   All 4 matching constructions (b = 1: n, n+1, n+2; b = 2: n+7; b >= 3 even: 2b^2 + n - b;
   b >= 3 mixed: 2b^2 + n - b + 1) across k in {b, b+1} (plus b = 1, k = 3) and inconsistent
   multi-coordinate blocks.
2. Theorem J (Complete Exact Leaf-Only-P DAG Complexity S_DAG^{leaf-P}(k, g)):
   Exact b = 1 (2n-1, n+2, n+c_0+3), exact Construction J1 b = 2, h = 0 (13 for m = 2;
   2m+8 split for m >= 3), exact Construction C2 b = 2, h >= 1 (11-gate core giving 2m+h+7,
   e.g. 12 gates at (2, 1, (1, 1)), plus direct J2 split counterexample), and exact unified
   Construction C1 b >= 3 (2b^2 + 2(m-b) + h + 2 - [h = 0 and m > b]), strictly asserting
   IsLeafP and IsTargetPruned.
3. Negative Result N1 (Target-Pruned Single-Gate Cross-Bucket Multiplicity Audit):
   Verifies IsTargetPruned and exactly 1 surviving join in EVERY signed cross bucket
   (2/2 on Construction C2 for b = 2, h = 1..3; b(b-1)/b(b-1) on Construction C1 for
   b = 3..8, h = 0..1, singleton and split).
4. Theorem K & Frontier Theorems F, G, H:
   - Standing b = 0 impossibility (t(e^n) = e, t(bot^n) = bot);
   - Theorem K2 bottom-up {bot, top} elimination with structural constant-elimination check;
   - Theorem F / Construction C3 exact e-augmented leaf-P complexity 2m + 6 + [m = 2] for
     b = 2, h = 0 (11 gates at m = 2, 12 at m = 3, 14 at m = 4; EOnly, IsLeafP, boundary-safe);
   - Theorem G rank lifting: elementary orbit-reduction check (<= 1 bad-to-nonbottom map)
     and join-count bound J <= (b+1)^2 - 2 on all optimal C1/C2 circuits;
   - Theorem H simultaneous optimal size and O(log n) depth via parallel mixed construction
     (depth <= ceil_log2(S + 1) + 5) and Kraft-rebalanced cyclic even construction
     (depth <= ceil_log2(S + 1) + 8);
   - Independent lower-vs-upper formula-grid check comparing Release #28 Theorem 6.2(ii)
     (max(n - 1, b^2) for all b >= 1) vs. Wave I across 1 <= b <= 12, 0 <= h <= 10.
5. Executed Paired DAG Benchmark Table (20 representative signatures).
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import itertools
import json
import os
from pathlib import Path
import random
import sys
import tempfile
import time
from typing import Any, Sequence

sys.dont_write_bytecode = True

if not __debug__:
    raise RuntimeError(
        "python -O (__debug__ == False) is not permitted for verify_circuit_complexity.py"
    )

REPO_ROOT = Path(__file__).resolve().parents[1]
DEFAULT_OUT = REPO_ROOT / "data" / "circuit_complexity_verification.json"

BOT = 0
NEUT = 1


def _require(cond: bool, msg: str = "Verification assertion failed") -> None:
    if not cond:
        raise AssertionError(msg)


def ceil_log2(val: int) -> int:
    _require(val >= 1, f"ceil_log2 requires val >= 1, got {val}")
    return 0 if val <= 1 else (val - 1).bit_length()


# ---------------------------------------------------------------------------
# 1. Odd Flat Carrier M_k (Integer Encoding) & Straight-Line DAG Engine
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CarrierTables:
    k: int
    top: int
    size: int
    atoms: tuple[int, ...]
    inv_p: tuple[int, ...]
    meet: tuple[tuple[int, ...], ...]
    join: tuple[tuple[int, ...], ...]
    op_tables: dict[tuple[bool, bool, bool], tuple[tuple[int, ...], ...]]


_CARRIER_CACHE: dict[int, CarrierTables] = {}


def get_carrier(k: int) -> CarrierTables:
    _require(k >= 1, f"k must be >= 1, got {k}")
    cached = _CARRIER_CACHE.get(k)
    if cached is not None:
        return cached
    top = 2 * k + 2
    size = top + 1
    atoms = tuple(range(1, top))
    inv_p = tuple(u if (u <= 1 or u == top) else (u ^ 1) for u in range(size))

    meet_rows: list[tuple[int, ...]] = []
    join_rows: list[tuple[int, ...]] = []
    for u in range(size):
        m_row: list[int] = []
        j_row: list[int] = []
        for v in range(size):
            if u == BOT or v == BOT:
                m_row.append(BOT)
            elif u == top:
                m_row.append(v)
            elif v == top:
                m_row.append(u)
            elif u == v:
                m_row.append(u)
            else:
                m_row.append(BOT)

            if u == top or v == top:
                j_row.append(top)
            elif u == BOT:
                j_row.append(v)
            elif v == BOT:
                j_row.append(u)
            elif u == v:
                j_row.append(u)
            else:
                j_row.append(top)
        meet_rows.append(tuple(m_row))
        join_rows.append(tuple(j_row))

    meet_t = tuple(meet_rows)
    join_t = tuple(join_rows)
    op_tables: dict[tuple[bool, bool, bool], tuple[tuple[int, ...], ...]] = {}
    for is_j in (False, True):
        base = join_t if is_j else meet_t
        for lf in (False, True):
            for rf in (False, True):
                op_tables[(is_j, lf, rf)] = tuple(
                    tuple(
                        base[inv_p[u] if lf else u][inv_p[v] if rf else v]
                        for v in range(size)
                    )
                    for u in range(size)
                )

    ct = CarrierTables(
        k=k,
        top=top,
        size=size,
        atoms=atoms,
        inv_p=inv_p,
        meet=meet_t,
        join=join_t,
        op_tables=op_tables,
    )
    _CARRIER_CACHE[k] = ct
    return ct


def atom_val(orbit: int, neg: bool = False) -> int:
    _require(orbit >= 0, f"Negative orbit {orbit}")
    return 2 + 2 * orbit + (1 if neg else 0)


# Wire reference encoding:
#   ("inp", idx, flip)
#   ("gate", idx, flip)
#   ("const", kind, False)   where kind in {"bot", "top", "neut"}
WireRef = tuple[str, Any, bool]
GateRec = tuple[bool, WireRef, WireRef]  # (is_join, lhs, rhs)


class DagBuilder:
    """Straight-line binary-gate DAG builder with strict structural validation (F16)."""

    def __init__(self, n: int) -> None:
        _require(n >= 1, f"Arity n must be >= 1, got {n}")
        self.n = n
        self.gates: list[GateRec] = []

    def _validate_ref(self, ref: Any, max_gate_idx: int, label: str) -> None:
        if not isinstance(ref, tuple) or len(ref) != 3:
            raise ValueError(f"Malformed wire reference in {label}: {ref!r}")
        tag, idx, fl = ref
        if not isinstance(fl, bool):
            raise ValueError(f"Non-boolean wire flip in {label}: {ref!r}")
        if tag == "inp":
            if not isinstance(idx, int) or isinstance(idx, bool) or not (0 <= idx < self.n):
                raise ValueError(f"Input wire index out of range in {label}: {ref!r}")
        elif tag == "gate":
            if not isinstance(idx, int) or isinstance(idx, bool) or not (0 <= idx < max_gate_idx):
                raise ValueError(
                    f"Gate wire index {idx!r} not strictly earlier than {max_gate_idx} in {label}"
                )
        elif tag == "const":
            if idx not in ("bot", "top", "neut") or fl is not False:
                raise ValueError(f"Illegal constant wire in {label}: {ref!r}")
        else:
            raise ValueError(f"Unknown wire tag {tag!r} in {label}")

    def validate(self, out_ref: WireRef) -> None:
        """Verify structural acyclicity, valid wire tags, legal indices, and valid output (F16)."""
        for gi, rec in enumerate(self.gates):
            if not isinstance(rec, tuple) or len(rec) != 3 or not isinstance(rec[0], bool):
                raise ValueError(f"Malformed gate record at index {gi}: {rec!r}")
            _, lhs, rhs = rec
            self._validate_ref(lhs, gi, f"gate[{gi}].lhs")
            self._validate_ref(rhs, gi, f"gate[{gi}].rhs")
        self._validate_ref(out_ref, len(self.gates), "out_ref")

    def inp(self, idx: int, flip: bool = False) -> WireRef:
        _require(isinstance(idx, int) and not isinstance(idx, bool) and 0 <= idx < self.n, f"Bad inp {idx}")
        return ("inp", idx, bool(flip))

    def const_wire(self, kind: str) -> WireRef:
        _require(kind in ("bot", "top", "neut"), f"Invalid constant wire kind: {kind!r}")
        return ("const", kind, False)

    def flip_ref(self, ref: WireRef) -> WireRef:
        self._validate_ref(ref, len(self.gates), "flip_ref")
        tag, idx, fl = ref
        if tag == "const":
            return ref
        return (tag, idx, not fl)

    def meet(self, lhs: WireRef, rhs: WireRef) -> WireRef:
        gid = len(self.gates)
        self._validate_ref(lhs, gid, f"meet[{gid}].lhs")
        self._validate_ref(rhs, gid, f"meet[{gid}].rhs")
        self.gates.append((False, lhs, rhs))
        return ("gate", gid, False)

    def join(self, lhs: WireRef, rhs: WireRef) -> WireRef:
        gid = len(self.gates)
        self._validate_ref(lhs, gid, f"join[{gid}].lhs")
        self._validate_ref(rhs, gid, f"join[{gid}].rhs")
        self.gates.append((True, lhs, rhs))
        return ("gate", gid, False)

    def meet_all(self, refs: Sequence[WireRef]) -> WireRef:
        _require(len(refs) >= 1, "meet_all requires at least one reference")
        cur = refs[0]
        for ref in refs[1:]:
            cur = self.meet(cur, ref)
        return cur

    def meet_all_balanced(self, refs: Sequence[WireRef]) -> WireRef:
        """Balanced binary meet tree of depth ceil_log2(len(refs)) using len(refs) - 1 meets."""
        _require(len(refs) >= 1, "meet_all_balanced requires at least one reference")
        layer = list(refs)
        while len(layer) > 1:
            nxt: list[WireRef] = []
            i = 0
            while i + 1 < len(layer):
                nxt.append(self.meet(layer[i], layer[i + 1]))
                i += 2
            if i < len(layer):
                nxt.append(layer[i])
            layer = nxt
        return layer[0]

    def meet_all_kraft(self, weighted_refs: Sequence[tuple[WireRef, int]]) -> WireRef:
        """Combine (ref, depth) items using len - 1 meets with depth <= ceil_log2(sum 2^d_i)."""
        _require(len(weighted_refs) >= 1, "meet_all_kraft requires >= 1 item")
        items = sorted(weighted_refs, key=lambda pair: -pair[1])
        total_w = sum(1 << d for _, d in items)
        height = ceil_log2(total_w)
        cap = 1 << height

        # Assign aligned intervals [pos, pos + 2^d) in decreasing power-of-two order.
        intervals: list[tuple[int, int, WireRef]] = []
        pos = 0
        for ref, d in items:
            w = 1 << d
            _require(pos % w == 0 and pos + w <= cap, "Kraft alignment invariant violated")
            intervals.append((pos, pos + w, ref))
            pos += w

        def _build_node(lo: int, hi: int, lo_idx: int, hi_idx: int) -> WireRef | None:
            if lo_idx >= hi_idx:
                return None
            if hi_idx - lo_idx == 1:
                return intervals[lo_idx][2]
            mid = (lo + hi) // 2
            split = lo_idx
            while split < hi_idx and intervals[split][1] <= mid:
                split += 1
            left_ref = _build_node(lo, mid, lo_idx, split)
            right_ref = _build_node(mid, hi, split, hi_idx)
            if left_ref is None:
                return right_ref
            if right_ref is None:
                return left_ref
            return self.meet(left_ref, right_ref)

        res = _build_node(0, cap, 0, len(intervals))
        _require(res is not None, "Kraft tree produced empty output")
        assert res is not None
        return res

    def gate_depths(self, out_ref: WireRef) -> tuple[int, list[int]]:
        """Return (output_depth, list_of_gate_depths) where inputs/constants have depth 0."""
        self.validate(out_ref)
        depths: list[int] = [0] * len(self.gates)

        def _rd(ref: WireRef) -> int:
            return depths[ref[1]] if ref[0] == "gate" else 0

        for gi, (_, lhs, rhs) in enumerate(self.gates):
            depths[gi] = 1 + max(_rd(lhs), _rd(rhs))
        return _rd(out_ref), depths

    def is_leaf_p(self, out_ref: WireRef) -> bool:
        self.validate(out_ref)
        for _, lhs, rhs in self.gates:
            if (lhs[0] == "gate" and lhs[2]) or (rhs[0] == "gate" and rhs[2]):
                return False
        return not (out_ref[0] == "gate" and out_ref[2])

    def is_constant_free(self, out_ref: WireRef) -> bool:
        self.validate(out_ref)
        for _, lhs, rhs in self.gates:
            if lhs[0] == "const" or rhs[0] == "const":
                return False
        return out_ref[0] != "const"

    def is_e_only(self, out_ref: WireRef) -> bool:
        """Return True iff every constant wire in the DAG is constant e ('neut') (L01)."""
        self.validate(out_ref)
        for _, lhs, rhs in self.gates:
            if (lhs[0] == "const" and lhs[1] != "neut") or (rhs[0] == "const" and rhs[1] != "neut"):
                return False
        return not (out_ref[0] == "const" and out_ref[1] != "neut")

    def count_joins(self, out_ref: WireRef) -> int:
        self.validate(out_ref)
        return sum(1 for is_j, _, _ in self.gates if is_j)

    def eval_with_trace(
        self, ct: CarrierTables, x: Sequence[int], out_ref: WireRef
    ) -> tuple[int, list[int]]:
        self.validate(out_ref)
        inv_p = ct.inv_p
        meet_t = ct.meet
        join_t = ct.join
        top_v = ct.top
        vals: list[int] = [0] * len(self.gates)

        for gi, (is_j, lhs, rhs) in enumerate(self.gates):
            lt, li, lf = lhs
            if lt == "gate":
                u = vals[li]
            elif lt == "inp":
                u = x[li]
            else:
                u = BOT if li == "bot" else (NEUT if li == "neut" else top_v)
            if lf:
                u = inv_p[u]

            rt, ri, rf = rhs
            if rt == "gate":
                v = vals[ri]
            elif rt == "inp":
                v = x[ri]
            else:
                v = BOT if ri == "bot" else (NEUT if ri == "neut" else top_v)
            if rf:
                v = inv_p[v]

            vals[gi] = join_t[u][v] if is_j else meet_t[u][v]

        ot, oi, of = out_ref
        if ot == "gate":
            res = vals[oi]
        elif ot == "inp":
            res = x[oi]
        else:
            res = BOT if oi == "bot" else (NEUT if oi == "neut" else top_v)
        if of:
            res = inv_p[res]
        return res, vals

    def compile_fast(
        self, ct: CarrierTables, out_ref: WireRef
    ) -> tuple[list[int], list[tuple[int, tuple[tuple[int, ...], ...], int, int]], int, bool]:
        """Pre-compile validated DAG to branch-free integer-indexed lookup operations."""
        self.validate(out_ref)
        n = self.n
        c_bot, c_neut, c_top = n, n + 1, n + 2
        g_off = n + 3
        buf = [0] * (g_off + len(self.gates))
        buf[c_bot] = BOT
        buf[c_neut] = NEUT
        buf[c_top] = ct.top

        def _slot(ref: WireRef) -> tuple[int, bool]:
            rt, ri, rf = ref
            if rt == "inp":
                return ri, rf
            if rt == "gate":
                return g_off + ri, rf
            if ri == "bot":
                return c_bot, False
            if ri == "neut":
                return c_neut, False
            return c_top, False

        ops: list[tuple[int, tuple[tuple[int, ...], ...], int, int]] = []
        op_tables = ct.op_tables
        for gi, (is_j, lhs, rhs) in enumerate(self.gates):
            ls, lf = _slot(lhs)
            rs, rf = _slot(rhs)
            ops.append((g_off + gi, op_tables[(is_j, lf, rf)], ls, rs))
        oslot, oflip = _slot(out_ref)
        return buf, ops, oslot, oflip

    def eval(self, ct: CarrierTables, x: Sequence[int], out_ref: WireRef) -> int:
        res, _ = self.eval_with_trace(ct, x, out_ref)
        return res

    def is_target_pruned(
        self, blocks: Sequence[int], h: int, out_ref: WireRef
    ) -> tuple[bool, str]:
        """Check Lemma I1 IsTargetPruned: reachable, target=top, no bot gates, joins on distinct atoms (F08)."""
        self.validate(out_ref)
        b = len(blocks)
        ct = get_carrier(b)
        rep: list[int] = []
        for i, c in enumerate(blocks):
            rep.extend([atom_val(i, False)] * c)
        rep.extend([NEUT] * h)
        out_v, vals = self.eval_with_trace(ct, rep, out_ref)
        if out_v != ct.top:
            return False, f"target output is {out_v} != TOP ({ct.top})"

        reachable: set[int] = set()
        if out_ref[0] == "gate":
            stack = [out_ref[1]]
            while stack:
                gi = stack.pop()
                if gi in reachable:
                    continue
                reachable.add(gi)
                _, lhs, rhs = self.gates[gi]
                if lhs[0] == "gate":
                    stack.append(lhs[1])
                if rhs[0] == "gate":
                    stack.append(rhs[1])
        if len(reachable) != len(self.gates):
            return False, f"unreachable gates present: {len(self.gates) - len(reachable)}"

        def _rv(ref: WireRef) -> int:
            rt, ri, rf = ref
            if rt == "gate":
                v = vals[ri]
            elif rt == "inp":
                v = rep[ri]
            else:
                v = BOT if ri == "bot" else (NEUT if ri == "neut" else ct.top)
            return ct.inv_p[v] if rf else v

        for gi, (is_j, lhs, rhs) in enumerate(self.gates):
            if vals[gi] == BOT:
                return False, f"gate {gi} has BOT target value"
            if is_j:
                u, v = _rv(lhs), _rv(rhs)
                if not (NEUT <= u < ct.top and NEUT <= v < ct.top and u != v):
                    return False, f"join gate {gi} has non-distinct-atom target inputs ({u}, {v})"
        return True, "ok"


def _run_compiled(
    ct: CarrierTables,
    x: Sequence[int],
    buf: list[int],
    ops: list[tuple[int, tuple[tuple[int, ...], ...], int, int]],
    oslot: int,
    oflip: bool,
    n: int,
) -> int:
    buf[:n] = x
    for dst, tbl, ls, rs in ops:
        buf[dst] = tbl[buf[ls]][buf[rs]]
    res = buf[oslot]
    return ct.inv_p[res] if oflip else res


def expected_guard_val(
    ct: CarrierTables, blocks: Sequence[int], h: int, x: Sequence[int]
) -> int:
    """Exact guard specification on canonical cell with block sizes `blocks` and `h` neutrals."""
    m = sum(blocks)
    if all(x[i] == NEUT for i in range(m)):
        return NEUT
    for v in range(h):
        if x[m + v] != NEUT:
            return BOT
    seen_orbits = 0
    pos = 0
    for c in blocks:
        val = x[pos]
        if val <= NEUT or val >= ct.top:
            return BOT
        for j in range(1, c):
            if x[pos + j] != val:
                return BOT
        bit = 1 << ((val - 2) >> 1)
        if seen_orbits & bit:
            return BOT
        seen_orbits |= bit
        pos += c
    return ct.top


# ---------------------------------------------------------------------------
# 2. Exact Closed-Form Complexity Formulas (Wave I Complete Classification & R28 T6.2(ii))
# ---------------------------------------------------------------------------


def b0_base(b: int, m: int) -> int:
    return 2 * b * b + 2 * (m - b)


def d0_base(b: int, m: int, h: int) -> int:
    return b0_base(b, m) + h - 1 + (2 if h >= 1 else 0)


def exact_s_dag_lower(b: int, c0: int, m: int, h: int) -> int:
    """Theorem I lower-bound closed form."""
    n = m + h
    if b == 1:
        if h == 0:
            return n
        return (n + 1) if c0 == 1 else (n + 2)
    if b == 2:
        return n + 7
    base = 2 * b * b + n - b - 1 + (2 if h >= 1 else 0)
    return (base + 1) if h == 0 else base


def exact_s_dag(b: int, c0: int, m: int, h: int) -> int:
    """Theorem I upper-bound / exact closed form."""
    n = m + h
    if b == 1:
        if h == 0:
            return n
        if c0 == 1:
            return n + 1
        return n + 2
    if b == 2:
        return n + 7
    return 2 * b * b + n - b + (1 if h >= 1 else 0)


def exact_leaf_p_lower(b: int, c0: int, m: int, h: int) -> int:
    """Complete Theorem J lower-bound closed form (incl. Theorems C, D, E)."""
    n = m + h
    if b == 1:
        if h == 0:
            return 2 * n - 1
        return (n + 2) if c0 == 1 else (n + c0 + 3)
    if b == 2:
        if h == 0:
            return 13 if m == 2 else 2 * m + 8
        return d0_base(2, m, h) + 2  # Theorem E: 2m + h + 7
    if h == 0:
        return d0_base(b, m, 0) + 3 - (1 if m > b else 0)  # Theorem D: B_0 + 2 - [m > b]
    return d0_base(b, m, h) + 1  # Theorem C: B_0 + h + 2


def exact_leaf_p_upper(b: int, c0: int, m: int, h: int) -> int:
    """Complete Theorem J upper-bound closed form (b=1, J1, C2, C1)."""
    n = m + h
    if b == 1:
        if h == 0:
            return 2 * n - 1
        return (n + 2) if c0 == 1 else (n + c0 + 3)
    if b == 2:
        if h == 0:
            return 2 * m + 8 + (1 if m == 2 else 0)
        return 2 * m + h + 7
    return b0_base(b, m) + h + 2 - (1 if (h == 0 and m > b) else 0)


def exact_leaf_p_const_e(b: int, c0: int, m: int, h: int) -> int:
    """Theorem F exact S_DAG^{leaf-P, e}(k, g) closed form."""
    if b == 2 and h == 0:
        return 2 * m + 6 + (1 if m == 2 else 0)
    return exact_leaf_p_upper(b, c0, m, h)


def r28_t6_bounds(b: int, c0: int, m: int, h: int) -> tuple[int, int, int]:
    """Return (r28_lb, r28_ub_general, r28_ub_leaf_p) from Release #28 Theorem 6.2(ii) (F01)."""
    n = m + h
    lb = max(n - 1, b * b)  # F01: uniform max(n - 1, b^2) for ALL b >= 1
    if b == 1:
        if h == 0:
            return (lb, n, 2 * n - 1)
        if c0 == 1:
            return (lb, n + 1, n + 2)
        return (lb, n + 3, n + c0 + 3)
    ub_gen = 3 * b * b + n - 1
    ub_lp = 4 * b * b + 2 * m + h - 2 * b - 1
    return (lb, ub_gen, ub_lp)


# ---------------------------------------------------------------------------
# 3. Explicit DAG Constructions (Theorems I, J [J1, C2, C1], F [C3], H [Parallel/Kraft])
# ---------------------------------------------------------------------------


def _build_block_conjs(
    dag: DagBuilder, blocks: Sequence[int], *, neg: bool = False, balanced: bool = False
) -> tuple[list[WireRef], list[WireRef]]:
    conjs: list[WireRef] = []
    reps: list[WireRef] = []
    pos = 0
    for c in blocks:
        reps.append(dag.inp(pos, neg))
        lits = [dag.inp(pos + j, neg) for j in range(c)]
        conjs.append(dag.meet_all_balanced(lits) if balanced else dag.meet_all(lits))
        pos += c
    return conjs, reps


def _build_neutral_e(dag: DagBuilder, m: int, h: int, *, balanced: bool = False) -> WireRef:
    _require(h >= 1, "_build_neutral_e requires h >= 1")
    lits = [dag.inp(m + v, False) for v in range(h)]
    lits.append(dag.inp(m, True))
    return dag.meet_all_balanced(lits) if balanced else dag.meet_all(lits)


def build_theorem_i_dag(blocks: Sequence[int], h: int) -> tuple[DagBuilder, WireRef]:
    """Construct the exact optimal unrestricted binary-gate DAG of Theorem I."""
    b = len(blocks)
    m = sum(blocks)
    n = m + h
    _require(b >= 1 and all(c >= 1 for c in blocks) and h >= 0, "Invalid cell signature")
    dag = DagBuilder(n)

    if b == 1:
        c0 = blocks[0]
        z0 = dag.meet_all([dag.inp(j, False) for j in range(c0)])
        if h == 0:
            out = dag.join(z0, dag.flip_ref(z0))
        elif c0 == 1:
            e_det = _build_neutral_e(dag, 1, h)
            j_gate = dag.join(e_det, dag.inp(0, False))
            out = dag.meet(j_gate, dag.flip_ref(j_gate))
        else:
            e_det = _build_neutral_e(dag, c0, h)
            j_gate = dag.join(e_det, dag.inp(0, True))
            a_gate = dag.meet(z0, j_gate)
            out = dag.join(a_gate, dag.flip_ref(a_gate))
    elif b == 2 or h >= 1:
        z_list, u_list = _build_block_conjs(dag, blocks, neg=False)
        if h >= 1:
            e_det = _build_neutral_e(dag, m, h)
            t_cur = dag.join(e_det, u_list[0])
        else:
            t_cur = dag.join(u_list[0], dag.flip_ref(u_list[0]))
        for i in range(1, b):
            a_i = dag.meet(z_list[i], t_cur)
            t_cur = dag.join(a_i, dag.flip_ref(a_i))
        factors: list[WireRef] = [dag.flip_ref(z_list[0]), t_cur]
        for i in range(b):
            for j in range(i + 1, b):
                factors.append(dag.join(u_list[i], u_list[j]))
                factors.append(dag.join(u_list[i], dag.flip_ref(u_list[j])))
        w_gate = dag.meet_all(factors)
        out = dag.join(w_gate, dag.flip_ref(w_gate))
    else:
        z_list, u_list = _build_block_conjs(dag, blocks, neg=False)
        f_list: list[WireRef] = []
        for i in range(b):
            ip1 = (i + 1) % b
            ip2 = (i + 2) % b
            j12 = dag.join(u_list[ip1], u_list[ip2])
            mt = dag.meet(dag.flip_ref(z_list[i]), j12)
            f_list.append(dag.join(z_list[i], mt))
        s_list: list[WireRef] = []
        for i in range(b):
            ip1 = (i + 1) % b
            s_list.append(dag.meet(dag.flip_ref(z_list[ip1]), f_list[i]))
        h_list: list[WireRef] = []
        for i in range(b):
            im1 = (i - 1) % b
            h_list.append(dag.join(dag.flip_ref(s_list[im1]), s_list[i]))
        c_list: list[WireRef] = []
        for p in range(b):
            for r in range(p + 1, b):
                if (r - p) % b != 1 and (p - r) % b != 1:
                    pp1 = (p + 1) % b
                    rp1 = (r + 1) % b
                    jpr = dag.join(u_list[p], u_list[r])
                    mt = dag.meet(dag.flip_ref(u_list[rp1]), jpr)
                    c_list.append(dag.join(u_list[pp1], mt))
        v_gate = dag.meet_all(h_list + c_list)
        out = dag.meet(v_gate, dag.flip_ref(v_gate))

    exp_sz = exact_s_dag(b, blocks[0], m, h)
    _require(len(dag.gates) == exp_sz, f"Theorem I size mismatch {blocks}, h={h}: {len(dag.gates)} != {exp_sz}")
    _require(dag.is_constant_free(out), "Theorem I DAG must be constant-free")
    return dag, out


def build_theorem_h_parallel_dag(blocks: Sequence[int], h: int) -> tuple[DagBuilder, WireRef, int]:
    """Build size-optimal unrestricted DAG of depth O(log n) (Theorem H) and return (dag, out, depth)."""
    b = len(blocks)
    m = sum(blocks)
    n = m + h
    _require(b >= 1 and all(c >= 1 for c in blocks) and h >= 0, "Invalid cell signature")
    dag = DagBuilder(n)

    if b == 1:
        c0 = blocks[0]
        z0 = dag.meet_all_balanced([dag.inp(j, False) for j in range(c0)])
        if h == 0:
            out = dag.join(z0, dag.flip_ref(z0))
        elif c0 == 1:
            e_det = _build_neutral_e(dag, 1, h, balanced=True)
            j_gate = dag.join(e_det, dag.inp(0, False))
            out = dag.meet(j_gate, dag.flip_ref(j_gate))
        else:
            e_det = _build_neutral_e(dag, c0, h, balanced=True)
            j_gate = dag.join(e_det, dag.inp(0, True))
            a_gate = dag.meet(z0, j_gate)
            out = dag.join(a_gate, dag.flip_ref(a_gate))
    elif b == 2 or h >= 1:
        # Theorem H parallel mixed construction (2b^2 + n - b + 1 gates, depth <= ceil_log2(S + 1) + 5)
        z_list, u_list = _build_block_conjs(dag, blocks, neg=False, balanced=True)
        x = u_list[0]
        if h >= 1:
            e_det = _build_neutral_e(dag, m, h, balanced=True)
            b1 = dag.join(e_det, x)
            b1_d = 1 + ceil_log2(h + 1)
        else:
            b1 = dag.join(x, dag.flip_ref(x))
            b1_d = 1

        w_items: list[tuple[WireRef, int]] = [(dag.flip_ref(z_list[0]), ceil_log2(blocks[0]))]
        for i in range(1, b):
            bi_ref = b1 if i == 1 else dag.join(x, u_list[i - 1])
            bi_d = b1_d if i == 1 else 1
            ai = dag.meet(z_list[i], bi_ref)
            ti = dag.join(ai, dag.flip_ref(ai))
            ti_d = 2 + max(ceil_log2(blocks[i]), bi_d)
            w_items.append((ti, ti_d))

        for i in range(b):
            for j in range(i + 1, b):
                if not (i == 0 and 1 <= j <= b - 2):
                    w_items.append((dag.join(u_list[i], u_list[j]), 1))
                w_items.append((dag.join(u_list[i], dag.flip_ref(u_list[j])), 1))

        w_gate = dag.meet_all_kraft(w_items)
        out = dag.join(w_gate, dag.flip_ref(w_gate))
    else:
        # Rebalanced cyclic even construction (2b^2 + n - b gates, depth <= ceil_log2(S + 1) + 8)
        z_list, u_list = _build_block_conjs(dag, blocks, neg=False, balanced=True)
        z_d = [ceil_log2(c) for c in blocks]
        f_list: list[WireRef] = []
        f_d: list[int] = []
        for i in range(b):
            ip1 = (i + 1) % b
            ip2 = (i + 2) % b
            j12 = dag.join(u_list[ip1], u_list[ip2])
            mt = dag.meet(dag.flip_ref(z_list[i]), j12)
            f_list.append(dag.join(z_list[i], mt))
            f_d.append(2 + max(z_d[i], 1))
        s_list: list[WireRef] = []
        s_d: list[int] = []
        for i in range(b):
            ip1 = (i + 1) % b
            s_list.append(dag.meet(dag.flip_ref(z_list[ip1]), f_list[i]))
            s_d.append(1 + max(z_d[ip1], f_d[i]))
        v_items: list[tuple[WireRef, int]] = []
        for i in range(b):
            im1 = (i - 1) % b
            hi = dag.join(dag.flip_ref(s_list[im1]), s_list[i])
            v_items.append((hi, 1 + max(s_d[im1], s_d[i])))
        for p in range(b):
            for r in range(p + 1, b):
                if (r - p) % b != 1 and (p - r) % b != 1:
                    pp1 = (p + 1) % b
                    rp1 = (r + 1) % b
                    jpr = dag.join(u_list[p], u_list[r])
                    mt = dag.meet(dag.flip_ref(u_list[rp1]), jpr)
                    v_items.append((dag.join(u_list[pp1], mt), 3))
        v_gate = dag.meet_all_kraft(v_items)
        out = dag.meet(v_gate, dag.flip_ref(v_gate))

    exp_sz = exact_s_dag(b, blocks[0], m, h)
    _require(len(dag.gates) == exp_sz, f"Theorem H size mismatch {blocks}, h={h}: {len(dag.gates)} != {exp_sz}")
    depth, _ = dag.gate_depths(out)
    lb_d = ceil_log2(exp_sz + 1)
    slack = 3 if b == 1 else (5 if (b == 2 or h >= 1) else 8)
    _require(
        lb_d <= depth <= lb_d + slack,
        f"Theorem H depth bound violated for {blocks}, h={h}: depth={depth}, lb={lb_d}, slack={slack}",
    )
    return dag, out, depth


def build_theorem_h_leafp_parallel_dag(blocks: Sequence[int], h: int) -> tuple[DagBuilder, WireRef, int]:
    """Build size-optimal leaf-P DAG of depth <= ceil_log2(S + 1) + 14 across ALL regimes (P1-14)."""
    b = len(blocks)
    m = sum(blocks)
    n = m + h
    _require(b >= 1 and all(c >= 1 for c in blocks) and h >= 0, "Invalid cell signature")
    dag = DagBuilder(n)

    if b == 1:
        c0 = blocks[0]
        z0 = dag.meet_all_balanced([dag.inp(j, False) for j in range(c0)])
        nz0 = dag.meet_all_balanced([dag.inp(j, True) for j in range(c0)])
        if h == 0:
            out = dag.join(z0, nz0)
        elif c0 == 1:
            e_det = _build_neutral_e(dag, 1, h, balanced=True)
            out = dag.meet(dag.join(e_det, dag.inp(0, False)), dag.join(e_det, dag.inp(0, True)))
        else:
            e_det = _build_neutral_e(dag, c0, h, balanced=True)
            j0 = dag.join(z0, nz0)
            j1 = dag.join(e_det, dag.inp(0, False))
            j2 = dag.join(e_det, dag.inp(0, True))
            out = dag.meet(j0, dag.meet(j1, j2))
    elif b == 2 and h == 0:
        c0, c1 = blocks[0], blocks[1]
        if c0 >= 2:
            x_idxs = list(range(0, c0))
            y_idxs = list(range(c0, m))
        elif c1 >= 2:
            x_idxs = list(range(c0, m))
            y_idxs = list(range(0, c0))
        else:
            x_idxs = [0]
            y_idxs = [1]

        l_ref = dag.inp(x_idxs[0], False)
        r_ref = (
            dag.meet_all_balanced([dag.inp(j, False) for j in x_idxs[1:]])
            if len(x_idxs) >= 2
            else l_ref
        )
        n_ref = dag.meet_all_balanced([dag.inp(j, True) for j in x_idxs])
        y_ref = dag.meet_all_balanced([dag.inp(j, False) for j in y_idxs])
        py_ref = dag.meet_all_balanced([dag.inp(j, True) for j in y_idxs])
        x_rep, px_rep = dag.inp(x_idxs[0], False), dag.inp(x_idxs[0], True)
        y_rep, py_rep = dag.inp(y_idxs[0], False), dag.inp(y_idxs[0], True)

        u_g = dag.join(l_ref, n_ref)
        q_g = dag.meet(py_ref, u_g)
        v_g = dag.join(y_ref, q_g)
        s_g = dag.meet(n_ref, v_g)
        a_g = dag.join(r_ref, s_g)
        b_g = dag.join(y_ref, s_g)
        c_g = dag.join(l_ref, q_g)
        c_pos = dag.join(x_rep, y_rep)
        c_neg = dag.join(px_rep, py_rep)
        f_list = [a_g, b_g, c_g, c_pos, c_neg]
        _, gdepths = dag.gate_depths(f_list[-1])
        wfactors = [(f, gdepths[f[1]] if f[0] == "gate" else 0) for f in f_list]
        out = dag.meet_all_kraft(wfactors)
    elif b == 2 and h >= 1:
        z_list, u_list = _build_block_conjs(dag, blocks, neg=False, balanced=True)
        n_list, nu_list = _build_block_conjs(dag, blocks, neg=True, balanced=True)
        e_det = _build_neutral_e(dag, m, h, balanced=True)

        c_pos = dag.join(u_list[0], u_list[1])
        c_neg = dag.join(u_list[0], nu_list[1])
        c_g = dag.meet(c_pos, c_neg)
        q_g = dag.meet(n_list[0], c_g)
        h_g = dag.join(e_det, q_g)
        v_g = dag.meet(n_list[1], h_g)
        t_g = dag.join(z_list[1], v_g)
        m_g = dag.meet(h_g, t_g)
        a_g = dag.meet(z_list[0], m_g)
        ap_g = dag.meet(n_list[0], m_g)
        out = dag.join(a_g, ap_g)
    else:
        # Parallelized C1 with Kraft-balanced M (exact size, IsTargetPruned, all b(b-1) buckets == 1, depth <= lb + 14)
        coord_slices: list[list[int]] = []
        pos = 0
        for c in blocks:
            coord_slices.append(list(range(pos, pos + c)))
            pos += c
        if h == 0 and m > b:
            ns_idx = next(i for i, sl in enumerate(coord_slices) if len(sl) >= 2)
            if ns_idx != 0:
                coord_slices[0], coord_slices[ns_idx] = coord_slices[ns_idx], coord_slices[0]

        s = b - 1
        z_list_opt: list[WireRef | None] = [None] * b
        n_list = []
        u_pos = [dag.inp(sl[0], False) for sl in coord_slices]
        u_neg = [dag.inp(sl[0], True) for sl in coord_slices]
        l_ref_opt: WireRef | None = None
        r_ref_opt: WireRef | None = None

        for i, sl in enumerate(coord_slices):
            n_list.append(dag.meet_all_balanced([dag.inp(j, True) for j in sl]))
            if i == 0 and h == 0 and m > b:
                l_ref_opt = dag.inp(sl[0], False)
                r_ref_opt = dag.meet_all_balanced([dag.inp(j, False) for j in sl[1:]])
            else:
                z_list_opt[i] = dag.meet_all_balanced([dag.inp(j, False) for j in sl])

        if h >= 1:
            l_ref_opt = _build_neutral_e(dag, m, h, balanced=True)
            r_ref_opt = z_list_opt[0]
        elif m == b:
            l_ref_opt = z_list_opt[0]
            r_ref_opt = z_list_opt[0]

        assert l_ref_opt is not None and r_ref_opt is not None
        x_w = u_pos[0]
        z_s = z_list_opt[s]
        assert z_s is not None

        q_g = dag.meet(dag.meet(n_list[0], dag.join(x_w, z_s)), dag.join(x_w, n_list[s]))
        u_g = dag.join(l_ref_opt, q_g)

        v_arr: list[WireRef | None] = [None] * (s + 1)
        f_arr: list[WireRef | None] = [None] * (s + 1)
        v_arr[1] = dag.meet(n_list[1], u_g)
        z1 = z_list_opt[1]
        assert z1 is not None
        f_arr[1] = dag.join(z1, v_arr[1])

        z2 = z_list_opt[2]
        assert z2 is not None and v_arr[1] is not None
        v_arr[2] = dag.meet(
            dag.meet(n_list[2], dag.join(n_list[0], z1)),
            dag.join(n_list[0], v_arr[1]),
        )
        f_arr[2] = dag.join(z2, v_arr[2])

        for i in range(3, s + 1):
            z_i = z_list_opt[i]
            assert z_i is not None
            v_arr[i] = dag.meet(
                dag.meet(n_list[i], dag.join(u_neg[0], u_pos[i - 1])),
                dag.join(u_neg[0], u_neg[i - 1]),
            )
            f_arr[i] = dag.join(z_i, v_arr[i])

        factors: list[WireRef] = [f_arr[i] for i in range(1, s + 1) if f_arr[i] is not None]
        for i in range(1, s + 1):
            for j in range(i + 1, s + 1):
                factors.append(dag.join(u_neg[j], u_pos[i]))
                if i == 1 and j == 2:
                    v2, v1 = v_arr[2], v_arr[1]
                    assert v2 is not None and v1 is not None
                    factors.append(dag.join(v2, v1))
                else:
                    factors.append(dag.join(u_neg[j], u_neg[i]))

        _, gdepths = dag.gate_depths(factors[-1])
        wfactors = [(f, gdepths[f[1]] if f[0] == "gate" else 0) for f in factors]
        m_gate = dag.meet_all_kraft(wfactors)
        out = dag.join(dag.meet(r_ref_opt, m_gate), dag.meet(q_g, m_gate))

    exp_sz = exact_leaf_p_upper(b, blocks[0], m, h)
    _require(dag.is_leaf_p(out) and dag.is_constant_free(out), f"Parallel leaf-P violated IsLeafP: {blocks}, h={h}")
    _require(len(dag.gates) == exp_sz, f"Parallel leaf-P size mismatch {blocks}, h={h}: {len(dag.gates)} != {exp_sz}")
    pruned_ok, pruned_msg = dag.is_target_pruned(blocks, h, out)
    _require(pruned_ok, f"Parallel leaf-P not target-pruned for {blocks}, h={h}: {pruned_msg}")
    depth, _ = dag.gate_depths(out)
    lb_d = ceil_log2(exp_sz + 1)
    _require(
        lb_d <= depth <= lb_d + 14,
        f"Parallel leaf-P depth bound violated for {blocks}, h={h}: depth={depth}, lb={lb_d}",
    )
    return dag, out, depth


def build_c1_dag(blocks: Sequence[int], h: int) -> tuple[DagBuilder, WireRef]:
    """Construction C1 (exact b >= 3 leaf-P DAG, size B_0 + h + 2 - [h=0 and m>b], all cross buckets == 1)."""
    b = len(blocks)
    m = sum(blocks)
    n = m + h
    _require(b >= 3 and all(c >= 1 for c in blocks) and h >= 0, "C1 requires b >= 3")

    # Compute block coordinate slices; if h == 0 and m > b, move a nonsingleton block to logical index 0.
    coord_slices: list[list[int]] = []
    pos = 0
    for c in blocks:
        coord_slices.append(list(range(pos, pos + c)))
        pos += c
    if h == 0 and m > b:
        ns_idx = next(i for i, sl in enumerate(coord_slices) if len(sl) >= 2)
        if ns_idx != 0:
            coord_slices[0], coord_slices[ns_idx] = coord_slices[ns_idx], coord_slices[0]

    dag = DagBuilder(n)
    s = b - 1
    z_list: list[WireRef | None] = [None] * b
    n_list: list[WireRef] = []
    l_ref: WireRef | None = None
    r_ref: WireRef | None = None

    for i, sl in enumerate(coord_slices):
        n_list.append(dag.meet_all([dag.inp(j, True) for j in sl]))
        if i == 0 and h == 0 and m > b:
            l_ref = dag.inp(sl[0], False)
            r_ref = dag.meet_all([dag.inp(j, False) for j in sl[1:]])
        else:
            z_list[i] = dag.meet_all([dag.inp(j, False) for j in sl])

    if h >= 1:
        l_ref = _build_neutral_e(dag, m, h)
        r_ref = z_list[0]
    elif m == b:
        l_ref = z_list[0]
        r_ref = z_list[0]

    assert l_ref is not None and r_ref is not None
    x = dag.inp(coord_slices[0][0], False)
    z_s = z_list[s]
    assert z_s is not None

    q_g = dag.meet(dag.meet(n_list[0], dag.join(x, z_s)), dag.join(x, n_list[s]))
    u_g = dag.join(l_ref, q_g)

    v_arr: list[WireRef | None] = [None] * (s + 1)
    f_arr: list[WireRef | None] = [None] * (s + 1)
    v_arr[1] = dag.meet(n_list[1], u_g)
    z1 = z_list[1]
    assert z1 is not None
    f_arr[1] = dag.join(z1, v_arr[1])

    for i in range(2, s + 1):
        d_i = v_arr[1] if i == 2 else n_list[i - 1]
        z_im1 = z_list[i - 1]
        z_i = z_list[i]
        assert d_i is not None and z_im1 is not None and z_i is not None
        v_arr[i] = dag.meet(dag.meet(n_list[i], dag.join(n_list[0], z_im1)), dag.join(n_list[0], d_i))
        f_arr[i] = dag.join(z_i, v_arr[i])

    factors: list[WireRef] = [f_arr[i] for i in range(1, s + 1) if f_arr[i] is not None]
    for i in range(1, s + 1):
        z_i = z_list[i]
        assert z_i is not None
        for j in range(i + 1, s + 1):
            factors.append(dag.join(n_list[j], z_i))
            if i == 1 and j == 2:
                v2, v1 = v_arr[2], v_arr[1]
                assert v2 is not None and v1 is not None
                factors.append(dag.join(v2, v1))
            else:
                factors.append(dag.join(n_list[j], n_list[i]))

    m_gate = dag.meet_all(factors)
    out = dag.join(dag.meet(r_ref, m_gate), dag.meet(q_g, m_gate))
    exp_sz = exact_leaf_p_upper(b, blocks[0], m, h)
    _require(dag.is_leaf_p(out) and dag.is_constant_free(out), "C1 violated IsLeafP/constant-free")
    _require(len(dag.gates) == exp_sz, f"C1 size mismatch {blocks}, h={h}: {len(dag.gates)} != {exp_sz}")
    pruned_ok, pruned_msg = dag.is_target_pruned(blocks, h, out)
    _require(pruned_ok, f"C1 not target-pruned for {blocks}, h={h}: {pruned_msg}")
    return dag, out


def build_c2_dag(blocks: Sequence[int], h: int) -> tuple[DagBuilder, WireRef]:
    """Construction C2 (exact b = 2, h >= 1 leaf-P DAG, 11-gate core, size 2m + h + 7)."""
    _require(len(blocks) == 2 and h >= 1 and all(c >= 1 for c in blocks), "C2 requires b = 2, h >= 1")
    m = sum(blocks)
    n = m + h
    dag = DagBuilder(n)
    z_list, u_list = _build_block_conjs(dag, blocks, neg=False)
    n_list, nu_list = _build_block_conjs(dag, blocks, neg=True)
    e_det = _build_neutral_e(dag, m, h)

    c_pos = dag.join(u_list[0], u_list[1])
    c_neg = dag.join(u_list[0], nu_list[1])
    c_g = dag.meet(c_pos, c_neg)
    q_g = dag.meet(n_list[0], c_g)
    h_g = dag.join(e_det, q_g)
    v_g = dag.meet(n_list[1], h_g)
    t_g = dag.join(z_list[1], v_g)
    m_g = dag.meet(h_g, t_g)
    a_g = dag.meet(z_list[0], m_g)
    ap_g = dag.meet(n_list[0], m_g)
    out = dag.join(a_g, ap_g)

    exp_sz = 2 * m + h + 7
    _require(dag.is_leaf_p(out) and dag.is_constant_free(out), "C2 violated IsLeafP/constant-free")
    _require(len(dag.gates) == exp_sz, f"C2 size mismatch {blocks}, h={h}: {len(dag.gates)} != {exp_sz}")
    pruned_ok, pruned_msg = dag.is_target_pruned(blocks, h, out)
    _require(pruned_ok, f"C2 not target-pruned for {blocks}, h={h}: {pruned_msg}")
    return dag, out


def build_theorem_j_dag(blocks: Sequence[int], h: int) -> tuple[DagBuilder, WireRef]:
    """Construct the exact optimal IsLeafP binary-gate DAG of Theorem J across ALL signatures."""
    b = len(blocks)
    m = sum(blocks)
    n = m + h
    _require(b >= 1 and all(c >= 1 for c in blocks) and h >= 0, "Invalid cell signature")

    if b == 1:
        dag = DagBuilder(n)
        c0 = blocks[0]
        z0 = dag.meet_all([dag.inp(j, False) for j in range(c0)])
        nz0 = dag.meet_all([dag.inp(j, True) for j in range(c0)])
        if h == 0:
            out = dag.join(z0, nz0)
        elif c0 == 1:
            e_det = _build_neutral_e(dag, 1, h)
            out = dag.meet(dag.join(e_det, dag.inp(0, False)), dag.join(e_det, dag.inp(0, True)))
        else:
            e_det = _build_neutral_e(dag, c0, h)
            j0 = dag.join(z0, nz0)
            j1 = dag.join(e_det, dag.inp(0, False))
            j2 = dag.join(e_det, dag.inp(0, True))
            out = dag.meet(j0, dag.meet(j1, j2))
        exp_sz = exact_leaf_p_upper(1, c0, m, h)
        _require(dag.is_leaf_p(out) and dag.is_constant_free(out) and len(dag.gates) == exp_sz, "b=1 J mismatch")
        return dag, out

    if b == 2 and h == 0:
        # Construction J1: exact split circuit (13 for m = 2; 2m + 8 for m >= 3)
        dag = DagBuilder(m)
        c0, c1 = blocks[0], blocks[1]
        if c0 >= 2:
            x_idxs = list(range(0, c0))
            y_idxs = list(range(c0, m))
        elif c1 >= 2:
            x_idxs = list(range(c0, m))
            y_idxs = list(range(0, c0))
        else:
            x_idxs = [0]
            y_idxs = [1]

        l_ref = dag.inp(x_idxs[0], False)
        r_ref = dag.meet_all([dag.inp(j, False) for j in x_idxs[1:]]) if len(x_idxs) >= 2 else l_ref
        n_ref = dag.meet_all([dag.inp(j, True) for j in x_idxs])
        y_ref = dag.meet_all([dag.inp(j, False) for j in y_idxs])
        py_ref = dag.meet_all([dag.inp(j, True) for j in y_idxs])
        x_rep, px_rep = dag.inp(x_idxs[0], False), dag.inp(x_idxs[0], True)
        y_rep, py_rep = dag.inp(y_idxs[0], False), dag.inp(y_idxs[0], True)

        u_g = dag.join(l_ref, n_ref)
        q_g = dag.meet(py_ref, u_g)
        v_g = dag.join(y_ref, q_g)
        s_g = dag.meet(n_ref, v_g)
        a_g = dag.join(r_ref, s_g)
        b_g = dag.join(y_ref, s_g)
        c_g = dag.join(l_ref, q_g)
        c_pos = dag.join(x_rep, y_rep)
        c_neg = dag.join(px_rep, py_rep)
        out = dag.meet_all([a_g, b_g, c_g, c_pos, c_neg])

        exp_sz = 13 if m == 2 else 2 * m + 8
        _require(dag.is_leaf_p(out) and dag.is_constant_free(out) and len(dag.gates) == exp_sz, "J1 mismatch")
        return dag, out

    if b == 2 and h >= 1:
        return build_c2_dag(blocks, h)

    return build_c1_dag(blocks, h)


def build_c3_const_e_dag(blocks: Sequence[int]) -> tuple[DagBuilder, WireRef]:
    """Construction C3 (Theorem F): exact EOnly leaf-P + e DAG for b = 2, h = 0 (2m + 6 + [m = 2])."""
    _require(len(blocks) == 2 and all(c >= 1 for c in blocks), "C3 requires b = 2")
    c0, c1 = blocks[0], blocks[1]
    m = c0 + c1
    if c0 >= 2:
        x_idxs = list(range(0, c0))
        y_idxs = list(range(c0, m))
    elif c1 >= 2:
        x_idxs = list(range(c0, m))
        y_idxs = list(range(0, c0))
    else:
        x_idxs = [0]
        y_idxs = [1]

    dag = DagBuilder(m)
    x_g = dag.meet_all([dag.inp(j, False) for j in x_idxs])
    y_g = dag.meet_all([dag.inp(j, False) for j in y_idxs])
    n_g = dag.meet_all([dag.inp(j, True) for j in y_idxs])
    if len(x_idxs) >= 2:
        l_ref = dag.inp(x_idxs[0], True)
        r_ref = dag.meet_all([dag.inp(j, True) for j in x_idxs[1:]])
    else:
        l_ref = dag.inp(x_idxs[0], True)
        r_ref = l_ref

    c_g = dag.join(x_g, n_g)
    a_g = dag.meet(l_ref, c_g)
    u_g = dag.join(x_g, a_g)
    b_g = dag.meet(y_g, u_g)
    v_g = dag.join(b_g, n_g)
    s_g = dag.meet(x_g, v_g)
    t_g = dag.join(s_g, b_g)
    d_g = dag.meet(r_ref, t_g)
    h_g = dag.join(d_g, dag.const_wire("neut"))
    w_g = dag.join(s_g, d_g)
    out = dag.meet(h_g, w_g)

    exp_sz = 11 if m == 2 else 2 * m + 6
    _require(len(dag.gates) == exp_sz, f"C3 size mismatch {blocks}: {len(dag.gates)} != {exp_sz}")
    _require(dag.is_leaf_p(out), "C3 must satisfy IsLeafP")
    _require(dag.is_e_only(out), "C3 must satisfy EOnly (no .cBot/.cTop)")
    return dag, out


# ---------------------------------------------------------------------------
# 4. Evaluation Helpers (Exhaustive R_k^n & Structured Block/Inconsistent States)
# ---------------------------------------------------------------------------


def eval_exhaustive_rn(
    dag: DagBuilder, out_ref: WireRef, blocks: Sequence[int], h: int, k: int
) -> int:
    """Verify exact guard semantics on all (2k+1)^n words of R_k^n plus bot^n and e^n boundaries."""
    ct = get_carrier(k)
    n = sum(blocks) + h
    buf, ops, oslot, oflip = dag.compile_fast(ct, out_ref)
    _require(dag.eval(ct, (BOT,) * n, out_ref) == BOT, f"bot^n safety failed for {blocks}, h={h}")
    _require(dag.eval(ct, (NEUT,) * n, out_ref) == NEUT, f"e^n safety failed for {blocks}, h={h}")
    _require(
        _run_compiled(ct, (BOT,) * n, buf, ops, oslot, oflip, n) == BOT
        and _run_compiled(ct, (NEUT,) * n, buf, ops, oslot, oflip, n) == NEUT,
        "Compiled evaluator boundary mismatch",
    )

    cnt = 0
    for x in itertools.product(ct.atoms, repeat=n):
        got = _run_compiled(ct, x, buf, ops, oslot, oflip, n)
        exp = expected_guard_val(ct, blocks, h, x)
        if got != exp:
            raise AssertionError(
                f"Guard mismatch (exhaustive) blocks={blocks} h={h} k={k} x={x}: got={got} exp={exp}"
            )
        cnt += 1
    return cnt


def eval_structured_states(
    dag: DagBuilder,
    out_ref: WireRef,
    blocks: Sequence[int],
    h: int,
    k: int,
    *,
    include_inconsistent: bool = True,
) -> int:
    """Verify all block-level combinations (consistent + inconsistent masks) & neutral patterns."""
    ct = get_carrier(k)
    b = len(blocks)
    m = sum(blocks)
    n = m + h
    buf, ops, oslot, oflip = dag.compile_fast(ct, out_ref)
    _require(dag.eval(ct, (BOT,) * n, out_ref) == BOT, f"bot^n safety failed for {blocks}, h={h}")
    _require(dag.eval(ct, (NEUT,) * n, out_ref) == NEUT, f"e^n safety failed for {blocks}, h={h}")
    _require(
        _run_compiled(ct, (BOT,) * n, buf, ops, oslot, oflip, n) == BOT
        and _run_compiled(ct, (NEUT,) * n, buf, ops, oslot, oflip, n) == NEUT,
        "Compiled evaluator boundary mismatch",
    )

    a0_pos = atom_val(0, False)
    a0_neg = atom_val(0, True)
    a1_pos = atom_val(1, False) if k >= 2 else a0_neg

    if h == 0:
        neut_cases: list[tuple[int, ...]] = [()]
    else:
        nc: list[tuple[int, ...]] = [
            (NEUT,) * h,
            (a0_pos,) + (NEUT,) * (h - 1),
            (a0_neg,) + (NEUT,) * (h - 1),
            (a0_pos,) * h,
        ]
        if h >= 2:
            nc.append((NEUT, a0_pos) + (NEUT,) * (h - 2))
            nc.append((a0_pos, a1_pos) + (NEUT,) * (h - 2))
        neut_cases = list(dict.fromkeys(nc))

    per_block_states: list[list[tuple[int, ...]]] = []
    for c in blocks:
        states: list[tuple[int, ...]] = [(val,) * c for val in ct.atoms]
        if include_inconsistent and c >= 2:
            states.append((a0_pos,) + (a0_neg,) * (c - 1))
            states.append((a0_pos,) + (NEUT,) * (c - 1))
            states.append((NEUT,) + (a0_pos,) * (c - 1))
            if k >= 2:
                states.append((a0_pos,) + (a1_pos,) * (c - 1))
        per_block_states.append(states)

    inv_p = ct.inv_p
    all_neut_h = (NEUT,) * h
    neut_info = [(nc_seg, nc_seg == all_neut_h) for nc_seg in neut_cases]

    cnt = 0
    for block_tup in itertools.product(*per_block_states):
        pos = 0
        for seg in block_tup:
            seg_len = len(seg)
            buf[pos : pos + seg_len] = seg
            pos += seg_len
        prefix_t = tuple(buf[:m])
        exp_when_neut_ok = expected_guard_val(ct, blocks, h, prefix_t + all_neut_h)
        exp_when_neut_bad = NEUT if exp_when_neut_ok == NEUT else BOT
        for nc_seg, is_all_neut in neut_info:
            if h:
                buf[m:n] = nc_seg
            for dst, tbl, ls, rs in ops:
                buf[dst] = tbl[buf[ls]][buf[rs]]
            got = inv_p[buf[oslot]] if oflip else buf[oslot]
            exp = exp_when_neut_ok if is_all_neut else exp_when_neut_bad
            if got != exp:
                raise AssertionError(
                    f"Guard mismatch (structured) blocks={blocks} h={h} k={k} "
                    f"x={prefix_t + nc_seg}: got={got} exp={exp}"
                )
            cnt += 1
    _require(b >= 1 and cnt > 0, "Empty structured evaluation set")
    return cnt


# ---------------------------------------------------------------------------
# 5. Verification Suites (Theorems I, J [C1/C2], N1, K/F/G/H, Benchmarks)
# ---------------------------------------------------------------------------


def verify_theorem_i() -> dict[str, Any]:
    """Verify all 4 Theorem I unrestricted binary-gate DAG constructions."""
    exhaustive_cases = 0
    exhaustive_evals = 0
    structured_cases = 0
    structured_evals = 0
    boundary_bot_checks = 0
    case_summaries: list[dict[str, Any]] = []

    for c0, h, k in (
        (1, 0, 1),
        (1, 0, 2),
        (2, 0, 2),
        (3, 0, 2),
        (1, 1, 2),
        (1, 2, 2),
        (1, 3, 2),
        (2, 1, 2),
        (2, 2, 2),
        (3, 1, 2),
        (2, 1, 3),
    ):
        dag, out = build_theorem_i_dag([c0], h)
        cnt = eval_exhaustive_rn(dag, out, [c0], h, k)
        exhaustive_cases += 1
        exhaustive_evals += cnt
        boundary_bot_checks += 1
        case_summaries.append(
            {
                "regime": "b=1",
                "blocks": [c0],
                "h": h,
                "k": k,
                "size": len(dag.gates),
                "mode": "exhaustive_rn",
                "evaluations": cnt,
            }
        )

    for blocks, h, k in (
        ([1, 1], 0, 2),
        ([1, 1], 0, 3),
        ([1, 1], 1, 2),
        ([1, 1], 1, 3),
        ([1, 1], 2, 2),
        ([2, 1], 0, 2),
        ([1, 2], 0, 2),
        ([2, 2], 0, 2),
        ([3, 1], 0, 2),
        ([2, 1], 1, 2),
        ([2, 2], 1, 2),
        ([2, 1], 2, 2),
    ):
        dag, out = build_theorem_i_dag(blocks, h)
        n = sum(blocks) + h
        if (2 * k + 1) ** n <= 16000:
            cnt = eval_exhaustive_rn(dag, out, blocks, h, k)
            exhaustive_cases += 1
            exhaustive_evals += cnt
            mode = "exhaustive_rn"
        else:
            cnt = eval_structured_states(dag, out, blocks, h, k, include_inconsistent=True)
            structured_cases += 1
            structured_evals += cnt
            mode = "structured_states"
        boundary_bot_checks += 1
        case_summaries.append(
            {
                "regime": "b=2",
                "blocks": list(blocks),
                "h": h,
                "k": k,
                "size": len(dag.gates),
                "mode": mode,
                "evaluations": cnt,
            }
        )

    for blocks, h, k, inc in (
        ([1, 1, 1], 0, 3, False),
        ([1, 1, 1], 0, 4, False),
        ([2, 1, 1], 0, 3, True),
        ([1, 2, 1], 0, 3, True),
        ([1, 1, 2], 0, 3, True),
        ([2, 2, 1], 0, 3, True),
        ([1, 1, 1], 1, 3, False),
        ([1, 1, 1], 1, 4, False),
        ([1, 1, 1], 2, 3, False),
        ([2, 1, 1], 1, 3, True),
        ([1, 2, 1], 1, 3, True),
        ([1, 1, 2], 1, 3, True),
        ([1, 1, 1, 1], 0, 4, False),
        ([1, 1, 1, 1], 0, 5, False),
        ([2, 1, 1, 1], 0, 4, True),
        ([1, 2, 1, 1], 0, 4, True),
        ([1, 1, 2, 1], 0, 4, True),
        ([1, 1, 1, 2], 0, 4, True),
        ([1, 1, 1, 1], 1, 4, False),
        ([1, 1, 1, 1], 1, 5, False),
        ([2, 1, 1, 1], 1, 4, True),
        ([1, 1, 1, 1, 1], 0, 5, False),
        ([2, 1, 1, 1, 1], 0, 5, True),
        ([1, 1, 1, 1, 1], 1, 5, False),
    ):
        dag, out = build_theorem_i_dag(blocks, h)
        cnt = eval_structured_states(dag, out, blocks, h, k, include_inconsistent=inc)
        structured_cases += 1
        structured_evals += cnt
        boundary_bot_checks += 1
        case_summaries.append(
            {
                "regime": f"b={len(blocks)}_{'even' if h == 0 else 'mixed'}",
                "blocks": list(blocks),
                "h": h,
                "k": k,
                "size": len(dag.gates),
                "mode": "structured_states",
                "evaluations": cnt,
            }
        )

    return {
        "finite_checks_passed": True,
        "failures": 0,
        "exhaustive_cases": exhaustive_cases,
        "exhaustive_rn_evaluations": exhaustive_evals,
        "structured_cases": structured_cases,
        "structured_state_evaluations": structured_evals,
        "boundary_bot_checks": boundary_bot_checks,
        "cases": case_summaries,
    }


def _verify_j2_direct_split_counterexample() -> dict[str, Any]:
    """Verify Seat 3 counterexample showing direct positive-block split of J2 fails across k = 2, 3, 4."""
    # Cell: b = 2, blocks = [1, 2], h = 1 (coords: 0 = u0, 1 = L of block 1, 2 = R of block 1, 3 = E)
    dag = DagBuilder(4)
    z0, nz0 = dag.inp(0, False), dag.inp(0, True)
    l_ref, r_ref = dag.inp(1, False), dag.inp(2, False)
    nz1 = dag.meet(dag.inp(1, True), dag.inp(2, True))
    e_det = _build_neutral_e(dag, 3, 1)

    t1 = dag.join(l_ref, nz1)  # direct split: L in first use
    c1 = dag.join(z0, l_ref)
    c2 = dag.join(z0, dag.inp(1, True))
    mp = dag.meet(dag.meet(c1, c2), t1)
    q_g = dag.meet(nz0, mp)
    h1 = dag.join(e_det, q_g)
    a_g = dag.meet(z0, h1)
    t0 = dag.join(a_g, q_g)
    out = dag.join(dag.meet(r_ref, t0), dag.meet(nz1, t0))  # R in final use

    witnesses_checked = 0
    for k in (2, 3, 4):
        ct = get_carrier(k)
        for orb in range(k):
            for neg in (False, True):
                a_v = atom_val(orb, neg)
                x = (NEUT, a_v, NEUT, NEUT)  # u0 = e, L = a, R = e, E = e -> required BOT, gets NEUT!
                _require(expected_guard_val(ct, [1, 2], 1, x) == BOT, "J2 split witness must require BOT")
                got = dag.eval(ct, x, out)
                _require(got == NEUT, f"Expected J2 direct split failure to output NEUT, got {got}")
                witnesses_checked += 1
    _require(witnesses_checked == 18, f"Expected 18 non-fixed choices across k=2,3,4, got {witnesses_checked}")
    return {"counterexample_verified": True, "nonfixed_choices_checked": witnesses_checked}


def verify_theorem_j() -> dict[str, Any]:
    """Verify all exact Theorem J IsLeafP DAG constructions (b = 1, J1, C2, C1)."""
    exhaustive_cases = 0
    exhaustive_evals = 0
    structured_cases = 0
    structured_evals = 0
    boundary_bot_checks = 0
    case_summaries: list[dict[str, Any]] = []

    # 1. b = 1 exact (2n - 1, n + 2, n + c0 + 3)
    for c0, h, k in (
        (1, 0, 2),
        (2, 0, 2),
        (3, 0, 2),
        (1, 1, 2),
        (1, 2, 2),
        (1, 3, 2),
        (2, 1, 2),
        (2, 2, 2),
        (3, 1, 2),
        (2, 1, 3),
    ):
        dag, out = build_theorem_j_dag([c0], h)
        cnt = eval_exhaustive_rn(dag, out, [c0], h, k)
        exhaustive_cases += 1
        exhaustive_evals += cnt
        boundary_bot_checks += 1
        case_summaries.append(
            {
                "regime": "b=1_exact",
                "blocks": [c0],
                "h": h,
                "k": k,
                "size": len(dag.gates),
                "is_leaf_p": True,
                "mode": "exhaustive_rn",
                "evaluations": cnt,
            }
        )

    # 2. Construction J1: b = 2, h = 0 exact (13 for m = 2; 2m + 8 split for m >= 3)
    for blocks, k in (
        ([1, 1], 2),
        ([1, 1], 3),
        ([2, 1], 2),
        ([1, 2], 2),
        ([2, 2], 2),
        ([3, 1], 2),
        ([1, 3], 2),
        ([2, 1], 3),
    ):
        dag, out = build_theorem_j_dag(blocks, 0)
        if sum(blocks) <= 4 and k == 2:
            cnt = eval_exhaustive_rn(dag, out, blocks, 0, k)
            exhaustive_cases += 1
            exhaustive_evals += cnt
            mode = "exhaustive_rn"
        else:
            cnt = eval_structured_states(dag, out, blocks, 0, k, include_inconsistent=True)
            structured_cases += 1
            structured_evals += cnt
            mode = "structured_states"
        boundary_bot_checks += 1
        case_summaries.append(
            {
                "regime": "J1_b=2_h=0_exact",
                "blocks": list(blocks),
                "h": 0,
                "k": k,
                "size": len(dag.gates),
                "is_leaf_p": True,
                "mode": mode,
                "evaluations": cnt,
            }
        )

    # 3. Construction C2: exact b = 2, h >= 1 (2m + h + 7, incl. 12-gate (2, 1, (1, 1)))
    for blocks, h, k in (
        ([1, 1], 1, 2),
        ([1, 1], 1, 3),
        ([1, 1], 2, 2),
        ([1, 1], 3, 2),
        ([2, 1], 1, 2),
        ([1, 2], 1, 2),
        ([2, 2], 1, 2),
        ([3, 1], 1, 2),
        ([2, 1], 2, 2),
        ([2, 1], 1, 3),
    ):
        dag, out = build_theorem_j_dag(blocks, h)
        if sum(blocks) + h <= 5 and k == 2:
            cnt = eval_exhaustive_rn(dag, out, blocks, h, k)
            exhaustive_cases += 1
            exhaustive_evals += cnt
            mode = "exhaustive_rn"
        else:
            cnt = eval_structured_states(dag, out, blocks, h, k, include_inconsistent=True)
            structured_cases += 1
            structured_evals += cnt
            mode = "structured_states"
        boundary_bot_checks += 1
        case_summaries.append(
            {
                "regime": "C2_b=2_h>=1_exact",
                "blocks": list(blocks),
                "h": h,
                "k": k,
                "size": len(dag.gates),
                "is_leaf_p": True,
                "mode": mode,
                "evaluations": cnt,
            }
        )

    # 4. Construction C1: exact unified b = 3, 4, 5 (h = 0 singleton & split; h = 1, 2)
    for blocks, h, k, inc in (
        ([1, 1, 1], 0, 3, False),
        ([1, 1, 1], 0, 4, False),
        ([2, 1, 1], 0, 3, True),
        ([1, 2, 1], 0, 3, True),
        ([1, 1, 2], 0, 3, True),
        ([2, 2, 1], 0, 3, True),
        ([1, 1, 1, 1], 0, 4, False),
        ([1, 1, 1, 1], 0, 5, False),
        ([2, 1, 1, 1], 0, 4, True),
        ([1, 2, 1, 1], 0, 4, True),
        ([1, 1, 2, 1], 0, 4, True),
        ([1, 1, 1, 2], 0, 4, True),
        ([1, 1, 1, 1, 1], 0, 5, False),
        ([2, 1, 1, 1, 1], 0, 5, True),
        ([1, 1, 1], 1, 3, False),
        ([1, 1, 1], 1, 4, False),
        ([1, 1, 1], 2, 3, False),
        ([2, 1, 1], 1, 3, True),
        ([1, 2, 1], 1, 3, True),
        ([1, 1, 2], 1, 3, True),
        ([1, 1, 1, 1], 1, 4, False),
        ([1, 1, 1, 1], 1, 5, False),
        ([2, 1, 1, 1], 1, 4, True),
        ([1, 1, 1, 1, 1], 1, 5, False),
    ):
        dag, out = build_theorem_j_dag(blocks, h)
        cnt = eval_structured_states(dag, out, blocks, h, k, include_inconsistent=inc)
        structured_cases += 1
        structured_evals += cnt
        boundary_bot_checks += 1
        case_summaries.append(
            {
                "regime": f"C1_b={len(blocks)}_{'h=0_split' if (h == 0 and sum(blocks) > len(blocks)) else ('h=0_exact' if h == 0 else 'h>=1_exact')}",
                "blocks": list(blocks),
                "h": h,
                "k": k,
                "size": len(dag.gates),
                "is_leaf_p": True,
                "mode": "structured_states",
                "evaluations": cnt,
            }
        )

    j2_split_ce = _verify_j2_direct_split_counterexample()

    return {
        "finite_checks_passed": True,
        "all_constructions_is_leaf_p": True,
        "failures": 0,
        "exhaustive_cases": exhaustive_cases,
        "exhaustive_rn_evaluations": exhaustive_evals,
        "structured_cases": structured_cases,
        "structured_state_evaluations": structured_evals,
        "boundary_bot_checks": boundary_bot_checks,
        "j2_direct_split_counterexample": j2_split_ce,
        "cases": case_summaries,
    }


def _audit_cross_buckets(
    dag: DagBuilder, out_ref: WireRef, blocks: Sequence[int], h: int
) -> dict[str, Any]:
    """Enforce IsTargetPruned (F08) and count surviving cross joins per signed cross bucket (i, j, flip)."""
    dag.validate(out_ref)
    pruned_ok, pruned_msg = dag.is_target_pruned(blocks, h, out_ref)
    if not pruned_ok:
        raise AssertionError(f"DAG failed IsTargetPruned check in _audit_cross_buckets: {pruned_msg}")

    b = len(blocks)
    ct = get_carrier(b)
    rep: list[int] = []
    for i, c in enumerate(blocks):
        rep.extend([atom_val(i, False)] * c)
    rep.extend([NEUT] * h)

    _, vals = dag.eval_with_trace(ct, rep, out_ref)

    def _ref_val(ref: WireRef) -> int:
        rt, ri, rf = ref
        if rt == "gate":
            v = vals[ri]
        elif rt == "inp":
            v = rep[ri]
        else:
            v = BOT if ri == "bot" else (NEUT if ri == "neut" else ct.top)
        return ct.inv_p[v] if rf else v

    buckets: dict[tuple[int, int, bool], int] = {
        (i, j, fl): 0 for i in range(b) for j in range(i + 1, b) for fl in (False, True)
    }
    for is_j, lhs, rhs in dag.gates:
        if not is_j:
            continue
        u = _ref_val(lhs)
        v = _ref_val(rhs)
        if u == NEUT or v == NEUT:
            continue
        ou, su = (u - 2) >> 1, bool((u - 2) & 1)
        ov, sv = (v - 2) >> 1, bool((v - 2) & 1)
        if ou == ov:
            continue
        i_lo, i_hi = (ou, ov) if ou < ov else (ov, ou)
        flip = su ^ sv
        buckets[(i_lo, i_hi, flip)] += 1

    total_buckets = b * (b - 1)
    size_1 = sum(1 for c in buckets.values() if c == 1)
    size_ge2 = sum(1 for c in buckets.values() if c >= 2)
    size_0 = sum(1 for c in buckets.values() if c == 0)
    _require(size_0 == 0, f"Empty cross bucket found: {buckets}")
    double_buckets = [
        f"({i},{j},{int(fl)})={cnt}"
        for (i, j, fl), cnt in sorted(buckets.items())
        if cnt >= 2
    ]
    return {
        "b": b,
        "h": h,
        "blocks": list(blocks),
        "size": len(dag.gates),
        "join_count": dag.count_joins(out_ref),
        "is_target_pruned": True,
        "total_signed_cross_buckets": total_buckets,
        "buckets_of_size_1": size_1,
        "buckets_of_size_ge2": size_ge2,
        "multi_join_buckets": double_buckets,
    }


def verify_negative_result_n1() -> dict[str, Any]:
    """Audit target-pruned signed cross buckets on C2 (b=2, h=1..3) and C1 (b=3..8, h=0..1, singleton & split)."""
    c2_audits: list[dict[str, Any]] = []
    for h in (1, 2, 3):
        dag, out = build_c2_dag([1, 1], h)
        rec = _audit_cross_buckets(dag, out, [1, 1], h)
        _require(
            rec["buckets_of_size_1"] == 2
            and rec["buckets_of_size_ge2"] == 0
            and rec["join_count"] <= (2 + 1) ** 2 - 2,
            f"N1 C2 mismatch for h={h}: {rec}",
        )
        c2_audits.append(rec)

    c1_audits: list[dict[str, Any]] = []
    for b in range(3, 9):
        for blocks, h in (([1] * b, 0), ([2] + [1] * (b - 1), 0), ([1] * b, 1)):
            dag, out = build_c1_dag(blocks, h)
            rec = _audit_cross_buckets(dag, out, blocks, h)
            tot = b * (b - 1)
            _require(
                rec["buckets_of_size_1"] == tot
                and rec["buckets_of_size_ge2"] == 0
                and rec["multi_join_buckets"] == []
                and rec["join_count"] == b * b + 1 <= (b + 1) ** 2 - 2,
                f"N1 C1 mismatch for blocks={blocks}, h={h}: {rec}",
            )
            c1_audits.append(rec)

    return {
        "heuristic_refuted": True,
        "all_buckets_size_1_achieved": True,
        "c2_audits_count": len(c2_audits),
        "c1_audits_count": len(c1_audits),
        "total_audits": len(c2_audits) + len(c1_audits),
        "c2_audits": c2_audits,
        "c1_audits": c1_audits,
    }


def eliminate_bot_top(dag: DagBuilder, out_ref: WireRef) -> tuple[DagBuilder, WireRef]:
    """Bottom-up {bot, top} constant elimination (Theorem K2), preserving IsLeafP & size <=."""
    dag.validate(out_ref)
    new_dag = DagBuilder(dag.n)
    mapping: list[WireRef] = []

    def _resolve(ref: WireRef) -> WireRef:
        rt, ri, rf = ref
        if rt == "gate":
            base = mapping[ri]
            return new_dag.flip_ref(base) if rf else base
        return ref

    for is_j, lhs, rhs in dag.gates:
        u = _resolve(lhs)
        v = _resolve(rhs)
        if is_j:
            if u[0] == "const" and u[1] == "bot":
                mapping.append(v)
            elif v[0] == "const" and v[1] == "bot":
                mapping.append(u)
            elif (u[0] == "const" and u[1] == "top") or (v[0] == "const" and v[1] == "top"):
                mapping.append(("const", "top", False))
            else:
                mapping.append(new_dag.join(u, v))
        else:
            if u[0] == "const" and u[1] == "top":
                mapping.append(v)
            elif v[0] == "const" and v[1] == "top":
                mapping.append(u)
            elif (u[0] == "const" and u[1] == "bot") or (v[0] == "const" and v[1] == "bot"):
                mapping.append(("const", "bot", False))
            else:
                mapping.append(new_dag.meet(u, v))

    new_out = _resolve(out_ref)
    new_dag.validate(new_out)
    _require(len(new_dag.gates) <= len(dag.gates), "K2 elimination increased gate count")
    return new_dag, new_out


def verify_k2_elimination_structural(
    dag: DagBuilder, out_ref: WireRef, elim_dag: DagBuilder, elim_out: WireRef, ct: CarrierTables
) -> tuple[int, bool]:
    """Verify F09: zero {bot,top} constants in gate operands, constant output only for constant functions, and IsLeafP."""
    elim_dag.validate(elim_out)
    for gi, (_, lhs, rhs) in enumerate(elim_dag.gates):
        _require(
            not (lhs[0] == "const" and lhs[1] in ("bot", "top")),
            f"F09: residual bot/top constant in eliminated gate[{gi}].lhs",
        )
        _require(
            not (rhs[0] == "const" and rhs[1] in ("bot", "top")),
            f"F09: residual bot/top constant in eliminated gate[{gi}].rhs",
        )
    if dag.is_leaf_p(out_ref):
        _require(elim_dag.is_leaf_p(elim_out), "F09: eliminate_bot_top broke IsLeafP")

    full_dom = tuple(range(ct.size))
    outputs: set[int] = set()
    evals = 0
    for x in itertools.product(full_dom, repeat=dag.n):
        v_orig = dag.eval(ct, x, out_ref)
        v_elim = elim_dag.eval(ct, x, elim_out)
        _require(v_orig == v_elim, f"K2 semantic mismatch at x={x}: {v_orig} != {v_elim}")
        outputs.add(v_orig)
        evals += 1

    is_const_fn = len(outputs) == 1
    if elim_out[0] == "const" and elim_out[1] in ("bot", "top"):
        _require(is_const_fn, "F09: non-constant function reduced to bot/top constant output")
    return evals, is_const_fn


def _verify_theorem_g_elementary_reductions() -> dict[str, Any]:
    """Verify Theorem G elementary orbit-reduction count (<= 1 non-bottom image on bad words with r > b)."""
    # Canonical test: words of length n occupying r = b + 1 orbits on R_{b+1}^n
    bad_words_checked = 0
    reductions_checked = 0
    max_nonbottom_observed = 0
    for b, blocks, h in ((2, [1, 1], 1), (2, [2, 1], 1), (3, [1, 1, 1], 1)):
        r = b + 1
        n = sum(blocks) + h
        ct = get_carrier(r)
        # Enumerate words occupying ALL r orbits (0..r-1)
        for x in itertools.product(ct.atoms, repeat=n):
            orbs = {(v - 2) >> 1 for v in x if v >= 2}
            if len(orbs) != r:
                continue
            _require(expected_guard_val(ct, blocks, h, x) == BOT, "r > b word must require BOT")
            bad_words_checked += 1
            non_bot_images = 0

            # r orbit erasures
            for o_erase in range(r):
                mapped = tuple(NEUT if (v >= 2 and ((v - 2) >> 1) == o_erase) else v for v in x)
                reductions_checked += 1
                if expected_guard_val(ct, blocks, h, mapped) != BOT:
                    non_bot_images += 1

            # 2 * comb(r, 2) signed orbit mergers (merge hi -> lo with flip in {False, True})
            for o_lo in range(r):
                for o_hi in range(o_lo + 1, r):
                    for fl in (False, True):
                        mapped_l: list[int] = []
                        for v in x:
                            if v >= 2 and ((v - 2) >> 1) == o_hi:
                                s = bool((v - 2) & 1) ^ fl
                                mapped_l.append(atom_val(o_lo, s))
                            else:
                                mapped_l.append(v)
                        reductions_checked += 1
                        if expected_guard_val(ct, blocks, h, tuple(mapped_l)) != BOT:
                            non_bot_images += 1

            if non_bot_images > max_nonbottom_observed:
                max_nonbottom_observed = non_bot_images
            _require(
                non_bot_images <= 1,
                f"Theorem G violation: bad word {x} had {non_bot_images} non-bottom reductions",
            )
    return {
        "finite_checks_passed": True,
        "bad_words_checked": bad_words_checked,
        "elementary_reductions_checked": reductions_checked,
        "max_nonbottom_reductions_observed": max_nonbottom_observed,
    }


def _verify_c_opt_ge_one() -> dict[str, Any]:
    """Exhaustively confirm no size<=3 depth<=2 constant-free DAG guards (b=1, c0=1, h=1) on M_1 (C_opt >= 1)."""
    ct = get_carrier(1)
    words = tuple(itertools.product(ct.atoms, repeat=2))
    target = tuple(expected_guard_val(ct, [1], 1, w) for w in words)

    # All 4 input literals on n = 2: x0, Px0, x1, Px1
    lit_tables: list[tuple[int, ...]] = [
        tuple(w[0] for w in words),
        tuple(ct.inv_p[w[0]] for w in words),
        tuple(w[1] for w in words),
        tuple(ct.inv_p[w[1]] for w in words),
    ]
    # All distinct depth-1 gate functions (meet or join of any two literals)
    depth1_list: list[tuple[int, ...]] = []
    seen_d1: set[tuple[int, ...]] = set()
    for is_j in (False, True):
        tbl = ct.join if is_j else ct.meet
        for i in range(4):
            ti = lit_tables[i]
            for j in range(i, 4):
                tj = lit_tables[j]
                ft = tuple(tbl[ti[p]][tj[p]] for p in range(len(words)))
                if ft not in seen_d1:
                    seen_d1.add(ft)
                    depth1_list.append(ft)
                    _require(ft != target, "Found impossible size-1 exact guard for b=1,c0=1,h=1")
                    _require(
                        tuple(ct.inv_p[v] for v in ft) != target,
                        "Found impossible flipped size-1 exact guard for b=1,c0=1,h=1",
                    )

    # Every size-3 depth<=2 DAG has at most two depth-1 gates (g0, g1) feeding a depth-2 output gate g2
    candidates_checked = 0
    for idx0 in range(len(depth1_list)):
        g0 = depth1_list[idx0]
        pg0 = tuple(ct.inv_p[v] for v in g0)
        for idx1 in range(idx0, len(depth1_list)):
            g1 = depth1_list[idx1]
            pg1 = tuple(ct.inv_p[v] for v in g1)
            wires = lit_tables + [g0, pg0, g1, pg1]
            for is_j in (False, True):
                tbl = ct.join if is_j else ct.meet
                for a in range(len(wires)):
                    wa = wires[a]
                    for b_i in range(a, len(wires)):
                        wb = wires[b_i]
                        out_t = tuple(tbl[wa[p]][wb[p]] for p in range(len(words)))
                        out_p = tuple(ct.inv_p[v] for v in out_t)
                        candidates_checked += 2
                        _require(
                            out_t != target and out_p != target,
                            "Found impossible size<=3 depth<=2 exact guard for b=1,c0=1,h=1",
                        )

    dag3, out3, dep3 = build_theorem_h_parallel_dag([1], 1)
    _require(len(dag3.gates) == 3 and dep3 == 3 and ceil_log2(3 + 1) == 2, "C_opt >= 1 witness mismatch")
    ev3 = eval_exhaustive_rn(dag3, out3, [1], 1, 1)
    return {
        "finite_checks_passed": True,
        "witness_signature": {"blocks": [1], "h": 1, "k": 1},
        "optimal_size": 3,
        "ceil_log2_s_plus_1": 2,
        "min_depth_achieved": dep3,
        "implied_c_opt_lower_bound": dep3 - 2,
        "distinct_depth1_functions": len(depth1_list),
        "depth_le2_size_le3_candidates_exhausted": candidates_checked,
        "depth3_witness_exhaustive_evals": ev3,
    }


def _verify_theorem_h_leafp_parallel_depth() -> dict[str, Any]:
    """Verify P1-14 parallelized size-optimal leaf-P DAGs (depth <= ceil_log2(S+1) + 14) + skewed asymptotics."""
    cases: list[dict[str, Any]] = []
    exhaustive_evals = 0
    structured_evals = 0
    for blocks, h, k in (
        ([1], 0, 2),
        ([3], 0, 2),
        ([1], 2, 2),
        ([2], 1, 2),
        ([1, 1], 0, 2),
        ([2, 1], 0, 2),
        ([1, 1], 1, 2),
        ([2, 1], 1, 2),
        ([1, 1, 1], 0, 3),
        ([2, 1, 1], 0, 3),
        ([1, 1, 1], 1, 3),
        ([2, 1, 1], 1, 3),
        ([1, 1, 1, 1], 0, 4),
        ([1, 1, 1, 1], 1, 4),
        ([2, 1, 1, 1], 1, 4),
        ([1, 1, 1, 1, 1], 0, 5),
    ):
        dag, out, depth = build_theorem_h_leafp_parallel_dag(blocks, h)
        b = len(blocks)
        n = sum(blocks) + h
        sz = len(dag.gates)
        lb_d = ceil_log2(sz + 1)
        buckets_size_1: int | None = None
        multi_join_buckets: list[str] = []
        if b >= 3 or (b == 2 and h >= 1):
            ba = _audit_cross_buckets(dag, out, blocks, h)
            _require(
                ba["buckets_of_size_1"] == b * (b - 1) and ba["buckets_of_size_ge2"] == 0,
                f"Parallel leaf-P C1/C2 lost singleton buckets on {blocks}, h={h}: {ba}",
            )
            buckets_size_1 = ba["buckets_of_size_1"]
            cross_regime = "c1_c2_all_singleton"
        elif b == 2 and h == 0:
            # R3-P1-01: Lemma 4.6 forces (2, 2) signed cross-bucket multiplicities in b = 2, h = 0.
            ba = _audit_cross_buckets(dag, out, blocks, h)
            _require(
                ba["buckets_of_size_1"] == 0
                and ba["buckets_of_size_ge2"] == 2
                and ba["multi_join_buckets"] == ["(0,1,0)=2", "(0,1,1)=2"],
                f"Parallel leaf-P b=2,h=0 expected (2,2) cross buckets on {blocks}: {ba}",
            )
            buckets_size_1 = 0
            multi_join_buckets = list(ba["multi_join_buckets"])
            cross_regime = "j1_b2_h0_pair_2_2"
        else:
            cross_regime = "b1_no_cross_buckets"
        if (2 * k + 1) ** n <= 10000:
            ev = eval_exhaustive_rn(dag, out, blocks, h, k)
            exhaustive_evals += ev
            mode = "exhaustive_rn"
        else:
            inc = any(c >= 2 for c in blocks)
            ev = eval_structured_states(dag, out, blocks, h, k, include_inconsistent=inc)
            structured_evals += ev
            mode = "structured_states"
        cases.append(
            {
                "blocks": list(blocks),
                "h": h,
                "k": k,
                "size": sz,
                "depth": depth,
                "ceil_log2_s_plus_1": lb_d,
                "additive_overhead": depth - lb_d,
                "is_leaf_p": True,
                "is_target_pruned": True,
                "cross_bucket_regime": cross_regime,
                "buckets_of_size_1": buckets_size_1,
                "multi_join_buckets": multi_join_buckets,
                "mode": mode,
                "evaluations": ev,
            }
        )

    asymptotic_cases: list[dict[str, Any]] = []
    for blocks, h in (
        ([500, 1, 1], 0),
        ([500, 1, 1], 500),
        ([1, 1, 500], 0),
        ([100, 100, 100, 100], 0),
        ([1000] + [1] * 30, 0),
        ([1000] + [1] * 30, 1000),
        ([1] * 40, 0),
        ([1] * 40, 500),
    ):
        dag, out, depth = build_theorem_h_leafp_parallel_dag(blocks, h)
        b = len(blocks)
        sz = len(dag.gates)
        lb_d = ceil_log2(sz + 1)
        ba = _audit_cross_buckets(dag, out, blocks, h)
        _require(
            ba["buckets_of_size_1"] == b * (b - 1),
            f"Asymptotic parallel leaf-P lost singleton buckets: b={b}, h={h}",
        )
        asymptotic_cases.append(
            {
                "b": b,
                "m": sum(blocks),
                "h": h,
                "size": sz,
                "depth": depth,
                "ceil_log2_s_plus_1": lb_d,
                "additive_overhead": depth - lb_d,
                "buckets_of_size_1": ba["buckets_of_size_1"],
            }
        )

    max_ov = max(
        max(c["additive_overhead"] for c in cases),
        max(c["additive_overhead"] for c in asymptotic_cases),
    )
    _require(max_ov <= 14, f"Parallel leaf-P depth overhead exceeded +14: {max_ov}")
    return {
        "finite_checks_passed": True,
        "c1_c2_all_singleton_buckets_verified": True,
        "j1_b2_h0_buckets_2_2_verified": True,
        "cases_verified": len(cases),
        "asymptotic_cases_verified": len(asymptotic_cases),
        "exhaustive_rn_evaluations": exhaustive_evals,
        "structured_state_evaluations": structured_evals,
        "max_additive_overhead": max_ov,
        "cases": cases,
        "asymptotic_cases": asymptotic_cases,
    }


def _verify_theorem_h_parallel_depth() -> dict[str, Any]:
    """Verify Theorem H parallel b=1 (+3), mixed/b=2 (+5), & cyclic even (+8) size-optimal DAGs (P1-13)."""
    cases: list[dict[str, Any]] = []
    exhaustive_evals = 0
    structured_evals = 0
    for blocks, h, k in (
        ([1], 0, 2),
        ([3], 0, 2),
        ([1], 2, 2),
        ([2], 1, 2),
        ([1, 1], 0, 2),
        ([2, 1], 0, 2),
        ([1, 1], 1, 2),
        ([2, 1], 1, 2),
        ([1, 1, 1], 0, 3),
        ([2, 1, 1], 0, 3),
        ([1, 1, 1], 1, 3),
        ([2, 1, 1], 1, 3),
        ([1, 1, 1, 1], 0, 4),
        ([1, 1, 1, 1], 1, 4),
        ([2, 1, 1, 1], 1, 4),
        ([1, 1, 1, 1, 1], 0, 5),
    ):
        dag, out, depth = build_theorem_h_parallel_dag(blocks, h)
        n = sum(blocks) + h
        sz = len(dag.gates)
        lb_d = ceil_log2(sz + 1)
        if (2 * k + 1) ** n <= 10000:
            ev = eval_exhaustive_rn(dag, out, blocks, h, k)
            exhaustive_evals += ev
            mode = "exhaustive_rn"
        else:
            inc = any(c >= 2 for c in blocks)
            ev = eval_structured_states(dag, out, blocks, h, k, include_inconsistent=inc)
            structured_evals += ev
            mode = "structured_states"
        cases.append(
            {
                "blocks": list(blocks),
                "h": h,
                "k": k,
                "size": sz,
                "depth": depth,
                "ceil_log2_s_plus_1": lb_d,
                "additive_overhead": depth - lb_d,
                "mode": mode,
                "evaluations": ev,
            }
        )
    max_b1 = max(c["additive_overhead"] for c in cases if len(c["blocks"]) == 1)
    max_mixed = max(c["additive_overhead"] for c in cases if len(c["blocks"]) == 2 or (len(c["blocks"]) >= 3 and c["h"] >= 1))
    max_even = max(c["additive_overhead"] for c in cases if len(c["blocks"]) >= 3 and c["h"] == 0)
    _require(
        max_b1 <= 3 and max_mixed <= 5 and max_even <= 8,
        f"Theorem H overhead exceeded: b1={max_b1}, mixed={max_mixed}, even={max_even}",
    )
    return {
        "finite_checks_passed": True,
        "cases_verified": len(cases),
        "exhaustive_rn_evaluations": exhaustive_evals,
        "structured_state_evaluations": structured_evals,
        "max_b1_overhead": max_b1,
        "max_mixed_overhead": max_mixed,
        "max_even_overhead": max_even,
        "cases": cases,
    }


def verify_theorem_k_and_frontier() -> dict[str, Any]:
    """Verify b=0 impossibility, K2 elimination, Theorem F (C3), Theorem G, Theorem H, & R28 grid."""
    rng = random.Random(20261218)

    # 1. Standing b = 0 impossibility & T_0-safety
    b0_dag_cases = 0
    b0_scalar_evals = 0
    for k in (1, 2, 3):
        ct = get_carrier(k)
        for n in (1, 2, 3, 4, 5):
            for trial in range(4):
                dag = DagBuilder(n)
                refs: list[WireRef] = [dag.inp(i, False) for i in range(n)] + [
                    dag.inp(i, True) for i in range(n)
                ]
                leaf_p_only = (trial % 2 == 0)
                for _ in range(n + trial + 1):
                    lhs = rng.choice(refs)
                    rhs = rng.choice(refs)
                    if not leaf_p_only and rng.random() < 0.35:
                        lhs = dag.flip_ref(lhs)
                    if not leaf_p_only and rng.random() < 0.35:
                        rhs = dag.flip_ref(rhs)
                    refs.append(dag.join(lhs, rhs) if rng.random() < 0.5 else dag.meet(lhs, rhs))
                final_out = refs[-1]
                _require(dag.eval(ct, (NEUT,) * n, final_out) == NEUT, "b=0 e^n closure failed")
                _require(dag.eval(ct, (BOT,) * n, final_out) == BOT, "b=0 bot^n closure failed")
                b0_dag_cases += 1
                b0_scalar_evals += 2

    # 2. Theorem K2 {bot, top} constant elimination (F09 structural + semantic check)
    k2_dags_checked = 0
    k2_mk_evaluations = 0
    ct1 = get_carrier(1)
    for leaf_p_mode in (False, True):
        for trial in range(30):
            n = 2 if trial < 20 else 3
            dag = DagBuilder(n)
            refs = (
                [dag.inp(i, False) for i in range(n)]
                + [dag.inp(i, True) for i in range(n)]
                + [dag.const_wire("bot"), dag.const_wire("top")]
            )
            for _ in range(6):
                lhs = rng.choice(refs)
                rhs = rng.choice(refs)
                if not leaf_p_mode and rng.random() < 0.3:
                    lhs = dag.flip_ref(lhs)
                if not leaf_p_mode and rng.random() < 0.3:
                    rhs = dag.flip_ref(rhs)
                refs.append(dag.join(lhs, rhs) if rng.random() < 0.5 else dag.meet(lhs, rhs))
            out_ref = refs[-1]
            if leaf_p_mode:
                _require(dag.is_leaf_p(out_ref), "Generated K2 leaf-P fixture violated IsLeafP")
            elim_dag, elim_out = eliminate_bot_top(dag, out_ref)
            ev, _ = verify_k2_elimination_structural(dag, out_ref, elim_dag, elim_out, ct1)
            k2_mk_evaluations += ev
            k2_dags_checked += 1

    # 3. Theorem F / Construction C3: exact b = 2, h = 0 EOnly leaf-P + e (11 for m=2, 12 for m=3, 14 for m=4)
    c3_cases: list[dict[str, Any]] = []
    c3_rn_evals = 0
    c3_bot_checks = 0
    for blocks, k_list in (
        ([1, 1], (2, 3, 4)),
        ([2, 1], (2, 3)),
        ([1, 2], (2,)),
        ([2, 2], (2,)),
        ([3, 1], (2,)),
    ):
        dag_c3, out_c3 = build_c3_const_e_dag(blocks)
        for k in k_list:
            cnt = eval_exhaustive_rn(dag_c3, out_c3, blocks, 0, k)
            c3_rn_evals += cnt
            c3_bot_checks += 1
            c3_cases.append(
                {
                    "blocks": list(blocks),
                    "m": sum(blocks),
                    "k": k,
                    "constant_free_leaf_p_exact": exact_leaf_p_upper(2, blocks[0], sum(blocks), 0),
                    "const_e_leaf_p_exact": len(dag_c3.gates),
                    "is_leaf_p": True,
                    "e_only": True,
                    "boundary_bot_safe": True,
                    "exhaustive_rn_evaluations": cnt,
                }
            )

    # 4. Theorem G elementary orbit reductions
    thm_g = _verify_theorem_g_elementary_reductions()

    # 5. Theorem H parallel size-optimal log-depth DAGs (unrestricted +3/+5/+8, leaf-P +14, & C_opt >= 1)
    thm_h = _verify_theorem_h_parallel_depth()
    thm_h_lp = _verify_theorem_h_leafp_parallel_depth()
    c_opt_lb = _verify_c_opt_ge_one()

    # 6. Independent lower-vs-upper formula-grid check (F01 + F09) across 1 <= b <= 12, 0 <= h <= 10
    grid_configs = 0
    max_s_dag_gap: int | None = None
    max_leaf_p_gap_h0: int | None = None
    max_leaf_p_gap_h_ge1: int | None = None
    for b in range(1, 13):
        for h in range(0, 11):
            for extra_m in (0, 2):
                m = b + extra_m
                c0 = 1 + extra_m
                r28_lb, r28_ug, r28_ulp = r28_t6_bounds(b, c0, m, h)
                s_lb = exact_s_dag_lower(b, c0, m, h)
                s_ub = exact_s_dag(b, c0, m, h)
                lp_lb = exact_leaf_p_lower(b, c0, m, h)
                lp_ub = exact_leaf_p_upper(b, c0, m, h)
                lpe = exact_leaf_p_const_e(b, c0, m, h)

                _require(r28_lb <= s_lb <= s_ub <= r28_ug, f"R28/Thm I ordering failed at b={b},h={h},m={m}")
                _require(s_ub <= lpe <= lp_lb <= lp_ub <= r28_ulp, f"Thm J/F ordering failed at b={b},h={h},m={m}")
                s_gap = s_ub - s_lb
                lp_gap = lp_ub - lp_lb
                _require(s_gap == 0 and lp_gap == 0, f"Non-zero exact gap at b={b},h={h},m={m}: {s_gap}, {lp_gap}")
                max_s_dag_gap = s_gap if max_s_dag_gap is None else max(max_s_dag_gap, s_gap)
                if h == 0:
                    max_leaf_p_gap_h0 = lp_gap if max_leaf_p_gap_h0 is None else max(max_leaf_p_gap_h0, lp_gap)
                else:
                    max_leaf_p_gap_h_ge1 = lp_gap if max_leaf_p_gap_h_ge1 is None else max(max_leaf_p_gap_h_ge1, lp_gap)
                grid_configs += 1

    return {
        "b0_impossibility": {
            "dag_cases": b0_dag_cases,
            "scalar_evaluations": b0_scalar_evals,
            "all_neut_fixed": True,
            "all_bot_safe": True,
        },
        "k2_bot_top_elimination": {
            "dags_checked": k2_dags_checked,
            "mk_evaluations": k2_mk_evaluations,
            "all_semantic_exact": True,
            "all_structural_const_free": True,
            "all_is_leaf_p_preserved": True,
        },
        "theorem_f_c3_const_e_exact": {
            "cases_verified": len(c3_cases),
            "exhaustive_rn_evaluations": c3_rn_evals,
            "boundary_bot_checks": c3_bot_checks,
            "all_e_only": True,
            "all_boundary_bot_safe": True,
            "cases": c3_cases,
        },
        "theorem_g_rank_lifting": thm_g,
        "theorem_h_parallel_depth": thm_h,
        "theorem_h_leaf_p_parallel_depth": thm_h_lp,
        "theorem_h_c_opt_ge_one": c_opt_lb,
        "formula_grid_r28_vs_wave_i": {
            "b_range": [1, 12],
            "h_range": [0, 10],
            "multiplicity_offsets": [0, 2],
            "configs_verified": grid_configs,
            "max_unrestricted_gap": max_s_dag_gap,
            "max_leaf_p_gap_h0": max_leaf_p_gap_h0,
            "max_leaf_p_gap_h_ge1": max_leaf_p_gap_h_ge1,
        },
    }


def verify_executed_benchmarks() -> list[dict[str, Any]]:
    """Construct, audit, and evaluate both unrestricted and exact leaf-P DAGs on 20 representative cells."""
    specs: tuple[tuple[str, list[int], int, int], ...] = (
        ("b1_h0_c1", [1], 0, 1),
        ("b1_h0_c3", [3], 0, 2),
        ("b1_h1_c1", [1], 1, 2),
        ("b1_h2_c1", [1], 2, 2),
        ("b1_h1_c2", [2], 1, 2),
        ("b1_h2_c3", [3], 2, 2),
        ("b2_h0_1_1", [1, 1], 0, 2),
        ("b2_h0_2_1", [2, 1], 0, 2),
        ("b2_h0_2_2", [2, 2], 0, 2),
        ("b2_h1_1_1", [1, 1], 1, 2),
        ("b2_h2_1_1", [1, 1], 2, 2),
        ("b2_h1_2_1", [2, 1], 1, 2),
        ("b3_h0_1_1_1", [1, 1, 1], 0, 3),
        ("b3_h0_2_1_1", [2, 1, 1], 0, 3),
        ("b3_h1_1_1_1", [1, 1, 1], 1, 3),
        ("b3_h1_2_1_1", [2, 1, 1], 1, 3),
        ("b4_h0_1_1_1_1", [1, 1, 1, 1], 0, 4),
        ("b4_h1_1_1_1_1", [1, 1, 1, 1], 1, 4),
        ("b4_h1_2_1_1_1", [2, 1, 1, 1], 1, 4),
        ("b5_h0_1_1_1_1_1", [1, 1, 1, 1, 1], 0, 5),
    )

    rows: list[dict[str, Any]] = []
    for label, blocks, h, k in specs:
        b = len(blocks)
        m = sum(blocks)
        n = m + h
        c0 = blocks[0]
        r28_lb, r28_ug, r28_ulp = r28_t6_bounds(b, c0, m, h)
        s_dag_exact = exact_s_dag(b, c0, m, h)
        lp_exact = exact_leaf_p_upper(b, c0, m, h)
        _require(lp_exact == exact_leaf_p_lower(b, c0, m, h), f"Benchmark leaf-P exact mismatch: {label}")
        lpe_exact = exact_leaf_p_const_e(b, c0, m, h)

        dag_gen, out_gen = build_theorem_i_dag(blocks, h)
        dag_lp, out_lp = build_theorem_j_dag(blocks, h)
        dag_f, out_f = (
            build_c3_const_e_dag(blocks) if (b == 2 and h == 0) else build_theorem_j_dag(blocks, h)
        )
        dag_h, out_h, opt_depth = build_theorem_h_parallel_dag(blocks, h)
        dag_hlp, out_hlp, lp_opt_depth = build_theorem_h_leafp_parallel_dag(blocks, h)
        _require(len(dag_gen.gates) == s_dag_exact, f"Benchmark gen size mismatch: {label}")
        _require(len(dag_lp.gates) == lp_exact and dag_lp.is_leaf_p(out_lp), f"Benchmark lp mismatch: {label}")
        _require(
            len(dag_f.gates) == lpe_exact and dag_f.is_leaf_p(out_f) and dag_f.is_e_only(out_f),
            f"Benchmark leaf-P+e mismatch: {label}",
        )
        _require(len(dag_h.gates) == s_dag_exact, f"Benchmark parallel unrestricted mismatch: {label}")
        _require(
            len(dag_hlp.gates) == lp_exact and dag_hlp.is_leaf_p(out_hlp),
            f"Benchmark parallel leaf-P mismatch: {label}",
        )
        # R3-P1-02: Audit IsTargetPruned on ALL 5 benchmark variants (100/100 benchmark DAGs).
        for v_name, v_dag, v_out in (
            ("theorem_i_unrestricted", dag_gen, out_gen),
            ("theorem_j_leaf_p", dag_lp, out_lp),
            ("theorem_f_leaf_p_const_e", dag_f, out_f),
            ("theorem_h_parallel_unrestricted", dag_h, out_h),
            ("theorem_h_parallel_leaf_p", dag_hlp, out_hlp),
        ):
            pr_ok, pr_msg = v_dag.is_target_pruned(blocks, h, v_out)
            _require(pr_ok, f"Benchmark {label} variant {v_name} failed IsTargetPruned: {pr_msg}")

        # P1-07: Execute and evaluate ALL FIVE circuit variants on every single benchmark row.
        if (2 * k + 1) ** n <= 16000:
            ev_gen = eval_exhaustive_rn(dag_gen, out_gen, blocks, h, k)
            ev_lp = eval_exhaustive_rn(dag_lp, out_lp, blocks, h, k)
            ev_f = eval_exhaustive_rn(dag_f, out_f, blocks, h, k)
            ev_h = eval_exhaustive_rn(dag_h, out_h, blocks, h, k)
            ev_hlp = eval_exhaustive_rn(dag_hlp, out_hlp, blocks, h, k)
            mode = "exhaustive_rn"
        else:
            inc = any(c >= 2 for c in blocks)
            ev_gen = eval_structured_states(dag_gen, out_gen, blocks, h, k, include_inconsistent=inc)
            ev_lp = eval_structured_states(dag_lp, out_lp, blocks, h, k, include_inconsistent=inc)
            ev_f = eval_structured_states(dag_f, out_f, blocks, h, k, include_inconsistent=inc)
            ev_h = eval_structured_states(dag_h, out_h, blocks, h, k, include_inconsistent=inc)
            ev_hlp = eval_structured_states(dag_hlp, out_hlp, blocks, h, k, include_inconsistent=inc)
            mode = "structured_states"
        _require(
            ev_gen == ev_lp == ev_f == ev_h == ev_hlp,
            f"Benchmark evaluation count mismatch across 5 variants for {label}",
        )

        rows.append(
            {
                "label": label,
                "b": b,
                "h": h,
                "blocks": list(blocks),
                "m": m,
                "n": n,
                "k": k,
                "r28_t6_lb": r28_lb,
                "r28_t6_ub_general": r28_ug,
                "r28_t6_ub_leaf_p": r28_ulp,
                "wave_i_s_dag_exact": s_dag_exact,
                "wave_i_leaf_p_lb": lp_exact,
                "wave_i_leaf_p_ub": lp_exact,
                "wave_i_leaf_p_exact": True,
                "wave_i_leaf_p_gap": 0,
                "wave_i_leaf_p_const_e_exact": lpe_exact,
                "wave_i_s_dag_parallel_depth": opt_depth,
                "wave_i_leaf_p_parallel_depth": lp_opt_depth,
                "variants_evaluated": [
                    "theorem_i_unrestricted",
                    "theorem_j_leaf_p",
                    "theorem_f_leaf_p_const_e",
                    "theorem_h_parallel_unrestricted",
                    "theorem_h_parallel_leaf_p",
                ],
                "all_five_variants_target_pruned": True,
                "eval_mode": mode,
                "executed_dag_evaluations_per_variant": ev_gen,
            }
        )
    return rows


def run_all_verifications() -> dict[str, Any]:
    thm_i = verify_theorem_i()
    thm_j = verify_theorem_j()
    neg_n1 = verify_negative_result_n1()
    thm_kfgh = verify_theorem_k_and_frontier()
    benchmarks = verify_executed_benchmarks()

    bench_evals_per_variant = sum(r["executed_dag_evaluations_per_variant"] for r in benchmarks)
    c3 = thm_kfgh["theorem_f_c3_const_e_exact"]
    thm_h = thm_kfgh["theorem_h_parallel_depth"]
    thm_h_lp = thm_kfgh["theorem_h_leaf_p_parallel_depth"]
    c_opt_lb = thm_kfgh["theorem_h_c_opt_ge_one"]
    thm_g = thm_kfgh["theorem_g_rank_lifting"]

    total_exhaustive_rn = (
        thm_i["exhaustive_rn_evaluations"]
        + thm_j["exhaustive_rn_evaluations"]
        + c3["exhaustive_rn_evaluations"]
        + thm_h["exhaustive_rn_evaluations"]
        + thm_h_lp["exhaustive_rn_evaluations"]
        + c_opt_lb["depth3_witness_exhaustive_evals"]
    )
    total_structured = (
        thm_i["structured_state_evaluations"]
        + thm_j["structured_state_evaluations"]
        + thm_h["structured_state_evaluations"]
        + thm_h_lp["structured_state_evaluations"]
    )
    total_boundary_bot = (
        thm_i["boundary_bot_checks"]
        + thm_j["boundary_bot_checks"]
        + c3["boundary_bot_checks"]
        + thm_h["cases_verified"]
        + thm_h_lp["cases_verified"]
        + 1
    )

    return {
        "schema_version": "2.0",
        "release": "odd-flat-circuit-complexity",
        "companion_release": 29,
        "version": "1.0.0",
        "status": "PASS",
        "continues_release": {
            "number": 28,
            "repo": "ycmath/odd-flat-guard-complexity",
            "version": "1.0.0",
            "version_doi": "10.5281/zenodo.25371940",
            "concept_doi": "10.5281/zenodo.25371939",
        },
        "headline_counts": {
            "theorem_i_exhaustive_cases": thm_i["exhaustive_cases"],
            "theorem_i_exhaustive_rn_evaluations": thm_i["exhaustive_rn_evaluations"],
            "theorem_i_structured_cases": thm_i["structured_cases"],
            "theorem_i_structured_state_evaluations": thm_i["structured_state_evaluations"],
            "theorem_j_exhaustive_cases": thm_j["exhaustive_cases"],
            "theorem_j_exhaustive_rn_evaluations": thm_j["exhaustive_rn_evaluations"],
            "theorem_j_structured_cases": thm_j["structured_cases"],
            "theorem_j_structured_state_evaluations": thm_j["structured_state_evaluations"],
            "j2_direct_split_counterexample_choices": thm_j["j2_direct_split_counterexample"]["nonfixed_choices_checked"],
            "negative_n1_bucket_audits": neg_n1["total_audits"],
            "b0_impossibility_dag_cases": thm_kfgh["b0_impossibility"]["dag_cases"],
            "b0_impossibility_scalar_evaluations": thm_kfgh["b0_impossibility"]["scalar_evaluations"],
            "k2_constant_elim_dags": thm_kfgh["k2_bot_top_elimination"]["dags_checked"],
            "k2_constant_elim_mk_evaluations": thm_kfgh["k2_bot_top_elimination"]["mk_evaluations"],
            "theorem_f_c3_cases": c3["cases_verified"],
            "theorem_f_c3_exhaustive_rn_evaluations": c3["exhaustive_rn_evaluations"],
            "theorem_g_bad_words_checked": thm_g["bad_words_checked"],
            "theorem_g_elementary_reductions_checked": thm_g["elementary_reductions_checked"],
            "theorem_h_parallel_cases": thm_h["cases_verified"],
            "theorem_h_exhaustive_rn_evaluations": thm_h["exhaustive_rn_evaluations"],
            "theorem_h_structured_state_evaluations": thm_h["structured_state_evaluations"],
            "theorem_h_leaf_p_parallel_cases": thm_h_lp["cases_verified"],
            "theorem_h_leaf_p_asymptotic_cases": thm_h_lp["asymptotic_cases_verified"],
            "theorem_h_leaf_p_exhaustive_rn_evaluations": thm_h_lp["exhaustive_rn_evaluations"],
            "theorem_h_leaf_p_structured_state_evaluations": thm_h_lp["structured_state_evaluations"],
            "theorem_h_leaf_p_max_overhead": thm_h_lp["max_additive_overhead"],
            "c_opt_ge_one_depth_le2_candidates_exhausted": c_opt_lb["depth_le2_size_le3_candidates_exhausted"],
            "formula_grid_configs_verified": thm_kfgh["formula_grid_r28_vs_wave_i"]["configs_verified"],
            "executed_dag_benchmark_count": len(benchmarks),
            "executed_dag_benchmark_variants_per_row": 5,
            "executed_dag_benchmark_pruned_dags_audited": len(benchmarks) * 5,
            "executed_dag_benchmark_evaluations_per_variant": bench_evals_per_variant,
            "total_exhaustive_rn_evaluations": total_exhaustive_rn,
            "total_structured_state_evaluations": total_structured,
            "total_boundary_bot_checks": total_boundary_bot,
        },
        "theorem_i_unrestricted_dags": thm_i,
        "theorem_j_leaf_p_dags": thm_j,
        "negative_result_n1_cross_buckets": neg_n1,
        "theorem_k_rank_constants_and_frontier": thm_kfgh,
        "executed_dag_benchmarks": benchmarks,
    }


def serialize_report(report: dict[str, Any]) -> bytes:
    return (json.dumps(report, indent=2, sort_keys=False) + "\n").encode("utf-8")


# ---------------------------------------------------------------------------
# 6. Safe Path Validation (F13, F17, F18, CP07, CP08) & Exclusive Atomic Write
# ---------------------------------------------------------------------------


def _raise_walk_error(exc: OSError) -> None:
    raise RuntimeError(
        f"Directory traversal failed during path validation ({exc.__class__.__name__})"
    ) from exc


def _iter_repo_files(repo_root: Path) -> list[Path]:
    out: list[Path] = []
    lean_resolved = (repo_root / "lean").resolve()
    for dirpath, dirnames, filenames in os.walk(repo_root, onerror=_raise_walk_error):
        dirnames[:] = [
            d
            for d in dirnames
            if d != ".git" and not (d == ".lake" and Path(dirpath).resolve() == lean_resolved)
        ]
        dp = Path(dirpath)
        for fn in filenames:
            out.append(dp / fn)
    return out


def _ensure_strictly_outside_repo(raw_path: Path, repo_root: Path, label: str) -> Path:
    """Validate raw_path (expanded absolute & resolved) lies strictly outside repo_root (F17)."""
    repo_resolved = repo_root.resolve(strict=True)
    expanded = raw_path.expanduser()
    abs_path = Path(os.path.abspath(expanded))
    resolved = abs_path.resolve(strict=False)
    if resolved == repo_resolved or repo_resolved in resolved.parents:
        raise ValueError(f"{label} must lie strictly outside repository root: {raw_path}")
    for anc in (abs_path, *abs_path.parents, resolved, *resolved.parents):
        if anc.exists():
            if os.path.samefile(anc, repo_resolved):
                raise ValueError(f"{label} aliases repository root via filesystem link: {raw_path}")
    if abs_path.exists() or resolved.exists():
        probe = abs_path if abs_path.exists() else resolved
        for rf in _iter_repo_files(repo_resolved):
            if os.path.samefile(probe, rf):
                rel = rf.relative_to(repo_resolved).as_posix()
                raise ValueError(f"{label} shares file identity with repository file {rel}")
    return resolved


def validate_out_destination(
    out_raw: Path,
    *,
    repo_root: Path = REPO_ROOT,
    check_only: bool = False,
) -> Path:
    """Allow ONLY unredirected data/circuit_complexity_verification.json inside repo, or external paths (CP07, F17)."""
    expanded = out_raw.expanduser()
    abs_out = Path(os.path.abspath(expanded))
    resolved = abs_out.resolve(strict=False)
    if check_only:
        return resolved

    repo_resolved = repo_root.resolve(strict=True)
    expected_data_dir = repo_resolved / "data"
    expected_canonical = expected_data_dir / "circuit_complexity_verification.json"
    raw_data_dir = repo_root / "data"
    raw_canonical = raw_data_dir / "circuit_complexity_verification.json"

    if raw_data_dir.is_symlink() or expected_data_dir.is_symlink():
        raise ValueError("Canonical data/ directory must not be a symlink")
    if raw_data_dir.exists() or expected_data_dir.exists():
        if (
            not expected_data_dir.is_dir()
            or raw_data_dir.resolve(strict=True) != expected_data_dir
            or expected_data_dir.resolve(strict=True) != expected_data_dir
            or not os.path.samefile(raw_data_dir, expected_data_dir)
        ):
            raise ValueError("Canonical data/ directory is redirected outside its expected path")

    if raw_canonical.is_symlink() or expected_canonical.is_symlink():
        raise ValueError(
            "Canonical data/circuit_complexity_verification.json must not be a symlink"
        )
    if raw_canonical.exists() or expected_canonical.exists():
        if (
            raw_canonical.resolve(strict=True) != expected_canonical
            or expected_canonical.resolve(strict=True) != expected_canonical
            or not os.path.samefile(raw_canonical, expected_canonical)
        ):
            raise ValueError(
                "Canonical data/circuit_complexity_verification.json resolves away from expected path"
            )

    if resolved == expected_canonical:
        if expanded.is_symlink() or abs_out.is_symlink():
            raise ValueError("--out path to canonical ledger must not be a symlink")
        if abs_out.exists() and expected_canonical.exists():
            if not os.path.samefile(abs_out, expected_canonical):
                raise ValueError(
                    "--out path resolves to canonical ledger but differs in file identity"
                )
        if expected_canonical.exists():
            for rf in _iter_repo_files(repo_resolved):
                if rf != expected_canonical and os.path.samefile(expected_canonical, rf):
                    rel = rf.relative_to(repo_resolved).as_posix()
                    raise ValueError(
                        f"Canonical ledger shares os.path.samefile identity with repository file {rel}"
                    )
        return expected_canonical

    return _ensure_strictly_outside_repo(
        out_raw,
        repo_resolved,
        "--out (only canonical data/circuit_complexity_verification.json is allowed inside repository)",
    )


def _atomic_write_exclusive(target: Path, payload: bytes) -> None:
    """Register exclusive temp pathname inside try/finally before writing/closing (F18)."""
    target.parent.mkdir(parents=True, exist_ok=True)
    tmp_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="wb",
            prefix=f".{target.name}.",
            suffix=".tmp",
            dir=str(target.parent),
            delete=False,
        ) as tf:
            tmp_path = Path(tf.name)
            tf.write(payload)
        os.replace(tmp_path, target)
    finally:
        if tmp_path is not None and tmp_path.exists():
            try:
                tmp_path.unlink()
            except OSError:
                pass


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Deterministic verification suite for Companion Release 29 (odd-flat-circuit-complexity)."
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=DEFAULT_OUT,
        help="Output JSON path (only canonical data/circuit_complexity_verification.json or external path).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Read-only check mode: recompute in memory and verify exact byte parity against --out.",
    )
    parser.add_argument(
        "--timing-out",
        type=Path,
        default=None,
        help="Optional external JSON file (strictly outside repo) receiving elapsed_sec.",
    )
    args = parser.parse_args(argv)

    if args.check and args.timing_out is not None:
        raise ValueError("--timing-out cannot be combined with --check")

    out_target = validate_out_destination(args.out, repo_root=REPO_ROOT, check_only=args.check)
    timing_target: Path | None = None
    if args.timing_out is not None:
        timing_target = _ensure_strictly_outside_repo(args.timing_out, REPO_ROOT, "--timing-out")
        if timing_target == out_target:
            raise ValueError("--out and --timing-out must not refer to the same file")
        if args.out.expanduser().exists() and args.timing_out.expanduser().exists():
            if os.path.samefile(args.out.expanduser(), args.timing_out.expanduser()):
                raise ValueError("--out and --timing-out share os.path.samefile identity")

    t0 = time.perf_counter()
    report = run_all_verifications()
    payload = serialize_report(report)
    elapsed = round(time.perf_counter() - t0, 3)
    digest = hashlib.sha256(payload).hexdigest()

    if args.check:
        if not out_target.is_file():
            raise FileNotFoundError(f"--check target does not exist: {out_target}")
        disk_bytes = out_target.read_bytes()
        if disk_bytes != payload:
            disk_sha = hashlib.sha256(disk_bytes).hexdigest()
            raise RuntimeError(
                f"--check byte-parity mismatch: disk={disk_sha} ({len(disk_bytes)} B) "
                f"!= recomputed={digest} ({len(payload)} B)"
            )
        print(
            f"[PASS] Verified byte-identical parity ({len(payload)} B, SHA-256={digest}, "
            f"elapsed={elapsed}s)"
        )
        return 0

    _atomic_write_exclusive(out_target, payload)
    if timing_target is not None:
        _atomic_write_exclusive(
            timing_target,
            (json.dumps({"elapsed_sec": elapsed}, indent=2) + "\n").encode("utf-8"),
        )

    print(
        f"[PASS] Wrote deterministic verification ledger ({len(payload)} B, "
        f"SHA-256={digest}, elapsed={elapsed}s)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
