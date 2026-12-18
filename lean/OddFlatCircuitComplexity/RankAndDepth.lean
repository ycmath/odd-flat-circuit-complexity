/-
Copyright (c) 2026 Companion Release 29 Authors.
All rights reserved.

# RankAndDepth — Theorems F, G, and H (`odd-flat-circuit-complexity`, Release 29 Round 2)

Complete core-only Lean 4 formalization of:
1. **Theorem F (`theorem_F_leafP_const_e_exact`)** and **Construction C3 (`buildC3Dag`)**:
   exact constant-`e` `leaf-P` complexity across ALL signatures:
   `2m + 6 + [m = 2]` for `b = 2, h = 0` (exact 2-gate saving, 11 gates at `m = 2`,
   boundary-safe `EOnly`), and invariant `= exactLeafPDagSize g` for all other signatures.
2. **Theorem G (`theorem_G_rank_lift_of_join_count`, `theorem_G_optimal_leafP_rank_universal`,
   `theorem_G_leafP_rank_indep_all`)**:
   elementary orbit-reduction counting (`r^2` reductions, `≤ J` obstructed by joins,
   `≤ 1` landing in target/disjoint-support) showing every target-pruned rank-`b` exact guard
   with `countJoins d ≤ (b + 1)^2 - 2` (`b ≥ 2`) lifts universally to every rank `k ≥ b`,
   hence every optimal `leaf-P` circuit in the formerly open windows is rank-universal and
   `S_DAG^{leaf-P}(k, g) = S_DAG^{leaf-P}(b, g)` across ALL signatures.
3. **Theorem H (`theorem_H_optimal_size_log_depth`)**:
   Kraft-weighted balanced binary meet scheduling (`pushMeetWKraft`), parallel unrestricted
   mixed construction (`buildParallelMixedGates`), and balanced cyclic/single-block
   constructions attaining exact optimal unrestricted size `exactUnrestrictedDagSize g` at
   simultaneous logarithmic binary depth `ceilLog2 (S + 1) ≤ dagDepth d ≤ ceilLog2 (S + 1) + 8`.

Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
zero Classical.choice, zero set_option. Axiom ceiling strictly `{propext, Quot.sound}`.
-/
import OddFlatCircuitComplexity.LeafPExact
import OddFlatCircuitComplexity.ConstantsAndRank
import OddFlatCircuitComplexity.UnrestrictedUpper

namespace OddFlatCircuitComplexity

private theorem exists_block_of_inB_false {k n : Nat} (g : Cell k n) {j : Fin n}
    (h : g.inB j = false) : ∃ r : Fin g.blocks, g.inBlock r j = true := by
  cases hrj : g.rep j with
  | none => unfold Cell.inB at h; rw [hrj] at h; cases h
  | some ob =>
      refine ⟨⟨ob.1.val, g.orbit_lt_blocks j ob.1 ob.2 hrj⟩, ?_⟩
      simp [Cell.inBlock, hrj]

private theorem blockVal_bot_of_not_consistent {k n : Nat} (g : Cell k n) (x : Word k n)
    (r : Fin g.blocks) (h : ¬ ∀ j ∈ g.blockList r, normVal g x j = embed x (g.repCoord r)) :
    blockVal g x r = .bot :=
  (eval_blockVal_cases g x r).resolve_left (fun hc => h hc.1)

private theorem list_getD_eq_getElem {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d = l[i]'h := by
  simp [List.getD, List.getElem?_eq_getElem h]

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ a ∈ l1, a ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hxnot, hxsnd⟩
      have hx2 : x ∈ l2 := hsub x (List.Mem.head _)
      have hsub' : ∀ a ∈ xs, a ∈ l2.filter (fun z => decide (z ≠ x)) := fun a ha =>
        List.mem_filter.mpr ⟨hsub a (List.Mem.tail _ ha), decide_eq_true_iff.mpr (fun heq => hxnot (heq ▸ ha))⟩
      have hih := ih hxsnd hsub'
      have hflt : (l2.filter (fun z => decide (z ≠ x))).length < l2.length := by
        have h1 := length_filter_eq_countP (fun z => decide (z ≠ x)) l2
        have h2 := countP_add_not (fun z => decide (z ≠ x)) l2
        have hpos : 0 < l2.countP (fun z => !(decide (z ≠ x))) :=
          (countP_pos_iff_exists _ _).mpr ⟨x, hx2, by simp⟩
        omega
      simp only [List.length_cons]; omega

/-! ### 1. Theorem F: Exact Constant-`e` `leaf-P` Classification & Construction C3 -/

/-- Exact minimum `leaf-P` size with constant `e` (`DagExt n`) across all signatures:
    `2m + 6 + [m = 2]` for `b = 2, h = 0`, and `exactLeafPDagSize g` otherwise. -/
def exactLeafPEConstSize {k n : Nat} (g : Cell k n) : Nat :=
  if g.blocks = 2 ∧ g.hLen = 0 then
    2 * g.mLen + 6 + (if g.mLen = 2 then 1 else 0)
  else
    exactLeafPDagSize g

/-- Extended wire reference with `none` representing `.cNeut` (`e`) and `some r` representing `r : WRef n`.
    Omits `.cBot` and `.cTop` by construction, so compiled circuits are automatically `EOnly`. -/
abbrev WRefExt (n : Nat) := Option (WRef n)

structure WGateExt (n : Nat) where
  isJoin : Bool
  l : WRefExt n
  r : WRefExt n

private def WRefExt.wf {n : Nat} (m : Nat) : WRefExt n → Prop
  | none => True
  | some r => r.wf m

private def WRefExt.lp {n : Nat} : WRefExt n → Prop
  | none => True
  | some r => r.lp

private theorem WRefExt.wf_mono {n m1 m2 : Nat} (h : m1 ≤ m2) {r : WRefExt n}
    (hw : r.wf m1) : r.wf m2 := by
  cases r with
  | none => trivial
  | some r' => exact WRef.wf_mono h hw

private def WRefExt.toDagExtRef {n m : Nat} : (r : WRefExt n) → r.wf m → DagExtRef n m
  | none, _ => .cNeut
  | some (.inl v, f), _ => .inp v f
  | some (.inr j, f), h => .gate ⟨j, h⟩ f

private def wfWListExt {n : Nat} (gs : List (WGateExt n)) : Prop :=
  ∀ (j : Nat) (hj : j < gs.length), (gs[j]'hj).l.wf j ∧ (gs[j]'hj).r.wf j

private def lpWListExt {n : Nat} (gs : List (WGateExt n)) : Prop :=
  ∀ (j : Nat) (hj : j < gs.length), (gs[j]'hj).l.lp ∧ (gs[j]'hj).r.lp

private def compileDagExt {n : Nat} (gs : List (WGateExt n)) (hwf : wfWListExt gs)
    (out : WRefExt n) (hout : out.wf gs.length) : DagExt n where
  size := gs.length
  isJoin i := (gs[i.val]'i.isLt).isJoin
  lhs i := (gs[i.val]'i.isLt).l.toDagExtRef (hwf i.val i.isLt).1
  rhs i := (gs[i.val]'i.isLt).r.toDagExtRef (hwf i.val i.isLt).2
  out := out.toDagExtRef hout

private theorem compileDagExt_eOnly {n : Nat} (gs : List (WGateExt n)) (hwf : wfWListExt gs)
    (out : WRefExt n) (hout : out.wf gs.length) :
    (compileDagExt gs hwf out hout).EOnly := by
  have hr : ∀ {m : Nat} (r : WRefExt n) (h : r.wf m), (r.toDagExtRef h).EOnly := fun r h => by
    cases r with
    | none => trivial
    | some r' => rcases r' with ⟨v | j, f⟩ <;> trivial
  exact ⟨fun i => ⟨hr _ _, hr _ _⟩, hr _ _⟩

private theorem compileDagExt_isLeafP {n : Nat} (gs : List (WGateExt n)) (hwf : wfWListExt gs)
    (hlp : lpWListExt gs) (out : WRefExt n) (hout : out.wf gs.length) (hlpo : out.lp) :
    (compileDagExt gs hwf out hout).IsLeafP := by
  have hr : ∀ {m : Nat} (r : WRefExt n) (h : r.wf m), r.lp → (r.toDagExtRef h).isLeafP := fun r h hl => by
    cases r with
    | none => trivial
    | some r' => rcases r' with ⟨v | j, f⟩ <;> exact hl
  exact ⟨fun i => ⟨hr _ _ (hlp i.val i.isLt).1, hr _ _ (hlp i.val i.isLt).2⟩, hr _ _ hlpo⟩

private def liftWGate {n : Nat} (gt : WGate n) : WGateExt n :=
  ⟨gt.isJoin, some gt.l, some gt.r⟩

private theorem evalDagExt_lift_prefix {k n : Nat} (y : Fin n → Mk k)
    (pre : List (WGate n)) (tail : List (WGateExt n))
    (hwf : wfWListExt (pre.map liftWGate ++ tail))
    (out : WRefExt n) (hout : out.wf (pre.map liftWGate ++ tail).length) :
    ∀ (j : Nat) (hj : j < pre.length),
      evalDagExtGate y (compileDagExt (pre.map liftWGate ++ tail) hwf out hout) j
        (by dsimp only [compileDagExt]; rw [List.length_append, List.length_map]; omega) =
      evalWList y pre j := by
  intro j; induction j using Nat.strongRecOn with
  | ind j ih =>
      intro hj
      let gs := pre.map liftWGate ++ tail
      have hjg : j < gs.length := by dsimp [gs]; rw [List.length_append, List.length_map]; omega
      rw [evalDagExtGate_eq y (compileDagExt gs hwf out hout) ⟨j, hjg⟩]
      have hget : gs[j]'hjg = liftWGate (pre[j]'hj) := by
        dsimp only [gs]; rw [List.getElem_append_left (by rw [List.length_map]; exact hj), List.getElem_map]
      have hwf_j : (pre[j]'hj).l.wf j ∧ (pre[j]'hj).r.wf j := by
        have h := hwf j hjg; rw [hget] at h; exact h
      have href : ∀ (r : WRef n) (hr : r.wf j),
          evalDagExtRef y (compileDagExt gs hwf out hout) (Nat.le_of_lt hjg)
            (WRefExt.toDagExtRef (some r) hr) = evalWRef y pre r := by
        intro r hr; rcases r with ⟨v | u, f⟩
        · rfl
        · simp only [WRefExt.toDagExtRef, evalDagExtRef, evalWRef]
          rw [ih u hr (Nat.lt_trans hr hj)]
      have hstep_pre : evalWList y pre j =
          if (pre[j]'hj).isJoin then Mk.join (evalWRef y pre (pre[j]'hj).l) (evalWRef y pre (pre[j]'hj).r)
          else Mk.meet (evalWRef y pre (pre[j]'hj).l) (evalWRef y pre (pre[j]'hj).r) := by
        conv => lhs; unfold evalWList
        simp only [hj, dite_true]
        have hev_eq : ∀ (r : WRef n), r.wf j →
            (match r with
             | (.inl v, f) => Mk.invPBool f (y v)
             | (.inr u, f) => if hu : u < j then Mk.invPBool f (evalWList y pre u) else .bot) =
            evalWRef y pre r := fun r hr => by
          rcases r with ⟨_ | u, f⟩
          · rfl
          · have hu : u < j := hr; simp only [hu, dite_true, evalWRef]
        change (if (pre[j]'hj).isJoin then
                  Mk.join (match (pre[j]'hj).l with
                           | (.inl v, f) => Mk.invPBool f (y v)
                           | (.inr u, f) => if hu : u < j then Mk.invPBool f (evalWList y pre u) else .bot)
                          (match (pre[j]'hj).r with
                           | (.inl v, f) => Mk.invPBool f (y v)
                           | (.inr u, f) => if hu : u < j then Mk.invPBool f (evalWList y pre u) else .bot)
                else
                  Mk.meet (match (pre[j]'hj).l with
                           | (.inl v, f) => Mk.invPBool f (y v)
                           | (.inr u, f) => if hu : u < j then Mk.invPBool f (evalWList y pre u) else .bot)
                          (match (pre[j]'hj).r with
                           | (.inl v, f) => Mk.invPBool f (y v)
                           | (.inr u, f) => if hu : u < j then Mk.invPBool f (evalWList y pre u) else .bot)) = _
        rw [hev_eq _ hwf_j.1, hev_eq _ hwf_j.2]
      rw [hstep_pre]
      have h1 : (compileDagExt gs hwf out hout).isJoin ⟨j, hjg⟩ = (pre[j]'hj).isJoin := by
        simp only [compileDagExt, hget, liftWGate]
      have h2 : evalDagExtRef y (compileDagExt gs hwf out hout) (Nat.le_of_lt hjg)
          ((compileDagExt gs hwf out hout).lhs ⟨j, hjg⟩) = evalWRef y pre (pre[j]'hj).l := by
        have hl : (compileDagExt gs hwf out hout).lhs ⟨j, hjg⟩ =
            WRefExt.toDagExtRef (some (pre[j]'hj).l) hwf_j.1 := by
          simp only [compileDagExt]
          have hgen : ∀ (g1 g2 : WGateExt n) (he : g1 = g2) (h1 : g1.l.wf j) (h2 : g2.l.wf j),
              g1.l.toDagExtRef h1 = g2.l.toDagExtRef h2 := fun _ _ he _ _ => by subst he; rfl
          exact hgen _ _ hget _ _
        rw [hl]; exact href _ hwf_j.1
      have h3 : evalDagExtRef y (compileDagExt gs hwf out hout) (Nat.le_of_lt hjg)
          ((compileDagExt gs hwf out hout).rhs ⟨j, hjg⟩) = evalWRef y pre (pre[j]'hj).r := by
        have hr : (compileDagExt gs hwf out hout).rhs ⟨j, hjg⟩ =
            WRefExt.toDagExtRef (some (pre[j]'hj).r) hwf_j.2 := by
          simp only [compileDagExt]
          have hgen : ∀ (g1 g2 : WGateExt n) (he : g1 = g2) (h1 : g1.r.wf j) (h2 : g2.r.wf j),
              g1.r.toDagExtRef h1 = g2.r.toDagExtRef h2 := fun _ _ he _ _ => by subst he; rfl
          exact hgen _ _ hget _ _
        rw [hr]; exact href _ hwf_j.2
      rw [h1, h2, h3]

private theorem evalDagExtRef_lift_prefix {k n : Nat} (y : Fin n → Mk k)
    (pre : List (WGate n)) (tail : List (WGateExt n))
    (hwf : wfWListExt (pre.map liftWGate ++ tail))
    (out : WRefExt n) (hout : out.wf (pre.map liftWGate ++ tail).length)
    (m : Nat) (hm : m ≤ (pre.map liftWGate ++ tail).length)
    (r : WRef n) (hr : r.wf pre.length) (hrm : r.wf m) :
    evalDagExtRef y (compileDagExt (pre.map liftWGate ++ tail) hwf out hout) hm
      (WRefExt.toDagExtRef (some r) hrm) = evalWRef y pre r := by
  rcases r with ⟨v | j, f⟩
  · rfl
  · simp only [WRefExt.toDagExtRef, evalDagExtRef, evalWRef]
    rw [evalDagExt_lift_prefix y pre tail hwf out hout j hr]

/-- Pivot block for Construction C3 (`b = 2, h = 0`): chooses a block of size `≥ 2` whenever `m > 2`. -/
private def c3Pivot {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) : Fin g.blocks :=
  if 2 ≤ g.blockSize ⟨0, by omega⟩ then ⟨0, by omega⟩ else ⟨1, by omega⟩

private def c3Other {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) : Fin g.blocks :=
  if (c3Pivot g hb).val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

private theorem c3Pivot_ne_other {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) :
    c3Pivot g hb ≠ c3Other g hb := by
  unfold c3Other c3Pivot; split <;> intro h <;> (have := congrArg Fin.val h; simp at this)

private theorem c3Pivot_size_ge2 {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) (hm : 2 < g.mLen) :
    2 ≤ g.blockSize (c3Pivot g hb) := by
  let r0 : Fin g.blocks := ⟨0, by omega⟩
  let r1 : Fin g.blocks := ⟨1, by omega⟩
  have hfr : List.finRange g.blocks = [r0, r1] := by
    refine List.ext_getElem (by simp [hb]) fun j h1 h2 => ?_
    have hj : j = 0 ∨ j = 1 := by simp at h2; omega
    rcases hj with rfl | rfl <;> apply Fin.ext <;> simp [r0, r1]
  have hsum : g.mLen = g.blockSize r0 + g.blockSize r1 := by
    rw [← g.sum_blockSize, hfr]; simp [sumNat]
  unfold c3Pivot; by_cases h0 : 2 ≤ g.blockSize ⟨0, by omega⟩
  · simp [h0]
  · simp only [h0, ite_false]; change 2 ≤ g.blockSize r1; change ¬ 2 ≤ g.blockSize r0 at h0; omega

/-- Preprocessing stage of Construction C3 (`b = 2, h = 0`): builds `X = Z_{r0}`, `Y = Z_{r1}`,
    `N = N_{r1}`, and `(L, R)` splitting `N_{r0}` when `m > 2` (or `L = R = N_{r0}` when `m = 2`). -/
private def c3Pre {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) :
    List (WGate n) × WRef n × WRef n × WRef n × WRef n × WRef n :=
  let r0 := c3Pivot g hb
  let r1 := c3Other g hb
  let pX := pushMeetW [] (blockLitRefs g false r0).1 (blockLitRefs g false r0).2
  let pY := pushMeetW pX.1 (blockLitRefs g false r1).1 (blockLitRefs g false r1).2
  let pN := pushMeetW pY.1 (blockLitRefs g true r1).1 (blockLitRefs g true r1).2
  if 2 < g.mLen then
    match g.blockList r0 with
    | vA :: vB :: rest =>
        let lRef : WRef n := (.inl vA, !(g.coordSign vA))
        let pR := pushMeetW pN.1 (.inl vB, !(g.coordSign vB)) (rest.map (fun j => (.inl j, !(g.coordSign j))))
        (pR.1, pX.2, pY.2, pN.2, lRef, pR.2)
    | _ => (pN.1, pX.2, pY.2, pN.2, (.inl (g.repCoord r0), true), (.inl (g.repCoord r0), true))
  else
    let pN0 := pushMeetW pN.1 (blockLitRefs g true r0).1 (blockLitRefs g true r0).2
    (pN0.1, pX.2, pY.2, pN.2, pN0.2, pN0.2)

/-- 11-gate core of Construction C3 (`C, A, U, B, V, S, T, D, H = D ∨ e, W = S ∨ D, G = H ∧ W`). -/
private def c3Core {n : Nat} (b0 : Nat) (xRef yRef nRef lRef rRef : WRef n) : List (WGateExt n) :=
  [ ⟨true,  some xRef, some nRef⟩,                              -- b0 + 0:  C = X ∨ N
    ⟨false, some lRef, some (.inr (b0 + 0), false)⟩,            -- b0 + 1:  A = L ∧ C
    ⟨true,  some xRef, some (.inr (b0 + 1), false)⟩,            -- b0 + 2:  U = X ∨ A
    ⟨false, some yRef, some (.inr (b0 + 2), false)⟩,            -- b0 + 3:  B = Y ∧ U
    ⟨true,  some (.inr (b0 + 3), false), some nRef⟩,            -- b0 + 4:  V = B ∨ N
    ⟨false, some xRef, some (.inr (b0 + 4), false)⟩,            -- b0 + 5:  S = X ∧ V
    ⟨true,  some (.inr (b0 + 5), false), some (.inr (b0 + 3), false)⟩, -- b0 + 6:  T = S ∨ B
    ⟨false, some rRef, some (.inr (b0 + 6), false)⟩,            -- b0 + 7:  D = R ∧ T
    ⟨true,  some (.inr (b0 + 7), false), none⟩,                 -- b0 + 8:  H = D ∨ e
    ⟨true,  some (.inr (b0 + 5), false), some (.inr (b0 + 7), false)⟩, -- b0 + 9:  W = S ∨ D
    ⟨false, some (.inr (b0 + 8), false), some (.inr (b0 + 9), false)⟩ ] -- b0 + 10: G = H ∧ W

private def c3Gates {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) : List (WGateExt n) :=
  let pre := c3Pre g hb
  pre.1.map liftWGate ++ c3Core pre.1.length pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2

/-- Semantic function of the 11-gate C3 core on arbitrary carrier inputs `(X, Y, N, L, R)`. -/
private def c3CoreSem {k : Nat} (X Y N L R : Mk k) : Mk k :=
  let C := Mk.join X N
  let A := Mk.meet L C
  let U := Mk.join X A
  let B := Mk.meet Y U
  let V := Mk.join B N
  let S := Mk.meet X V
  let T := Mk.join S B
  let D := Mk.meet R T
  let H := Mk.join D .neut
  let W := Mk.join S D
  Mk.meet H W

private theorem c3CoreSem_bot_all {k : Nat} : c3CoreSem (.bot : Mk k) .bot .bot .bot .bot = .bot := by
  simp [c3CoreSem, Mk.join_self, Mk.meet_bot_right]

private theorem c3CoreSem_block1_inconsistent {k : Nat} (X L R : Mk k) :
    c3CoreSem X .bot .bot L R = .bot := by
  simp [c3CoreSem, Mk.meet_bot_left, Mk.join_bot_left, Mk.meet_bot_right, Mk.join_bot_right]

private theorem c3CoreSem_block0_inconsistent {k : Nat} (Y N L R : Mk k)
    (hLR : Mk.meet L R = .bot) : c3CoreSem .bot Y N L R = .bot := by
  unfold c3CoreSem; dsimp only
  have hS : Mk.meet .bot (Mk.join (Mk.meet Y (Mk.join .bot (Mk.meet L (Mk.join .bot N)))) N) = .bot :=
    Mk.meet_bot_left _
  have hA : Mk.le (Mk.meet L (Mk.join .bot N)) L := Mk.meet_le_left _ _
  have hU : Mk.le (Mk.join .bot (Mk.meet L (Mk.join .bot N))) L := by rw [Mk.join_bot_left]; exact hA
  have hB : Mk.le (Mk.meet Y (Mk.join .bot (Mk.meet L (Mk.join .bot N)))) L :=
    Mk.le_trans (Mk.meet_le_right _ _) hU
  have hT : Mk.le (Mk.join .bot (Mk.meet Y (Mk.join .bot (Mk.meet L (Mk.join .bot N))))) L := by
    rw [Mk.join_bot_left]; exact hB
  have hD : Mk.meet R (Mk.join .bot (Mk.meet Y (Mk.join .bot (Mk.meet L (Mk.join .bot N))))) = .bot := by
    apply Mk.le_bot_iff.mp
    have h1 := Mk.le_meet (Mk.le_refl R) hT
    rwa [Mk.meet_comm R L, hLR] at h1
  rw [hS, hD, Mk.join_self, Mk.meet_bot_right]

private theorem c3CoreSem_consistent {k : Nat} (x y : Mk k) (hx : x.isCarrierAtom) (hy : y.isCarrierAtom) :
    c3CoreSem x y (Mk.invP y) (Mk.invP x) (Mk.invP x) =
      if x = .neut ∧ y = .neut then .neut
      else if x ≠ .neut ∧ y ≠ .neut ∧ x ≠ y ∧ x ≠ Mk.invP y then .top
      else .bot := by
  cases x with
  | bot | top => cases hx
  | neut =>
      cases y with
      | bot | top => cases hy
      | neut =>
          simp [c3CoreSem, Mk.invP, Mk.join_self, Mk.meet_self]
      | atom o2 s2 =>
          have hne1 : (Mk.neut : Mk k) ≠ .atom o2 (!s2) := fun h => nomatch h
          have hne2 : (Mk.atom o2 s2 : Mk k) ≠ .neut := fun h => nomatch h
          simp [c3CoreSem, Mk.invP,
                Mk.join_ne_atoms (.neut : Mk k) (.atom o2 (!s2)) trivial trivial hne1,
                Mk.meet_top_right,
                Mk.meet_ne_atoms (.neut : Mk k) (.atom o2 (!s2)) trivial trivial hne1,
                Mk.meet_ne_atoms (.atom o2 s2 : Mk k) .neut trivial trivial hne2,
                Mk.join_bot_left, Mk.meet_bot_right, Mk.join_self]
  | atom o1 s1 =>
      cases y with
      | bot | top => cases hy
      | neut =>
          have hne1 : (Mk.atom o1 s1 : Mk k) ≠ .neut := fun h => nomatch h
          have hne2 : (Mk.atom o1 (!s1) : Mk k) ≠ .neut := fun h => nomatch h
          have hne3 : (Mk.atom o1 s1 : Mk k) ≠ .atom o1 (!s1) := by cases s1 <;> intro h <;> injection h with _ hs <;> cases hs
          simp [c3CoreSem, Mk.invP,
                Mk.join_ne_atoms (.atom o1 s1 : Mk k) .neut trivial trivial hne1,
                Mk.meet_top_right,
                Mk.join_ne_atoms (.atom o1 s1 : Mk k) (.atom o1 (!s1)) trivial trivial hne3,
                Mk.meet_ne_atoms (.atom o1 s1 : Mk k) .neut trivial trivial hne1,
                Mk.meet_ne_atoms (.atom o1 (!s1) : Mk k) .neut trivial trivial hne2,
                Mk.join_self, Mk.join_bot_left, Mk.meet_bot_right]
      | atom o2 s2 =>
          have hne_s1 : (Mk.atom o1 s1 : Mk k) ≠ .atom o1 (!s1) := by cases s1 <;> intro h <;> injection h with _ hs <;> cases hs
          have hne_s2 : (Mk.atom o2 s2 : Mk k) ≠ .atom o2 (!s2) := by cases s2 <;> intro h <;> injection h with _ hs <;> cases hs
          by_cases ho : o1 = o2
          · subst ho
            by_cases hs : s1 = s2
            · subst hs
              have hne_e : (Mk.neut : Mk k) ≠ .atom o1 s1 := fun h => nomatch h
              simp [c3CoreSem, Mk.invP,
                    Mk.join_ne_atoms (.atom o1 s1 : Mk k) (.atom o1 (!s1)) trivial trivial hne_s1,
                    Mk.meet_top_right, Mk.join_self,
                    Mk.meet_ne_atoms (.atom o1 (!s1) : Mk k) (.atom o1 s1) trivial trivial hne_s1.symm,
                    Mk.join_bot_left, Mk.join_bot_right,
                    Mk.meet_ne_atoms (.neut : Mk k) (.atom o1 s1) trivial trivial hne_e]
            · have hs' : s2 = !s1 := by cases s1 <;> cases s2 <;> simp_all
              subst hs'
              have hinv : (!!s1) = s1 := Bool.not_not s1
              have hne_e : (Mk.neut : Mk k) ≠ .atom o1 s1 := fun h => nomatch h
              simp [c3CoreSem, Mk.invP, hinv, Mk.join_self, Mk.meet_self,
                    Mk.meet_ne_atoms (.atom o1 (!s1) : Mk k) (.atom o1 s1) trivial trivial hne_s1.symm,
                    Mk.join_bot_right, Mk.join_bot_left,
                    Mk.meet_ne_atoms (.neut : Mk k) (.atom o1 s1) trivial trivial hne_e]
          · have h1 : (Mk.atom o1 s1 : Mk k) ≠ .atom o2 (!s2) := fun h => ho (by injection h)
            have h2 : (Mk.atom o1 s1 : Mk k) ≠ .atom o2 s2 := fun h => ho (by injection h)
            have h3 : (Mk.atom o1 (!s1) : Mk k) ≠ .atom o2 s2 := fun h => ho (by injection h)
            have h4 : (Mk.atom o2 s2 : Mk k) ≠ .atom o2 (!s2) := hne_s2
            have h5 : (Mk.atom o1 (!s1) : Mk k) ≠ .neut := fun h => nomatch h
            simp [c3CoreSem, Mk.invP, h1, h2,
                  Mk.join_ne_atoms (.atom o1 s1 : Mk k) (.atom o2 (!s2)) trivial trivial h1,
                  Mk.meet_top_right,
                  Mk.join_ne_atoms (.atom o1 s1 : Mk k) (.atom o1 (!s1)) trivial trivial hne_s1,
                  Mk.join_ne_atoms (.atom o2 s2 : Mk k) (.atom o2 (!s2)) trivial trivial h4,
                  Mk.join_ne_atoms (.atom o1 s1 : Mk k) (.atom o2 s2) trivial trivial h2,
                  Mk.join_ne_atoms (.atom o1 (!s1) : Mk k) .neut trivial trivial h5]
private theorem c3Pre_spec {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) :
    let pre := c3Pre g hb
    let r0 := c3Pivot g hb
    let r1 := c3Other g hb
    wfWList pre.1 ∧ lpWList pre.1 ∧
    pre.2.1.wf pre.1.length ∧ pre.2.1.lp ∧
    pre.2.2.1.wf pre.1.length ∧ pre.2.2.1.lp ∧
    pre.2.2.2.1.wf pre.1.length ∧ pre.2.2.2.1.lp ∧
    pre.2.2.2.2.1.wf pre.1.length ∧ pre.2.2.2.2.1.lp ∧
    pre.2.2.2.2.2.wf pre.1.length ∧ pre.2.2.2.2.2.lp ∧
    pre.1.length = (if g.mLen = 2 then 0 else 2 * g.mLen - 5) ∧
    (evalWRef (fun _ => (.bot : Mk k)) pre.1 pre.2.1 = .bot ∧
     evalWRef (fun _ => (.bot : Mk k)) pre.1 pre.2.2.1 = .bot ∧
     evalWRef (fun _ => (.bot : Mk k)) pre.1 pre.2.2.2.1 = .bot ∧
     evalWRef (fun _ => (.bot : Mk k)) pre.1 pre.2.2.2.2.1 = .bot ∧
     evalWRef (fun _ => (.bot : Mk k)) pre.1 pre.2.2.2.2.2 = .bot) ∧
    (∀ x : Word k n,
      evalWRef (embed x) pre.1 pre.2.1 = blockVal g x r0 ∧
      evalWRef (embed x) pre.1 pre.2.2.1 = blockVal g x r1 ∧
      evalWRef (embed x) pre.1 pre.2.2.2.1 = Mk.invP (blockVal g x r1) ∧
      Mk.meet (evalWRef (embed x) pre.1 pre.2.2.2.2.1) (evalWRef (embed x) pre.1 pre.2.2.2.2.2) =
        Mk.invP (blockVal g x r0) ∧
      ((∀ j ∈ g.blockList r0, normVal g x j = embed x (g.repCoord r0)) →
        evalWRef (embed x) pre.1 pre.2.2.2.2.1 = Mk.invP (embed x (g.repCoord r0)) ∧
        evalWRef (embed x) pre.1 pre.2.2.2.2.2 = Mk.invP (embed x (g.repCoord r0)))) := by
  let r0 := c3Pivot g hb
  let r1 := c3Other g hb
  have hne01 : r0 ≠ r1 := c3Pivot_ne_other g hb
  have hfr : List.finRange g.blocks = [⟨0, by omega⟩, ⟨1, by omega⟩] := by
    refine List.ext_getElem (by simp [hb]) fun j h1 h2 => ?_
    have hj : j = 0 ∨ j = 1 := by simp at h2; omega
    rcases hj with rfl | rfl <;> apply Fin.ext <;> simp
  have hm_sum : g.mLen = g.blockSize r0 + g.blockSize r1 := by
    have h1 : g.mLen = g.blockSize ⟨0, by omega⟩ + g.blockSize ⟨1, by omega⟩ := by
      rw [← g.sum_blockSize, hfr]; simp [sumNat]
    dsimp only [r0, r1]; unfold c3Other c3Pivot
    by_cases h0 : 2 ≤ g.blockSize ⟨0, by omega⟩ <;> simp [h0] <;> omega
  have hc0_pos := g.blockSize_pos r0
  have hc1_pos := g.blockSize_pos r1
  have hbl_ok : ∀ (neg : Bool) (r : Fin g.blocks) (m : Nat),
      (blockLitRefs g neg r).1.wf m ∧ (blockLitRefs g neg r).1.lp ∧
      ∀ wr ∈ (blockLitRefs g neg r).2, wr.wf m ∧ wr.lp := fun neg r m => by
    unfold blockLitRefs; cases g.blockList r with
    | nil => exact ⟨trivial, trivial, fun _ h => by cases h⟩
    | cons _ _ => exact ⟨trivial, trivial, fun wr hr => by rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; exact ⟨trivial, trivial⟩⟩
  have hbl_len : ∀ (neg : Bool) (r : Fin g.blocks), (blockLitRefs g neg r).2.length = g.blockSize r - 1 := fun neg r => by
    unfold blockLitRefs Cell.blockSize; cases g.blockList r <;> simp
  have hbl_eval : ∀ (x : Word k n) (neg : Bool) (r : Fin g.blocks) (gs' : List (WGate n)),
      meetList (evalWRef (embed x) gs' (blockLitRefs g neg r).1)
               ((blockLitRefs g neg r).2.map (evalWRef (embed x) gs')) =
      Mk.invPBool neg (blockVal g x r) := fun x neg r gs' => by
    unfold blockLitRefs blockVal; cases hbl : g.blockList r with
    | nil => exact absurd hbl (g.blockList_ne_nil r)
    | cons j js =>
        have h1 : evalWRef (embed x) gs' (.inl j, xor neg (g.coordSign j)) = Mk.invPBool neg (normVal g x j) := by
          dsimp only [evalWRef, normVal]; rw [Mk.invPBool_invPBool]
        have h2 : (js.map fun u => (.inl u, xor neg (g.coordSign u))).map (evalWRef (embed x) gs') =
            (js.map (normVal g x)).map (Mk.invPBool neg) := by
          rw [List.map_map, List.map_map]; apply List.map_congr_left; intro u _
          dsimp only [Function.comp, evalWRef, normVal]; rw [Mk.invPBool_invPBool]
        rw [h1, h2, ← meetList_invPBool]
  have hbl_bot : ∀ (neg : Bool) (r : Fin g.blocks) (gs' : List (WGate n)),
      meetList (evalWRef (fun _ => (.bot : Mk k)) gs' (blockLitRefs g neg r).1)
               ((blockLitRefs g neg r).2.map (evalWRef (fun _ => (.bot : Mk k)) gs')) = .bot := fun neg r gs' => by
    have h1 : evalWRef (fun _ => (.bot : Mk k)) gs' (blockLitRefs g neg r).1 = .bot := by
      unfold blockLitRefs; cases g.blockList r <;> simp [evalWRef, Mk.invPBool, Mk.invP]
    rw [h1]; exact meetList_bot_of_mem _ _ (Or.inl rfl)
  let pX := pushMeetW [] (blockLitRefs g false r0).1 (blockLitRefs g false r0).2
  obtain ⟨⟨sX, hsX, hlX⟩, hpX_wf, hpX_rwf, hpX_lp, hpX_ev⟩ := pushMeetW_spec (blockLitRefs g false r0).2 [] (blockLitRefs g false r0).1 wfWList_nil
    (hbl_ok false r0 0).1 (fun wr h => ((hbl_ok false r0 0).2.2 wr h).1)
  have hlpX := hpX_lp (fun _ h => by cases h) (hbl_ok false r0 0).2.1 (fun wr h => ((hbl_ok false r0 0).2.2 wr h).2)
  let pY := pushMeetW pX.1 (blockLitRefs g false r1).1 (blockLitRefs g false r1).2
  obtain ⟨⟨sY, hsY, hlY⟩, hpY_wf, hpY_rwf, hpY_lp, hpY_ev⟩ := pushMeetW_spec (blockLitRefs g false r1).2 pX.1 (blockLitRefs g false r1).1 hpX_wf
    (hbl_ok false r1 _).1 (fun wr h => ((hbl_ok false r1 _).2.2 wr h).1)
  have hlpY := hpY_lp hlpX.1 (hbl_ok false r1 0).2.1 (fun wr h => ((hbl_ok false r1 0).2.2 wr h).2)
  let pN := pushMeetW pY.1 (blockLitRefs g true r1).1 (blockLitRefs g true r1).2
  obtain ⟨⟨sN, hsN, hlN⟩, hpN_wf, hpN_rwf, hpN_lp, hpN_ev⟩ := pushMeetW_spec (blockLitRefs g true r1).2 pY.1 (blockLitRefs g true r1).1 hpY_wf
    (hbl_ok true r1 _).1 (fun wr h => ((hbl_ok true r1 _).2.2 wr h).1)
  have hlpN := hpN_lp hlpY.1 (hbl_ok true r1 0).2.1 (fun wr h => ((hbl_ok true r1 0).2.2 wr h).2)
  have hlenX : pX.1.length = g.blockSize r0 - 1 := by dsimp [pX]; rw [hsX, List.nil_append, hlX, hbl_len]
  have hlenY : pY.1.length = (g.blockSize r0 - 1) + (g.blockSize r1 - 1) := by dsimp [pY]; rw [hsY, List.length_append, hlenX, hlY, hbl_len]
  have hlenN : pN.1.length = (g.blockSize r0 - 1) + 2 * (g.blockSize r1 - 1) := by dsimp [pN]; rw [hsN, List.length_append, hlenY, hlN, hbl_len]; omega
  dsimp only [c3Pre]
  by_cases hm2 : 2 < g.mLen
  · simp only [hm2, ite_true]
    have hc0_2 : 2 ≤ g.blockSize r0 := c3Pivot_size_ge2 g hb hm2
    cases hbl : g.blockList r0 with
    | nil => exfalso; unfold Cell.blockSize at hc0_2; rw [hbl] at hc0_2; simp at hc0_2
    | cons vA tl =>
        cases tl with
        | nil => exfalso; unfold Cell.blockSize at hc0_2; rw [hbl] at hc0_2; simp at hc0_2
        | cons vB rest =>
            dsimp only
            let pR := pushMeetW pN.1 (.inl vB, !(g.coordSign vB)) (rest.map (fun j => (.inl j, !(g.coordSign j))))
            obtain ⟨⟨sR, hsR, hlR⟩, hpR_wf, hpR_rwf, hpR_lp, hpR_ev⟩ := pushMeetW_spec (rest.map (fun j => (.inl j, !(g.coordSign j)))) pN.1 (.inl vB, !(g.coordSign vB)) hpN_wf
              trivial (fun wr h => by rcases List.mem_map.mp h with ⟨_, _, rfl⟩; trivial)
            have hlpR := hpR_lp hlpN.1 trivial (fun wr h => by rcases List.mem_map.mp h with ⟨_, _, rfl⟩; trivial)
            have hbr0 : g.blockSize r0 = rest.length + 2 := by unfold Cell.blockSize; rw [hbl]; simp
            have hlenR : pR.1.length = (if g.mLen = 2 then 0 else 2 * g.mLen - 5) := by
              have hne2 : g.mLen ≠ 2 := by omega
              simp only [hne2, ite_false]; dsimp [pR]; rw [hsR, List.length_append, hlR, List.length_map, hlenN]; omega
            have hle_XR : pX.1.length ≤ pR.1.length := by rw [hsR, hsN, hsY, List.length_append, List.length_append, List.length_append]; omega
            have hle_YR : pY.1.length ≤ pR.1.length := by rw [hsR, hsN, List.length_append, List.length_append]; omega
            have hle_NR : pN.1.length ≤ pR.1.length := by rw [hsR, List.length_append]; omega
            have hpR_X : pR.1 = pX.1 ++ (sY ++ sN ++ sR) := by rw [hsR, hsN, hsY]; simp [List.append_assoc]
            have hpR_Y : pR.1 = pY.1 ++ (sN ++ sR) := by rw [hsR, hsN, List.append_assoc]
            refine ⟨hpR_wf, hlpR.1, WRef.wf_mono hle_XR hpX_rwf, hlpX.2,
              WRef.wf_mono hle_YR hpY_rwf, hlpY.2, WRef.wf_mono hle_NR hpN_rwf, hlpN.2,
              trivial, trivial, hpR_rwf, hlpR.2, hlenR, ?_, ?_⟩
            · refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · rw [hpR_X, evalWRef_append_left _ pX.1 _ hpX_rwf, hpX_ev k _]; exact hbl_bot false r0 []
              · rw [hpR_Y, evalWRef_append_left _ pY.1 _ hpY_rwf, hpY_ev k _]; exact hbl_bot false r1 pX.1
              · rw [hsR, evalWRef_append_left _ pN.1 _ hpN_rwf, hpN_ev k _]; exact hbl_bot true r1 pY.1
              · simp [evalWRef, Mk.invPBool, Mk.invP]
              · rw [hpR_ev k _]; apply meetList_bot_of_mem _ _ (Or.inl (by simp [evalWRef, Mk.invPBool, Mk.invP]))
            · intro x
              have hevX : evalWRef (embed x) pR.1 pX.2 = blockVal g x r0 := by
                rw [hpR_X, evalWRef_append_left _ pX.1 _ hpX_rwf, hpX_ev k _, hbl_eval x false r0]; rfl
              have hevY : evalWRef (embed x) pR.1 pY.2 = blockVal g x r1 := by
                rw [hpR_Y, evalWRef_append_left _ pY.1 _ hpY_rwf, hpY_ev k _, hbl_eval x false r1]; rfl
              have hevN : evalWRef (embed x) pR.1 pN.2 = Mk.invP (blockVal g x r1) := by
                rw [hsR, evalWRef_append_left _ pN.1 _ hpN_rwf, hpN_ev k _, hbl_eval x true r1]; rfl
              have hevL : evalWRef (embed x) pR.1 (.inl vA, !(g.coordSign vA)) = Mk.invP (normVal g x vA) := by
                dsimp only [evalWRef, normVal]; rw [show (!(g.coordSign vA)) = xor true (g.coordSign vA) by cases g.coordSign vA <;> rfl, ← Mk.invPBool_invPBool]; rfl
              have hevR : evalWRef (embed x) pR.1 pR.2 = Mk.invP (meetList (normVal g x vB) (rest.map (normVal g x))) := by
                rw [hpR_ev k _]
                have h1 : evalWRef (embed x) pN.1 (.inl vB, !(g.coordSign vB)) = Mk.invPBool true (normVal g x vB) := by
                  dsimp only [evalWRef, normVal]; rw [show (!(g.coordSign vB)) = xor true (g.coordSign vB) by cases g.coordSign vB <;> rfl, ← Mk.invPBool_invPBool]
                have h2 : (rest.map fun j => (.inl j, !(g.coordSign j))).map (evalWRef (embed x) pN.1) =
                    (rest.map (normVal g x)).map (Mk.invPBool true) := by
                  rw [List.map_map, List.map_map]; apply List.map_congr_left; intro u _
                  dsimp only [Function.comp, evalWRef, normVal]
                  rw [show (!(g.coordSign u)) = xor true (g.coordSign u) by cases g.coordSign u <;> rfl, ← Mk.invPBool_invPBool]
                rw [h1, h2, ← meetList_invPBool]; rfl
              refine ⟨hevX, hevY, hevN, ?_, ?_⟩
              · rw [hevL, hevR, ← Mk.invP_meet]
                congr 1; unfold blockVal; rw [hbl]; simp only [List.map_cons, meetList]
                have hassoc : ∀ (a b : Mk k) (ls : List (Mk k)), Mk.meet a (meetList b ls) = meetList (Mk.meet a b) ls := fun a b ls => by
                  induction ls generalizing a b with | nil => rfl | cons c cs ih => simp only [meetList, ih, Mk.meet_assoc]
                exact hassoc _ _ _
              · intro hcon
                have hA := hcon vA (List.Mem.head _)
                have hB := hcon vB (List.Mem.tail _ (List.Mem.head _))
                refine ⟨by rw [hevL, hA], ?_⟩
                rw [hevR]; congr 1
                apply meetList_eq_const (embed x (g.repCoord r0)) (normVal g x vB) (rest.map (normVal g x)) hB
                intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
                exact hcon u (List.Mem.tail _ (List.Mem.tail _ hu))
  · simp only [hm2, ite_false]
    have hm_eq2 : g.mLen = 2 := by have := g.blocks_le_mLen; omega
    have hc0_1 : g.blockSize r0 = 1 := by omega
    have hc1_1 : g.blockSize r1 = 1 := by omega
    let pN0 := pushMeetW pN.1 (blockLitRefs g true r0).1 (blockLitRefs g true r0).2
    obtain ⟨⟨sN0, hsN0, hlN0⟩, hpN0_wf, hpN0_rwf, hpN0_lp, hpN0_ev⟩ := pushMeetW_spec (blockLitRefs g true r0).2 pN.1 (blockLitRefs g true r0).1 hpN_wf
      (hbl_ok true r0 _).1 (fun wr h => ((hbl_ok true r0 _).2.2 wr h).1)
    have hlpN0 := hpN0_lp hlpN.1 (hbl_ok true r0 0).2.1 (fun wr h => ((hbl_ok true r0 0).2.2 wr h).2)
    have hlenN0 : pN0.1.length = (if g.mLen = 2 then 0 else 2 * g.mLen - 5) := by
      simp only [hm_eq2, ite_true]; dsimp [pN0]; rw [hsN0, List.length_append, hlN0, hbl_len, hlenN]; simp only [hc0_1, hc1_1]
    have hle_X : pX.1.length ≤ pN0.1.length := by rw [hsN0, hsN, hsY, List.length_append, List.length_append, List.length_append]; omega
    have hle_Y : pY.1.length ≤ pN0.1.length := by rw [hsN0, hsN, List.length_append, List.length_append]; omega
    have hle_N : pN.1.length ≤ pN0.1.length := by rw [hsN0, List.length_append]; omega
    have hp_X : pN0.1 = pX.1 ++ (sY ++ sN ++ sN0) := by rw [hsN0, hsN, hsY]; simp [List.append_assoc]
    have hp_Y : pN0.1 = pY.1 ++ (sN ++ sN0) := by rw [hsN0, hsN, List.append_assoc]
    refine ⟨hpN0_wf, hlpN0.1, WRef.wf_mono hle_X hpX_rwf, hlpX.2,
      WRef.wf_mono hle_Y hpY_rwf, hlpY.2, WRef.wf_mono hle_N hpN_rwf, hlpN.2,
      hpN0_rwf, hlpN0.2, hpN0_rwf, hlpN0.2, hlenN0, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hp_X, evalWRef_append_left _ pX.1 _ hpX_rwf, hpX_ev k _]; exact hbl_bot false r0 []
      · rw [hp_Y, evalWRef_append_left _ pY.1 _ hpY_rwf, hpY_ev k _]; exact hbl_bot false r1 pX.1
      · rw [hsN0, evalWRef_append_left _ pN.1 _ hpN_rwf, hpN_ev k _]; exact hbl_bot true r1 pY.1
      · rw [hpN0_ev k _]; exact hbl_bot true r0 pN.1
      · rw [hpN0_ev k _]; exact hbl_bot true r0 pN.1
    · intro x
      have hevX : evalWRef (embed x) pN0.1 pX.2 = blockVal g x r0 := by
        rw [hp_X, evalWRef_append_left _ pX.1 _ hpX_rwf, hpX_ev k _, hbl_eval x false r0]; rfl
      have hevY : evalWRef (embed x) pN0.1 pY.2 = blockVal g x r1 := by
        rw [hp_Y, evalWRef_append_left _ pY.1 _ hpY_rwf, hpY_ev k _, hbl_eval x false r1]; rfl
      have hevN : evalWRef (embed x) pN0.1 pN.2 = Mk.invP (blockVal g x r1) := by
        rw [hsN0, evalWRef_append_left _ pN.1 _ hpN_rwf, hpN_ev k _, hbl_eval x true r1]; rfl
      have hevN0 : evalWRef (embed x) pN0.1 pN0.2 = Mk.invP (blockVal g x r0) := by
        rw [hpN0_ev k _, hbl_eval x true r0]; rfl
      refine ⟨hevX, hevY, hevN, by rw [hevN0, Mk.meet_self], fun hcon => ?_⟩
      have hbv0 : blockVal g x r0 = embed x (g.repCoord r0) := by
        unfold blockVal; cases hbl : g.blockList r0 with
        | nil => exact absurd hbl (g.blockList_ne_nil r0)
        | cons j js =>
            apply meetList_eq_const (embed x (g.repCoord r0)) (normVal g x j) (js.map (normVal g x)) (hcon j (by rw [hbl]; exact List.Mem.head _))
            intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
            exact hcon u (by rw [hbl]; exact List.Mem.tail _ hu)
      rw [hevN0, hbv0]; exact ⟨rfl, rfl⟩

private theorem c3Gates_wf_lp {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) :
    wfWListExt (c3Gates g hb) ∧ lpWListExt (c3Gates g hb) ∧
    (c3Gates g hb).length = 2 * g.mLen + 6 + (if g.mLen = 2 then 1 else 0) := by
  have hp := c3Pre_spec g hb
  let pre := c3Pre g hb
  let b0 := pre.1.length
  have hlen : (c3Gates g hb).length = b0 + 11 := by
    dsimp only [c3Gates, c3Core]; rw [List.length_append, List.length_map]; simp [b0, pre]
  have hlen_exact : (c3Gates g hb).length = 2 * g.mLen + 6 + (if g.mLen = 2 then 1 else 0) := by
    have := g.blocks_le_mLen; rw [hlen]; dsimp [b0]; rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.1]
    by_cases hm2 : g.mLen = 2 <;> simp only [hm2, ite_true, ite_false] <;> omega
  have hboth : ∀ (j : Nat) (hj : j < (c3Gates g hb).length),
      (((c3Gates g hb)[j]'hj).l.wf j ∧ ((c3Gates g hb)[j]'hj).r.wf j) ∧
      (((c3Gates g hb)[j]'hj).l.lp ∧ ((c3Gates g hb)[j]'hj).r.lp) := fun j hj => by
    by_cases hlt : j < b0
    · have hget : (c3Gates g hb)[j]'hj = liftWGate (pre.1[j]'hlt) := by
        have hj' : j < (pre.1.map liftWGate ++ c3Core b0 pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2).length := hj
        change (pre.1.map liftWGate ++ c3Core b0 pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2)[j]'hj' = _
        rw [List.getElem_append_left (by rw [List.length_map]; exact hlt), List.getElem_map]
      rw [hget]; exact ⟨hp.1 j hlt, hp.2.1 j hlt⟩
    · have hge : b0 ≤ j := Nat.le_of_not_lt hlt
      have hsub : j - b0 < 11 := by omega
      have hget : (c3Gates g hb)[j]'hj = (c3Core b0 pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2)[j - b0]'hsub := by
        have hj' : j < (pre.1.map liftWGate ++ c3Core b0 pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2).length := hj
        change (pre.1.map liftWGate ++ c3Core b0 pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2)[j]'hj' = _
        rw [List.getElem_append_right (by rw [List.length_map]; exact hge)]
        congr 1; rw [List.length_map]
      rw [hget]
      generalize hk : j - b0 = t at hsub ⊢
      have hge' : pre.1.length ≤ j := hge
      have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [c3Core, List.getElem_cons_zero, List.getElem_cons_succ, WRefExt.wf, WRefExt.lp]
      · exact ⟨⟨WRef.wf_mono hge' hp.2.2.1, WRef.wf_mono hge' hp.2.2.2.2.2.2.1⟩, ⟨hp.2.2.2.1, hp.2.2.2.2.2.2.2.1⟩⟩
      · exact ⟨⟨WRef.wf_mono hge' hp.2.2.2.2.2.2.2.2.1, by simp [WRef.wf]; omega⟩, ⟨hp.2.2.2.2.2.2.2.2.2.1, rfl⟩⟩
      · exact ⟨⟨WRef.wf_mono hge' hp.2.2.1, by simp [WRef.wf]; omega⟩, ⟨hp.2.2.2.1, rfl⟩⟩
      · exact ⟨⟨WRef.wf_mono hge' hp.2.2.2.2.1, by simp [WRef.wf]; omega⟩, ⟨hp.2.2.2.2.2.1, rfl⟩⟩
      · exact ⟨⟨by simp [WRef.wf]; omega, WRef.wf_mono hge' hp.2.2.2.2.2.2.1⟩, ⟨rfl, hp.2.2.2.2.2.2.2.1⟩⟩
      · exact ⟨⟨WRef.wf_mono hge' hp.2.2.1, by simp [WRef.wf]; omega⟩, ⟨hp.2.2.2.1, rfl⟩⟩
      · exact ⟨⟨by simp [WRef.wf]; omega, by simp [WRef.wf]; omega⟩, ⟨rfl, rfl⟩⟩
      · exact ⟨⟨WRef.wf_mono hge' hp.2.2.2.2.2.2.2.2.2.2.1, by simp [WRef.wf]; omega⟩, ⟨hp.2.2.2.2.2.2.2.2.2.2.2.1, rfl⟩⟩
      · exact ⟨⟨by simp [WRef.wf]; omega, trivial⟩, ⟨rfl, trivial⟩⟩
      · exact ⟨⟨by simp [WRef.wf]; omega, by simp [WRef.wf]; omega⟩, ⟨rfl, rfl⟩⟩
      · exact ⟨⟨by simp [WRef.wf]; omega, by simp [WRef.wf]; omega⟩, ⟨rfl, rfl⟩⟩
  exact ⟨fun j hj => (hboth j hj).1, fun j hj => (hboth j hj).2, hlen_exact⟩

/-- **Construction C3 (`b = 2, h = 0`)**: explicit `EOnly`, boundary-safe `IsLeafP` `DagExt n`
    achieving exact size `2m + 6 + [m = 2]` (`11` gates at `m = 2`, saving 2 gates over constant-free). -/
def buildC3Dag {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) : DagExt n :=
  let h := c3Gates_wf_lp g hb
  compileDagExt (c3Gates g hb) h.1 (some (.inr ((c3Pre g hb).1.length + 10), false))
    (by simp only [WRefExt.wf, WRef.wf, c3Gates, c3Core, List.length_append, List.length_map]; simp)

private def evalWRefExtWith {k n : Nat} (y : Fin n → Mk k) (d : DagExt n) : WRefExt n → Mk k
  | none => .neut
  | some (.inl v, f) => Mk.invPBool f (y v)
  | some (.inr u, f) => if hu : u < d.size then Mk.invPBool f (evalDagExtGate y d u hu) else .bot

theorem theorem_C3_leafP_const_e_upper {k n : Nat} (g : Cell k n)
    (hb : g.blocks = 2) (hh : g.hLen = 0) :
    let d := buildC3Dag g hb
    IsExactGuardDagExt g d ∧ d.IsLeafP ∧ d.EOnly ∧
    evalDagExt (fun _ => (.bot : Mk k)) d = .bot ∧
    d.size = 2 * g.mLen + 6 + (if g.mLen = 2 then 1 else 0) := by
  have hp := c3Pre_spec g hb
  have hwl := c3Gates_wf_lp g hb
  let pre := c3Pre g hb
  let b0 := pre.1.length
  let d := buildC3Dag g hb
  have hd_len : d.size = b0 + 11 := by
    dsimp only [d, buildC3Dag, compileDagExt, c3Gates, c3Core]; rw [List.length_append, List.length_map]; simp [b0, pre]
  have hev_core : ∀ y : Fin n → Mk k,
      evalDagExt y d = c3CoreSem
        (evalWRef y pre.1 pre.2.1) (evalWRef y pre.1 pre.2.2.1)
        (evalWRef y pre.1 pre.2.2.2.1) (evalWRef y pre.1 pre.2.2.2.2.1)
        (evalWRef y pre.1 pre.2.2.2.2.2) := fun y => by
    have hstep : ∀ t (ht : t < 11),
        evalDagExtGate y d (b0 + t) (by omega) =
          let gt := (c3Core b0 pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2)[t]'ht
          if gt.isJoin then Mk.join (evalWRefExtWith y d gt.l) (evalWRefExtWith y d gt.r)
          else Mk.meet (evalWRefExtWith y d gt.l) (evalWRefExtWith y d gt.r) := fun t ht => by
      have hbd : b0 + t < (c3Gates g hb).length := by
        change b0 + t < d.size; omega
      have hget : (c3Gates g hb)[b0 + t]'hbd = (c3Core b0 pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2)[t]'ht := by
        have hbd' : b0 + t < (pre.1.map liftWGate ++ c3Core b0 pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2).length := hbd
        change (pre.1.map liftWGate ++ c3Core b0 pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2)[b0 + t]'hbd' = _
        rw [List.getElem_append_right (by rw [List.length_map]; exact Nat.le_add_right b0 t)]
        congr 1; rw [List.length_map]; omega
      rw [evalDagExtGate_eq y d ⟨b0 + t, by omega⟩]
      have href : ∀ (r : WRefExt n) (hr : r.wf (b0 + t)),
          evalDagExtRef y d (Nat.le_of_lt (show b0 + t < d.size by omega)) (r.toDagExtRef hr) =
            evalWRefExtWith y d r := fun r hr => by
        cases r with
        | none => rfl
        | some r' =>
            rcases r' with ⟨v | u, f⟩
            · rfl
            · have hu : u < d.size := by change u < b0 + t at hr; omega
              simp only [WRefExt.toDagExtRef, evalDagExtRef, evalWRefExtWith, hu, dite_true]
      have h1 : d.isJoin ⟨b0 + t, by omega⟩ = ((c3Core b0 pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2)[t]'ht).isJoin := by
        dsimp only [d, buildC3Dag, compileDagExt]; rw [hget]
      have hwf_t : ((c3Core b0 pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2)[t]'ht).l.wf (b0 + t) ∧
          ((c3Core b0 pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2)[t]'ht).r.wf (b0 + t) := by
        have h := hwl.1 (b0 + t) hbd; rw [hget] at h; exact h
      have h2 : evalDagExtRef y d (Nat.le_of_lt (show b0 + t < d.size by omega)) (d.lhs ⟨b0 + t, by omega⟩) =
          evalWRefExtWith y d ((c3Core b0 pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2)[t]'ht).l := by
        have hl : d.lhs ⟨b0 + t, by omega⟩ = ((c3Core b0 pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2)[t]'ht).l.toDagExtRef hwf_t.1 := by
          dsimp only [d, buildC3Dag, compileDagExt]
          have hgen : ∀ (g1 g2 : WGateExt n) (he : g1 = g2) (h1 : g1.l.wf (b0 + t)) (h2 : g2.l.wf (b0 + t)),
              g1.l.toDagExtRef h1 = g2.l.toDagExtRef h2 := fun _ _ he _ _ => by subst he; rfl
          exact hgen _ _ hget _ _
        rw [hl]; exact href _ hwf_t.1
      have h3 : evalDagExtRef y d (Nat.le_of_lt (show b0 + t < d.size by omega)) (d.rhs ⟨b0 + t, by omega⟩) =
          evalWRefExtWith y d ((c3Core b0 pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2)[t]'ht).r := by
        have hr : d.rhs ⟨b0 + t, by omega⟩ = ((c3Core b0 pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2)[t]'ht).r.toDagExtRef hwf_t.2 := by
          dsimp only [d, buildC3Dag, compileDagExt]
          have hgen : ∀ (g1 g2 : WGateExt n) (he : g1 = g2) (h1 : g1.r.wf (b0 + t)) (h2 : g2.r.wf (b0 + t)),
              g1.r.toDagExtRef h1 = g2.r.toDagExtRef h2 := fun _ _ he _ _ => by subst he; rfl
          exact hgen _ _ hget _ _
        rw [hr]; exact href _ hwf_t.2
      rw [h1, h2, h3]
    have hpreR : ∀ (r : WRef n), r.wf b0 →
        evalWRefExtWith y d (some r) = evalWRef y pre.1 r := fun r hr => by
      rcases r with ⟨v | u, f⟩
      · rfl
      · have hu : u < d.size := by change u < b0 at hr; omega
        simp only [evalWRefExtWith, hu, dite_true, evalWRef]
        congr 1
        dsimp only [d, buildC3Dag, c3Gates]
        exact evalDagExt_lift_prefix y pre.1 (c3Core b0 pre.2.1 pre.2.2.1 pre.2.2.2.1 pre.2.2.2.2.1 pre.2.2.2.2.2) hwl.1 _ _ u hr
    have g0 : evalDagExtGate y d (b0 + 0) (by omega) = Mk.join (evalWRef y pre.1 pre.2.1) (evalWRef y pre.1 pre.2.2.2.1) := by
      rw [hstep 0 (by omega)]; simp only [c3Core, List.getElem_cons_zero, ite_true]
      rw [hpreR _ hp.2.2.1, hpreR _ hp.2.2.2.2.2.2.1]
    have g1 : evalDagExtGate y d (b0 + 1) (by omega) = Mk.meet (evalWRef y pre.1 pre.2.2.2.2.1) (evalDagExtGate y d (b0 + 0) (by omega)) := by
      rw [hstep 1 (by omega)]; simp only [c3Core, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
      rw [hpreR _ hp.2.2.2.2.2.2.2.2.1]; simp only [evalWRefExtWith, show b0 + 0 < d.size by omega, dite_true, Mk.invPBool, Bool.false_eq_true, ite_false]; rfl
    have g2 : evalDagExtGate y d (b0 + 2) (by omega) = Mk.join (evalWRef y pre.1 pre.2.1) (evalDagExtGate y d (b0 + 1) (by omega)) := by
      rw [hstep 2 (by omega)]; simp only [c3Core, List.getElem_cons_succ, List.getElem_cons_zero, ite_true]
      rw [hpreR _ hp.2.2.1]; simp only [evalWRefExtWith, show b0 + 1 < d.size by omega, dite_true, Mk.invPBool, Bool.false_eq_true, ite_false]; rfl
    have g3 : evalDagExtGate y d (b0 + 3) (by omega) = Mk.meet (evalWRef y pre.1 pre.2.2.1) (evalDagExtGate y d (b0 + 2) (by omega)) := by
      rw [hstep 3 (by omega)]; simp only [c3Core, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
      rw [hpreR _ hp.2.2.2.2.1]; simp only [evalWRefExtWith, show b0 + 2 < d.size by omega, dite_true, Mk.invPBool, Bool.false_eq_true, ite_false]; rfl
    have g4 : evalDagExtGate y d (b0 + 4) (by omega) = Mk.join (evalDagExtGate y d (b0 + 3) (by omega)) (evalWRef y pre.1 pre.2.2.2.1) := by
      rw [hstep 4 (by omega)]; simp only [c3Core, List.getElem_cons_succ, List.getElem_cons_zero, ite_true]
      rw [hpreR _ hp.2.2.2.2.2.2.1]; simp only [evalWRefExtWith, show b0 + 3 < d.size by omega, dite_true, Mk.invPBool, Bool.false_eq_true, ite_false]; rfl
    have g5 : evalDagExtGate y d (b0 + 5) (by omega) = Mk.meet (evalWRef y pre.1 pre.2.1) (evalDagExtGate y d (b0 + 4) (by omega)) := by
      rw [hstep 5 (by omega)]; simp only [c3Core, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
      rw [hpreR _ hp.2.2.1]; simp only [evalWRefExtWith, show b0 + 4 < d.size by omega, dite_true, Mk.invPBool, Bool.false_eq_true, ite_false]; rfl
    have g6 : evalDagExtGate y d (b0 + 6) (by omega) = Mk.join (evalDagExtGate y d (b0 + 5) (by omega)) (evalDagExtGate y d (b0 + 3) (by omega)) := by
      rw [hstep 6 (by omega)]; simp only [c3Core, List.getElem_cons_succ, List.getElem_cons_zero, ite_true]
      simp only [evalWRefExtWith, show b0 + 5 < d.size by omega, show b0 + 3 < d.size by omega, dite_true, Mk.invPBool, Bool.false_eq_true, ite_false]
    have g7 : evalDagExtGate y d (b0 + 7) (by omega) = Mk.meet (evalWRef y pre.1 pre.2.2.2.2.2) (evalDagExtGate y d (b0 + 6) (by omega)) := by
      rw [hstep 7 (by omega)]; simp only [c3Core, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
      rw [hpreR _ hp.2.2.2.2.2.2.2.2.2.2.1]; simp only [evalWRefExtWith, show b0 + 6 < d.size by omega, dite_true, Mk.invPBool, Bool.false_eq_true, ite_false]; rfl
    have g8 : evalDagExtGate y d (b0 + 8) (by omega) = Mk.join (evalDagExtGate y d (b0 + 7) (by omega)) .neut := by
      rw [hstep 8 (by omega)]; simp only [c3Core, List.getElem_cons_succ, List.getElem_cons_zero, ite_true]
      simp only [evalWRefExtWith, show b0 + 7 < d.size by omega, dite_true, Mk.invPBool, Bool.false_eq_true, ite_false]
    have g9 : evalDagExtGate y d (b0 + 9) (by omega) = Mk.join (evalDagExtGate y d (b0 + 5) (by omega)) (evalDagExtGate y d (b0 + 7) (by omega)) := by
      rw [hstep 9 (by omega)]; simp only [c3Core, List.getElem_cons_succ, List.getElem_cons_zero, ite_true]
      simp only [evalWRefExtWith, show b0 + 5 < d.size by omega, show b0 + 7 < d.size by omega, dite_true, Mk.invPBool, Bool.false_eq_true, ite_false]
    have g10 : evalDagExtGate y d (b0 + 10) (by omega) = Mk.meet (evalDagExtGate y d (b0 + 8) (by omega)) (evalDagExtGate y d (b0 + 9) (by omega)) := by
      rw [hstep 10 (by omega)]; simp only [c3Core, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
      simp only [evalWRefExtWith, show b0 + 8 < d.size by omega, show b0 + 9 < d.size by omega, dite_true, Mk.invPBool, Bool.false_eq_true, ite_false]
    unfold evalDagExt; change evalDagExtGate y d (b0 + 10) (by omega) = _
    rw [g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0]; rfl
  refine ⟨?_, compileDagExt_isLeafP _ hwl.1 hwl.2.1 _ _ rfl, compileDagExt_eOnly _ hwl.1 _ _, ?_, hwl.2.2⟩
  · -- `IsExactGuardDagExt g d`
    let r0 := c3Pivot g hb
    let r1 := c3Other g hb
    have hne01 : r0 ≠ r1 := c3Pivot_ne_other g hb
    have hr_all : ∀ r : Fin g.blocks, r = r0 ∨ r = r1 := fun r => by
      dsimp only [r0, r1]; unfold c3Other c3Pivot
      by_cases h0 : 2 ≤ g.blockSize ⟨0, by omega⟩ <;> simp only [h0, ite_true, ite_false]
      · by_cases hr0 : r.val = 0
        · exact Or.inl (Fin.ext hr0)
        · exact Or.inr (Fin.ext (by dsimp only; have := r.isLt; omega))
      · by_cases hr0 : r.val = 0
        · exact Or.inr (Fin.ext hr0)
        · exact Or.inl (Fin.ext (by dsimp only; have := r.isLt; omega))
    intro x
    rw [hev_core (embed x)]
    obtain ⟨hX, hY, hN, hLR, hLR_con⟩ := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x
    rw [hX, hY, hN]
    rcases all_true_or_false (fun j => decide (normVal g x j = embed x (g.repCoord r1))) (g.blockList r1) with hcon1' | ⟨j1b, hj1m, hj1f⟩
    · have hcon1 : ∀ j ∈ g.blockList r1, normVal g x j = embed x (g.repCoord r1) := fun j hj => of_decide_eq_true (hcon1' j hj)
      have hbv1 : blockVal g x r1 = embed x (g.repCoord r1) := by
        unfold blockVal; cases hbl : g.blockList r1 with
        | nil => exact absurd hbl (g.blockList_ne_nil r1)
        | cons j js =>
            apply meetList_eq_const (embed x (g.repCoord r1)) (normVal g x j) (js.map (normVal g x)) (hcon1 j (by rw [hbl]; exact List.Mem.head _))
            intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
            exact hcon1 u (by rw [hbl]; exact List.Mem.tail _ hu)
      rcases all_true_or_false (fun j => decide (normVal g x j = embed x (g.repCoord r0))) (g.blockList r0) with hcon0' | ⟨j0b, hj0m, hj0f⟩
      · have hcon0 : ∀ j ∈ g.blockList r0, normVal g x j = embed x (g.repCoord r0) := fun j hj => of_decide_eq_true (hcon0' j hj)
        have hbv0 : blockVal g x r0 = embed x (g.repCoord r0) := by
          unfold blockVal; cases hbl : g.blockList r0 with
          | nil => exact absurd hbl (g.blockList_ne_nil r0)
          | cons j js =>
              apply meetList_eq_const (embed x (g.repCoord r0)) (normVal g x j) (js.map (normVal g x)) (hcon0 j (by rw [hbl]; exact List.Mem.head _))
              intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
              exact hcon0 u (by rw [hbl]; exact List.Mem.tail _ hu)
        obtain ⟨hL, hR⟩ := hLR_con hcon0
        rw [hbv0, hbv1, hL, hR, c3CoreSem_consistent (embed x (g.repCoord r0)) (embed x (g.repCoord r1)) (embedAtom_isCarrierAtom _) (embedAtom_isCarrierAtom _)]
        have hdisj_iff : g.disjointSupport x ↔ embed x (g.repCoord r0) = .neut ∧ embed x (g.repCoord r1) = .neut := by
          constructor
          · intro hd
            have h0 : x (g.repCoord r0) = none := hd (g.repCoord r0) (g.repCoord_inB_false r0)
            have h1 : x (g.repCoord r1) = none := hd (g.repCoord r1) (g.repCoord_inB_false r1)
            exact ⟨by simp [embed, h0, embedAtom], by simp [embed, h1, embedAtom]⟩
          · intro ⟨h0, h1⟩ j hjb
            have ⟨r, hr⟩ := exists_block_of_inB_false g hjb
            have hmem : j ∈ g.blockList r := List.mem_filter.mpr ⟨List.mem_finRange j, hr⟩
            have hnv : normVal g x j = .neut := by
              rcases hr_all r with rfl | rfl
              · rw [hcon0 j hmem, h0]
              · rw [hcon1 j hmem, h1]
            unfold normVal at hnv; rw [Mk.invPBool_eq_neut_iff] at hnv
            cases hxj : x j with | none => rfl | some _ => simp [embed, hxj, embedAtom] at hnv
        have hsame_iff : cellOfWord x = some g ↔
            embed x (g.repCoord r0) ≠ .neut ∧ embed x (g.repCoord r1) ≠ .neut ∧
            embed x (g.repCoord r0) ≠ embed x (g.repCoord r1) ∧
            embed x (g.repCoord r0) ≠ Mk.invP (embed x (g.repCoord r1)) := by
          rw [word_matches_unique_cell x g, sameCell_iff_normVal g x]
          constructor
          · intro ⟨_, _, hnf, hdiff⟩
            have h0 : embed x (g.repCoord r0) ≠ .neut := by cases h : x (g.repCoord r0) with | none => have := hnf r0; simp [embed, h, embedAtom, Mk.isNonFixed] at this | some _ => simp [embed, h, embedAtom]
            have h1 : embed x (g.repCoord r1) ≠ .neut := by cases h : x (g.repCoord r1) with | none => have := hnf r1; simp [embed, h, embedAtom, Mk.isNonFixed] at this | some _ => simp [embed, h, embedAtom]
            refine ⟨h0, h1, ?_, ?_⟩ <;> intro heq <;> (
              cases hx0 : x (g.repCoord r0) with
              | none => exact h0 (by simp [embed, hx0, embedAtom])
              | some ob0 =>
                  cases hx1 : x (g.repCoord r1) with
                  | none => exact h1 (by simp [embed, hx1, embedAtom])
                  | some ob1 =>
                      simp only [embed, hx0, hx1, embedAtom, Mk.invP] at heq
                      exact hdiff r0 r1 hne01 ob0.1 ob0.2 ob1.1 ob1.2 (by simp [embed, hx0, embedAtom]) (by simp [embed, hx1, embedAtom]) (by injection heq))
          · intro ⟨h0, h1, hne1, hne2⟩
            refine ⟨fun v hv => absurd hv (by rw [g.inB_false_of_hLen_zero hh v]; intro h; cases h),
                    fun r => by rcases hr_all r with rfl | rfl; exact hcon0; exact hcon1,
                    fun r => by
                      rcases hr_all r with rfl | rfl
                      · cases hx0 : x (g.repCoord r0) with | none => exact absurd (by simp [embed, hx0, embedAtom]) h0 | some _ => simp [embed, hx0, embedAtom, Mk.isNonFixed]
                      · cases hx1 : x (g.repCoord r1) with | none => exact absurd (by simp [embed, hx1, embedAtom]) h1 | some _ => simp [embed, hx1, embedAtom, Mk.isNonFixed],
                    fun ra rb hne o1 s1 o2 s2 ha hb' ho => by
                      subst ho
                      have hpair : (ra = r0 ∧ rb = r1) ∨ (ra = r1 ∧ rb = r0) := by
                        rcases hr_all ra with rfl | rfl <;> rcases hr_all rb with rfl | rfl
                        · exact absurd rfl hne
                        · exact Or.inl ⟨rfl, rfl⟩
                        · exact Or.inr ⟨rfl, rfl⟩
                        · exact absurd rfl hne
                      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · rw [ha, hb'] at hne1 hne2; simp only [Mk.invP] at hne2; cases s1 <;> cases s2 <;> simp at hne1 hne2
                      · rw [ha, hb'] at hne1 hne2; simp only [Mk.invP] at hne2; cases s1 <;> cases s2 <;> simp at hne1 hne2⟩
        by_cases hdis : g.disjointSupport x
        · have hd' := hdisj_iff.mp hdis
          have hnm : cellOfWord x ≠ some g := fun h => (hsame_iff.mp h).1 hd'.1
          simp [hd', hdis, hnm]
        · have hnd' : ¬ (embed x (g.repCoord r0) = .neut ∧ embed x (g.repCoord r1) = .neut) := fun h => hdis (hdisj_iff.mpr h)
          by_cases hsm : cellOfWord x = some g
          · have hs' := hsame_iff.mp hsm; simp [hs', hsm]
          · have hns' : ¬ (embed x (g.repCoord r0) ≠ .neut ∧ embed x (g.repCoord r1) ≠ .neut ∧
                embed x (g.repCoord r0) ≠ embed x (g.repCoord r1) ∧
                embed x (g.repCoord r0) ≠ Mk.invP (embed x (g.repCoord r1))) := fun h => hsm (hsame_iff.mpr h)
            simp [hnd', hns', hsm, hdis]
      · -- Block `r0` is inconsistent!
        have hcon0 : ¬ (∀ j ∈ g.blockList r0, normVal g x j = embed x (g.repCoord r0)) := fun hc => by simp [hc j0b hj0m] at hj0f
        have hbot0 : blockVal g x r0 = .bot := blockVal_bot_of_not_consistent g x r0 hcon0
        have hLR_bot : Mk.meet (evalWRef (embed x) pre.1 pre.2.2.2.2.1) (evalWRef (embed x) pre.1 pre.2.2.2.2.2) = .bot := by
          rw [hLR, hbot0]; rfl
        rw [hbot0, c3CoreSem_block0_inconsistent _ _ _ _ hLR_bot]
        have hnm : cellOfWord x ≠ some g := fun h =>
          hcon0 (((sameCell_iff_normVal g x).mp ((word_matches_unique_cell x g).mp h)).2.1 r0)
        have hnd : ¬ g.disjointSupport x := fun hd => hcon0 (fun j hj => by
          have hjb : g.inB j = false := g.inBlock_inB_false (List.mem_filter.mp hj).2
          simp [normVal, embed, hd j hjb, hd (g.repCoord r0) (g.repCoord_inB_false r0), embedAtom, Mk.invPBool_neut])
        simp [hnm, hnd]
    · -- Block `r1` is inconsistent!
      have hcon1 : ¬ (∀ j ∈ g.blockList r1, normVal g x j = embed x (g.repCoord r1)) := fun hc => by simp [hc j1b hj1m] at hj1f
      have hbot1 : blockVal g x r1 = .bot := blockVal_bot_of_not_consistent g x r1 hcon1
      rw [hbot1, show Mk.invP (.bot : Mk k) = .bot from rfl, c3CoreSem_block1_inconsistent]
      have hnm : cellOfWord x ≠ some g := fun h =>
        hcon1 (((sameCell_iff_normVal g x).mp ((word_matches_unique_cell x g).mp h)).2.1 r1)
      have hnd : ¬ g.disjointSupport x := fun hd => hcon1 (fun j hj => by
        have hjb : g.inB j = false := g.inBlock_inB_false (List.mem_filter.mp hj).2
        simp [normVal, embed, hd j hjb, hd (g.repCoord r1) (g.repCoord_inB_false r1), embedAtom, Mk.invPBool_neut])
      simp [hnm, hnd]
  · -- Boundary safety `evalDagExt (fun _ => .bot) d = .bot`
    rw [hev_core (fun _ => (.bot : Mk k))]
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hb1, hb2, hb3, hb4, hb5]; exact c3CoreSem_bot_all

/-- Generalized Lemma J3 oriented cross-join bound for arbitrary pinned `e` (`p : Nat`)
    whenever no neutral join survives (`eBDag g d = 0`) at `b = 2, h = 0`. -/
private theorem lemma_J3_four_oriented_cross_pin_no_eB {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hlp : d.IsLeafP)
    (hb : g.blocks = 2) (_hh : g.hLen = 0) (heB0 : eBDag g d = 0) :
    4 ≤ totalCrossJoins g d := by
  let x0 := embed (padNeut p g.rep)
  let r0 : Fin g.blocks := ⟨0, by omega⟩
  let r1 : Fin g.blocks := ⟨1, by omega⟩
  have hne_r : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
  let o0 := g.blockOrbit r0
  let o1 := g.blockOrbit r1
  have hne_o : o0 ≠ o1 := fun h => hne_r (Fin.ext (by have := congrArg Fin.val h; dsimp [o0, o1, Cell.blockOrbit] at this; exact this))
  have hno_eb : ∀ i : Fin d.size, d.isJoin i = true →
      evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) ≠ .neut ∧
      evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) ≠ .neut := by
    intro i hji
    have h0 := (countP_eq_zero_iff _ _).mp heB0 i (List.mem_finRange i)
    simp only [hji, Bool.true_and] at h0
    have ⟨hau, hav, _⟩ := hd.pruned.join_atoms i hji
    constructor <;> intro hn
    · rw [hn] at h0
      cases hv : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) with
      | bot | top => rw [hv] at hav; cases hav
      | neut => exact absurd (hn.trans hv.symm) (hd.pruned.join_atoms i hji).2.2
      | atom _ _ => rw [hv] at h0; simp [isEBPair] at h0
    · rw [hn] at h0
      cases hu : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) with
      | bot | top => rw [hu] at hau; cases hau
      | neut => exact absurd (hu.trans hn.symm) (hd.pruned.join_atoms i hji).2.2
      | atom _ _ => rw [hu] at h0; simp [isEBPair] at h0
  have h1 : ∀ s0 s1 : Bool, 1 ≤ crossOrientDag g d o0 o1 s0 s1 := by
    intro s0 s1
    by_cases hz : crossOrientDag g d o0 o1 s0 s1 = 0
    · exfalso
      have hnone : ∀ i : Fin d.size,
          (d.isJoin i && isOrientCrossPair o0 o1 s0 s1
            (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
            (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i))) = false :=
        fun i => (countP_eq_zero_iff _ _).mp hz i (List.mem_finRange i)
      let flip : Bool := xor s0 s1
      let c : Mk k := .atom o0 (!s0)
      let x' : Word k n := fun v => mergeAtomMap o1 o0 flip (g.rep v)
      let xf := embed (padNeut p x')
      have hxi : x' (g.repCoord r1) = some (o0, xor false flip) := by
        simp [x', g.repCoord_val r1, mergeAtomMap, o1, r1, Cell.blockOrbit]
      have hxj : x' (g.repCoord r0) = some (o0, false) := by
        dsimp only [x']; rw [g.repCoord_val r0]; simp only [mergeAtomMap]
        change (if o0 = o1 then some (o0, xor false flip) else some (o0, false)) = some (o0, false)
        simp [hne_o]
      have hnm := not_match_of_orbit_merge g hne_r.symm (g.repCoord_inBlock r1) (g.repCoord_inBlock r0) hxi hxj
      have hnd := not_disjoint_of_supp_some g (x := x') (g.repCoord_inB_false r0) (by rw [hxj]; intro h; cases h)
      have hbot : evalDag xf d = .bot := hd.bot_off x' hnm hnd
      have hinp : ∀ (v : Fin (n + p)) (f : Bool),
          (Mk.invPBool f (x0 v) = .atom o0 (!s0) ∨ Mk.invPBool f (x0 v) = .atom o1 (!s1)) →
          Mk.invPBool f (xf v) = c := by
        intro v f hor
        have hxf_eq : xf v = mergeMkMap o1 o0 flip (x0 v) := by
          simp only [xf, x0, embed, padNeut]
          by_cases hv : v.val < n
          · simp only [hv, dite_true, x']
            cases h : g.rep ⟨v.val, hv⟩ with
            | none => rfl
            | some ob => simp only [embedAtom, mergeAtomMap, mergeMkMap]; by_cases he : ob.1 = o1 <;> simp [he]
          · simp [hv, embedAtom, mergeMkMap]
        rw [hxf_eq, ← mergeMkMap_invPBool]
        rcases hor with h | h <;> rw [h]
        · dsimp only [mergeMkMap]; rw [ite_eq_right hne_o]
        · dsimp only [mergeMkMap]; rw [ite_eq_left rfl]
          congr 1; dsimp only [flip]; cases s0 <;> cases s1 <;> rfl
      have hgate : ∀ (m : Nat) (hm : m < d.size),
          (evalDagGate x0 d m hm = .top → Mk.inUp c (evalDagGate xf d m hm) = true) ∧
          ((evalDagGate x0 d m hm = .atom o0 (!s0) ∨ evalDagGate x0 d m hm = .atom o1 (!s1)) →
            evalDagGate xf d m hm = c) := by
        intro m; induction m using Nat.strongRecOn with
        | ind m ih =>
            intro hm
            have href : ∀ (ref : DagRef (n + p) m), ref.isLeafP →
                (evalDagRef x0 d (Nat.le_of_lt hm) ref = .top → Mk.inUp c (evalDagRef xf d (Nat.le_of_lt hm) ref) = true) ∧
                ((evalDagRef x0 d (Nat.le_of_lt hm) ref = .atom o0 (!s0) ∨ evalDagRef x0 d (Nat.le_of_lt hm) ref = .atom o1 (!s1)) →
                  evalDagRef xf d (Nat.le_of_lt hm) ref = c) := by
              intro ref hrlp; cases ref with
              | inp v f =>
                  refine ⟨(fun ht => by
                    exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (embedAtom_isCarrierAtom (padNeut p g.rep v))
                    simp only [evalDagRef, x0, embed] at ht; rw [ht] at ha; cases ha), fun hor => hinp v f hor⟩
              | gate u f =>
                  have hff : f = false := hrlp; subst hff
                  simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false]
                  exact ih u.val u.isLt (Nat.lt_trans u.isLt hm)
            let i : Fin d.size := ⟨m, hm⟩
            have hlu := href (d.lhs i) (hlp.1 i).1
            have hrv := href (d.rhs i) (hlp.1 i).2
            rcases pruned_gate_cases hd.pruned i with ⟨hji, hti⟩ | ⟨hmtt, hti⟩ | ⟨hmta, ha⟩ | ⟨hmaa, ha⟩
            · refine ⟨fun _ => ?_, fun hor => by rcases hor with h | h <;> rw [hti] at h <;> cases h⟩
              rw [evalDagGate_eq xf d i, hji]; simp only [ite_true]
              have ⟨hau, hav, hne⟩ := hd.pruned.join_atoms i hji
              have hnn := hno_eb i hji
              have hru := dag_inRgExt_pin g d (Nat.le_of_lt hm) (d.lhs i)
              have hrv_r := dag_inRgExt_pin g d (Nat.le_of_lt hm) (d.rhs i)
              have hnc := hnone i; rw [hji, Bool.true_and] at hnc
              cases hu0 : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs i) with
              | bot | top => rw [hu0] at hau; cases hau
              | neut => exact absurd hu0 hnn.1
              | atom oa sa =>
                  cases hv0 : evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs i) with
                  | bot | top => rw [hv0] at hav; cases hav
                  | neut => exact absurd hv0 hnn.2
                  | atom ob sb =>
                      rw [hu0] at hru; rw [hv0] at hrv_r; dsimp only [InRgExt] at hru hrv_r
                      have hoa : oa = o0 ∨ oa = o1 := by
                        by_cases h0 : oa.val = 0; exact Or.inl (Fin.ext h0); exact Or.inr (Fin.ext (by dsimp [o1, r1, Cell.blockOrbit]; omega))
                      have hob : ob = o0 ∨ ob = o1 := by
                        by_cases h0 : ob.val = 0; exact Or.inl (Fin.ext h0); exact Or.inr (Fin.ext (by dsimp [o1, r1, Cell.blockOrbit]; omega))
                      rcases hoa with rfl | rfl <;> rcases hob with rfl | rfl
                      · have hsne : sa ≠ sb := fun hs => hne (by rw [hu0, hv0, hs])
                        by_cases hsa : sa = !s0
                        · rw [hlu.2 (Or.inl (by rw [hu0, hsa]))]; exact Mk.inUp_join_of_left c _ _ trivial (by simp [Mk.inUp])
                        · have hsb : sb = !s0 := by cases s0 <;> cases sa <;> cases sb <;> first | rfl | exact absurd rfl hsne | exact absurd rfl hsa
                          rw [hrv.2 (Or.inl (by rw [hv0, hsb]))]; exact Mk.inUp_join_of_right c _ _ trivial (by simp [Mk.inUp])
                      · by_cases hsa : sa = !s0
                        · rw [hlu.2 (Or.inl (by rw [hu0, hsa]))]; exact Mk.inUp_join_of_left c _ _ trivial (by simp [Mk.inUp])
                        · by_cases hsb : sb = !s1
                          · rw [hrv.2 (Or.inr (by rw [hv0, hsb]))]; exact Mk.inUp_join_of_right c _ _ trivial (by simp [Mk.inUp])
                          · exfalso
                            have ha' : sa = s0 := by cases s0 <;> cases sa <;> first | rfl | exact absurd rfl hsa
                            have hb' : sb = s1 := by cases s1 <;> cases sb <;> first | rfl | exact absurd rfl hsb
                            rw [hu0, hv0, ha', hb'] at hnc; simp [isOrientCrossPair] at hnc
                      · by_cases hsa : sa = !s1
                        · rw [hlu.2 (Or.inr (by rw [hu0, hsa]))]; exact Mk.inUp_join_of_left c _ _ trivial (by simp [Mk.inUp])
                        · by_cases hsb : sb = !s0
                          · rw [hrv.2 (Or.inl (by rw [hv0, hsb]))]; exact Mk.inUp_join_of_right c _ _ trivial (by simp [Mk.inUp])
                          · exfalso
                            have ha' : sa = s1 := by cases s1 <;> cases sa <;> first | rfl | exact absurd rfl hsa
                            have hb' : sb = s0 := by cases s0 <;> cases sb <;> first | rfl | exact absurd rfl hsb
                            rw [hu0, hv0, ha', hb'] at hnc; simp [isOrientCrossPair] at hnc
                      · have hsne : sa ≠ sb := fun hs => hne (by rw [hu0, hv0, hs])
                        by_cases hsa : sa = !s1
                        · rw [hlu.2 (Or.inr (by rw [hu0, hsa]))]; exact Mk.inUp_join_of_left c _ _ trivial (by simp [Mk.inUp])
                        · have hsb : sb = !s1 := by cases s1 <;> cases sa <;> cases sb <;> first | rfl | exact absurd rfl hsne | exact absurd rfl hsa
                          rw [hrv.2 (Or.inr (by rw [hv0, hsb]))]; exact Mk.inUp_join_of_right c _ _ trivial (by simp [Mk.inUp])
            · simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmtt
              refine ⟨fun _ => ?_, fun hor => by rcases hor with h | h <;> rw [hti] at h <;> cases h⟩
              rw [evalDagGate_eq xf d i, hmtt.1.1]; simp only [Bool.false_eq_true, ite_false]
              rw [Mk.inUp_meet c _ _ trivial, hlu.1 hmtt.1.2, hrv.1 hmtt.2]; rfl
            · simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
              refine ⟨(fun ht => by rw [ht] at ha; cases ha), fun hor => ?_⟩
              have hinUp : ∀ w : Mk k, Mk.inUp c w = true → w = c ∨ w = .top := fun w hw => by
                unfold Mk.inUp at hw; simp only [Bool.or_eq_true, decide_eq_true_eq] at hw; exact hw
              rw [evalDagGate_eq x0 d i, hmta.1] at hor; simp only [Bool.false_eq_true, ite_false] at hor
              rw [evalDagGate_eq xf d i, hmta.1]; simp only [Bool.false_eq_true, ite_false]
              rcases hmta.2 with ⟨hu, _⟩ | ⟨_, hv⟩
              · rw [hu, Mk.meet_top_left] at hor
                rw [hrv.2 hor]; rcases hinUp _ (hlu.1 hu) with h | h <;> rw [h]
                · exact Mk.meet_self c
                · exact Mk.meet_top_left c
              · rw [hv, Mk.meet_top_right] at hor
                rw [hlu.2 hor]; rcases hinUp _ (hrv.1 hv) with h | h <;> rw [h]
                · exact Mk.meet_self c
                · exact Mk.meet_top_right c
            · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
              refine ⟨(fun ht => by rw [ht] at ha; cases ha), fun hor => ?_⟩
              rw [evalDagGate_eq x0 d i, hmaa.1.1.1] at hor; simp only [Bool.false_eq_true, ite_false] at hor
              rw [hmaa.2, Mk.meet_self] at hor
              rw [evalDagGate_eq xf d i, hmaa.1.1.1]; simp only [Bool.false_eq_true, ite_false]
              rw [hlu.2 (by rcases hor with h | h; exact Or.inl (hmaa.2.trans h); exact Or.inr (hmaa.2.trans h)),
                  hrv.2 hor, Mk.meet_self]
      obtain ⟨o, fo, ho⟩ := hd.pruned.out_gate
      have hfo : fo = false := by have h := hlp.2; rw [ho] at h; exact h
      subst hfo
      have hot : evalDagGate x0 d o.val o.isLt = .top := by
        have ht := hd.pruned.eval_top; unfold evalDag at ht; rw [ho] at ht; exact ht
      have hup := (hgate o.val o.isLt).1 hot
      have hob : evalDagGate xf d o.val o.isLt = .bot := by unfold evalDag at hbot; rw [ho] at hbot; exact hbot
      rw [hob] at hup; simp [Mk.inUp] at hup
    · omega
  have hpairs : allPairs (List.finRange g.blocks) = [(r0, r1)] := by
    have hfr : List.finRange g.blocks = [r0, r1] := by
      refine List.ext_getElem (by simp [hb]) fun j h1 h2 => ?_
      have hj : j = 0 ∨ j = 1 := by simp at h2; omega
      rcases hj with rfl | rfl <;> apply Fin.ext <;> simp [r0, r1]
    rw [hfr]; rfl
  have htot : totalCrossJoins g d = crossDag g d r0 r1 false + crossDag g d r0 r1 true := by
    unfold totalCrossJoins; rw [hpairs]; simp [sumNat]
  have hsum_eq : crossDag g d r0 r1 false + crossDag g d r0 r1 true =
      crossOrientDag g d o0 o1 false false + crossOrientDag g d o0 o1 true true +
      crossOrientDag g d o0 o1 false true + crossOrientDag g d o0 o1 true false := by
    unfold crossDag crossOrientDag
    simp only [countP_eq_sumNat, ← sumNat_add]
    apply sumNat_congr; intro i _
    cases hji : d.isJoin i with
    | false => simp
    | true =>
        simp only [Bool.true_and]
        cases evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) with
        | bot | top | neut => simp [isDCrossPair, isOrientCrossPair]
        | atom oa sa =>
            cases evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) with
            | bot | top | neut => simp [isDCrossPair, isOrientCrossPair]
            | atom ob sb =>
                have hoa0 : oa = o0 ↔ oa.val = r0.val := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
                have hoa1 : oa = o1 ↔ oa.val = r1.val := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
                have hob0 : ob = o0 ↔ ob.val = r0.val := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
                have hob1 : ob = o1 ↔ ob.val = r1.val := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
                have hne01 : r0.val ≠ r1.val := by dsimp [r0, r1]; omega
                simp only [isDCrossPair, isOrientCrossPair, hoa0, hoa1, hob0, hob1]
                by_cases h1a : oa.val = r0.val ∧ ob.val = r1.val
                · have h2a : ¬ (oa.val = r1.val ∧ ob.val = r0.val) := by omega
                  cases sa <;> cases sb <;> simp [h1a]
                · by_cases h2a : oa.val = r1.val ∧ ob.val = r0.val
                  · cases sa <;> cases sb <;> simp [h2a]
                  · by_cases ha0 : oa.val = r0.val <;> by_cases ha1 : oa.val = r1.val <;> cases sa <;> cases sb <;> simp_all
  have := h1 false false; have := h1 true true; have := h1 false true; have := h1 true false; omega

/-- **Theorem F (Exact Constant-`e` `leaf-P` Complexity across ALL Signatures)**:
    - When `b = 2, h = 0`: `S_DAG^{leaf-P, ⊥,⊤,e}(k, g) = 2m + 6 + [m = 2]` (`11` at `m = 2`),
      attained by the boundary-safe `EOnly` Construction C3 (`buildC3Dag`).
    - In every other regime (`b = 1`, `b = 2 ∧ h ≥ 1`, `b ≥ 3`): constant `e` yields ZERO
      size reduction (`S_DAG^{leaf-P, ⊥,⊤,e}(k, g) = exactLeafPDagSize g`). -/
theorem theorem_F_leafP_const_e_exact {k n : Nat} (g : Cell k n) :
    (∃ d : DagExt n, IsExactGuardDagExt g d ∧ d.IsLeafP ∧ d.EOnly ∧
      evalDagExt (fun _ => (.bot : Mk k)) d = .bot ∧ d.size = exactLeafPEConstSize g) ∧
    (∀ d : DagExt n, IsExactGuardDagExt g d → d.IsLeafP → exactLeafPEConstSize g ≤ d.size) := by
  by_cases h20 : g.blocks = 2 ∧ g.hLen = 0
  · obtain ⟨hb2, hh0⟩ := h20
    have hsz_eq : exactLeafPEConstSize g = 2 * g.mLen + 6 + (if g.mLen = 2 then 1 else 0) := by
      unfold exactLeafPEConstSize; simp [hb2, hh0]
    rw [hsz_eq]
    refine ⟨⟨buildC3Dag g hb2, theorem_C3_leafP_const_e_upper g hb2 hh0⟩, ?_⟩
    intro d hd hlp
    obtain ⟨d1, hsz1, hlp1, hd1⟩ := elimBotTopDagExt g d hd
    obtain ⟨d', hsz2, hlp2, hpr⟩ := prune_exact_guard_pin g d1 hd1
    have hlp' : d'.IsLeafP := hlp2 (hlp1 hlp)
    suffices hlo : 2 * g.mLen + 6 + (if g.mLen = 2 then 1 else 0) ≤ d'.size by omega
    obtain ⟨o, fo, ho⟩ := hpr.pruned.out_gate
    have hex := leafP_excess_accounting g d' hpr hlp' (by omega) ho
    dsimp only at hex
    let r0 : Fin g.blocks := ⟨0, by omega⟩
    let r1 : Fin g.blocks := ⟨1, by omega⟩
    have hfr : List.finRange g.blocks = [r0, r1] := by
      refine List.ext_getElem (by simp [hb2]) fun j h1 h2 => ?_
      have hj : j = 0 ∨ j = 1 := by simp at h2; omega
      rcases hj with rfl | rfl <;> apply Fin.ext <;> simp [r0, r1]
    have hm_sum : g.mLen = g.blockSize r0 + g.blockSize r1 := by rw [← g.sum_blockSize, hfr]; simp [sumNat]
    have hJ1_0 := lemma_J1_block_contrib_leafP g d' hpr hlp' r0 (Or.inl (by omega))
    have hJ1_1 := lemma_J1_block_contrib_leafP g d' hpr hlp' r1 (Or.inl (by omega))
    have hcr2 : 2 ≤ totalCrossJoins g d' := by have := lemma_I5_cross_joins_ge g d' hpr; rw [hb2] at this; exact this
    have hsum_d : sumNat (fun r => aClsDag g d' r + 2 * dIntDag g d' r - 2 * g.blockSize r) (List.finRange g.blocks) =
        (aClsDag g d' r0 + 2 * dIntDag g d' r0 - 2 * g.blockSize r0) +
        (aClsDag g d' r1 + 2 * dIntDag g d' r1 - 2 * g.blockSize r1) := by rw [hfr]; simp [sumNat]
    rw [hsum_d, hb2] at hex
    by_cases heB : eBDag g d' = 0
    · have hcr4 := lemma_J3_four_oriented_cross_pin_no_eB g d' hpr hlp' hb2 hh0 heB
      obtain ⟨r_star, hr_star⟩ := lemma_I6_first_internal_join_b2_h0 g d' hpr hb2 heB
      have hr_c : r_star = r0 ∨ r_star = r1 := by
        by_cases h0 : r_star.val = 0; exact Or.inl (Fin.ext h0); exact Or.inr (Fin.ext (by have := r_star.isLt; dsimp [r1]; omega))
      have hc0_p := g.blockSize_pos r0; have hc1_p := g.blockSize_pos r1
      by_cases hm2 : g.mLen = 2
      · simp only [hm2, ite_true]
        rcases hr_c with rfl | rfl
        · have h0 := hJ1_0.2.2.2.2.2 hr_star (by clear hJ1_0 hJ1_1; omega)
          have h1 := hJ1_1.2.2.1; clear hJ1_0 hJ1_1; omega
        · have h1 := hJ1_1.2.2.2.2.2 hr_star (by clear hJ1_0 hJ1_1; omega)
          have h0 := hJ1_0.2.2.1; clear hJ1_0 hJ1_1; omega
      · simp only [hm2, ite_false]
        rcases hr_c with rfl | rfl
        · have h0 := hJ1_0.2.2.2.2.1 hr_star; have h1 := hJ1_1.2.2.1; clear hJ1_0 hJ1_1; omega
        · have h1 := hJ1_1.2.2.2.2.1 hr_star; have h0 := hJ1_0.2.2.1; clear hJ1_0 hJ1_1; omega
    · have heB_pos : 1 ≤ eBDag g d' := by clear hJ1_0 hJ1_1; omega
      have hmb := g.blocks_le_mLen
      have hJ0_le := hJ1_0.2.2.1
      have hJ1_le := hJ1_1.2.2.1
      by_cases hlt : d'.size < 2 * g.mLen + 6 + (if g.mLen = 2 then 1 else 0)
      · exfalso
        have hcomb : totalCrossJoins g d' = 2 ∧ eBDag g d' = 1 ∧
            excessTopFanout (embed (padNeut 1 g.rep)) d' o ≤ 1 ∧
            (aClsDag g d' r0 + 2 * dIntDag g d' r0 - 2 * g.blockSize r0) +
            (aClsDag g d' r1 + 2 * dIntDag g d' r1 - 2 * g.blockSize r1) ≤ (if g.mLen = 2 then 1 else 0) := by
          clear hJ1_0 hJ1_1
          generalize aClsDag g d' r0 + 2 * dIntDag g d' r0 - 2 * g.blockSize r0 = exc0 at hex ⊢
          generalize aClsDag g d' r1 + 2 * dIntDag g d' r1 - 2 * g.blockSize r1 = exc1 at hex ⊢
          generalize totalCrossJoins g d' = cr at hex hcr2 ⊢
          generalize eBDag g d' = eb at hex heB_pos ⊢
          generalize excessTopFanout (embed (padNeut 1 g.rep)) d' o = ft at hex ⊢
          generalize d'.size = sz at hex hlt
          by_cases hm2 : g.mLen = 2 <;> simp only [hm2, ite_true, ite_false] at hlt ⊢ <;>
            exact ⟨by omega, by omega, by omega, by omega⟩
        obtain ⟨hcr_eq, heB_eq, hF_le1, hexc_le⟩ := hcomb
        have hd0_eq : dIntDag g d' r0 = 1 := by
          have hI3_0 := (lemma_I3_block_contrib g d' hpr r0 (Or.inl (by omega))).1
          by_cases hm2 : g.mLen = 2
          · have hc0 : g.blockSize r0 = 1 := by have := g.blockSize_pos r0; have := g.blockSize_pos r1; clear hJ1_0 hJ1_1 hI3_0; omega
            simp only [hm2, ite_true] at hexc_le
            by_cases hd2 : 2 ≤ dIntDag g d' r0
            · have h4 := hJ1_0.2.2.2.2.2 hd2 hc0; clear hJ1_0 hJ1_1 hI3_0; omega
            · clear hJ1_0 hJ1_1; omega
          · simp only [hm2, ite_false] at hexc_le
            exact hJ1_0.2.2.2.1 (by clear hJ1_0 hJ1_1 hI3_0; omega)
        have hd1_eq : dIntDag g d' r1 = 1 := by
          have hI3_1 := (lemma_I3_block_contrib g d' hpr r1 (Or.inl (by omega))).1
          by_cases hm2 : g.mLen = 2
          · have hc1 : g.blockSize r1 = 1 := by have := g.blockSize_pos r0; have := g.blockSize_pos r1; clear hJ1_0 hJ1_1 hI3_1; omega
            simp only [hm2, ite_true] at hexc_le
            by_cases hd2 : 2 ≤ dIntDag g d' r1
            · have h4 := hJ1_1.2.2.2.2.2 hd2 hc1; clear hJ1_0 hJ1_1 hI3_1; omega
            · clear hJ1_0 hJ1_1; omega
          · simp only [hm2, ite_false] at hexc_le
            exact hJ1_1.2.2.2.1 (by clear hJ1_0 hJ1_1 hI3_1; omega)
        exact theorem_E_steps12_no_one_each g d' hpr hlp' hb2 ho heB_eq hcr_eq hd0_eq hd1_eq hF_le1
      · clear hJ1_0 hJ1_1; omega
  · have hsz_eq : exactLeafPEConstSize g = exactLeafPDagSize g := by
      unfold exactLeafPEConstSize; simp [h20]
    have hnot20 : g.blocks = 2 → g.hLen ≠ 0 := fun h1 h2 => h20 ⟨h1, h2⟩
    clear h20
    rw [hsz_eq]
    constructor
    · obtain ⟨d0, hd0, hlp0, hsz0⟩ := (theorem_J_complete_exact_leafP g).1
      refine ⟨d0.toDagExt, fun x => (d0.toDagExt_eval (embed x)).trans (hd0 x),
        d0.toDagExt_isLeafP hlp0, ?_, ?_, hsz0⟩
      · have hr : ∀ {m : Nat} (r : DagRef n m), r.toDagExtRef.EOnly := fun r => by cases r <;> trivial
        exact ⟨fun i => ⟨hr _, hr _⟩, hr _⟩
      · rw [d0.toDagExt_eval]; exact dag_bot_safety d0
    · intro d hd hlp
      by_cases hb1 : g.blocks = 1
      · have heq : exactLeafPDagSize g = exactLeafPB1Size g := by unfold exactLeafPDagSize exactLeafPB1Size; simp [hb1]
        rw [heq]; exact (theorem_K3_const_e_invariance_leafP_b1 g hb1).1 d hd hlp
      · obtain ⟨d1, hsz1, hlp1, hd1⟩ := elimBotTopDagExt g d hd
        by_cases hb2 : g.blocks = 2
        · have hh_ne : g.hLen ≠ 0 := hnot20 hb2
          have hh1 : 1 ≤ g.hLen := by clear hnot20; omega
          have hlo := theorem_E_leafP_b2_mixed_lower_pin g d1 hd1 (hlp1 hlp) hb2 hh1
          have heq : exactLeafPDagSize g = 2 * g.mLen + g.hLen + 7 := by
            unfold exactLeafPDagSize; simp [hb2, hh_ne]
          rw [heq]; clear hnot20; omega
        · have hb3 : 3 ≤ g.blocks := by have := g.hblocks_pos; clear hnot20; omega
          by_cases hh0 : g.hLen = 0
          · have hlo := theorem_D_leafP_even_b_ge3_lower_pin g d1 hd1 (hlp1 hlp) hb3 hh0
            unfold exactLeafPDagSize; unfold leafPBaseD0 at hlo
            simp only [hb1, hb2, hh0, ite_false, ite_true] at hlo ⊢
            by_cases hbm : g.blocks < g.mLen <;> simp only [hbm, ite_true, ite_false] at hlo ⊢ <;> (clear hnot20; omega)
          · have hh1 : 1 ≤ g.hLen := by clear hnot20; omega
            have hlo := theorem_C_leafP_mixed_lower_pin g d1 hd1 (hlp1 hlp) (by clear hnot20; omega) hh1
            unfold exactLeafPDagSize; unfold leafPBaseD0 at hlo
            simp only [hb1, hb2, hh0, hh1, ite_false, ite_true] at hlo ⊢
            have hbm := g.blocks_le_mLen
            clear hnot20
            generalize g.mLen = m at hlo hbm ⊢
            generalize g.blocks = b at hlo hbm hb3 ⊢
            generalize g.hLen = h at hlo hh1 ⊢
            omega
/-! ### 2. Theorem G: Elementary Orbit-Reduction Rank Lifting & Universal Rank Independence -/

/-- Injective orbit relabeling `φ : Fin k1 → Fin k2` on carrier `Mk k1 → Mk k2`. -/
private def relabelMk {k1 k2 : Nat} (φ : Fin k1 → Fin k2) : Mk k1 → Mk k2
  | .bot => .bot
  | .top => .top
  | .neut => .neut
  | .atom o s => .atom (φ o) s

private def relabelAtom {k1 k2 : Nat} (φ : Fin k1 → Fin k2) : RAtom k1 → RAtom k2
  | none => none
  | some (o, s) => some (φ o, s)

private def relabelWord {k1 k2 n : Nat} (φ : Fin k1 → Fin k2) (x : Word k1 n) : Word k2 n :=
  fun v => relabelAtom φ (x v)

private theorem relabelMk_invPBool {k1 k2 : Nat} (φ : Fin k1 → Fin k2) (f : Bool) (u : Mk k1) :
    relabelMk φ (Mk.invPBool f u) = Mk.invPBool f (relabelMk φ u) := by
  cases u <;> cases f <;> rfl

private theorem relabelMk_meet {k1 k2 : Nat} (φ : Fin k1 → Fin k2)
    (hinj : ∀ a b, φ a = φ b → a = b) (u v : Mk k1) :
    relabelMk φ (Mk.meet u v) = Mk.meet (relabelMk φ u) (relabelMk φ v) := by
  cases u <;> cases v <;> simp [relabelMk, Mk.meet]
  rename_i o1 s1 o2 s2
  by_cases h : o1 = o2 ∧ s1 = s2
  · simp [h]
  · have h' : ¬ (φ o1 = φ o2 ∧ s1 = s2) := fun ⟨ho, hs⟩ => h ⟨hinj o1 o2 ho, hs⟩
    simp [h, h']

private theorem relabelMk_join {k1 k2 : Nat} (φ : Fin k1 → Fin k2)
    (hinj : ∀ a b, φ a = φ b → a = b) (u v : Mk k1) :
    relabelMk φ (Mk.join u v) = Mk.join (relabelMk φ u) (relabelMk φ v) := by
  cases u <;> cases v <;> simp [relabelMk, Mk.join]
  rename_i o1 s1 o2 s2
  by_cases h : o1 = o2 ∧ s1 = s2
  · simp [h]
  · have h' : ¬ (φ o1 = φ o2 ∧ s1 = s2) := fun ⟨ho, hs⟩ => h ⟨hinj o1 o2 ho, hs⟩
    simp [h, h']

private theorem evalDag_relabelMk {k1 k2 m : Nat} (φ : Fin k1 → Fin k2)
    (hinj : ∀ a b, φ a = φ b → a = b) (d : Dag m) (y : Fin m → Mk k1) :
    evalDag (fun v => relabelMk φ (y v)) d = relabelMk φ (evalDag y d) := by
  have hgate : ∀ (j : Nat) (hj : j < d.size),
      evalDagGate (fun v => relabelMk φ (y v)) d j hj = relabelMk φ (evalDagGate y d j hj) := by
    intro j; induction j using Nat.strongRecOn with
    | ind j ih =>
        intro hj
        have href : ∀ (r : DagRef m j),
            evalDagRef (fun v => relabelMk φ (y v)) d (Nat.le_of_lt hj) r =
            relabelMk φ (evalDagRef y d (Nat.le_of_lt hj) r) := fun r => by
          cases r with
          | inp v f => simp [evalDagRef, relabelMk_invPBool]
          | gate u f => simp only [evalDagRef]; rw [ih u.val u.isLt (Nat.lt_trans u.isLt hj), relabelMk_invPBool]
        rw [evalDagGate_eq _ d ⟨j, hj⟩, evalDagGate_eq y d ⟨j, hj⟩]
        cases hji : d.isJoin ⟨j, hj⟩
        · simp only [Bool.false_eq_true, ite_false]; rw [href, href, relabelMk_meet φ hinj]
        · simp only [ite_true]; rw [href, href, relabelMk_join φ hinj]
  unfold evalDag
  cases d.out with
  | inp v f => simp [evalDagRef, relabelMk_invPBool]
  | gate u f => simp only [evalDagRef]; rw [hgate u.val u.isLt, relabelMk_invPBool]

/-- Deduplicated list of distinct occupied non-fixed orbits in `x : Word k n`. -/
def occOrbits {k n : Nat} (x : Word k n) : List (Fin k) :=
  (List.finRange k).filter (fun o =>
    (List.finRange n).any (fun v =>
      match x v with
      | some (o', _) => decide (o' = o)
      | none => false))

private theorem occOrbits_nodup {k n : Nat} (x : Word k n) : (occOrbits x).Nodup :=
  (List.nodup_finRange k).filter _

private theorem mem_occOrbits_iff {k n : Nat} (x : Word k n) (o : Fin k) :
    o ∈ occOrbits x ↔ ∃ v : Fin n, ∃ s : Bool, x v = some (o, s) := by
  unfold occOrbits; rw [List.mem_filter]; simp only [List.mem_finRange, true_and, List.any_eq_true]
  constructor
  · intro ⟨v, hv⟩
    cases hxv : x v with
    | none => simp [hxv] at hv
    | some ob =>
        rcases ob with ⟨o', s'⟩
        simp only [hxv, decide_eq_true_eq] at hv
        subst hv; exact ⟨v, s', hxv⟩
  · intro ⟨v, s, hxv⟩
    exact ⟨v, by simp [hxv]⟩

/-- Elementary orbit reduction on `Fin k`: either erase one orbit `o`, or merge `o1` into `o2`
    with relative sign `fl`. -/
inductive ElemRed (k : Nat) where
  | erase (o : Fin k)
  | merge (o1 o2 : Fin k) (fl : Bool)
  deriving DecidableEq

def ElemRed.applyAtom {k : Nat} : ElemRed k → RAtom k → RAtom k
  | .erase o => eraseAtomMap o
  | .merge o1 o2 fl => mergeAtomMap o1 o2 fl

def ElemRed.applyMk {k : Nat} : ElemRed k → Mk k → Mk k
  | .erase o => eraseMkMap o
  | .merge o1 o2 fl => mergeMkMap o1 o2 fl

def ElemRed.applyWord {k n : Nat} (r : ElemRed k) (x : Word k n) : Word k n :=
  fun v => r.applyAtom (x v)

private theorem ElemRed.applyMk_invPBool {k : Nat} (r : ElemRed k) (f : Bool) (u : Mk k) :
    r.applyMk (Mk.invPBool f u) = Mk.invPBool f (r.applyMk u) := by
  cases r with
  | erase o => exact eraseMkMap_invPBool o f u
  | merge o1 o2 fl => exact mergeMkMap_invPBool o1 o2 fl f u

private theorem ElemRed.applyMk_embedAtom {k : Nat} (r : ElemRed k) (a : RAtom k) :
    embedAtom (r.applyAtom a) = r.applyMk (embedAtom a) := by
  cases r with
  | erase o =>
      cases a with
      | none => rfl
      | some ob => simp only [ElemRed.applyAtom, ElemRed.applyMk, embedAtom, eraseAtomMap, eraseMkMap]; by_cases he : ob.1 = o <;> simp [he]
  | merge o1 o2 fl =>
      cases a with
      | none => rfl
      | some ob => simp only [ElemRed.applyAtom, ElemRed.applyMk, embedAtom, mergeAtomMap, mergeMkMap]; by_cases he : ob.1 = o1 <;> simp [he]

private theorem ElemRed.applyMk_bot_iff {k : Nat} (r : ElemRed k) (u : Mk k) :
    r.applyMk u = .bot ↔ u = .bot := by
  cases r with
  | erase o => cases u <;> simp [ElemRed.applyMk, eraseMkMap]; split <;> simp
  | merge o1 o2 fl => cases u <;> simp [ElemRed.applyMk, mergeMkMap]; split <;> simp

private theorem ElemRed.applyMk_mono {k : Nat} (r : ElemRed k) {u v : Mk k} (h : Mk.le u v) :
    Mk.le (r.applyMk u) (r.applyMk v) := by
  rcases h with rfl | rfl | rfl
  · cases r <;> simp [ElemRed.applyMk, eraseMkMap, mergeMkMap, Mk.le]
  · cases r <;> simp [ElemRed.applyMk, eraseMkMap, mergeMkMap, Mk.le]
  · exact Mk.le_refl _

private theorem ElemRed.applyMk_meet_le {k : Nat} (r : ElemRed k) (u v : Mk k) :
    Mk.le (r.applyMk (Mk.meet u v)) (Mk.meet (r.applyMk u) (r.applyMk v)) := by
  rw [← Mk.meet_self (r.applyMk (Mk.meet u v))]
  exact Mk.le_meet (r.applyMk_mono (Mk.meet_le_left u v)) (r.applyMk_mono (Mk.meet_le_right u v))

/-- Predicate indicating that reduction `r` collapses a distinct carrier-atom pair `(u, v)`. -/
def redObstructs {k : Nat} (r : ElemRed k) (u v : Mk k) : Bool :=
  match u, v with
  | .neut, .atom o _ => decide (r = .erase o)
  | .atom o _, .neut => decide (r = .erase o)
  | .atom o1 s1, .atom o2 s2 =>
      if o1 = o2 then
        if s1 = s2 then false else decide (r = .erase o1)
      else
        decide (r = .merge o1 o2 (xor s1 s2) ∨ r = .merge o2 o1 (xor s2 s1))
  | _, _ => false

private theorem ElemRed.applyMk_join_le_of_not_obstruct {k : Nat} (r : ElemRed k) (u v : Mk k)
    (hno : redObstructs r u v = false) :
    Mk.le (r.applyMk (Mk.join u v)) (Mk.join (r.applyMk u) (r.applyMk v)) := by
  cases u with
  | bot => rw [Mk.join_bot_left]; exact Mk.le_trans (Mk.le_refl _) (Mk.le_join_right _ _)
  | top => cases r <;> simp [ElemRed.applyMk, eraseMkMap, mergeMkMap, Mk.join_top_left, Mk.le_refl]
  | neut =>
      cases v with
      | bot => rw [Mk.join_bot_right]; exact Mk.le_join_left _ _
      | top => cases r <;> simp [ElemRed.applyMk, eraseMkMap, mergeMkMap, Mk.join_top_right, Mk.le_refl]
      | neut => rw [Mk.join_self, Mk.join_self]; exact Mk.le_refl _
      | atom o s =>
          have hne : r ≠ .erase o := by simp [redObstructs] at hno; exact hno
          have hne_app : r.applyMk .neut ≠ r.applyMk (.atom o s) := by
            cases r with
            | erase o' =>
                have ho : o ≠ o' := fun h => hne (by subst h; rfl)
                simp [ElemRed.applyMk, eraseMkMap, ho]
            | merge o1 o2 fl =>
                simp [ElemRed.applyMk, mergeMkMap]; split <;> exact fun h => nomatch h
          have ha2 : (r.applyMk (.atom o s)).isCarrierAtom := by
            cases r with
            | erase o' => simp [ElemRed.applyMk, eraseMkMap]; split <;> trivial
            | merge o1 o2 fl => simp [ElemRed.applyMk, mergeMkMap]; split <;> trivial
          have ha1 : (r.applyMk .neut).isCarrierAtom := by cases r <;> trivial
          rw [Mk.join_ne_atoms .neut (.atom o s) trivial trivial (fun h => nomatch h),
              Mk.join_ne_atoms _ _ ha1 ha2 hne_app]
          cases r <;> simp [ElemRed.applyMk, eraseMkMap, mergeMkMap, Mk.le_refl]
  | atom o1 s1 =>
      cases v with
      | bot => rw [Mk.join_bot_right]; exact Mk.le_join_left _ _
      | top => cases r <;> simp [ElemRed.applyMk, eraseMkMap, mergeMkMap, Mk.join_top_right, Mk.le_refl]
      | neut =>
          have hne : r ≠ .erase o1 := by simp [redObstructs] at hno; exact hno
          have hne_app : r.applyMk (.atom o1 s1) ≠ r.applyMk .neut := by
            cases r with
            | erase o' =>
                have ho : o1 ≠ o' := fun h => hne (by subst h; rfl)
                simp [ElemRed.applyMk, eraseMkMap, ho]
            | merge o1' o2' fl =>
                simp [ElemRed.applyMk, mergeMkMap]; split <;> exact fun h => nomatch h
          have ha1 : (r.applyMk (.atom o1 s1)).isCarrierAtom := by
            cases r with
            | erase o' => simp [ElemRed.applyMk, eraseMkMap]; split <;> trivial
            | merge o1' o2' fl => simp [ElemRed.applyMk, mergeMkMap]; split <;> trivial
          have ha2 : (r.applyMk .neut).isCarrierAtom := by cases r <;> trivial
          rw [Mk.join_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => nomatch h),
              Mk.join_ne_atoms _ _ ha1 ha2 hne_app]
          cases r <;> simp [ElemRed.applyMk, eraseMkMap, mergeMkMap, Mk.le_refl]
      | atom o2 s2 =>
          by_cases heq : o1 = o2 ∧ s1 = s2
          · obtain ⟨rfl, rfl⟩ := heq; rw [Mk.join_self, Mk.join_self]; exact Mk.le_refl _
          · have hne_at : (Mk.atom o1 s1 : Mk k) ≠ .atom o2 s2 := fun h => heq ⟨by injection h, by injection h⟩
            have ha1 : (r.applyMk (.atom o1 s1)).isCarrierAtom := by
              cases r <;> simp [ElemRed.applyMk, eraseMkMap, mergeMkMap] <;> split <;> trivial
            have ha2 : (r.applyMk (.atom o2 s2)).isCarrierAtom := by
              cases r <;> simp [ElemRed.applyMk, eraseMkMap, mergeMkMap] <;> split <;> trivial
            have hne_app : r.applyMk (.atom o1 s1) ≠ r.applyMk (.atom o2 s2) := by
              by_cases ho : o1 = o2
              · subst ho
                have hs : s1 ≠ s2 := fun h => heq ⟨rfl, h⟩
                have hne_r : r ≠ .erase o1 := by simp [redObstructs, hs] at hno; exact hno
                cases r with
                | erase o' =>
                    have ho' : o1 ≠ o' := fun h => hne_r (by subst h; rfl)
                    simp [ElemRed.applyMk, eraseMkMap, ho', hs]
                | merge oa ob fl =>
                    simp only [ElemRed.applyMk, mergeMkMap]
                    by_cases h1 : o1 = oa
                    · simp only [h1, ite_true]; intro h; injection h with _ hss
                      have : s1 = s2 := by cases s1 <;> cases s2 <;> cases fl <;> simp_all
                      exact hs this
                    · simp [h1, hs]
              · simp only [redObstructs, ho, ite_false, decide_eq_false_iff_not, not_or] at hno
                cases r with
                | erase o' =>
                    simp only [ElemRed.applyMk, eraseMkMap]
                    by_cases h1 : o1 = o'
                    · subst h1; simp [Ne.symm ho]
                    · by_cases h2 : o2 = o'
                      · subst h2; simp [h1]
                      · simp [h1, h2, ho]
                | merge oa ob fl =>
                    simp only [ElemRed.applyMk, mergeMkMap]
                    by_cases h1 : o1 = oa
                    · subst h1
                      have h2 : o2 ≠ o1 := Ne.symm ho
                      simp only [ite_true, h2, ite_false]
                      intro h; injection h with hob hfl; subst hob
                      exact hno.1 (by congr 1; cases s1 <;> cases s2 <;> cases fl <;> first | rfl | exact absurd hfl (by decide))
                    · by_cases h2 : o2 = oa
                      · subst h2; simp only [h1, ite_false, ite_true]
                        intro h; injection h with hob hfl; subst hob
                        exact hno.2 (by congr 1; cases s1 <;> cases s2 <;> cases fl <;> first | rfl | exact absurd hfl (by decide))
                      · simp [h1, h2, ho]
            rw [Mk.join_ne_atoms (.atom o1 s1 : Mk k) (.atom o2 s2) trivial trivial hne_at, Mk.join_ne_atoms _ _ ha1 ha2 hne_app]
            cases r <;> simp [ElemRed.applyMk, eraseMkMap, mergeMkMap, Mk.le_refl]

/-- The `r^2` elementary reductions on a nodup orbit list `os` (`r` erasures + `2 * C(r, 2)` merges). -/
def allElemReds {k : Nat} (os : List (Fin k)) : List (ElemRed k) :=
  os.map ElemRed.erase ++
  (allPairs os).flatMap (fun p => [ElemRed.merge p.2 p.1 false, ElemRed.merge p.2 p.1 true])

private theorem allPairs_length_twice {α : Type} (l : List α) :
    2 * (allPairs l).length = l.length * (l.length - 1) := by
  induction l with
  | nil => simp [allPairs]
  | cons a tl ih =>
      simp only [allPairs, List.length_append, List.length_map, List.length_cons, Nat.add_sub_cancel]
      have hmul : (tl.length + 1) * tl.length = tl.length * (tl.length - 1) + 2 * tl.length := by
        cases h : tl.length with
        | zero => simp
        | succ m =>
            simp only [Nat.add_sub_cancel]
            rw [Nat.add_mul, Nat.mul_add, Nat.add_mul]; omega
      omega

private theorem allElemReds_length {k : Nat} (os : List (Fin k)) :
    (allElemReds os).length = os.length * os.length := by
  unfold allElemReds; rw [List.length_append, List.length_map]
  have hfm : ∀ (ps : List (Fin k × Fin k)),
      (ps.flatMap (fun p => [ElemRed.merge p.2 p.1 false, ElemRed.merge p.2 p.1 true])).length = 2 * ps.length := fun ps => by
    induction ps with | nil => rfl | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
  rw [hfm, allPairs_length_twice]
  cases h : os.length with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel]; rw [Nat.mul_add, Nat.add_mul]; omega

private theorem mem_allPairs_distinct {α : Type} {l : List α} (hnd : l.Nodup) {a b : α}
    (h : (a, b) ∈ allPairs l) : a ∈ l ∧ b ∈ l ∧ a ≠ b := by
  induction l with
  | nil => cases h
  | cons x tl ih =>
      simp only [List.nodup_cons] at hnd
      simp only [allPairs, List.mem_append, List.mem_map] at h
      rcases h with ⟨y, hy, heq⟩ | htl
      · injection heq with h1 h2; subst h1; subst h2
        exact ⟨List.Mem.head _, List.Mem.tail _ hy, fun heq' => hnd.1 (heq' ▸ hy)⟩
      · have ⟨ha, hb, hne⟩ := ih hnd.2 htl
        exact ⟨List.Mem.tail _ ha, List.Mem.tail _ hb, hne⟩

private theorem mem_allPairs_not_symm {α : Type} {l : List α} (hnd : l.Nodup) {a b : α}
    (h1 : (a, b) ∈ allPairs l) (h2 : (b, a) ∈ allPairs l) : False := by
  induction l with
  | nil => cases h1
  | cons x tl ih =>
      simp only [List.nodup_cons] at hnd
      simp only [allPairs, List.mem_append, List.mem_map] at h1 h2
      rcases h1 with ⟨y, hy, heq1⟩ | h1'
      · injection heq1 with hx hy'; subst hx; subst hy'
        rcases h2 with ⟨z, hz, heq2⟩ | h2'
        · injection heq2 with hax hzx; subst hax; exact hnd.1 hy
        · exact hnd.1 (mem_allPairs_distinct hnd.2 h2').2.1
      · rcases h2 with ⟨z, hz, heq2⟩ | h2'
        · injection heq2 with hbx hzx; subst hbx; exact hnd.1 (mem_allPairs_distinct hnd.2 h1').2.1
        · exact ih hnd.2 h1' h2'

private theorem allPairs_nodup {α : Type} {l : List α} (hnd : l.Nodup) : (allPairs l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x tl ih =>
      simp only [List.nodup_cons] at hnd
      unfold allPairs
      rw [List.nodup_append]
      refine ⟨?_, ih hnd.2, fun p hp1 q hp2 heq => ?_⟩
      · have hmap : ∀ (ls : List α), ls.Nodup → (ls.map fun y => (x, y)).Nodup := fun ls hls => by
          induction ls with
          | nil => exact List.nodup_nil
          | cons a bs ih' =>
              simp only [List.nodup_cons] at hls
              simp only [List.map_cons, List.nodup_cons, List.mem_map]
              exact ⟨fun ⟨y, hy, h⟩ => hls.1 ((by injection h : y = a) ▸ hy), ih' hls.2⟩
        exact hmap tl hnd.2
      · subst heq; rcases List.mem_map.mp hp1 with ⟨y, _, rfl⟩
        exact hnd.1 (mem_allPairs_distinct hnd.2 hp2).1

private theorem allElemReds_nodup {k : Nat} {os : List (Fin k)} (hnd : os.Nodup) :
    (allElemReds os).Nodup := by
  unfold allElemReds; rw [List.nodup_append]
  refine ⟨?_, ?_, fun a ha b hb heq => ?_⟩
  · induction os with
    | nil => exact List.nodup_nil
    | cons x tl ih =>
        simp only [List.nodup_cons] at hnd
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        exact ⟨fun ⟨y, hy, h⟩ => hnd.1 ((by injection h : y = x) ▸ hy), ih hnd.2⟩
  · have haux : ∀ (ps : List (Fin k × Fin k)), ps.Nodup →
        (ps.flatMap (fun p => [ElemRed.merge p.2 p.1 false, ElemRed.merge p.2 p.1 true])).Nodup := fun ps hps => by
      induction ps with
      | nil => exact List.nodup_nil
      | cons p tl ih =>
          simp only [List.nodup_cons] at hps
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false]
          refine ⟨fun h => ?_, fun h => ?_, ih hps.2⟩
          · rcases h with hc | ⟨q, hq, hm⟩
            · cases hc
            · rcases hm with h' | h'
              · injection h' with h2 h1; exact hps.1 (Prod.ext h1.symm h2.symm ▸ hq)
              · injection h' with _ _ hb; cases hb
          · rcases h with ⟨q, hq, hm⟩
            rcases hm with h' | h'
            · injection h' with _ _ hb; cases hb
            · injection h' with h2 h1; exact hps.1 (Prod.ext h1.symm h2.symm ▸ hq)
    exact haux (allPairs os) (allPairs_nodup hnd)
  · subst heq; rcases List.mem_map.mp ha with ⟨o, _, rfl⟩
    rcases List.mem_flatMap.mp hb with ⟨p, _, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hc | hc <;> cases hc

private theorem countP_le_one_of_unique {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (p : α → Bool) (huniq : ∀ a ∈ l, ∀ b ∈ l, p a = true → p b = true → a = b) :
    l.countP p ≤ 1 := by
  induction l with
  | nil => simp
  | cons x tl ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.countP_cons]
      cases hpx : p x with
      | false =>
          exact ih hnd.2 (fun a ha b hb hpa hpb => huniq a (List.Mem.tail _ ha) b (List.Mem.tail _ hb) hpa hpb)
      | true =>
          have h0 : tl.countP p = 0 := (countP_eq_zero_iff p tl).mpr (fun y hy => by
            cases hpy : p y with
            | false => rfl
            | true => exact absurd (huniq x (List.Mem.head _) y (List.Mem.tail _ hy) hpx hpy ▸ hy) hnd.1)
          simp [h0]

/-- **Lemma G1**: Any single pair `(u, v)` is obstructed by at most `1` reduction in `allElemReds os`. -/
private theorem lemma_G1_obstruct_le_one {k : Nat} (os : List (Fin k)) (hnd : os.Nodup) (u v : Mk k) :
    (allElemReds os).countP (fun r => redObstructs r u v) ≤ 1 := by
  apply countP_le_one_of_unique _ (allElemReds_nodup hnd)
  intro r1 hr1 r2 hr2 h1 h2
  have hmem_pair : ∀ oa ob fl, ElemRed.merge oa ob fl ∈ allElemReds os → (ob, oa) ∈ allPairs os := by
    intro oa ob fl hm; unfold allElemReds at hm; rcases List.mem_append.mp hm with hm1 | hm2
    · rcases List.mem_map.mp hm1 with ⟨o, _, hc⟩; cases hc
    · rcases List.mem_flatMap.mp hm2 with ⟨p, hp, hq⟩
      cases hq with
      | head => exact hp
      | tail _ hq' => cases hq' with | head => exact hp | tail _ hnil => cases hnil
  cases u with
  | bot | top => simp [redObstructs] at h1
  | neut =>
      cases v with
      | bot | top | neut => simp [redObstructs] at h1
      | atom o s => simp [redObstructs] at h1 h2; rw [h1, h2]
  | atom o1 s1 =>
      cases v with
      | bot | top => simp [redObstructs] at h1
      | neut => simp [redObstructs] at h1 h2; rw [h1, h2]
      | atom o2 s2 =>
          by_cases ho : o1 = o2
          · subst ho; by_cases hs : s1 = s2
            · simp [redObstructs, hs] at h1
            · simp [redObstructs, hs] at h1 h2; rw [h1, h2]
          · simp only [redObstructs, ho, ite_false, decide_eq_true_eq] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · rfl
            · exfalso; exact mem_allPairs_not_symm hnd (hmem_pair _ _ _ hr1) (hmem_pair _ _ _ hr2)
            · exfalso; exact mem_allPairs_not_symm hnd (hmem_pair _ _ _ hr1) (hmem_pair _ _ _ hr2)
            · rfl

private theorem occOrbits_applyWord_lt {k n : Nat} (x : Word k n) {r : ElemRed k}
    (hr : r ∈ allElemReds (occOrbits x)) :
    (occOrbits (r.applyWord x)).length < (occOrbits x).length := by
  have hnd := occOrbits_nodup x
  have hsub_drop : ∀ o_drop ∈ occOrbits x, (∀ o ∈ occOrbits (r.applyWord x), o ∈ occOrbits x ∧ o ≠ o_drop) →
      (occOrbits (r.applyWord x)).length < (occOrbits x).length := fun o_drop hdrop hall => by
    have hsub : ∀ o ∈ occOrbits (r.applyWord x), o ∈ (occOrbits x).filter (fun z => decide (z ≠ o_drop)) := fun o ho =>
      List.mem_filter.mpr ⟨(hall o ho).1, decide_eq_true_iff.mpr (hall o ho).2⟩
    have hle := nodup_length_le_of_subset (occOrbits_nodup (r.applyWord x)) hsub
    have hlt : ((occOrbits x).filter (fun z => decide (z ≠ o_drop))).length < (occOrbits x).length := by
      have h1 := length_filter_eq_countP (fun z => decide (z ≠ o_drop)) (occOrbits x)
      have h2 := countP_add_not (fun z => decide (z ≠ o_drop)) (occOrbits x)
      have hpos : 0 < (occOrbits x).countP (fun z => !(decide (z ≠ o_drop))) :=
        (countP_pos_iff_exists _ _).mpr ⟨o_drop, hdrop, by simp⟩
      omega
    omega
  unfold allElemReds at hr; rcases List.mem_append.mp hr with hm1 | hm2
  · rcases List.mem_map.mp hm1 with ⟨o, ho, rfl⟩
    apply hsub_drop o ho; intro o' ho'
    obtain ⟨v, s, hxv⟩ := (mem_occOrbits_iff _ o').mp ho'
    dsimp only [ElemRed.applyWord, ElemRed.applyAtom, eraseAtomMap] at hxv
    cases hv : x v with
    | none => rw [hv] at hxv; cases hxv
    | some ob =>
        rw [hv] at hxv; by_cases heq : ob.1 = o
        · simp [heq] at hxv
        · simp only [heq, ite_false] at hxv; injection hxv with hp; injection hp with ho_eq _
          subst ho_eq; exact ⟨(mem_occOrbits_iff x ob.1).mpr ⟨v, ob.2, hv⟩, heq⟩
  · rcases List.mem_flatMap.mp hm2 with ⟨p, hp, hq⟩
    have ⟨hp1, hp2, hne⟩ := mem_allPairs_distinct hnd hp
    have hfl : ∃ fl, r = ElemRed.merge p.2 p.1 fl := by
      cases hq with | head => exact ⟨false, rfl⟩ | tail _ hq' => cases hq' with | head => exact ⟨true, rfl⟩ | tail _ hnil => cases hnil
    obtain ⟨fl, rfl⟩ := hfl
    apply hsub_drop p.2 hp2; intro o' ho'
    obtain ⟨v, s, hxv⟩ := (mem_occOrbits_iff _ o').mp ho'
    dsimp only [ElemRed.applyWord, ElemRed.applyAtom, mergeAtomMap] at hxv
    cases hv : x v with
    | none => rw [hv] at hxv; cases hxv
    | some ob =>
        rw [hv] at hxv; by_cases heq : ob.1 = p.2
        · simp only [heq, ite_true] at hxv; injection hxv with hp'; injection hp' with ho_eq _
          subst ho_eq; exact ⟨hp1, hne⟩
        · simp only [heq, ite_false] at hxv; injection hxv with hp'; injection hp' with ho_eq _
          subst ho_eq; exact ⟨(mem_occOrbits_iff x ob.1).mpr ⟨v, ob.2, hv⟩, heq⟩

/-- **Lemma G2**: For a required-bottom word `x` with `r > b ≥ 2` distinct orbits, at most ONE
    reduction in `allElemReds (occOrbits x)` lands in `cellOfWord = some g ∨ g.disjointSupport`. -/
private theorem lemma_G2_nonbot_red_le_one {k n : Nat} (g : Cell k n) (hb : 2 ≤ g.blocks)
    (x : Word k n) (hr : g.blocks < (occOrbits x).length)
    (hnd : ¬ g.disjointSupport x) :
    (allElemReds (occOrbits x)).countP (fun r =>
      decide (cellOfWord (r.applyWord x) = some g ∨ g.disjointSupport (r.applyWord x))) ≤ 1 := by
  have hnd_os := occOrbits_nodup x
  have hmem_pair : ∀ oa ob fl, ElemRed.merge oa ob fl ∈ allElemReds (occOrbits x) → (ob, oa) ∈ allPairs (occOrbits x) := by
    intro oa ob fl hm; unfold allElemReds at hm; rcases List.mem_append.mp hm with hm1 | hm2
    · rcases List.mem_map.mp hm1 with ⟨o, _, hc⟩; cases hc
    · rcases List.mem_flatMap.mp hm2 with ⟨p, hp, hq⟩
      cases hq with | head => exact hp | tail _ hq' => cases hq' with | head => exact hp | tail _ hnil => cases hnil
  -- Helper: if `r.applyWord x` has `disjointSupport`, then `r = .erase o*` where `o*` is the UNIQUE orbit on `g.inB = false`!
  have hdisj_uniq : ∀ r ∈ allElemReds (occOrbits x), g.disjointSupport (r.applyWord x) →
      ∃ o0 : Fin k, r = .erase o0 ∧
        ∀ j : Fin n, g.inB j = false → ∀ o s, x j = some (o, s) → o = o0 := by
    intro r _ hd
    have hex : ∃ j : Fin n, g.inB j = false ∧ x j ≠ none := by
      by_cases hall : (List.finRange n).all (fun j => g.inB j || (x j).isNone) = true
      · exfalso; apply hnd; intro j hjb
        have h1 := List.all_eq_true.mp hall j (List.mem_finRange j)
        simp [hjb] at h1; exact h1
      · have hne : (List.finRange n).any (fun j => !(g.inB j) && !(x j).isNone) = true := by
          cases h2 : (List.finRange n).any (fun j => !(g.inB j) && !(x j).isNone) with
          | true => rfl
          | false =>
              exfalso; apply hall; apply List.all_eq_true.mpr; intro w hw
              cases hb' : g.inB w with
              | true => simp
              | false =>
                  cases hxw : x w with
                  | none => simp
                  | some _ =>
                      exfalso
                      have htrue : (List.finRange n).any (fun j => !(g.inB j) && !(x j).isNone) = true :=
                        List.any_eq_true.mpr ⟨w, hw, by rw [hb', hxw]; rfl⟩
                      rw [h2] at htrue; cases htrue
        obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hne
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hj
        exact ⟨j, hj.1, fun hc => by simp [hc] at hj⟩
    obtain ⟨j0, hj0b, hj0ne⟩ := hex
    cases hxj0 : x j0 with
    | none => exact absurd hxj0 hj0ne
    | some ob0 =>
        have hdj0 := hd j0 hj0b
        cases r with
        | merge oa ob fl =>
            dsimp only [ElemRed.applyWord, ElemRed.applyAtom, mergeAtomMap] at hdj0
            rw [hxj0] at hdj0; by_cases hm : ob0.1 = oa <;> simp [hm] at hdj0
        | erase o0 =>
            dsimp only [ElemRed.applyWord, ElemRed.applyAtom, eraseAtomMap] at hdj0
            rw [hxj0] at hdj0; by_cases ho0 : ob0.1 = o0
            · refine ⟨o0, rfl, fun j hjb o s hxj => ?_⟩
              have hdj := hd j hjb; dsimp only [ElemRed.applyWord, ElemRed.applyAtom, eraseAtomMap] at hdj
              rw [hxj] at hdj; by_cases ho : o = o0; exact ho; simp [ho] at hdj
            · simp [ho0] at hdj0
  apply countP_le_one_of_unique _ (allElemReds_nodup hnd_os)
  intro r1 hr1 r2 hr2 h1 h2
  simp only [decide_eq_true_eq] at h1 h2
  -- First rule out `disjointSupport` alongside anything else!
  rcases h1 with h1c | h1d
  · rcases h2 with h2c | h2d
    · -- BOTH `r1` and `r2` produce `cellOfWord = some g`!
      have hsc1 := (sameCell_iff_normVal g (r1.applyWord x)).mp ((word_matches_unique_cell _ g).mp h1c)
      have hsc2 := (sameCell_iff_normVal g (r2.applyWord x)).mp ((word_matches_unique_cell _ g).mp h2c)
      -- Case 1: some neutral coordinate `v` (`g.inB v = true`) is occupied in `x`!
      by_cases hneut_occ : (List.finRange n).any (fun v => g.inB v && !(x v).isNone) = true
      · obtain ⟨v, _, hv⟩ := List.any_eq_true.mp hneut_occ
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv
        cases hxv : x v with
        | none => simp [hxv] at hv
        | some ob =>
            have h1v := hsc1.1 v hv.1
            have h2v := hsc2.1 v hv.1
            have hforce : ∀ r : ElemRed k, r.applyAtom (some ob) = none → r = .erase ob.1 := fun r h => by
              cases r with
              | merge oa ob' fl => dsimp [ElemRed.applyAtom, mergeAtomMap] at h; by_cases hm : ob.1 = oa <;> simp [hm] at h
              | erase o0 => dsimp [ElemRed.applyAtom, eraseAtomMap] at h; by_cases ho : ob.1 = o0; subst ho; rfl; simp [ho] at h
            rw [hforce r1 (by rw [← hxv]; exact h1v), hforce r2 (by rw [← hxv]; exact h2v)]
      · -- Case 2: EVERY neutral coordinate is `none` in `x`!
        -- So EVERY orbit `o ∈ occOrbits x` occurs on some block `b(o) : Fin g.blocks`!
        have hneut_none : ∀ v : Fin n, g.inB v = true → x v = none := fun v hv => by
          cases hxv : x v with
          | none => rfl
          | some _ =>
              exfalso; apply hneut_occ; apply List.any_eq_true.mpr
              exact ⟨v, List.mem_finRange v, by simp [hv, hxv]⟩
        -- Pigeonhole: map each `o ∈ occOrbits x` (`length > g.blocks`) to the block of its first witness `v : Fin n`!
        have hex_blk : ∀ o ∈ occOrbits x, ∃ q : Fin g.blocks, ∃ v ∈ g.blockList q, ∃ s : Bool, x v = some (o, s) := by
          intro o ho
          obtain ⟨v, s, hxv⟩ := (mem_occOrbits_iff x o).mp ho
          have hnb : g.inB v = false := by cases hb' : g.inB v; rfl; rw [hneut_none v hb'] at hxv; cases hxv
          obtain ⟨q, hq⟩ := exists_block_of_inB_false g hnb
          exact ⟨q, v, List.mem_filter.mpr ⟨List.mem_finRange v, hq⟩, s, hxv⟩
        -- Since `(occOrbits x).length > g.blocks`, some block `q` contains TWO distinct orbits `o1 ≠ o2`!
        have hex_split : ∃ (q : Fin g.blocks) (u w : Fin n),
            u ∈ g.blockList q ∧ w ∈ g.blockList q ∧
            ∃ (ou ow : Fin k) (su sw : Bool), ou ≠ ow ∧ x u = some (ou, su) ∧ x w = some (ow, sw) := by
          -- Suppose every block has at most 1 orbit in `x`; then `occOrbits x` injects into `List.finRange g.blocks`, contradicting `hr`!
          by_cases hsp : (List.finRange g.blocks).any (fun q =>
              (g.blockList q).any (fun u =>
                (g.blockList q).any (fun w =>
                  match x u, x w with
                  | some (ou, _), some (ow, _) => decide (ou ≠ ow)
                  | _, _ => false))) = true
          · obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hsp
            obtain ⟨u, hu, hu'⟩ := List.any_eq_true.mp hq
            obtain ⟨w, hw, hw'⟩ := List.any_eq_true.mp hu'
            cases hxu : x u with
            | none => simp [hxu] at hw'
            | some obu =>
                cases hxw : x w with
                | none => simp [hxu, hxw] at hw'
                | some obw =>
                    simp only [hxu, hxw, decide_eq_true_eq] at hw'
                    exact ⟨q, u, w, hu, hw, obu.1, obw.1, obu.2, obw.2, hw', hxu, hxw⟩
          · exfalso
            have hsame_blk : ∀ (q : Fin g.blocks) (u w : Fin n), u ∈ g.blockList q → w ∈ g.blockList q →
                ∀ ou su ow sw, x u = some (ou, su) → x w = some (ow, sw) → ou = ow := by
              intro q u w hu hw ou su ow sw hxu hxw
              by_cases heq : ou = ow; exact heq
              exfalso; apply hsp; apply List.any_eq_true.mpr
              exact ⟨q, List.mem_finRange q, List.any_eq_true.mpr ⟨u, hu, List.any_eq_true.mpr ⟨w, hw, by simp [hxu, hxw, heq]⟩⟩⟩
            -- Pick for each `q : Fin g.blocks` the optional orbit appearing on `g.blockList q`!
            let blkOrb (q : Fin g.blocks) : Option (Fin k) :=
              ((g.blockList q).filterMap (fun v => (x v).map Prod.fst)).head?
            have hsub : ∀ o ∈ occOrbits x, o ∈ (List.finRange g.blocks).filterMap blkOrb := by
              intro o ho
              obtain ⟨q, v, hv, s, hxv⟩ := hex_blk o ho
              apply List.mem_filterMap.mpr; refine ⟨q, List.mem_finRange q, ?_⟩
              dsimp only [blkOrb]
              cases hfm : (g.blockList q).filterMap (fun w => (x w).map Prod.fst) with
              | nil =>
                  exfalso
                  have hm : o ∈ (g.blockList q).filterMap (fun w => (x w).map Prod.fst) :=
                    List.mem_filterMap.mpr ⟨v, hv, by simp [hxv]⟩
                  rw [hfm] at hm; cases hm
              | cons o' rest =>
                  simp only [List.head?_cons]
                  have hm' : o' ∈ (g.blockList q).filterMap (fun w => (x w).map Prod.fst) := by rw [hfm]; exact List.Mem.head _
                  obtain ⟨w, hw, hxw'⟩ := List.mem_filterMap.mp hm'
                  cases hxw : x w with
                  | none => simp [hxw] at hxw'
                  | some obw =>
                      simp only [hxw, Option.map_some, Option.some.injEq] at hxw'
                      rw [← hxw', hsame_blk q w v hw hv obw.1 obw.2 o s hxw hxv]
            have hle1 := nodup_length_le_of_subset hnd_os hsub
            have hle2 : ((List.finRange g.blocks).filterMap blkOrb).length ≤ g.blocks := by
              have hfm_le : ∀ {α β : Type} (l : List α) (f : α → Option β), (l.filterMap f).length ≤ l.length := fun l f => by
                induction l with | nil => simp | cons a tl ih => simp only [List.filterMap_cons]; cases f a <;> simp <;> omega
              have := hfm_le (List.finRange g.blocks) blkOrb; rw [List.length_finRange] at this; exact this
            omega
        obtain ⟨q, u, w, hu, hw, ou, ow, su, sw, hne_ow, hxu, hxw⟩ := hex_split
        -- Any reduction `r ∈ allElemReds (occOrbits x)` producing `SameCell g (r.applyWord x)` MUST merge `ou` and `ow` with the exact flip!
        have hforce_merge : ∀ r ∈ allElemReds (occOrbits x), SameCell (r.applyWord x) g.rep →
            (r = .merge ou ow (xor (xor su sw) (xor (g.coordSign u) (g.coordSign w))) ∨
             r = .merge ow ou (xor (xor sw su) (xor (g.coordSign w) (g.coordSign u)))) := by
          intro r _ hsc
          have ⟨_, hcls, hnf, _⟩ := (sameCell_iff_normVal g (r.applyWord x)).mp hsc
          have hnu : normVal g (r.applyWord x) u = normVal g (r.applyWord x) w := (hcls q u hu).trans (hcls q w hw).symm
          have hnf_u : Mk.isNonFixed (normVal g (r.applyWord x) u) := by
            rw [hcls q u hu]; exact hnf q
          cases r with
          | erase o0 =>
              dsimp only [normVal, embed, ElemRed.applyWord, ElemRed.applyAtom, eraseAtomMap] at hnu hnf_u
              rw [hxu, hxw] at hnu; rw [hxu] at hnf_u
              by_cases h1 : ou = o0
              · simp [h1, embedAtom, Mk.invPBool_neut, Mk.isNonFixed] at hnf_u
              · by_cases h2 : ow = o0
                · simp [h1, h2, embedAtom, Mk.invPBool_neut, Mk.invPBool_atom] at hnu
                · simp only [h1, h2, ite_false, embedAtom, Mk.invPBool_atom] at hnu
                  injection hnu with ho _; exact absurd ho hne_ow
          | merge oa ob fl =>
              dsimp only [normVal, embed, ElemRed.applyWord, ElemRed.applyAtom, mergeAtomMap] at hnu
              rw [hxu, hxw] at hnu
              by_cases h1 : ou = oa
              · subst h1
                have h2 : ow ≠ ou := Ne.symm hne_ow
                simp only [ite_true, h2, ite_false, embedAtom, Mk.invPBool_atom] at hnu
                injection hnu with hob hfl; subst hob
                left; congr 1
                cases hcu : g.coordSign u <;> cases hcw : g.coordSign w <;> rw [hcu, hcw] at hfl <;>
                  cases su <;> cases sw <;> cases fl <;> first | rfl | exact absurd hfl (by decide)
              · by_cases h2 : ow = oa
                · subst h2; simp only [h1, ite_false, ite_true, embedAtom, Mk.invPBool_atom] at hnu
                  injection hnu with hob hfl; subst hob
                  right; congr 1
                  cases hcu : g.coordSign u <;> cases hcw : g.coordSign w <;> rw [hcu, hcw] at hfl <;>
                    cases su <;> cases sw <;> cases fl <;> first | rfl | exact absurd hfl (by decide)
                · simp only [h1, h2, ite_false, embedAtom, Mk.invPBool_atom] at hnu
                  injection hnu with ho _; exact absurd ho hne_ow
        rcases hforce_merge r1 hr1 ((word_matches_unique_cell _ g).mp h1c) with rfl | rfl <;>
        rcases hforce_merge r2 hr2 ((word_matches_unique_cell _ g).mp h2c) with rfl | rfl
        · rfl
        · exfalso; exact mem_allPairs_not_symm hnd_os (hmem_pair _ _ _ hr1) (hmem_pair _ _ _ hr2)
        · exfalso; exact mem_allPairs_not_symm hnd_os (hmem_pair _ _ _ hr1) (hmem_pair _ _ _ hr2)
        · rfl
    · -- `r1` gives `cellOfWord = some g`, `r2` gives `disjointSupport` → impossible since `b ≥ 2`!
      exfalso
      obtain ⟨o0, _, hall0⟩ := hdisj_uniq r2 hr2 h2d
      have hsc1 := (sameCell_iff_normVal g (r1.applyWord x)).mp ((word_matches_unique_cell _ g).mp h1c)
      let b0 : Fin g.blocks := ⟨0, by omega⟩
      let b1 : Fin g.blocks := ⟨1, by omega⟩
      have hne01 : b0 ≠ b1 := fun h => by have := congrArg Fin.val h; dsimp [b0, b1] at this; omega
      cases hx0 : x (g.repCoord b0) with
      | none =>
          have hnf0 := hsc1.2.2.1 b0
          have hr0 : r1.applyWord x (g.repCoord b0) = none := by
            dsimp [ElemRed.applyWord]; rw [hx0]; cases r1 <;> rfl
          simp [embed, hr0, embedAtom, Mk.isNonFixed] at hnf0
      | some ob0 =>
          cases hx1 : x (g.repCoord b1) with
          | none =>
              have hnf1 := hsc1.2.2.1 b1
              have hr1' : r1.applyWord x (g.repCoord b1) = none := by
                dsimp [ElemRed.applyWord]; rw [hx1]; cases r1 <;> rfl
              simp [embed, hr1', embedAtom, Mk.isNonFixed] at hnf1
          | some ob1 =>
              have ho0 := hall0 (g.repCoord b0) (g.repCoord_inB_false b0) ob0.1 ob0.2 hx0
              have ho1 := hall0 (g.repCoord b1) (g.repCoord_inB_false b1) ob1.1 ob1.2 hx1
              -- Both `repCoord b0` and `repCoord b1` have the SAME orbit `o0` in `x`, hence SAME orbit in `r1.applyWord x`!
              cases hr0 : r1.applyWord x (g.repCoord b0) with
              | none => have hnf0 := hsc1.2.2.1 b0; simp [embed, hr0, embedAtom, Mk.isNonFixed] at hnf0
              | some rb0 =>
                  cases hr1' : r1.applyWord x (g.repCoord b1) with
                  | none => have hnf1 := hsc1.2.2.1 b1; simp [embed, hr1', embedAtom, Mk.isNonFixed] at hnf1
                  | some rb1 =>
                      have hsame_r : rb0.1 = rb1.1 := by
                        dsimp [ElemRed.applyWord] at hr0 hr1'; rw [hx0] at hr0; rw [hx1] at hr1'
                        cases r1 with
                        | erase oa =>
                            dsimp [ElemRed.applyAtom, eraseAtomMap] at hr0 hr1'; rw [ho0] at hr0; rw [ho1] at hr1'
                            by_cases h : o0 = oa <;> simp [h] at hr0 hr1'
                            rw [← congrArg Prod.fst hr0, ← congrArg Prod.fst hr1']
                        | merge oa ob fl =>
                            dsimp [ElemRed.applyAtom, mergeAtomMap] at hr0 hr1'; rw [ho0] at hr0; rw [ho1] at hr1'
                            by_cases h : o0 = oa <;> simp [h] at hr0 hr1'
                            · rw [← congrArg Prod.fst hr0, ← congrArg Prod.fst hr1']
                            · rw [← congrArg Prod.fst hr0, ← congrArg Prod.fst hr1']
                      exact hsc1.2.2.2 b0 b1 hne01 rb0.1 rb0.2 rb1.1 rb1.2
                        (by simp [embed, hr0, embedAtom]) (by simp [embed, hr1', embedAtom]) hsame_r
  · rcases h2 with h2c | h2d
    · -- Symmetric impossible case (`r1` gives `disjointSupport`, `r2` gives `cellOfWord = some g`)!
      exfalso
      obtain ⟨o0, _, hall0⟩ := hdisj_uniq r1 hr1 h1d
      have hsc2 := (sameCell_iff_normVal g (r2.applyWord x)).mp ((word_matches_unique_cell _ g).mp h2c)
      let b0 : Fin g.blocks := ⟨0, by omega⟩
      let b1 : Fin g.blocks := ⟨1, by omega⟩
      have hne01 : b0 ≠ b1 := fun h => by have := congrArg Fin.val h; dsimp [b0, b1] at this; omega
      cases hx0 : x (g.repCoord b0) with
      | none =>
          have hnf0 := hsc2.2.2.1 b0
          have hr0 : r2.applyWord x (g.repCoord b0) = none := by dsimp [ElemRed.applyWord]; rw [hx0]; cases r2 <;> rfl
          simp [embed, hr0, embedAtom, Mk.isNonFixed] at hnf0
      | some ob0 =>
          cases hx1 : x (g.repCoord b1) with
          | none =>
              have hnf1 := hsc2.2.2.1 b1
              have hr1' : r2.applyWord x (g.repCoord b1) = none := by dsimp [ElemRed.applyWord]; rw [hx1]; cases r2 <;> rfl
              simp [embed, hr1', embedAtom, Mk.isNonFixed] at hnf1
          | some ob1 =>
              have ho0 := hall0 (g.repCoord b0) (g.repCoord_inB_false b0) ob0.1 ob0.2 hx0
              have ho1 := hall0 (g.repCoord b1) (g.repCoord_inB_false b1) ob1.1 ob1.2 hx1
              cases hr0 : r2.applyWord x (g.repCoord b0) with
              | none => have hnf0 := hsc2.2.2.1 b0; simp [embed, hr0, embedAtom, Mk.isNonFixed] at hnf0
              | some rb0 =>
                  cases hr1' : r2.applyWord x (g.repCoord b1) with
                  | none => have hnf1 := hsc2.2.2.1 b1; simp [embed, hr1', embedAtom, Mk.isNonFixed] at hnf1
                  | some rb1 =>
                      have hsame_r : rb0.1 = rb1.1 := by
                        dsimp [ElemRed.applyWord] at hr0 hr1'; rw [hx0] at hr0; rw [hx1] at hr1'
                        cases r2 with
                        | erase oa =>
                            dsimp [ElemRed.applyAtom, eraseAtomMap] at hr0 hr1'; rw [ho0] at hr0; rw [ho1] at hr1'
                            by_cases h : o0 = oa <;> simp [h] at hr0 hr1'
                            rw [← congrArg Prod.fst hr0, ← congrArg Prod.fst hr1']
                        | merge oa ob fl =>
                            dsimp [ElemRed.applyAtom, mergeAtomMap] at hr0 hr1'; rw [ho0] at hr0; rw [ho1] at hr1'
                            by_cases h : o0 = oa <;> simp [h] at hr0 hr1'
                            · rw [← congrArg Prod.fst hr0, ← congrArg Prod.fst hr1']
                            · rw [← congrArg Prod.fst hr0, ← congrArg Prod.fst hr1']
                      exact hsc2.2.2.2 b0 b1 hne01 rb0.1 rb0.2 rb1.1 rb1.2
                        (by simp [embed, hr0, embedAtom]) (by simp [embed, hr1', embedAtom]) hsame_r
    · obtain ⟨o1, rfl, hall1⟩ := hdisj_uniq r1 hr1 h1d
      obtain ⟨o2, rfl, hall2⟩ := hdisj_uniq r2 hr2 h2d
      have hex : ∃ j : Fin n, g.inB j = false ∧ x j ≠ none := by
        by_cases hall : (List.finRange n).all (fun j => g.inB j || (x j).isNone) = true
        · exfalso; apply hnd; intro j hjb
          have h1 := List.all_eq_true.mp hall j (List.mem_finRange j)
          simp [hjb] at h1; exact h1
        · have hne : (List.finRange n).any (fun j => !(g.inB j) && !(x j).isNone) = true := by
            cases h2' : (List.finRange n).any (fun j => !(g.inB j) && !(x j).isNone) with
            | true => rfl
            | false =>
                exfalso; apply hall; apply List.all_eq_true.mpr; intro w hw
                cases hb' : g.inB w with
                | true => simp
                | false =>
                    cases hxw : x w with
                    | none => simp
                    | some _ =>
                        exfalso
                        have htrue : (List.finRange n).any (fun j => !(g.inB j) && !(x j).isNone) = true :=
                          List.any_eq_true.mpr ⟨w, hw, by rw [hb', hxw]; rfl⟩
                        rw [h2'] at htrue; cases htrue
          obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hne
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hj
          exact ⟨j, hj.1, fun hc => by simp [hc] at hj⟩
      obtain ⟨j, hjb, hjne⟩ := hex
      cases hxj : x j with
      | none => exact absurd hxj hjne
      | some ob => rw [← hall1 j hjb ob.1 ob.2 hxj, ← hall2 j hjb ob.1 ob.2 hxj]

/-- **Theorem G (Rank Lifting below Join Threshold `J ≤ (b + 1)^2 - 2`)**:
    For every `g : Cell k n` with `2 ≤ g.blocks` and every target-pruned rank-`b` exact guard
    `d : Dag (n + p)` (with or without internal `P`, and with arbitrary constant-`e` pins `p`),
    if `countJoins d ≤ (g.blocks + 1)^2 - 2`, then the EXACT SAME DAG `d` is an exact guard
    at ambient rank `k`! -/
theorem theorem_G_rank_lift_of_join_count {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hb : 2 ≤ g.blocks)
    (hmin : IsExactGuardDagPin g.toMinRank p d)
    (hpr : IsTargetPruned (embed (padNeut p g.toMinRank.rep)) d)
    (hJ : countJoins d ≤ (g.blocks + 1) * (g.blocks + 1) - 2) :
    IsExactGuardDagPin g p d := by
  -- Helper 1: `g.toMinRank` and `g` have the same `inB` and `disjointSupport` under any injective relabeling!
  have hinB_min : ∀ v : Fin n, g.inB v = g.toMinRank.inB v := fun v => by
    simp only [Cell.inB, Cell.toMinRank]
    cases h : g.rep v with
    | none => rw [g.toMinRankRep_none v h]; rfl
    | some ob => rw [g.toMinRankRep_some v ob.1 ob.2 h]; rfl
  -- Helper 2: `IsTargetPruned` transports from `g.toMinRank` to `g` via `liftMk`!
  let liftF : Fin g.blocks → Fin k := fun a => ⟨a.val, Nat.lt_of_lt_of_le a.isLt (nonfixed_block_count_le g)⟩
  have hlift_inj : ∀ a b : Fin g.blocks, liftF a = liftF b → a = b := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; exact this)
  have hrep_lift : ∀ v : Fin (n + p), embed (padNeut p g.rep) v = relabelMk liftF (embed (padNeut p g.toMinRank.rep) v) := fun v => by
    simp only [embed, padNeut]
    by_cases hv : v.val < n
    · simp only [hv, dite_true]
      cases h : g.rep ⟨v.val, hv⟩ with
      | none => simp [Cell.toMinRank, g.toMinRankRep_none _ h, embedAtom, relabelMk]
      | some ob =>
          simp only [Cell.toMinRank, g.toMinRankRep_some _ ob.1 ob.2 h, embedAtom, relabelMk, liftF]
    · simp [hv, embedAtom, relabelMk]
  -- Helper 3: On any disjoint-support word `x : Word k n`, target-pruning gives `Mk.le .neut (evalDag (embed (padNeut p x)) d)`!
  have hdisj_ge_neut : ∀ x : Word k n, g.disjointSupport x →
      Mk.le .neut (evalDag (embed (padNeut p x)) d) := by
    intro x hdis
    let x0 := embed (padNeut p g.toMinRank.rep)
    let xw := embed (padNeut p x)
    have hgate : ∀ (m : Nat) (hm : m < d.size),
        (evalDagGate x0 d m hm = .top → Mk.le .neut (evalDagGate xw d m hm)) ∧
        (∀ o s, evalDagGate x0 d m hm = .atom o s → evalDagGate xw d m hm = .neut) := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ih =>
          intro hm
          have href : ∀ (r : DagRef (n + p) m),
              (evalDagRef x0 d (Nat.le_of_lt hm) r = .top → Mk.le .neut (evalDagRef xw d (Nat.le_of_lt hm) r)) ∧
              (∀ o s, evalDagRef x0 d (Nat.le_of_lt hm) r = .atom o s → evalDagRef xw d (Nat.le_of_lt hm) r = .neut) := by
            intro r; cases r with
            | inp v f =>
                refine ⟨(fun ht => by
                  exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (embedAtom_isCarrierAtom (padNeut p g.toMinRank.rep v))
                  simp only [evalDagRef, x0, embed] at ht; rw [ht] at ha; cases ha), fun o s ha => ?_⟩
                simp only [evalDagRef, x0, xw, embed, padNeut] at ha ⊢
                by_cases hv : v.val < n
                · simp only [hv, dite_true] at ha ⊢
                  have hnb : g.inB ⟨v.val, hv⟩ = false := by
                    cases hb' : g.inB ⟨v.val, hv⟩; rfl
                    exfalso; rw [hinB_min] at hb'; rw [g.toMinRank.embed_inB_true hb', embedAtom, Mk.invPBool_neut] at ha; cases ha
                  rw [hdis ⟨v.val, hv⟩ hnb, embedAtom, Mk.invPBool_neut]
                · simp only [hv, dite_false, embedAtom, Mk.invPBool_neut] at ha; cases ha
            | gate u f =>
                refine ⟨fun ht => ?_, fun o s ha => ?_⟩
                · simp only [evalDagRef] at ht ⊢
                  have htu : evalDagGate x0 d u.val (Nat.lt_trans u.isLt hm) = .top := (Mk.invPBool_eq_top_iff f _).mp ht
                  have hle := (ih u.val u.isLt (Nat.lt_trans u.isLt hm)).1 htu
                  rcases hle with h | h | h
                  · cases h
                  · rw [h, Mk.invPBool_top]; exact Or.inr (Or.inl rfl)
                  · rw [← h, Mk.invPBool_neut]; exact Mk.le_refl _
                · simp only [evalDagRef] at ha ⊢
                  cases hu : evalDagGate x0 d u.val (Nat.lt_trans u.isLt hm) with
                  | bot => rw [hu, Mk.invPBool_bot] at ha; cases ha
                  | top => rw [hu, Mk.invPBool_top] at ha; cases ha
                  | neut => rw [hu, Mk.invPBool_neut] at ha; cases ha
                  | atom o' s' => rw [(ih u.val u.isLt (Nat.lt_trans u.isLt hm)).2 o' s' hu, Mk.invPBool_neut]
          let i : Fin d.size := ⟨m, hm⟩
          have hl := href (d.lhs i); have hr' := href (d.rhs i)
          rcases pruned_gate_cases hpr i with ⟨hji, hti⟩ | ⟨hmtt, hti⟩ | ⟨hmta, ha⟩ | ⟨hmaa, ha⟩
          · refine ⟨fun _ => ?_, fun o s hc => by rw [hti] at hc; cases hc⟩
            rw [evalDagGate_eq xw d i, hji]; simp only [ite_true]
            have ⟨hau, hav, hne⟩ := hpr.join_atoms i hji
            cases hu : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs i) with
            | bot | top => rw [hu] at hau; cases hau
            | atom o s => rw [hl.2 o s hu]; exact Mk.le_join_left _ _
            | neut =>
                cases hv : evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs i) with
                | bot | top => rw [hv] at hav; cases hav
                | neut => exact absurd (hu.trans hv.symm) hne
                | atom o s => rw [hr'.2 o s hv]; exact Mk.le_join_right _ _
          · simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmtt
            refine ⟨fun _ => ?_, fun o s hc => by rw [hti] at hc; cases hc⟩
            rw [evalDagGate_eq xw d i, hmtt.1.1]; simp only [Bool.false_eq_true, ite_false]
            have h1 := Mk.le_meet (hl.1 hmtt.1.2) (hr'.1 hmtt.2); rwa [Mk.meet_self] at h1
          · simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
            refine ⟨(fun ht => by rw [ht] at ha; cases ha), fun o s hc => ?_⟩
            rw [evalDagGate_eq x0 d i, hmta.1] at hc; simp only [Bool.false_eq_true, ite_false] at hc
            rw [evalDagGate_eq xw d i, hmta.1]; simp only [Bool.false_eq_true, ite_false]
            rcases hmta.2 with ⟨hu, _⟩ | ⟨_, hv⟩
            · rw [hu, Mk.meet_top_left] at hc; rw [hr'.2 o s hc]
              rcases hl.1 hu with h | h | h
              · cases h
              · rw [h, Mk.meet_top_left]
              · rw [← h, Mk.meet_self]
            · rw [hv, Mk.meet_top_right] at hc; rw [hl.2 o s hc]
              rcases hr'.1 hv with h | h | h
              · cases h
              · rw [h, Mk.meet_top_right]
              · rw [← h, Mk.meet_self]
          · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
            refine ⟨(fun ht => by rw [ht] at ha; cases ha), fun o s hc => ?_⟩
            rw [evalDagGate_eq x0 d i, hmaa.1.1.1] at hc; simp only [Bool.false_eq_true, ite_false] at hc
            rw [hmaa.2, Mk.meet_self] at hc
            rw [evalDagGate_eq xw d i, hmaa.1.1.1]; simp only [Bool.false_eq_true, ite_false]
            rw [hl.2 o s (hmaa.2.trans hc), hr'.2 o s hc, Mk.meet_self]
    obtain ⟨o, fo, ho⟩ := hpr.out_gate
    have hot : evalDagGate x0 d o.val o.isLt = .top := by
      have ht := hpr.eval_top; unfold evalDag at ht; rw [ho] at ht; exact (Mk.invPBool_eq_top_iff fo _).mp ht
    unfold evalDag; rw [ho]; simp only [evalDagRef]
    rcases (hgate o.val o.isLt).1 hot with h | h | h
    · cases h
    · rw [h, Mk.invPBool_top]; exact Or.inr (Or.inl rfl)
    · rw [← h, Mk.invPBool_neut]; exact Mk.le_refl _
  -- Helper 4: Unobstructed reduction propagation `Mk.le (r.applyMk (evalDag (embed (padNeut p x)) d)) (evalDag (embed (padNeut p (r.applyWord x))) d)`!
  have hprop : ∀ (x : Word k n) (r : ElemRed k),
      (∀ i : Fin d.size, d.isJoin i = true →
        redObstructs r
          (evalDagRef (embed (padNeut p x)) d (Nat.le_of_lt i.isLt) (d.lhs i))
          (evalDagRef (embed (padNeut p x)) d (Nat.le_of_lt i.isLt) (d.rhs i)) = false) →
      Mk.le (r.applyMk (evalDag (embed (padNeut p x)) d))
            (evalDag (embed (padNeut p (r.applyWord x))) d) := by
    intro x r hno
    let x1 := embed (padNeut p x)
    let x2 := embed (padNeut p (r.applyWord x))
    have hx_eq : ∀ v : Fin (n + p), x2 v = r.applyMk (x1 v) := fun v => by
      simp only [x1, x2, embed, padNeut]
      by_cases hv : v.val < n
      · simp only [hv, dite_true]; exact r.applyMk_embedAtom (x ⟨v.val, hv⟩)
      · simp only [hv, dite_false, embedAtom]; cases r <;> rfl
    have hgate : ∀ (m : Nat) (hm : m < d.size),
        Mk.le (r.applyMk (evalDagGate x1 d m hm)) (evalDagGate x2 d m hm) := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ih =>
          intro hm
          have href : ∀ (ref : DagRef (n + p) m),
              Mk.le (r.applyMk (evalDagRef x1 d (Nat.le_of_lt hm) ref)) (evalDagRef x2 d (Nat.le_of_lt hm) ref) := fun ref => by
            cases ref with
            | inp v f => simp only [evalDagRef]; rw [r.applyMk_invPBool, hx_eq]; exact Mk.le_refl _
            | gate u f =>
                simp only [evalDagRef]; rw [r.applyMk_invPBool]
                exact Mk.le_invPBool f (ih u.val u.isLt (Nat.lt_trans u.isLt hm))
          let i : Fin d.size := ⟨m, hm⟩
          rw [evalDagGate_eq x1 d i, evalDagGate_eq x2 d i]
          cases hji : d.isJoin i with
          | false =>
              simp only [Bool.false_eq_true, ite_false]
              exact Mk.le_trans (r.applyMk_meet_le _ _) (Mk.le_meet (href (d.lhs i)) (href (d.rhs i)))
          | true =>
              simp only [ite_true]
              exact Mk.le_trans (r.applyMk_join_le_of_not_obstruct _ _ (hno i hji))
                (Mk.le_join (href (d.lhs i)) (href (d.rhs i)))
    unfold evalDag
    cases d.out with
    | inp v f =>
        simp only [evalDagRef]; rw [r.applyMk_invPBool]
        change Mk.le (Mk.invPBool f (r.applyMk (x1 v))) (Mk.invPBool f (x2 v))
        rw [hx_eq]; exact Mk.le_refl _
    | gate u f => simp only [evalDagRef]; rw [r.applyMk_invPBool]; exact Mk.le_invPBool f (hgate u.val u.isLt)
  -- Main proof by strong induction on `r = (occOrbits x).length`!
  have hmain : ∀ (r : Nat) (x : Word k n), (occOrbits x).length = r →
      evalDag (embed (padNeut p x)) d =
        if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot := by
    intro r; induction r using Nat.strongRecOn with
    | ind r ih =>
        intro x hr_eq
        by_cases hle : r ≤ g.blocks
        · -- Base case `r ≤ b`: injectively relabel occupied orbits of `x` into `Fin g.blocks`!
          let os := occOrbits x
          have hnd_os := occOrbits_nodup x
          let inOs (o : Fin k) : Bool := os.any (fun u => u.val == o.val)
          have hinOs_iff : ∀ o : Fin k, inOs o = true ↔ o ∈ os := fun o => by
            dsimp only [inOs]
            rw [List.any_eq_true]
            exact ⟨fun ⟨u, hu, he⟩ => (Fin.ext (beq_iff_eq.mp he)) ▸ hu, fun ho => ⟨o, ho, beq_iff_eq.mpr rfl⟩⟩
          let rest : List (Fin k) := (List.finRange k).filter (fun o => !inOs o)
          have hnd_rest : rest.Nodup := (List.nodup_finRange k).filter _
          have hdisj_or : ∀ o, o ∈ os → o ∉ rest := fun o ho hr' => by
            have h1 := (List.mem_filter.mp hr').2
            have h2 : inOs o = true := (hinOs_iff o).mpr ho
            rw [h2] at h1; cases h1
          have hlen_or : (os ++ rest).length = k := by
            rw [List.length_append]
            have h1 : rest.length = (List.finRange k).countP (fun o => !inOs o) := length_filter_eq_countP _ _
            have h2 := countP_add_not (fun o : Fin k => inOs o) (List.finRange k)
            have h3 : (List.finRange k).countP (fun o => inOs o) = os.length := by
              rw [← length_filter_eq_countP]
              have hsub1 : ∀ o ∈ os, o ∈ (List.finRange k).filter (fun o => inOs o) := fun o ho =>
                List.mem_filter.mpr ⟨List.mem_finRange o, (hinOs_iff o).mpr ho⟩
              have hsub2 : ∀ o ∈ (List.finRange k).filter (fun o => inOs o), o ∈ os := fun o ho =>
                (hinOs_iff o).mp (List.mem_filter.mp ho).2
              exact Nat.le_antisymm (nodup_length_le_of_subset ((List.nodup_finRange k).filter _) hsub2)
                (nodup_length_le_of_subset hnd_os hsub1)
            rw [List.length_finRange] at h2; omega
          have hnd_all : (os ++ rest).Nodup :=
            List.nodup_append.mpr ⟨hnd_os, hnd_rest, fun a ha b hb heq => hdisj_or a ha (heq ▸ hb)⟩
          have hbk : g.blocks ≤ k := nonfixed_block_count_le g
          let φ : Fin g.blocks → Fin k := fun j => (os ++ rest)[j.val]'(by have := j.isLt; rw [hlen_or]; omega)
          have hφ_inj : ∀ a b : Fin g.blocks, φ a = φ b → a = b := fun a b h => by
            dsimp only [φ] at h
            have hnodup_inj : ∀ {α : Type} {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
                l[i]'hi = l[j]'hj → i = j := by
              intro α l; induction l with
              | nil => intro _ i _ hi; exact absurd hi (Nat.not_lt_zero _)
              | cons y ys ihl =>
                  intro hnd i j hi hj heq
                  rcases List.nodup_cons.mp hnd with ⟨hynot, hysnd⟩
                  cases i with
                  | zero =>
                      cases j with
                      | zero => rfl
                      | succ j' =>
                          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
                          exact absurd (heq ▸ List.getElem_mem _) hynot
                  | succ i' =>
                      cases j with
                      | zero =>
                          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
                          exact absurd (heq.symm ▸ List.getElem_mem _) hynot
                      | succ j' =>
                          simp only [List.getElem_cons_succ] at heq
                          exact congrArg Nat.succ (ihl hysnd _ _ heq)
            exact Fin.ext (hnodup_inj hnd_all _ _ h)
          -- Construct `xB : Word g.blocks n` such that `relabelWord φ xB = x`!
          let findIdx (o : Fin k) : Fin g.blocks :=
            match (List.finRange g.blocks).find? (fun j => decide (φ j = o)) with
            | some j => j
            | none => ⟨0, g.hblocks_pos⟩
          have hφ_find : ∀ o ∈ os, φ (findIdx o) = o := fun o ho => by
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ho
            have hidx_b : idx < g.blocks := by dsimp [os] at hidx; omega
            have hφ_idx : φ ⟨idx, hidx_b⟩ = o := by dsimp [φ]; rw [List.getElem_append_left hidx, hget]
            dsimp only [findIdx]
            cases hf : (List.finRange g.blocks).find? (fun j => decide (φ j = o)) with
            | some j =>
                have hfind_p : ∀ {α : Type} (p : α → Bool) (l : List α) (a : α), l.find? p = some a → p a = true := by
                  intro α p l; induction l with
                  | nil => intro _ h; cases h
                  | cons y ys ihl =>
                      intro a h; simp only [List.find?_cons] at h
                      cases hpy : p y with
                      | true => simp [hpy] at h; subst h; exact hpy
                      | false => simp [hpy] at h; exact ihl a h
                exact decide_eq_true_iff.mp (hfind_p (fun j => decide (φ j = o)) (List.finRange g.blocks) j hf)
            | none =>
                exfalso; have := List.find?_eq_none.mp hf ⟨idx, hidx_b⟩ (List.mem_finRange _)
                simp [hφ_idx] at this
          let xB : Word g.blocks n := fun v =>
            match x v with
            | none => none
            | some (o, s) => some (findIdx o, s)
          have hrel_x : relabelWord φ xB = x := by
            funext v; dsimp only [relabelWord, xB]
            cases hxv : x v with
            | none => rfl
            | some ob =>
                simp only [relabelAtom]
                rw [hφ_find ob.1 ((mem_occOrbits_iff x ob.1).mpr ⟨v, ob.2, hxv⟩)]
          have hemb_x : ∀ v : Fin (n + p), embed (padNeut p x) v = relabelMk φ (embed (padNeut p xB) v) := fun v => by
            simp only [embed, padNeut]
            by_cases hv : v.val < n
            · simp only [hv, dite_true]; rw [← hrel_x]; dsimp [relabelWord]
              cases xB ⟨v.val, hv⟩ <;> rfl
            · simp [hv, embedAtom, relabelMk]
          have hev_eq : evalDag (embed (padNeut p x)) d = relabelMk φ (evalDag (embed (padNeut p xB)) d) := by
            have hfun : embed (padNeut p x) = fun v => relabelMk φ (embed (padNeut p xB) v) := funext hemb_x
            rw [hfun]; exact evalDag_relabelMk φ hφ_inj d _
          rw [hev_eq, hmin xB]
          have hdis_iff : g.disjointSupport x ↔ g.toMinRank.disjointSupport xB := by
            constructor
            · intro hd j hj
              have h1 := hd j (by rw [hinB_min]; exact hj)
              dsimp [xB]; rw [h1]
            · intro hd j hj
              have h1 := hd j (by rw [← hinB_min]; exact hj)
              rw [← hrel_x]; dsimp [relabelWord]; rw [h1]; rfl
          have hcell_iff : cellOfWord x = some g ↔ cellOfWord xB = some g.toMinRank := by
            rw [word_matches_unique_cell x g, word_matches_unique_cell xB g.toMinRank]
            constructor
            · intro ⟨h1, h2⟩
              refine ⟨fun i => ?_, fun i j o1 o2 s1 s2 o3 o4 s3 s4 hi hj hri hrj => ?_⟩
              · have := h1 i; rw [← hrel_x] at this; dsimp [relabelWord] at this
                cases hxi : xB i with
                | none =>
                    cases hgi : g.rep i with
                    | none => simp [Cell.toMinRank, g.toMinRankRep_none i hgi]
                    | some ob => rw [hxi, hgi] at this; simp [relabelAtom] at this
                | some ox =>
                    cases hgi : g.rep i with
                    | none => rw [hxi, hgi] at this; simp [relabelAtom] at this
                    | some ob => simp [Cell.toMinRank, g.toMinRankRep_some i ob.1 ob.2 hgi]
              · have hxi : x i = some (φ o1, s1) := by rw [← hrel_x]; dsimp [relabelWord]; rw [hi]; rfl
                have hxj : x j = some (φ o2, s2) := by rw [← hrel_x]; dsimp [relabelWord]; rw [hj]; rfl
                have hgi : g.rep i = some (liftF o3, s3) := by
                  cases hg' : g.rep i with
                  | none => simp [Cell.toMinRank, g.toMinRankRep_none i hg'] at hri
                  | some ob =>
                      rcases ob with ⟨o', s'⟩
                      simp only [Cell.toMinRank, g.toMinRankRep_some i o' s' hg'] at hri
                      injection hri with hp'; injection hp' with h1' h2'; subst h2'
                      have : o' = liftF o3 := Fin.ext (by dsimp [liftF]; rw [← h1'])
                      subst this; rfl
                have hgj : g.rep j = some (liftF o4, s4) := by
                  cases hg' : g.rep j with
                  | none => simp [Cell.toMinRank, g.toMinRankRep_none j hg'] at hrj
                  | some ob =>
                      rcases ob with ⟨o', s'⟩
                      simp only [Cell.toMinRank, g.toMinRankRep_some j o' s' hg'] at hrj
                      injection hrj with hp'; injection hp' with h1' h2'; subst h2'
                      have : o' = liftF o4 := Fin.ext (by dsimp [liftF]; rw [← h1'])
                      subst this; rfl
                have hp := h2 i j (φ o1) (φ o2) s1 s2 (liftF o3) (liftF o4) s3 s4 hxi hxj hgi hgj
                exact ⟨⟨fun h => hlift_inj _ _ (hp.1.mp (congrArg φ h)), fun h => hφ_inj _ _ (hp.1.mpr (congrArg liftF h))⟩,
                       fun h => hp.2 (congrArg φ h)⟩
            · intro ⟨h1, h2⟩
              refine ⟨fun i => ?_, fun i j o1 o2 s1 s2 o3 o4 s3 s4 hi hj hri hrj => ?_⟩
              · have := h1 i; rw [← hrel_x]; dsimp [relabelWord]
                cases hxi : xB i with
                | none =>
                    cases hgi : g.rep i with
                    | none => simp [relabelAtom]
                    | some ob => rw [hxi] at this; simp [Cell.toMinRank, g.toMinRankRep_some i ob.1 ob.2 hgi] at this
                | some ox =>
                    cases hgi : g.rep i with
                    | none => rw [hxi] at this; simp [Cell.toMinRank, g.toMinRankRep_none i hgi] at this
                    | some ob => simp [relabelAtom]
              · have hxi : ∃ o1', xB i = some (o1', s1) ∧ φ o1' = o1 := by
                  rw [← hrel_x] at hi; dsimp [relabelWord] at hi
                  cases h' : xB i with | none => rw [h'] at hi; cases hi | some ob => rw [h'] at hi; injection hi with hp'; injection hp' with h1' h2'; subst h2'; exact ⟨ob.1, rfl, h1'⟩
                have hxj : ∃ o2', xB j = some (o2', s2) ∧ φ o2' = o2 := by
                  rw [← hrel_x] at hj; dsimp [relabelWord] at hj
                  cases h' : xB j with | none => rw [h'] at hj; cases hj | some ob => rw [h'] at hj; injection hj with hp'; injection hp' with h1' h2'; subst h2'; exact ⟨ob.1, rfl, h1'⟩
                obtain ⟨o1', hbi, hφ1⟩ := hxi; obtain ⟨o2', hbj, hφ2⟩ := hxj
                have hmi : g.toMinRank.rep i = some (⟨o3.val, rgsCheckAux_orbit_lt g.rep (List.finRange n) 0 g.blocks g.hrgs i (List.mem_finRange i) o3 s3 hri⟩, s3) := g.toMinRankRep_some i o3 s3 hri
                have hmj : g.toMinRank.rep j = some (⟨o4.val, rgsCheckAux_orbit_lt g.rep (List.finRange n) 0 g.blocks g.hrgs j (List.mem_finRange j) o4 s4 hrj⟩, s4) := g.toMinRankRep_some j o4 s4 hrj
                have hp := h2 i j o1' o2' s1 s2 _ _ s3 s4 hbi hbj hmi hmj
                subst hφ1; subst hφ2
                exact ⟨⟨fun h => Fin.ext (by have := congrArg Fin.val (hp.1.mp (hφ_inj _ _ h)); exact this),
                        fun h => congrArg φ (hp.1.mpr (Fin.ext (by have := congrArg Fin.val h; exact this)))⟩,
                       fun h => hp.2 (hφ_inj _ _ h)⟩
          by_cases hc : cellOfWord xB = some g.toMinRank
          · simp [hc, hcell_iff.mpr hc, relabelMk]
          · by_cases hd : g.toMinRank.disjointSupport xB
            · simp [hc, hd, mt hcell_iff.mp hc, hdis_iff.mpr hd, relabelMk]
            · simp [hc, hd, mt hcell_iff.mp hc, mt hdis_iff.mp hd, relabelMk]
        · -- Inductive step `r > b`!
          have hgt : g.blocks < r := by omega
          have hnm : cellOfWord x ≠ some g := by
            intro hc
            have hsc := (sameCell_iff_normVal g x).mp ((word_matches_unique_cell x g).mp hc)
            -- Any word matching `g` has all occupied orbits in `{x (repCoord b) | b : Fin g.blocks}`, so `≤ g.blocks` orbits!
            let img := (List.finRange g.blocks).filterMap (fun b => (x (g.repCoord b)).map Prod.fst)
            have hsub : ∀ o ∈ occOrbits x, o ∈ img := fun o ho => by
              obtain ⟨v, s, hxv⟩ := (mem_occOrbits_iff x o).mp ho
              have hnb : g.inB v = false := by cases hb' : g.inB v; rfl; rw [hsc.1 v hb'] at hxv; cases hxv
              obtain ⟨q, hq⟩ := exists_block_of_inB_false g hnb
              have hcls := hsc.2.1 q v (List.mem_filter.mpr ⟨List.mem_finRange v, hq⟩)
              dsimp only [normVal, embed] at hcls; rw [hxv] at hcls
              cases hxq : x (g.repCoord q) with
              | none => simp [hxq, embedAtom, Mk.invPBool_atom] at hcls
              | some obq =>
                  simp only [hxq, embedAtom, Mk.invPBool_atom] at hcls
                  injection hcls with ho_eq _; subst ho_eq
                  exact List.mem_filterMap.mpr ⟨q, List.mem_finRange q, by simp [hxq]⟩
            have hle1 := nodup_length_le_of_subset (occOrbits_nodup x) hsub
            have hle2 : img.length ≤ g.blocks := by
              have hfm_le : ∀ {α β : Type} (l : List α) (f : α → Option β), (l.filterMap f).length ≤ l.length := fun l f => by
                induction l with | nil => simp | cons a tl ih' => simp only [List.filterMap_cons]; cases f a <;> simp <;> omega
              have := hfm_le (List.finRange g.blocks) (fun b => (x (g.repCoord b)).map Prod.fst); rw [List.length_finRange] at this; exact this
            omega
          let reds := allElemReds (occOrbits x)
          have hreds_len : reds.length = r * r := by dsimp [reds]; rw [allElemReds_length, hr_eq]
          have hrr : (g.blocks + 1) * (g.blocks + 1) ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
          have hsq_ge : 9 ≤ (g.blocks + 1) * (g.blocks + 1) :=
            Nat.mul_le_mul (show 3 ≤ g.blocks + 1 by omega) (show 3 ≤ g.blocks + 1 by omega)
          -- Total reductions in `reds` obstructed by SOME join gate is `≤ countJoins d`!
          let isObs (red : ElemRed k) : Bool :=
            (List.finRange d.size).any (fun i =>
              d.isJoin i && redObstructs red
                (evalDagRef (embed (padNeut p x)) d (Nat.le_of_lt i.isLt) (d.lhs i))
                (evalDagRef (embed (padNeut p x)) d (Nat.le_of_lt i.isLt) (d.rhs i)))
          have hobs_le : reds.countP isObs ≤ countJoins d := by
            rw [countP_eq_sumNat]
            have h1 : sumNat (fun red => if isObs red then 1 else 0) reds ≤
                sumNat (fun red => sumNat (fun i : Fin d.size =>
                  if d.isJoin i && redObstructs red
                      (evalDagRef (embed (padNeut p x)) d (Nat.le_of_lt i.isLt) (d.lhs i))
                      (evalDagRef (embed (padNeut p x)) d (Nat.le_of_lt i.isLt) (d.rhs i))
                  then 1 else 0) (List.finRange d.size)) reds := by
              apply sumNat_le; intro red _
              by_cases ho : isObs red = true
              · simp only [ho, ite_true]
                obtain ⟨i, hi, hfi⟩ := List.any_eq_true.mp ho
                have hle' := sumNat_le (fun j : Fin d.size => if j = i then 1 else 0)
                  (fun j => if d.isJoin j && redObstructs red
                      (evalDagRef (embed (padNeut p x)) d (Nat.le_of_lt j.isLt) (d.lhs j))
                      (evalDagRef (embed (padNeut p x)) d (Nat.le_of_lt j.isLt) (d.rhs j)) then 1 else 0)
                  (List.finRange d.size) (fun j _ => by by_cases hj : j = i; subst hj; simp [hfi]; simp [hj])
                rw [sumNat_ite_eq_of_mem i 1 _ (List.nodup_finRange _) hi] at hle'; exact hle'
              · simp [ho]
            have h2 := sumNat_swap (fun red (i : Fin d.size) =>
              if d.isJoin i && redObstructs red
                  (evalDagRef (embed (padNeut p x)) d (Nat.le_of_lt i.isLt) (d.lhs i))
                  (evalDagRef (embed (padNeut p x)) d (Nat.le_of_lt i.isLt) (d.rhs i))
              then 1 else 0) reds (List.finRange d.size)
            have h3 : sumNat (fun i : Fin d.size => sumNat (fun red =>
                  if d.isJoin i && redObstructs red
                      (evalDagRef (embed (padNeut p x)) d (Nat.le_of_lt i.isLt) (d.lhs i))
                      (evalDagRef (embed (padNeut p x)) d (Nat.le_of_lt i.isLt) (d.rhs i))
                  then 1 else 0) reds) (List.finRange d.size) ≤ countJoins d := by
              unfold countJoins; rw [countP_eq_sumNat]
              apply sumNat_le; intro i _
              cases hji : d.isJoin i with
              | false => simp [sumNat_const]
              | true =>
                  simp only [Bool.true_and, ite_true, ← countP_eq_sumNat]
                  exact lemma_G1_obstruct_le_one (occOrbits x) (occOrbits_nodup x) _ _
            omega
          by_cases hdis : g.disjointSupport x
          · simp only [hnm, hdis, ite_false, ite_true]
            have hge := hdisj_ge_neut x hdis
            rcases hge with h | htop | heq
            · cases h
            · exfalso
              have hex_good : ∃ red ∈ reds, isObs red = false := by
                have h2 := countP_add_not isObs reds
                rw [hreds_len] at h2
                have hpos : 0 < reds.countP (fun red => !(isObs red)) := by omega
                obtain ⟨red, hrm, hrf⟩ := (countP_pos_iff_exists _ _).mp hpos
                exact ⟨red, hrm, by cases h : isObs red; rfl; simp [h] at hrf⟩
              obtain ⟨red, hrm, hno⟩ := hex_good
              have hno_all : ∀ i : Fin d.size, d.isJoin i = true →
                  redObstructs red (evalDagRef (embed (padNeut p x)) d (Nat.le_of_lt i.isLt) (d.lhs i))
                    (evalDagRef (embed (padNeut p x)) d (Nat.le_of_lt i.isLt) (d.rhs i)) = false := by
                intro i hji
                cases h : redObstructs red _ _ with
                | false => rfl
                | true =>
                    exfalso
                    have htrue : isObs red = true := List.any_eq_true.mpr ⟨i, List.mem_finRange i, by rw [hji, h]; rfl⟩
                    rw [htrue] at hno; cases hno
              have hle_pr := hprop x red hno_all
              rw [htop] at hle_pr
              have hlt_r : (occOrbits (red.applyWord x)).length < r := by rw [← hr_eq]; exact occOrbits_applyWord_lt x hrm
              have hdis_red : g.disjointSupport (red.applyWord x) := fun j hjb => by
                dsimp [ElemRed.applyWord]; rw [hdis j hjb]; cases red <;> rfl
              have hnm_red : cellOfWord (red.applyWord x) ≠ some g := fun hc => by
                have hsc := (sameCell_iff_normVal g _).mp ((word_matches_unique_cell _ g).mp hc)
                have hnf0 := hsc.2.2.1 ⟨0, g.hblocks_pos⟩
                simp [embed, hdis_red (g.repCoord ⟨0, g.hblocks_pos⟩) (g.repCoord_inB_false _), embedAtom, Mk.isNonFixed] at hnf0
              have hev_red := ih (occOrbits (red.applyWord x)).length hlt_r (red.applyWord x) rfl
              simp only [hnm_red, hdis_red, ite_false, ite_true] at hev_red
              rw [hev_red] at hle_pr
              cases red <;> simp [ElemRed.applyMk, eraseMkMap, mergeMkMap, Mk.le] at hle_pr
            · exact heq.symm
          · simp only [hnm, hdis, ite_false]
            let isBad (red : ElemRed k) : Bool :=
              decide (cellOfWord (red.applyWord x) = some g ∨ g.disjointSupport (red.applyWord x))
            have hbad_le : reds.countP isBad ≤ 1 := lemma_G2_nonbot_red_le_one g hb x (by omega) hdis
            have hex_good : ∃ red ∈ reds, isObs red = false ∧ isBad red = false := by
              have h1 := countP_add_not (fun red => isObs red || isBad red) reds
              rw [hreds_len] at h1
              have hor_le : reds.countP (fun red => isObs red || isBad red) ≤ reds.countP isObs + reds.countP isBad := by
                simp only [countP_eq_sumNat, ← sumNat_add]
                apply sumNat_le; intro red _
                cases isObs red <;> cases isBad red <;> simp
              have hpos : 0 < reds.countP (fun red => !(isObs red || isBad red)) := by omega
              obtain ⟨red, hrm, hrf⟩ := (countP_pos_iff_exists _ _).mp hpos
              simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hrf
              exact ⟨red, hrm, hrf.1, hrf.2⟩
            obtain ⟨red, hrm, hno, hnbad⟩ := hex_good
            have hno_all : ∀ i : Fin d.size, d.isJoin i = true →
                redObstructs red (evalDagRef (embed (padNeut p x)) d (Nat.le_of_lt i.isLt) (d.lhs i))
                  (evalDagRef (embed (padNeut p x)) d (Nat.le_of_lt i.isLt) (d.rhs i)) = false := by
              intro i hji
              cases h : redObstructs red _ _ with
              | false => rfl
              | true =>
                  exfalso
                  have htrue : isObs red = true := List.any_eq_true.mpr ⟨i, List.mem_finRange i, by rw [hji, h]; rfl⟩
                  rw [htrue] at hno; cases hno
            have hle_pr := hprop x red hno_all
            have hlt_r : (occOrbits (red.applyWord x)).length < r := by rw [← hr_eq]; exact occOrbits_applyWord_lt x hrm
            have hev_red := ih (occOrbits (red.applyWord x)).length hlt_r (red.applyWord x) rfl
            simp only [isBad, decide_eq_false_iff_not, not_or] at hnbad
            simp only [hnbad.1, hnbad.2, ite_false] at hev_red
            rw [hev_red] at hle_pr
            exact (red.applyMk_bot_iff _).mp (Mk.le_bot_iff.mp hle_pr)
  intro x; exact hmain (occOrbits x).length x rfl

/-- Exact equality `exactLeafPDagSize g.toMinRank = exactLeafPDagSize g` across ALL signatures. -/
theorem exactLeafPDagSize_toMinRank {k n : Nat} (g : Cell k n) :
    exactLeafPDagSize g.toMinRank = exactLeafPDagSize g := by
  unfold exactLeafPDagSize exactLeafPB1Size exactLeafPB2H0Size
  have hb : g.toMinRank.blocks = g.blocks := rfl
  have hm : g.toMinRank.mLen = g.mLen := by
    unfold Cell.mLen Cell.suppList Cell.inB
    have heq : (List.finRange n).filter (fun i => !(g.toMinRank.rep i).isNone) =
        (List.finRange n).filter (fun i => !(g.rep i).isNone) := by
      apply filter_congr_mem; intro i _
      cases h : g.rep i with
      | none => simp [Cell.toMinRank, g.toMinRankRep_none i h]
      | some ob => simp [Cell.toMinRank, g.toMinRankRep_some i ob.1 ob.2 h]
    rw [heq]
  have hh : g.toMinRank.hLen = g.hLen := by
    have := g.hLen_add_mLen; have := g.toMinRank.hLen_add_mLen; omega
  simp only [hb, hm, hh]

/-- **Automatic Target-Pruning from Unrestricted Size Optimality (R2-01 / R2-02)**:
    Every size-optimal constant-free exact guard DAG (`d.size = exactUnrestrictedDagSize g`)
    is automatically target-pruned at `embed g.rep` (and in particular every gate is reachable
    from the output). -/
theorem isTargetPruned_of_optimal_unrestricted {k n : Nat} (g : Cell k n) (d : Dag n)
    (hd : IsExactGuardDag g d) (hopt : d.size = exactUnrestrictedDagSize g) :
    IsTargetPruned (embed g.rep) d := by
  have hx0 : ∀ v : Fin n, Mk.isCarrierAtom (embed g.rep v) := fun v => embedAtom_isCarrierAtom _
  have htop : evalDag (embed g.rep) d = .top := by rw [hd g.rep, cellOfRepresentative g]; simp
  apply isTargetPruned_of_not_not hx0 htop
  intro hnot
  have hpad : padNeut 0 g.rep = g.rep := padNeut_zero_eq g.rep
  have hnot0 : ¬ IsTargetPruned (embed (padNeut 0 g.rep)) d := by rwa [hpad]
  obtain ⟨d', hlt, _, hpr'⟩ := prune_exact_guard_pin_strict_of_not_pruned (p := 0) g d
    ((isExactGuardDagPin_zero_iff g d).mpr hd) hnot0
  have hlo := theorem_I_lower_pruned g d' hpr'
  omega

/-- **Automatic Target-Pruning from `leaf-P` Size Optimality (R2-01 / R2-02)**:
    Every size-optimal constant-free `IsLeafP` exact guard DAG (`d.size = exactLeafPDagSize g`)
    is automatically target-pruned at `embed g.rep`. -/
theorem isTargetPruned_of_optimal_leafP {k n : Nat} (g : Cell k n) (d : Dag n)
    (hd : IsExactGuardDag g d) (hlp : d.IsLeafP) (hopt : d.size = exactLeafPDagSize g) :
    IsTargetPruned (embed g.rep) d := by
  have hx0 : ∀ v : Fin n, Mk.isCarrierAtom (embed g.rep v) := fun v => embedAtom_isCarrierAtom _
  have htop : evalDag (embed g.rep) d = .top := by rw [hd g.rep, cellOfRepresentative g]; simp
  apply isTargetPruned_of_not_not hx0 htop
  intro hnot
  have hpad : padNeut 0 g.rep = g.rep := padNeut_zero_eq g.rep
  have hnot0 : ¬ IsTargetPruned (embed (padNeut 0 g.rep)) d := by rwa [hpad]
  obtain ⟨d', hlt, hlp', hpr'⟩ := prune_exact_guard_pin_strict_of_not_pruned (p := 0) g d
    ((isExactGuardDagPin_zero_iff g d).mpr hd) hnot0
  have hlo := theorem_J_complete_lower_pruned g d' hpr' (hlp' hlp)
  omega

/-- **Theorem G Corollary 1 (Every Optimal `leaf-P` Circuit in the Formerly Open Windows
    is Automatically Target-Pruned and Rank-Universal, R2-01)**:
    For every `g : Cell k n` in any of the three formerly open windows (`(b = 2, h ≥ 1)` or `b ≥ 3`),
    every rank-`b` optimal `IsLeafP` exact guard `d : Dag n` (`d.size = exactLeafPDagSize g.toMinRank`)
    is automatically target-pruned, satisfies `countJoins d ≤ (b + 1)^2 - 2`, and is ITSELF an
    exact guard (and target-pruned) at every ambient rank `k ≥ b`! -/
theorem theorem_G_optimal_leafP_rank_universal {k n : Nat} (g : Cell k n) (d : Dag n)
    (hwin : (g.blocks = 2 ∧ 1 ≤ g.hLen) ∨ 3 ≤ g.blocks)
    (hmin : IsExactGuardDag g.toMinRank d)
    (hlp : d.IsLeafP)
    (hopt : d.size = exactLeafPDagSize g.toMinRank) :
    IsTargetPruned (embed g.rep) d ∧
    countJoins d ≤ (g.blocks + 1) * (g.blocks + 1) - 2 ∧
    IsExactGuardDag g d := by
  have hpr : IsTargetPruned (embed g.toMinRank.rep) d :=
    isTargetPruned_of_optimal_leafP g.toMinRank d hmin hlp hopt
  have hb2 : 2 ≤ g.blocks := by rcases hwin with ⟨h, _⟩ | h <;> omega
  have hpad_rep : padNeut 0 g.toMinRank.rep = g.toMinRank.rep := funext (fun i => by simp [padNeut])
  have hpr0 : IsTargetPruned (embed (padNeut 0 g.toMinRank.rep)) d := by rwa [hpad_rep]
  have hpr_pin : IsPrunedGuardPin g.toMinRank (p := 0) d :=
    ⟨hpr0, fun x hnm hnd => by
      have hx := hmin x; simp [hnm, hnd] at hx
      have hpad : padNeut 0 x = x := funext (fun i => by simp [padNeut])
      rw [hpad]; exact hx⟩
  obtain ⟨o, fo, ho⟩ := hpr0.out_gate
  have hex := leafP_excess_accounting g.toMinRank (p := 0) d hpr_pin hlp hb2 ho
  dsimp only at hex
  have hJ_dec := pruned_J_decomp g.toMinRank (p := 0) d hpr0
  -- By Lemma A (`a_i + d_i ≥ 2 c_i - 1`), `d_i ≤ δ_i + 1` for every block `i`, so `∑ d_i ≤ b + ∑ δ_i`!
  have hd_le_delta : sumNat (fun r => dIntDag g.toMinRank (p := 0) d r) (List.finRange g.toMinRank.blocks) ≤
      g.blocks + sumNat (fun r => aClsDag g.toMinRank (p := 0) d r + 2 * dIntDag g.toMinRank (p := 0) d r - 2 * g.toMinRank.blockSize r)
        (List.finRange g.toMinRank.blocks) := by
    have h1 := sumNat_le (fun r => dIntDag g.toMinRank (p := 0) d r)
      (fun r => 1 + (aClsDag g.toMinRank (p := 0) d r + 2 * dIntDag g.toMinRank (p := 0) d r - 2 * g.toMinRank.blockSize r))
      (List.finRange g.toMinRank.blocks) (fun r _ => by
        have hA := lemma_A_joint_signed_block_connectivity g.toMinRank (p := 0) d hpr_pin hlp r (Or.inl hb2)
        omega)
    rw [sumNat_add, sumNat_const, List.length_finRange, Nat.one_mul] at h1; exact h1
  have hcr_ge := lemma_I5_cross_joins_ge g.toMinRank (p := 0) d hpr_pin
  have hbb : g.blocks * (g.blocks - 1) + g.blocks = g.blocks * g.blocks := by
    calc g.blocks * (g.blocks - 1) + g.blocks = g.blocks * (g.blocks - 1) + g.blocks * 1 := by simp
      _ = g.blocks * ((g.blocks - 1) + 1) := (Nat.mul_add _ _ _).symm
      _ = g.blocks * g.blocks := by rw [Nat.sub_add_cancel (by omega)]
  have h2bb : 2 * g.blocks * g.blocks = 2 * (g.blocks * g.blocks) := Nat.mul_assoc 2 g.blocks g.blocks
  have hsq : (g.blocks + 1) * (g.blocks + 1) = g.blocks * g.blocks + 2 * g.blocks + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have hJ_le : countJoins d ≤ (g.blocks + 1) * (g.blocks + 1) - 2 := by
    have hgm : g.toMinRank.mLen = g.mLen := by
      unfold Cell.mLen Cell.suppList Cell.inB
      have heq : (List.finRange n).filter (fun i => !(g.toMinRank.rep i).isNone) =
          (List.finRange n).filter (fun i => !(g.rep i).isNone) := by
        apply filter_congr_mem; intro i _
        cases h : g.rep i with | none => simp [Cell.toMinRank, g.toMinRankRep_none i h] | some ob => simp [Cell.toMinRank, g.toMinRankRep_some i ob.1 ob.2 h]
      rw [heq]
    have hgh : g.toMinRank.hLen = g.hLen := by have := g.hLen_add_mLen; have := g.toMinRank.hLen_add_mLen; omega
    rw [exactLeafPDagSize_toMinRank] at hopt
    have hb_eq_min : g.toMinRank.blocks = g.blocks := rfl
    rcases hwin with ⟨hb_eq, hh1⟩ | hb3
    · have hneut := (lemma_I4_neutral_contrib g.toMinRank (p := 0) d hpr_pin (by omega)).1
      have hneut_sum : g.hLen + 1 ≤ aBDag g.toMinRank (p := 0) d + eBDag g.toMinRank (p := 0) d := by
        obtain ⟨hng1, hng2, _, _⟩ := neutral_graph_decomp g.toMinRank (p := 0) d hpr_pin
        have he_pos := eBDag_pos_of_hLen_pos g.toMinRank (p := 0) d hpr_pin (by omega)
        have h2r : 2 * neutralTreeComponentCount g.toMinRank (p := 0) d ≤ eBDag g.toMinRank (p := 0) d :=
          Nat.le_trans (Nat.mul_le_mul_right _ (show 2 ≤ 2 * g.toMinRank.blocks by omega)) hng2
        rw [hgh] at hng1; omega
      unfold exactLeafPDagSize at hopt; simp only [hb_eq, show g.hLen ≠ 0 by omega, ite_false, ite_true] at hopt
      have hmb := g.blocks_le_mLen
      rw [hgm] at hex; rw [hgh] at hneut
      rw [hopt] at hex
      generalize sumNat (fun r => dIntDag g.toMinRank (p := 0) d r) (List.finRange g.toMinRank.blocks) = sD at hJ_dec hd_le_delta
      generalize sumNat (fun r => aClsDag g.toMinRank (p := 0) d r + 2 * dIntDag g.toMinRank (p := 0) d r - 2 * g.toMinRank.blockSize r) (List.finRange g.toMinRank.blocks) = sDel at hex hd_le_delta
      generalize totalCrossJoins g.toMinRank (p := 0) d = sCr at hex hJ_dec hcr_ge
      generalize aBDag g.toMinRank (p := 0) d = sAB at hex hneut hneut_sum
      generalize eBDag g.toMinRank (p := 0) d = sEB at hex hJ_dec hneut hneut_sum
      generalize excessTopFanout (embed (padNeut 0 g.toMinRank.rep)) d o = sF at hex
      generalize countJoins d = sJ at hJ_dec ⊢
      have hcr2 : 2 ≤ sCr := by rw [hb_eq_min, hb_eq] at hcr_ge; exact hcr_ge
      have hhex2 : 2 * g.mLen + g.hLen + 7 + 1 =
          2 * 2 * 2 + 2 * (g.mLen - 2) + sDel + 2 * (sCr - 2 * (2 - 1)) + (sAB + 2 * sEB) + sF := by
        simpa [hb_eq_min, hb_eq] using hex
      rw [hb_eq] at hsq hd_le_delta ⊢; omega
    · by_cases hh0 : g.hLen = 0
      · unfold exactLeafPDagSize at hopt
        simp only [show g.blocks ≠ 1 by omega, show g.blocks ≠ 2 by omega, hh0, ite_false, ite_true] at hopt
        rw [hgm] at hex; rw [hopt] at hex
        have hmb := g.blocks_le_mLen
        have hsub : 2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) + 2 - (if g.blocks < g.mLen then 1 else 0) ≤
            2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) + 2 := Nat.sub_le _ _
        have hpos_b : 9 ≤ g.blocks * g.blocks := Nat.mul_le_mul hb3 hb3
        generalize sumNat (fun r => dIntDag g.toMinRank (p := 0) d r) (List.finRange g.toMinRank.blocks) = sD at hJ_dec hd_le_delta
        generalize sumNat (fun r => aClsDag g.toMinRank (p := 0) d r + 2 * dIntDag g.toMinRank (p := 0) d r - 2 * g.toMinRank.blockSize r) (List.finRange g.toMinRank.blocks) = sDel at hex hd_le_delta
        generalize totalCrossJoins g.toMinRank (p := 0) d = sCr at hex hJ_dec hcr_ge
        generalize aBDag g.toMinRank (p := 0) d = sAB at hex
        generalize eBDag g.toMinRank (p := 0) d = sEB at hex hJ_dec
        generalize excessTopFanout (embed (padNeut 0 g.toMinRank.rep)) d o = sF at hex
        generalize countJoins d = sJ at hJ_dec ⊢
        have hhex2 : 2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) + 2 - (if g.blocks < g.mLen then 1 else 0) + 1 =
            (2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks)) + sDel + 2 * (sCr - g.blocks * (g.blocks - 1)) + (sAB + 2 * sEB) + sF := hex
        have hcr_ge' : g.blocks * (g.blocks - 1) ≤ sCr := hcr_ge
        omega
      · have hh1 : 1 ≤ g.hLen := by omega
        have hneut := (lemma_I4_neutral_contrib g.toMinRank (p := 0) d hpr_pin (by omega)).1
        have hneut_sum : g.hLen + 1 ≤ aBDag g.toMinRank (p := 0) d + eBDag g.toMinRank (p := 0) d := by
          obtain ⟨hng1, hng2, _, _⟩ := neutral_graph_decomp g.toMinRank (p := 0) d hpr_pin
          have he_pos := eBDag_pos_of_hLen_pos g.toMinRank (p := 0) d hpr_pin (by omega)
          have h2r : 2 * neutralTreeComponentCount g.toMinRank (p := 0) d ≤ eBDag g.toMinRank (p := 0) d :=
            Nat.le_trans (Nat.mul_le_mul_right _ (show 2 ≤ 2 * g.toMinRank.blocks by omega)) hng2
          rw [hgh] at hng1; omega
        unfold exactLeafPDagSize at hopt
        simp only [show g.blocks ≠ 1 by omega, show g.blocks ≠ 2 by omega, hh0, ite_false] at hopt
        rw [hgm] at hex; rw [hgh] at hneut; rw [hopt] at hex
        have hmb := g.blocks_le_mLen
        have hpos_b : 9 ≤ g.blocks * g.blocks := Nat.mul_le_mul hb3 hb3
        generalize sumNat (fun r => dIntDag g.toMinRank (p := 0) d r) (List.finRange g.toMinRank.blocks) = sD at hJ_dec hd_le_delta
        generalize sumNat (fun r => aClsDag g.toMinRank (p := 0) d r + 2 * dIntDag g.toMinRank (p := 0) d r - 2 * g.toMinRank.blockSize r) (List.finRange g.toMinRank.blocks) = sDel at hex hd_le_delta
        generalize totalCrossJoins g.toMinRank (p := 0) d = sCr at hex hJ_dec hcr_ge
        generalize aBDag g.toMinRank (p := 0) d = sAB at hex hneut hneut_sum
        generalize eBDag g.toMinRank (p := 0) d = sEB at hex hJ_dec hneut hneut_sum
        generalize excessTopFanout (embed (padNeut 0 g.toMinRank.rep)) d o = sF at hex
        generalize countJoins d = sJ at hJ_dec ⊢
        have hhex2 : 2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) + g.hLen + 2 + 1 =
            (2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks)) + sDel + 2 * (sCr - g.blocks * (g.blocks - 1)) + (sAB + 2 * sEB) + sF := hex
        have hcr_ge' : g.blocks * (g.blocks - 1) ≤ sCr := hcr_ge
        omega
  have hguard : IsExactGuardDag g d := (isExactGuardDagPin_zero_iff g d).mp
    (theorem_G_rank_lift_of_join_count (p := 0) g d hb2 ((isExactGuardDagPin_zero_iff g.toMinRank d).mpr hmin)
      (by have hpad : padNeut 0 g.toMinRank.rep = g.toMinRank.rep := funext (fun i => by simp [padNeut]); rwa [hpad]) hJ_le)
  have hpr_g : IsTargetPruned (embed g.rep) d :=
    isTargetPruned_of_optimal_leafP g d hguard hlp (hopt.trans (exactLeafPDagSize_toMinRank g))
  exact ⟨hpr_g, hJ_le, hguard⟩

/-- **Theorem G Corollary 2 (Complete Ambient-Rank Independence for `leaf-P` across ALL Signatures)**:
    `S_DAG^{leaf-P}(k, g) = S_DAG^{leaf-P}(b, g)` for ALL `k ≥ b ≥ 1` and every `g : Cell k n`. -/
theorem theorem_G_leafP_rank_indep_all {k n : Nat} (g : Cell k n) (S : Nat) :
    (∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size ≤ S) ↔
    (∃ d : Dag n, IsExactGuardDag g.toMinRank d ∧ d.IsLeafP ∧ d.size ≤ S) := by
  obtain ⟨⟨d1, hd1, hlp1, hsz1⟩, hlo1⟩ := theorem_J_complete_exact_leafP g
  obtain ⟨⟨d2, hd2, hlp2, hsz2⟩, hlo2⟩ := theorem_J_complete_exact_leafP g.toMinRank
  have heq := exactLeafPDagSize_toMinRank g
  constructor
  · intro ⟨d, hd, hlp, hle⟩; have := hlo1 d hd hlp; exact ⟨d2, hd2, hlp2, by omega⟩
  · intro ⟨d, hd, hlp, hle⟩; have := hlo2 d hd hlp; exact ⟨d1, hd1, hlp1, by omega⟩

/-! ### 3. Theorem H: Simultaneous Optimal Unrestricted Size and Logarithmic Binary Depth -/

/-- Binary ceiling logarithm: smallest `d` with `n ≤ 2 ^ d` (`ceilLog2 0 = 0`, `ceilLog2 1 = 0`). -/
def ceilLog2 (n : Nat) : Nat :=
  if h : n ≤ 1 then 0 else 1 + ceilLog2 ((n + 1) / 2)
termination_by n
decreasing_by omega

theorem ceilLog2_zero : ceilLog2 0 = 0 := by unfold ceilLog2; simp
theorem ceilLog2_one : ceilLog2 1 = 0 := by unfold ceilLog2; simp

theorem ceilLog2_eq_succ {n : Nat} (h : 2 ≤ n) :
    ceilLog2 n = 1 + ceilLog2 ((n + 1) / 2) := by
  conv => lhs; unfold ceilLog2
  have hnot : ¬ n ≤ 1 := by omega
  simp [hnot]

theorem le_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases h1 : n ≤ 1
      · unfold ceilLog2; simp [h1]
      · rw [ceilLog2_eq_succ (by omega), Nat.pow_add, Nat.pow_one]
        have hsub := ih ((n + 1) / 2) (by omega)
        omega

theorem ceilLog2_le_of_le_pow {n d : Nat} (h : n ≤ 2 ^ d) : ceilLog2 n ≤ d := by
  induction d generalizing n with
  | zero =>
      simp only [Nat.pow_zero] at h
      unfold ceilLog2; simp [h]
  | succ d ih =>
      by_cases h1 : n ≤ 1
      · unfold ceilLog2; simp [h1]
      · rw [ceilLog2_eq_succ (by omega)]
        rw [Nat.pow_succ] at h
        have hsub : (n + 1) / 2 ≤ 2 ^ d := by omega
        have := ih hsub
        omega

theorem ceilLog2_mono {a b : Nat} (h : a ≤ b) : ceilLog2 a ≤ ceilLog2 b :=
  ceilLog2_le_of_le_pow (Nat.le_trans h (le_pow_ceilLog2 b))

theorem ceilLog2_pow_two (d : Nat) : ceilLog2 (2 ^ d) = d := by
  apply Nat.le_antisymm (ceilLog2_le_of_le_pow (Nat.le_refl _))
  induction d with
  | zero => simp
  | succ d ih =>
      have hge2 : 2 ≤ 2 ^ (d + 1) := by
        rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := d); omega
      rw [ceilLog2_eq_succ hge2]
      have hhalf : 2 ^ d ≤ (2 ^ (d + 1) + 1) / 2 := by rw [Nat.pow_succ]; omega
      have := ceilLog2_mono hhalf
      omega

theorem pow_ceilLog2_lt_two_mul {n : Nat} (hn : 1 ≤ n) : 2 ^ ceilLog2 n < 2 * n := by
  by_cases h1 : n = 1
  · subst h1; simp [ceilLog2_one]
  · have hc_pos : 1 ≤ ceilLog2 n := by
      rw [ceilLog2_eq_succ (by omega)]; omega
    have hlt : 2 ^ (ceilLog2 n - 1) < n := by
      by_cases hle : n ≤ 2 ^ (ceilLog2 n - 1)
      · exfalso; have := ceilLog2_le_of_le_pow hle; omega
      · omega
    have hpow : 2 ^ ceilLog2 n = 2 ^ (ceilLog2 n - 1) * 2 := by
      conv => lhs; rw [show ceilLog2 n = (ceilLog2 n - 1) + 1 by omega, Nat.pow_succ]
    omega

theorem ceilLog2_mul_pow_le {n c : Nat} : ceilLog2 (n * 2 ^ c) ≤ ceilLog2 n + c := by
  apply ceilLog2_le_of_le_pow
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_right (2 ^ c) (le_pow_ceilLog2 n)

/-- Binary depth of gate `m` in `d : Dag n` (inputs have depth `0`, each binary gate adds `1`). -/
def dagGateDepth {n : Nat} (d : Dag n) (m : Nat) (hm : m < d.size) : Nat :=
  let dl := match d.lhs ⟨m, hm⟩ with
    | .inp _ _ => 0
    | .gate j _ => dagGateDepth d j.val (Nat.lt_trans j.isLt hm)
  let dr := match d.rhs ⟨m, hm⟩ with
    | .inp _ _ => 0
    | .gate j _ => dagGateDepth d j.val (Nat.lt_trans j.isLt hm)
  1 + max dl dr
termination_by m

/-- Binary depth of `d : Dag n` (`0` for direct input wire; gate depth of output gate otherwise). -/
def dagDepth {n : Nat} (d : Dag n) : Nat :=
  match d.out with
  | .inp _ _ => 0
  | .gate j _ => dagGateDepth d j.val j.isLt

private def reachListGate {n : Nat} (d : Dag n) (m : Nat) (hm : m < d.size) : List (Fin d.size) :=
  let ll := match d.lhs ⟨m, hm⟩ with
    | .inp _ _ => []
    | .gate j _ => reachListGate d j.val (Nat.lt_trans j.isLt hm)
  let lr := match d.rhs ⟨m, hm⟩ with
    | .inp _ _ => []
    | .gate j _ => reachListGate d j.val (Nat.lt_trans j.isLt hm)
  ⟨m, hm⟩ :: (ll ++ lr)
termination_by m

private theorem reachListGate_self {n : Nat} (d : Dag n) (m : Nat) (hm : m < d.size) :
    (⟨m, hm⟩ : Fin d.size) ∈ reachListGate d m hm := by
  unfold reachListGate; exact List.Mem.head _

private theorem reachListGate_length_le {n : Nat} (d : Dag n) (m : Nat) (hm : m < d.size) :
    (reachListGate d m hm).length + 1 ≤ 2 ^ dagGateDepth d m hm := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      unfold reachListGate dagGateDepth
      dsimp only
      have hL : (match d.lhs ⟨m, hm⟩ with
          | .inp _ _ => ([] : List (Fin d.size))
          | .gate j _ => reachListGate d j.val (Nat.lt_trans j.isLt hm)).length + 1 ≤
          2 ^ (match d.lhs ⟨m, hm⟩ with
          | .inp _ _ => 0
          | .gate j _ => dagGateDepth d j.val (Nat.lt_trans j.isLt hm)) := by
        cases h : d.lhs ⟨m, hm⟩ with
        | inp _ _ => simp
        | gate j _ => exact ih j.val j.isLt (Nat.lt_trans j.isLt hm)
      have hR : (match d.rhs ⟨m, hm⟩ with
          | .inp _ _ => ([] : List (Fin d.size))
          | .gate j _ => reachListGate d j.val (Nat.lt_trans j.isLt hm)).length + 1 ≤
          2 ^ (match d.rhs ⟨m, hm⟩ with
          | .inp _ _ => 0
          | .gate j _ => dagGateDepth d j.val (Nat.lt_trans j.isLt hm)) := by
        cases h : d.rhs ⟨m, hm⟩ with
        | inp _ _ => simp
        | gate j _ => exact ih j.val j.isLt (Nat.lt_trans j.isLt hm)
      generalize hll : (match d.lhs ⟨m, hm⟩ with
        | .inp _ _ => ([] : List (Fin d.size))
        | .gate j _ => reachListGate d j.val (Nat.lt_trans j.isLt hm)) = ll at hL ⊢
      generalize hlr : (match d.rhs ⟨m, hm⟩ with
        | .inp _ _ => ([] : List (Fin d.size))
        | .gate j _ => reachListGate d j.val (Nat.lt_trans j.isLt hm)) = lr at hR ⊢
      generalize hdl : (match d.lhs ⟨m, hm⟩ with
        | .inp _ _ => 0
        | .gate j _ => dagGateDepth d j.val (Nat.lt_trans j.isLt hm)) = dl at hL ⊢
      generalize hdr : (match d.rhs ⟨m, hm⟩ with
        | .inp _ _ => 0
        | .gate j _ => dagGateDepth d j.val (Nat.lt_trans j.isLt hm)) = dr at hR ⊢
      have hml : 2 ^ dl ≤ 2 ^ max dl dr := Nat.pow_le_pow_right (by omega) (Nat.le_max_left dl dr)
      have hmr : 2 ^ dr ≤ 2 ^ max dl dr := Nat.pow_le_pow_right (by omega) (Nat.le_max_right dl dr)
      have hpow : 2 ^ (1 + max dl dr) = 2 ^ max dl dr + 2 ^ max dl dr := by
        rw [Nat.pow_add, Nat.pow_one, Nat.two_mul]
      rw [List.length_cons, List.length_append, hpow]
      omega

private theorem reachListGate_step {n : Nat} (d : Dag n) (m : Nat) (hm : m < d.size)
    (t : Fin d.size) (ht : t ∈ reachListGate d m hm)
    (i : Fin d.size) (hlt : i.val < t.val)
    (hchild : d.lhs t = .gate ⟨i.val, hlt⟩ false ∨ d.lhs t = .gate ⟨i.val, hlt⟩ true ∨
      d.rhs t = .gate ⟨i.val, hlt⟩ false ∨ d.rhs t = .gate ⟨i.val, hlt⟩ true) :
    i ∈ reachListGate d m hm := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      unfold reachListGate at ht ⊢
      rcases List.mem_cons.mp ht with rfl | hmem
      · apply List.Mem.tail
        rcases hchild with hl | hl | hr | hr
        · apply List.mem_append_left; rw [hl]; exact reachListGate_self d i.val i.isLt
        · apply List.mem_append_left; rw [hl]; exact reachListGate_self d i.val i.isLt
        · apply List.mem_append_right; rw [hr]; exact reachListGate_self d i.val i.isLt
        · apply List.mem_append_right; rw [hr]; exact reachListGate_self d i.val i.isLt
      · apply List.Mem.tail
        rcases List.mem_append.mp hmem with hml | hmr
        · apply List.mem_append_left
          cases hl : d.lhs ⟨m, hm⟩ with
          | inp _ _ => rw [hl] at hml; cases hml
          | gate j _ => rw [hl] at hml; exact ih j.val j.isLt (Nat.lt_trans j.isLt hm) hml
        · apply List.mem_append_right
          cases hr : d.rhs ⟨m, hm⟩ with
          | inp _ _ => rw [hr] at hmr; cases hmr
          | gate j _ => rw [hr] at hmr; exact ih j.val j.isLt (Nat.lt_trans j.isLt hm) hmr

/-- Information-theoretic fan-in-2 lower bound: every target-pruned exact guard DAG `d` satisfies
    `ceilLog2 (d.size + 1) ≤ dagDepth d`. -/
theorem ceilLog2_size_le_dagDepth {k n : Nat} (g : Cell k n) (d : Dag n)
    (hex : IsExactGuardDag g d) (hpr : IsTargetPruned (embed g.rep) d) :
    ceilLog2 (d.size + 1) ≤ dagDepth d := by
  cases hout : d.out with
  | inp v f =>
      exfalso
      have htop : evalDag (embed g.rep) d = .top := by
        rw [hex g.rep, cellOfRepresentative g]; simp
      unfold evalDag at htop; rw [hout] at htop; dsimp only [evalDagRef] at htop
      have hat : Mk.isCarrierAtom (Mk.invPBool f (embed g.rep v)) :=
        (Mk.isCarrierAtom_invPBool_iff _ _).mpr (embedAtom_isCarrierAtom _)
      rw [htop] at hat; cases hat
  | gate o f =>
      unfold dagDepth; rw [hout]
      apply ceilLog2_le_of_le_pow
      have hall_reach : ∀ i : Fin d.size, i ∈ reachListGate d o.val o.isLt := by
        intro i
        have haux : ∀ (dist : Nat) (j : Fin d.size), d.size - j.val ≤ dist →
            j ∈ reachListGate d o.val o.isLt := by
          intro dist; induction dist with
          | zero => intro j hj; exfalso; omega
          | succ dist ih =>
              intro j hj
              by_cases hjo : j = o
              · rw [hjo]; exact reachListGate_self d o.val o.isLt
              · have hout_pos : 1 ≤ outdeg d j := hpr.outdeg_pos o f hout j hjo
                have hex_parent : ∃ t : Fin d.size, ∃ hlt : j.val < t.val,
                    (d.lhs t = .gate ⟨j.val, hlt⟩ false ∨ d.lhs t = .gate ⟨j.val, hlt⟩ true ∨
                     d.rhs t = .gate ⟨j.val, hlt⟩ false ∨ d.rhs t = .gate ⟨j.val, hlt⟩ true) := by
                  unfold outdeg at hout_pos
                  have hsum_pos : ∃ t ∈ List.finRange d.size,
                      1 ≤ refUsesGate j.val (d.lhs t) + refUsesGate j.val (d.rhs t) := by
                    have hgen : ∀ (l : List (Fin d.size)) (fn : Fin d.size → Nat),
                        1 ≤ sumNat fn l → ∃ t ∈ l, 1 ≤ fn t := fun l fn h1 => by
                      induction l with
                      | nil => simp [sumNat] at h1
                      | cons a tl ihl =>
                          simp only [sumNat] at h1
                          by_cases ha : 1 ≤ fn a
                          · exact ⟨a, List.Mem.head _, ha⟩
                          · obtain ⟨t, ht, hft⟩ := ihl (by omega)
                            exact ⟨t, List.Mem.tail _ ht, hft⟩
                    exact hgen (List.finRange d.size) _ hout_pos
                  obtain ⟨t, _, htpos⟩ := hsum_pos
                  cases hl : d.lhs t with
                  | gate u fu =>
                      by_cases hu : u.val = j.val
                      · have hlt : j.val < t.val := by have := u.isLt; omega
                        refine ⟨t, hlt, ?_⟩
                        have hueq : u = ⟨j.val, hlt⟩ := Fin.ext hu
                        cases fu
                        · exact Or.inl (by rw [hl, hueq])
                        · exact Or.inr (Or.inl (by rw [hl, hueq]))
                      · simp only [hl, refUsesGate, hu, ite_false, Nat.zero_add] at htpos
                        cases hr : d.rhs t with
                        | inp _ _ => simp [hr] at htpos
                        | gate v fv =>
                            simp only [hr] at htpos
                            have hv : v.val = j.val := by by_cases h' : v.val = j.val; exact h'; simp [h'] at htpos
                            have hlt : j.val < t.val := by have := v.isLt; omega
                            refine ⟨t, hlt, ?_⟩
                            have hveq : v = ⟨j.val, hlt⟩ := Fin.ext hv
                            cases fv
                            · exact Or.inr (Or.inr (Or.inl (by rw [hr, hveq])))
                            · exact Or.inr (Or.inr (Or.inr (by rw [hr, hveq])))
                  | inp _ _ =>
                      simp only [hl, refUsesGate, Nat.zero_add] at htpos
                      cases hr : d.rhs t with
                      | inp _ _ => simp [hr] at htpos
                      | gate v fv =>
                          simp only [hr] at htpos
                          have hv : v.val = j.val := by by_cases h' : v.val = j.val; exact h'; simp [h'] at htpos
                          have hlt : j.val < t.val := by have := v.isLt; omega
                          refine ⟨t, hlt, ?_⟩
                          have hveq : v = ⟨j.val, hlt⟩ := Fin.ext hv
                          cases fv
                          · exact Or.inr (Or.inr (Or.inl (by rw [hr, hveq])))
                          · exact Or.inr (Or.inr (Or.inr (by rw [hr, hveq])))
                obtain ⟨t, hlt, hch⟩ := hex_parent
                exact reachListGate_step d o.val o.isLt t (ih t (by omega)) j hlt hch
        exact haux d.size i (Nat.sub_le _ _)
      have hlen : d.size ≤ (reachListGate d o.val o.isLt).length := by
        have h := nodup_length_le_of_subset (List.nodup_finRange d.size) (fun a _ => hall_reach a)
        simpa [List.length_finRange] using h
      have hpow := reachListGate_length_le d o.val o.isLt
      dsimp only; omega

/-- **Unconditional Depth Lower Bound for Every Size-Optimal Unrestricted Exact Guard (R2-02)**:
    No `IsTargetPruned` hypothesis is needed because size optimality implies target pruning. -/
theorem theorem_H_optimal_depth_lower_unrestricted {k n : Nat} (g : Cell k n) (d : Dag n)
    (hex : IsExactGuardDag g d) (hopt : d.size = exactUnrestrictedDagSize g) :
    ceilLog2 (d.size + 1) ≤ dagDepth d :=
  ceilLog2_size_le_dagDepth g d hex (isTargetPruned_of_optimal_unrestricted g d hex hopt)

/-- **Unconditional Depth Lower Bound for Every Size-Optimal `leaf-P` Exact Guard (R2-02)**:
    No `IsTargetPruned` hypothesis is needed because `leaf-P` size optimality implies target pruning. -/
theorem theorem_H_optimal_depth_lower_leafP {k n : Nat} (g : Cell k n) (d : Dag n)
    (hex : IsExactGuardDag g d) (hlp : d.IsLeafP) (hopt : d.size = exactLeafPDagSize g) :
    ceilLog2 (d.size + 1) ≤ dagDepth d :=
  ceilLog2_size_le_dagDepth g d hex (isTargetPruned_of_optimal_leafP g d hex hlp hopt)

/-! #### Wire-list depth and Kraft-weighted balanced binary meet scheduler -/

def wGateDepth {n : Nat} (gs : List (WGate n)) (j : Nat) : Nat :=
  match gs[j]? with
  | none => 0
  | some gt =>
      let dl := match gt.l.1 with | .inl _ => 0 | .inr m => if m < j then wGateDepth gs m else 0
      let dr := match gt.r.1 with | .inl _ => 0 | .inr m => if m < j then wGateDepth gs m else 0
      1 + max dl dr
termination_by j

def wRefDepth {n : Nat} (gs : List (WGate n)) : WRef n → Nat
  | (.inl _, _) => 0
  | (.inr m, _) => wGateDepth gs m

private theorem wRefDepth_flip {n : Nat} (gs : List (WGate n)) (r : WRef n) :
    wRefDepth gs r.flip = wRefDepth gs r := by
  rcases r with ⟨v | m, f⟩ <;> rfl

private theorem wGateDepth_append_left {n : Nat} (gs suf : List (WGate n)) (j : Nat) (hj : j < gs.length) :
    wGateDepth (gs ++ suf) j = wGateDepth gs j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
      unfold wGateDepth
      rw [List.getElem?_append_left hj]
      cases hget : gs[j]? with
      | none => rfl
      | some gt =>
          dsimp only
          have hl : (match gt.l.1 with | .inl _ => 0 | .inr m => if m < j then wGateDepth (gs ++ suf) m else 0) =
              (match gt.l.1 with | .inl _ => 0 | .inr m => if m < j then wGateDepth gs m else 0) := by
            cases gt.l.1 with
            | inl _ => rfl
            | inr m => by_cases hm : m < j <;> simp [hm]; exact ih m hm (Nat.lt_trans hm hj)
          have hr : (match gt.r.1 with | .inl _ => 0 | .inr m => if m < j then wGateDepth (gs ++ suf) m else 0) =
              (match gt.r.1 with | .inl _ => 0 | .inr m => if m < j then wGateDepth gs m else 0) := by
            cases gt.r.1 with
            | inl _ => rfl
            | inr m => by_cases hm : m < j <;> simp [hm]; exact ih m hm (Nat.lt_trans hm hj)
          rw [hl, hr]

private theorem wRefDepth_append_left {n : Nat} (gs suf : List (WGate n)) {r : WRef n} (hr : r.wf gs.length) :
    wRefDepth (gs ++ suf) r = wRefDepth gs r := by
  rcases r with ⟨v | m, f⟩
  · rfl
  · exact wGateDepth_append_left gs suf m hr

private theorem wGateDepth_eq_step {n : Nat} (gs : List (WGate n)) (hwf : wfWList gs)
    (j : Nat) (hj : j < gs.length) :
    wGateDepth gs j = 1 + max (wRefDepth gs (gs[j]'hj).l) (wRefDepth gs (gs[j]'hj).r) := by
  conv => lhs; unfold wGateDepth
  rw [List.getElem?_eq_getElem hj]; dsimp only
  have ⟨hlw, hrw⟩ := hwf j hj
  have hl : (match (gs[j]'hj).l.1 with | .inl _ => 0 | .inr m => if m < j then wGateDepth gs m else 0) =
      wRefDepth gs (gs[j]'hj).l := by
    rcases h : (gs[j]'hj).l with ⟨v | m, f⟩
    · rfl
    · rw [h] at hlw; dsimp only [WRef.wf] at hlw; simp [wRefDepth, hlw]
  have hr : (match (gs[j]'hj).r.1 with | .inl _ => 0 | .inr m => if m < j then wGateDepth gs m else 0) =
      wRefDepth gs (gs[j]'hj).r := by
    rcases h : (gs[j]'hj).r with ⟨v | m, f⟩
    · rfl
    · rw [h] at hrw; dsimp only [WRef.wf] at hrw; simp [wRefDepth, hrw]
  rw [hl, hr]

private theorem wGateDepth_snoc_last {n : Nat} (gs : List (WGate n)) (gt : WGate n)
    (hlw : gt.l.wf gs.length) (hrw : gt.r.wf gs.length) :
    wGateDepth (gs ++ [gt]) gs.length = 1 + max (wRefDepth gs gt.l) (wRefDepth gs gt.r) := by
  conv => lhs; unfold wGateDepth
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; simp only [List.getElem?_cons_zero]
  have hl : (match gt.l.1 with | .inl _ => 0 | .inr m => if m < gs.length then wGateDepth (gs ++ [gt]) m else 0) =
      wRefDepth gs gt.l := by
    rcases h : gt.l with ⟨v | m, f⟩
    · rfl
    · rw [h] at hlw; dsimp only [WRef.wf] at hlw; simp [wRefDepth, hlw, wGateDepth_append_left gs [gt] m hlw]
  have hr : (match gt.r.1 with | .inl _ => 0 | .inr m => if m < gs.length then wGateDepth (gs ++ [gt]) m else 0) =
      wRefDepth gs gt.r := by
    rcases h : gt.r with ⟨v | m, f⟩
    · rfl
    · rw [h] at hrw; dsimp only [WRef.wf] at hrw; simp [wRefDepth, hrw, wGateDepth_append_left gs [gt] m hrw]
  rw [hl, hr]

private theorem dagGateDepth_eq {n : Nat} (d : Dag n) (m : Nat) (hm : m < d.size) :
    dagGateDepth d m hm =
      1 + max
        (match d.lhs ⟨m, hm⟩ with | .inp _ _ => 0 | .gate j _ => dagGateDepth d j.val (Nat.lt_trans j.isLt hm))
        (match d.rhs ⟨m, hm⟩ with | .inp _ _ => 0 | .gate j _ => dagGateDepth d j.val (Nat.lt_trans j.isLt hm)) := by
  conv => lhs; unfold dagGateDepth

private theorem dagDepth_le_size {n : Nat} (d : Dag n) : dagDepth d ≤ d.size := by
  have hgate : ∀ (m : Nat) (hm : m < d.size), dagGateDepth d m hm ≤ m + 1 := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm; rw [dagGateDepth_eq]
        have hL : (match d.lhs ⟨m, hm⟩ with | .inp _ _ => 0 | .gate j _ => dagGateDepth d j.val (Nat.lt_trans j.isLt hm)) ≤ m := by
          cases h : d.lhs ⟨m, hm⟩ with
          | inp _ _ => exact Nat.zero_le _
          | gate j _ => dsimp only; have := ih j.val j.isLt (Nat.lt_trans j.isLt hm); have hj : j.val < m := j.isLt; omega
        have hR : (match d.rhs ⟨m, hm⟩ with | .inp _ _ => 0 | .gate j _ => dagGateDepth d j.val (Nat.lt_trans j.isLt hm)) ≤ m := by
          cases h : d.rhs ⟨m, hm⟩ with
          | inp _ _ => exact Nat.zero_le _
          | gate j _ => dsimp only; have := ih j.val j.isLt (Nat.lt_trans j.isLt hm); have hj : j.val < m := j.isLt; omega
        have := Nat.max_le.mpr ⟨hL, hR⟩; omega
  unfold dagDepth
  cases h : d.out with
  | inp _ _ => exact Nat.zero_le _
  | gate j _ => dsimp only; have := hgate j.val j.isLt; have hj : j.val < d.size := j.isLt; omega

/-- **Additive Depth Overhead Lower Bound `C_opt ≥ 1` (P1-14 / R2-03)**:
    For any cell with `b = 1, c_0 = 1, h = 1` (so `n = 2`, `exactUnrestrictedDagSize g = 3`,
    `exactLeafPDagSize g = 4`), EVERY size-optimal exact guard DAG (`d.size = 3`) has
    `dagDepth d ≥ 3 = ceilLog2 (3 + 1) + 1`, proving that no universal constant `< 1` can hold
    in Theorem H! -/
theorem theorem_H_unrestricted_c_opt_ge_one {k n : Nat} (g : Cell k n) (d : Dag n)
    (hb : g.blocks = 1) (hc0 : g.blockSize ⟨0, g.hblocks_pos⟩ = 1) (hh : g.hLen = 1)
    (hd : IsExactGuardDag g d) (hopt : d.size = exactUnrestrictedDagSize g) :
    ceilLog2 (d.size + 1) + 1 ≤ dagDepth d ∧ 3 ≤ dagDepth d := by
  have hrm : g.mLen = 1 := by
    have h1 := g.b1_mLen_eq_blockSize hb; omega
  have hn2 : n = 2 := by have := g.hLen_add_mLen; omega
  have hsz3 : d.size = 3 := by
    rw [hopt]; unfold exactUnrestrictedDagSize
    simp only [hb, show g.hLen ≠ 0 by omega, hc0, ite_true, ite_false]; omega
  have hcl : ceilLog2 (d.size + 1) = 2 := by
    rw [hsz3]; exact ceilLog2_pow_two 2
  suffices hge3 : 3 ≤ dagDepth d by exact ⟨by omega, hge3⟩
  by_cases h3 : 3 ≤ dagDepth d
  · exact h3
  · exfalso
    have hle2 : dagDepth d ≤ 2 := by omega
    have hpr : IsTargetPruned (embed g.rep) d := isTargetPruned_of_optimal_unrestricted g d hd hopt
    obtain ⟨o, fo, hoo⟩ := hpr.out_gate
    have ho_val : o.val = 2 := by
      have hle_out : ∀ i : Fin d.size, i.val ≤ o.val := fun i => pruned_gate_le_out hpr hoo i
      have h2 := hle_out ⟨2, by omega⟩
      have holt := o.isLt
      dsimp only at h2
      omega
    have hdep_o : dagGateDepth d o.val o.isLt ≤ 2 := by
      unfold dagDepth at hle2; rw [hoo] at hle2; exact hle2
    have hgate_dep_pos : ∀ (m : Nat) (hm : m < d.size), 1 ≤ dagGateDepth d m hm := fun m hm => by
      rw [dagGateDepth_eq]; omega
    have hdep1_inp : ∀ (m : Nat) (hm : m < d.size), dagGateDepth d m hm ≤ 1 →
        (∃ v f, d.lhs ⟨m, hm⟩ = .inp v f) ∧ (∃ v f, d.rhs ⟨m, hm⟩ = .inp v f) := by
      intro m hm hdm
      rw [dagGateDepth_eq] at hdm
      constructor
      · cases hl : d.lhs ⟨m, hm⟩ with
        | inp v f => exact ⟨v, f, rfl⟩
        | gate j _ =>
            rw [hl] at hdm; dsimp only at hdm; have := hgate_dep_pos j.val (Nat.lt_trans j.isLt hm); omega
      · cases hr : d.rhs ⟨m, hm⟩ with
        | inp v f => exact ⟨v, f, rfl⟩
        | gate j _ =>
            rw [hr] at hdm; dsimp only at hdm; have := hgate_dep_pos j.val (Nat.lt_trans j.isLt hm); omega
    have h1_lt : 1 < d.size := by omega
    have h0_lt : 0 < d.size := by omega
    have h1_ne_o : (⟨1, h1_lt⟩ : Fin d.size) ≠ o := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    have hdep1_le1 : dagGateDepth d 1 h1_lt ≤ 1 := by
      have hout1 := hpr.outdeg_pos o fo hoo ⟨1, h1_lt⟩ h1_ne_o
      have huse1 : 1 ≤ refUsesGate 1 (d.lhs o) + refUsesGate 1 (d.rhs o) := by
        have hzero : ∀ j : Fin d.size, j ≠ o → refUsesGate 1 (d.lhs j) + refUsesGate 1 (d.rhs j) = 0 := by
          intro j hjo
          have hjlt : j.val < 2 := by have := j.isLt; have hne : j.val ≠ o.val := fun h => hjo (Fin.ext h); omega
          have hrl : refUsesGate 1 (d.lhs j) = 0 := by
            cases h : d.lhs j with | inp _ _ => rfl | gate u _ => simp only [refUsesGate]; have := u.isLt; simp only [show u.val ≠ 1 by omega, ite_false]
          have hrr : refUsesGate 1 (d.rhs j) = 0 := by
            cases h : d.rhs j with | inp _ _ => rfl | gate u _ => simp only [refUsesGate]; have := u.isLt; simp only [show u.val ≠ 1 by omega, ite_false]
          omega
        have hsum_eq : outdeg d ⟨1, h1_lt⟩ = refUsesGate 1 (d.lhs o) + refUsesGate 1 (d.rhs o) := by
          unfold outdeg
          rw [sumNat_congr _ (fun j : Fin d.size => if j = o then refUsesGate 1 (d.lhs o) + refUsesGate 1 (d.rhs o) else 0) _
            (fun j _ => by by_cases h : j = o; subst h; simp; simp [h, hzero j h])]
          exact sumNat_ite_eq_of_mem o _ _ (List.nodup_finRange _) (List.mem_finRange o)
        omega
      rw [dagGateDepth_eq] at hdep_o
      by_cases hl : 1 ≤ refUsesGate 1 (d.lhs o)
      · cases hlo : d.lhs o with
        | inp _ _ => rw [hlo] at hl; simp [refUsesGate] at hl
        | gate u _ =>
            rw [hlo] at hl hdep_o; dsimp only at hdep_o; simp only [refUsesGate] at hl
            have hu1 : u.val = 1 := by by_cases h : u.val = 1; exact h; simp [h] at hl
            have hd_eq : dagGateDepth d u.val (Nat.lt_trans u.isLt o.isLt) = dagGateDepth d 1 h1_lt := by
              congr 1
            rw [hd_eq] at hdep_o; omega
      · have hr : 1 ≤ refUsesGate 1 (d.rhs o) := by omega
        cases hro : d.rhs o with
        | inp _ _ => rw [hro] at hr; simp [refUsesGate] at hr
        | gate u _ =>
            rw [hro] at hr hdep_o; dsimp only at hdep_o; simp only [refUsesGate] at hr
            have hu1 : u.val = 1 := by by_cases h : u.val = 1; exact h; simp [h] at hr
            have hd_eq : dagGateDepth d u.val (Nat.lt_trans u.isLt o.isLt) = dagGateDepth d 1 h1_lt := by
              congr 1
            rw [hd_eq] at hdep_o; omega
    have hdep0_le1 : dagGateDepth d 0 h0_lt ≤ 1 := by
      rw [dagGateDepth_eq]
      cases hl : d.lhs ⟨0, h0_lt⟩ with
      | gate j _ => exact absurd j.isLt (Nat.not_lt_zero _)
      | inp _ _ =>
          cases hr : d.rhs ⟨0, h0_lt⟩ with
          | gate j _ => exact absurd j.isLt (Nat.not_lt_zero _)
          | inp _ _ => simp
    obtain ⟨⟨v0l, f0l, h0l⟩, ⟨v0r, f0r, h0r⟩⟩ := hdep1_inp 0 h0_lt hdep0_le1
    obtain ⟨⟨v1l, f1l, h1l⟩, ⟨v1r, f1r, h1r⟩⟩ := hdep1_inp 1 h1_lt hdep1_le1
    have huse_o : ∀ idx : Nat, idx < 2 → 1 ≤ refUsesGate idx (d.lhs o) + refUsesGate idx (d.rhs o) := by
      intro idx hidx
      have hout_i := hpr.outdeg_pos o fo hoo ⟨idx, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      have hzero : ∀ j : Fin d.size, j ≠ o → refUsesGate idx (d.lhs j) + refUsesGate idx (d.rhs j) = 0 := by
        intro j hjo
        have hjlt : j.val < 2 := by have := j.isLt; have hne : j.val ≠ o.val := fun h => hjo (Fin.ext h); omega
        by_cases hj0 : j.val = 0
        · have hj_eq : j = ⟨0, h0_lt⟩ := Fin.ext hj0; rw [hj_eq, h0l, h0r]; rfl
        · have hj_eq : j = ⟨1, h1_lt⟩ := Fin.ext (show j.val = 1 by omega); rw [hj_eq, h1l, h1r]; rfl
      have hsum_eq : outdeg d ⟨idx, by omega⟩ = refUsesGate idx (d.lhs o) + refUsesGate idx (d.rhs o) := by
        unfold outdeg
        rw [sumNat_congr _ (fun j : Fin d.size => if j = o then refUsesGate idx (d.lhs o) + refUsesGate idx (d.rhs o) else 0) _
          (fun j _ => by by_cases h : j = o; subst h; simp; simp [h, hzero j h])]
        exact sumNat_ite_eq_of_mem o _ _ (List.nodup_finRange _) (List.mem_finRange o)
      rw [hsum_eq] at hout_i; exact hout_i
    have hu0 := huse_o 0 (by omega)
    have hu1 := huse_o 1 (by omega)
    have ho_arms : ∃ (pL pR : Bool) (swap : Bool),
        (swap = false ∧ d.lhs o = .gate ⟨0, by omega⟩ pL ∧ d.rhs o = .gate ⟨1, by omega⟩ pR) ∨
        (swap = true  ∧ d.lhs o = .gate ⟨1, by omega⟩ pL ∧ d.rhs o = .gate ⟨0, by omega⟩ pR) := by
      cases hlo : d.lhs o with
      | inp _ _ =>
          rw [hlo] at hu0 hu1; simp only [refUsesGate, Nat.zero_add] at hu0 hu1
          cases hro : d.rhs o with
          | inp _ _ => rw [hro] at hu0; simp at hu0
          | gate u _ =>
              rw [hro] at hu0 hu1; simp only at hu0 hu1
              by_cases h : u.val = 0 <;> simp [h] at hu0 hu1
      | gate uL fL =>
          cases hro : d.rhs o with
          | inp _ _ =>
              rw [hlo, hro] at hu0 hu1; simp only [refUsesGate, Nat.add_zero] at hu0 hu1
              by_cases h : uL.val = 0 <;> simp [h] at hu0 hu1
          | gate uR fR =>
              rw [hlo, hro] at hu0 hu1; simp only [refUsesGate] at hu0 hu1
              by_cases hL0 : uL.val = 0
              · have hR1 : uR.val = 1 := by
                  simp only [hL0, show (0 : Nat) ≠ 1 by omega, ite_false, Nat.zero_add] at hu1
                  by_cases h : uR.val = 1; exact h; simp [h] at hu1
                refine ⟨fL, fR, false, Or.inl ⟨rfl, by congr 1; exact Fin.ext hL0, by congr 1; exact Fin.ext hR1⟩⟩
              · have hR0 : uR.val = 0 := by
                  simp only [hL0, ite_false, Nat.zero_add] at hu0
                  by_cases h : uR.val = 0; exact h; simp [h] at hu0
                have hL1 : uL.val = 1 := by
                  simp only [hR0, show (0 : Nat) ≠ 1 by omega, ite_false, Nat.add_zero] at hu1
                  by_cases h : uL.val = 1; exact h; simp [h] at hu1
                refine ⟨fL, fR, true, Or.inr ⟨rfl, by congr 1; exact Fin.ext hL1, by congr 1; exact Fin.ext hR0⟩⟩
    obtain ⟨pL, pR, swap, hcase_arms⟩ := ho_arms
    let mask0 : Bool := xor fo (if swap then pR else pL)
    let mask1 : Bool := xor fo (if swap then pL else pR)
    let gs' : List (WGate n) := [
      ⟨d.isJoin ⟨0, h0_lt⟩, (.inl v0l, xor mask0 f0l), (.inl v0r, xor mask0 f0r)⟩,
      ⟨d.isJoin ⟨1, h1_lt⟩, (.inl v1l, xor mask1 f1l), (.inl v1r, xor mask1 f1r)⟩,
      ⟨d.isJoin o, (.inr (if swap then 1 else 0), false), (.inr (if swap then 0 else 1), false)⟩
    ]
    have hwf' : wfWList gs' := by
      intro i hi; simp only [gs', List.length_cons, List.length_nil] at hi
      match i with
      | 0 => exact ⟨trivial, trivial⟩
      | 1 => exact ⟨trivial, trivial⟩
      | 2 => cases swap <;> exact ⟨by dsimp [gs', WRef.wf]; omega, by dsimp [gs', WRef.wf]; omega⟩
    have hlp' : lpWList gs' := by
      intro i hi; simp only [gs', List.length_cons, List.length_nil] at hi
      match i with
      | 0 => exact ⟨trivial, trivial⟩
      | 1 => exact ⟨trivial, trivial⟩
      | 2 => cases swap <;> exact ⟨rfl, rfl⟩
    have hout' : WRef.wf gs'.length ((.inr 2, false) : WRef n) := by simp [WRef.wf, gs']
    let d' : Dag n := compileDag gs' hwf' (.inr 2, false) hout'
    have hd'_lp : d'.IsLeafP := compileDag_isLeafP gs' hwf' hlp' (.inr 2, false) hout' rfl
    have hd'_eq : ∀ x : Word k n, evalDag (embed x) d' = evalDag (embed x) d := fun x => by
      have hlen3 : gs'.length = 3 := rfl
      have hsz3' : d'.size = 3 := rfl
      have hev0 : evalWList (embed x) gs' 0 = Mk.invPBool mask0 (evalDagGate (embed x) d 0 h0_lt) := by
        have h0 := eval_compileDag_gate (embed x) gs' hwf' (.inr 2, false) hout' 0 (by omega)
        rw [← h0, evalDagGate_eq (embed x) d' ⟨0, by omega⟩,
            evalDagGate_eq (embed x) d ⟨0, h0_lt⟩, h0l, h0r]
        dsimp only [d', compileDag, gs', List.getElem_cons_zero, WRef.toDagRef, evalDagRef]
        by_cases hj0 : d.isJoin ⟨0, h0_lt⟩ = true <;>
          simp only [hj0, Bool.false_eq_true, ite_false, ite_true, Mk.invPBool_join, Mk.invPBool_meet, Mk.invPBool_invPBool, Bool.xor_comm]
      have hev1 : evalWList (embed x) gs' 1 = Mk.invPBool mask1 (evalDagGate (embed x) d 1 h1_lt) := by
        have h1 := eval_compileDag_gate (embed x) gs' hwf' (.inr 2, false) hout' 1 (by omega)
        rw [← h1, evalDagGate_eq (embed x) d' ⟨1, by omega⟩,
            evalDagGate_eq (embed x) d ⟨1, h1_lt⟩, h1l, h1r]
        dsimp only [d', compileDag, gs', List.getElem_cons_succ, List.getElem_cons_zero, WRef.toDagRef, evalDagRef]
        by_cases hj1 : d.isJoin ⟨1, h1_lt⟩ = true <;>
          simp only [hj1, Bool.false_eq_true, ite_false, ite_true, Mk.invPBool_join, Mk.invPBool_meet, Mk.invPBool_invPBool, Bool.xor_comm]
      have htop_ev := eval_compileDag (embed x) gs' hwf' (.inr 2, false) hout'
      change evalDag (embed x) d' = _ at htop_ev
      rw [htop_ev]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      have h2 := eval_compileDag_gate (embed x) gs' hwf' (.inr 2, false) hout' 2 (by omega)
      rw [← h2, evalDagGate_eq (embed x) d' ⟨2, by omega⟩]
      unfold evalDag; rw [hoo]
      change _ = Mk.invPBool fo (evalDagGate (embed x) d o.val o.isLt)
      rw [evalDagGate_eq (embed x) d o]
      have hg0_eq : evalDagGate (embed x) d' 0 (by omega) = evalWList (embed x) gs' 0 :=
        eval_compileDag_gate (embed x) gs' hwf' (.inr 2, false) hout' 0 (by omega)
      have hg1_eq : evalDagGate (embed x) d' 1 (by omega) = evalWList (embed x) gs' 1 :=
        eval_compileDag_gate (embed x) gs' hwf' (.inr 2, false) hout' 1 (by omega)
      rcases hcase_arms with ⟨rfl, hl0, hr1⟩ | ⟨rfl, hl1, hr0⟩
      · rw [hl0, hr1]
        have hstep2 : (if d'.isJoin ⟨2, by omega⟩ = true
            then Mk.join (evalDagRef (embed x) d' (by omega) (d'.lhs ⟨2, by omega⟩)) (evalDagRef (embed x) d' (by omega) (d'.rhs ⟨2, by omega⟩))
            else Mk.meet (evalDagRef (embed x) d' (by omega) (d'.lhs ⟨2, by omega⟩)) (evalDagRef (embed x) d' (by omega) (d'.rhs ⟨2, by omega⟩))) =
          (if d.isJoin o = true
            then Mk.join (evalDagGate (embed x) d' 0 (by omega)) (evalDagGate (embed x) d' 1 (by omega))
            else Mk.meet (evalDagGate (embed x) d' 0 (by omega)) (evalDagGate (embed x) d' 1 (by omega))) := rfl
        rw [hstep2, hg0_eq, hg1_eq, hev0, hev1]
        simp only [mask0, mask1, evalDagRef, Bool.false_eq_true, ite_false]
        by_cases hjo : d.isJoin o = true <;>
          simp only [hjo, Bool.false_eq_true, ite_false, ite_true, Mk.invPBool_join, Mk.invPBool_meet, Mk.invPBool_invPBool]
      · rw [hl1, hr0]
        have hstep2 : (if d'.isJoin ⟨2, by omega⟩ = true
            then Mk.join (evalDagRef (embed x) d' (by omega) (d'.lhs ⟨2, by omega⟩)) (evalDagRef (embed x) d' (by omega) (d'.rhs ⟨2, by omega⟩))
            else Mk.meet (evalDagRef (embed x) d' (by omega) (d'.lhs ⟨2, by omega⟩)) (evalDagRef (embed x) d' (by omega) (d'.rhs ⟨2, by omega⟩))) =
          (if d.isJoin o = true
            then Mk.join (evalDagGate (embed x) d' 1 (by omega)) (evalDagGate (embed x) d' 0 (by omega))
            else Mk.meet (evalDagGate (embed x) d' 1 (by omega)) (evalDagGate (embed x) d' 0 (by omega))) := rfl
        rw [hstep2, hg1_eq, hg0_eq, hev1, hev0]
        simp only [mask0, mask1, evalDagRef, ite_true]
        by_cases hjo : d.isJoin o = true <;>
          simp only [hjo, Bool.false_eq_true, ite_false, ite_true, Mk.invPBool_join, Mk.invPBool_meet, Mk.invPBool_invPBool]
    have hd'_ex : IsExactGuardDag g d' := fun x => by rw [hd'_eq x]; exact hd x
    have hlo_lp := (theorem_J_complete_exact_leafP g).2 d' hd'_ex hd'_lp
    have hex_lp : exactLeafPDagSize g = 4 := by
      unfold exactLeafPDagSize exactLeafPB1Size
      simp only [hb, show g.hLen ≠ 0 by omega, hrm, ite_true, ite_false]; omega
    have hd'_sz : d'.size = 3 := rfl
    omega

private theorem dagGateDepth_compileDag {n : Nat} (gs : List (WGate n)) (hwf : wfWList gs)
    (out : WRef n) (hout : out.wf gs.length) (j : Nat) (hj : j < gs.length) :
    dagGateDepth (compileDag gs hwf out hout) j hj = wGateDepth gs j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
      rw [dagGateDepth_eq (compileDag gs hwf out hout) j hj, wGateDepth_eq_step gs hwf j hj]
      have hgl_eq : ∀ (r : WRef n) (hr : r.wf j) (dr : DagRef n j), dr = r.toDagRef hr →
          (match dr with | .inp _ _ => 0 | .gate m _ => wGateDepth gs m.val) = wRefDepth gs r := by
        intro r hr dr hdr; subst hdr; rcases r with ⟨v | m, f⟩ <;> rfl
      have hL_eq : (compileDag gs hwf out hout).lhs ⟨j, hj⟩ = (gs[j]'hj).l.toDagRef (hwf j hj).1 := rfl
      have hR_eq : (compileDag gs hwf out hout).rhs ⟨j, hj⟩ = (gs[j]'hj).r.toDagRef (hwf j hj).2 := rfl
      cases hl : (compileDag gs hwf out hout).lhs ⟨j, hj⟩ with
      | inp vl fl =>
          have hwl : wRefDepth gs (gs[j]'hj).l = 0 := by rw [← hgl_eq _ (hwf j hj).1 _ hL_eq, hl]
          cases hr : (compileDag gs hwf out hout).rhs ⟨j, hj⟩ with
          | inp vr fr =>
              have hwr : wRefDepth gs (gs[j]'hj).r = 0 := by rw [← hgl_eq _ (hwf j hj).2 _ hR_eq, hr]
              dsimp only; rw [hwl, hwr]
          | gate mr fr =>
              have hwr : wRefDepth gs (gs[j]'hj).r = wGateDepth gs mr.val := by rw [← hgl_eq _ (hwf j hj).2 _ hR_eq, hr]
              dsimp only; rw [hwl, hwr, ih mr.val mr.isLt (Nat.lt_trans mr.isLt hj)]
      | gate ml fl =>
          have hwl : wRefDepth gs (gs[j]'hj).l = wGateDepth gs ml.val := by rw [← hgl_eq _ (hwf j hj).1 _ hL_eq, hl]
          cases hr : (compileDag gs hwf out hout).rhs ⟨j, hj⟩ with
          | inp vr fr =>
              have hwr : wRefDepth gs (gs[j]'hj).r = 0 := by rw [← hgl_eq _ (hwf j hj).2 _ hR_eq, hr]
              dsimp only; rw [hwl, hwr, ih ml.val ml.isLt (Nat.lt_trans ml.isLt hj)]
          | gate mr fr =>
              have hwr : wRefDepth gs (gs[j]'hj).r = wGateDepth gs mr.val := by rw [← hgl_eq _ (hwf j hj).2 _ hR_eq, hr]
              dsimp only; rw [hwl, hwr, ih ml.val ml.isLt (Nat.lt_trans ml.isLt hj), ih mr.val mr.isLt (Nat.lt_trans mr.isLt hj)]

private theorem dagDepth_compileDag {n : Nat} (gs : List (WGate n)) (hwf : wfWList gs)
    (out : WRef n) (hout : out.wf gs.length) :
    dagDepth (compileDag gs hwf out hout) = wRefDepth gs out := by
  unfold dagDepth; dsimp only [compileDag]
  rcases out with ⟨v | m, f⟩
  · rfl
  · dsimp only [WRef.toDagRef, wRefDepth]
    exact dagGateDepth_compileDag gs hwf (.inr m, f) hout m hout

/-! #### Kraft-weighted balanced binary meet scheduler (`pushMeetWKraft`) -/

private def kraftWeight {n : Nat} (ls : List (WRef n × Nat)) : Nat :=
  sumNat (fun p => 2 ^ p.2) ls

private theorem kraftWeight_nil {n : Nat} : kraftWeight ([] : List (WRef n × Nat)) = 0 := rfl

private theorem kraftWeight_cons {n : Nat} (x : WRef n × Nat) (tl : List (WRef n × Nat)) :
    kraftWeight (x :: tl) = 2 ^ x.2 + kraftWeight tl := rfl

private theorem kraftWeight_append {n : Nat} (l1 l2 : List (WRef n × Nat)) :
    kraftWeight (l1 ++ l2) = kraftWeight l1 + kraftWeight l2 := sumNat_append _ l1 l2

private theorem kraftWeight_ge_length {n : Nat} (ls : List (WRef n × Nat)) :
    ls.length ≤ kraftWeight ls := by
  induction ls with
  | nil => simp [kraftWeight]
  | cons x tl ih =>
      rw [kraftWeight_cons, List.length_cons]
      have := Nat.one_le_two_pow (n := x.2); omega

private def insertDesc {n : Nat} (x : WRef n × Nat) : List (WRef n × Nat) → List (WRef n × Nat)
  | [] => [x]
  | y :: ys => if y.2 ≤ x.2 then x :: y :: ys else y :: insertDesc x ys

private def sortDesc {n : Nat} : List (WRef n × Nat) → List (WRef n × Nat)
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

private def IsSortedDesc {n : Nat} : List (WRef n × Nat) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, y.2 ≤ x.2) ∧ IsSortedDesc xs

private theorem insertDesc_length {n : Nat} (x : WRef n × Nat) (ls : List (WRef n × Nat)) :
    (insertDesc x ls).length = ls.length + 1 := by
  induction ls with
  | nil => rfl
  | cons y ys ih => by_cases h : y.2 ≤ x.2 <;> simp [insertDesc, h, ih]

private theorem sortDesc_length {n : Nat} (ls : List (WRef n × Nat)) :
    (sortDesc ls).length = ls.length := by
  induction ls with
  | nil => rfl
  | cons x xs ih => simp [sortDesc, insertDesc_length, ih]

private theorem insertDesc_mem_iff {n : Nat} (x : WRef n × Nat) (ls : List (WRef n × Nat)) (z : WRef n × Nat) :
    z ∈ insertDesc x ls ↔ z = x ∨ z ∈ ls := by
  induction ls with
  | nil => simp [insertDesc]
  | cons y ys ih =>
      by_cases h : y.2 ≤ x.2
      · simp [insertDesc, h]
      · simp only [insertDesc, h, ite_false, List.mem_cons, ih]
        constructor
        · intro hm; rcases hm with rfl | rfl | hm'
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hm')
        · intro hm; rcases hm with rfl | (rfl | hm')
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hm')

private theorem sortDesc_mem_iff {n : Nat} (ls : List (WRef n × Nat)) (z : WRef n × Nat) :
    z ∈ sortDesc ls ↔ z ∈ ls := by
  induction ls with
  | nil => simp [sortDesc]
  | cons x xs ih => simp [sortDesc, insertDesc_mem_iff, ih]

private theorem insertDesc_kraftWeight {n : Nat} (x : WRef n × Nat) (ls : List (WRef n × Nat)) :
    kraftWeight (insertDesc x ls) = 2 ^ x.2 + kraftWeight ls := by
  induction ls with
  | nil => simp [insertDesc, kraftWeight, sumNat]
  | cons y ys ih =>
      by_cases h : y.2 ≤ x.2
      · simp [insertDesc, h, kraftWeight, sumNat]
      · simp [insertDesc, h, kraftWeight_cons, ih]; omega

private theorem sortDesc_kraftWeight {n : Nat} (ls : List (WRef n × Nat)) :
    kraftWeight (sortDesc ls) = kraftWeight ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih => simp [sortDesc, insertDesc_kraftWeight, kraftWeight_cons, ih]

private theorem insertDesc_sorted {n : Nat} (x : WRef n × Nat) (ls : List (WRef n × Nat))
    (hs : IsSortedDesc ls) : IsSortedDesc (insertDesc x ls) := by
  induction ls with
  | nil => exact ⟨(fun _ h => by cases h), trivial⟩
  | cons y ys ih =>
      rcases hs with ⟨hy, hys⟩
      by_cases h : y.2 ≤ x.2
      · simp only [insertDesc, h, ite_true]
        refine ⟨fun z hz => ?_, ⟨hy, hys⟩⟩
        rcases List.mem_cons.mp hz with rfl | hm
        · exact h
        · exact Nat.le_trans (hy z hm) h
      · simp only [insertDesc, h, ite_false]
        refine ⟨fun z hz => ?_, ih hys⟩
        rcases (insertDesc_mem_iff x ys z).mp hz with rfl | hm
        · omega
        · exact hy z hm

private theorem sortDesc_sorted {n : Nat} (ls : List (WRef n × Nat)) : IsSortedDesc (sortDesc ls) := by
  induction ls with
  | nil => trivial
  | cons x xs ih => exact insertDesc_sorted x (sortDesc xs) ih

private theorem isSortedDesc_append {n : Nat} {l1 l2 : List (WRef n × Nat)}
    (hs : IsSortedDesc (l1 ++ l2)) :
    IsSortedDesc l1 ∧ IsSortedDesc l2 ∧ ∀ a ∈ l1, ∀ b ∈ l2, b.2 ≤ a.2 := by
  induction l1 with
  | nil => exact ⟨trivial, hs, fun _ h => by cases h⟩
  | cons x xs ih =>
      rcases hs with ⟨hx, hxs⟩
      obtain ⟨h1, h2, h12⟩ := ih hxs
      refine ⟨⟨fun y hy => hx y (List.mem_append_left l2 hy), h1⟩, h2, fun a ha b hb => ?_⟩
      rcases List.mem_cons.mp ha with rfl | hm
      · exact hx b (List.mem_append_right xs hb)
      · exact h12 a hm b hb

/-- Meet of a non-empty list of elements in `Mk k`. -/
private def meetNonEmpty {k : Nat} : (ls : List (Mk k)) → ls ≠ [] → Mk k
  | [], h => absurd rfl h
  | a :: tl, _ => meetList a tl

private theorem meetList_comm_head {k : Nat} (a b : Mk k) (tl : List (Mk k)) :
    meetList a (b :: tl) = meetList b (a :: tl) := by
  simp only [meetList, Mk.meet_comm a b]

private theorem meetList_append_ne {k : Nat} (a : Mk k) (tl1 : List (Mk k)) (b : Mk k) (tl2 : List (Mk k)) :
    meetList a (tl1 ++ b :: tl2) = Mk.meet (meetList a tl1) (meetList b tl2) := by
  induction tl1 generalizing a with
  | nil =>
      simp only [List.nil_append, meetList]
      have haux : ∀ (u v : Mk k) (l : List (Mk k)), meetList (Mk.meet u v) l = Mk.meet u (meetList v l) := fun u v l => by
        induction l generalizing u v with
        | nil => rfl
        | cons w ws ih => simp only [meetList, Mk.meet_assoc]; exact ih u (Mk.meet v w)
      exact haux a b tl2
  | cons x xs ih =>
      simp only [List.cons_append, meetList]; exact ih (Mk.meet a x)

private theorem meetNonEmpty_append {k : Nat} (l1 l2 : List (Mk k)) (h1 : l1 ≠ []) (h2 : l2 ≠ []) :
    meetNonEmpty (l1 ++ l2) (by intro hc; exact h1 (List.append_eq_nil_iff.mp hc).1) =
    Mk.meet (meetNonEmpty l1 h1) (meetNonEmpty l2 h2) := by
  cases l1 with
  | nil => exact absurd rfl h1
  | cons a tl1 =>
      cases l2 with
      | nil => exact absurd rfl h2
      | cons b tl2 => exact meetList_append_ne a tl1 b tl2

private theorem meetNonEmpty_congr {k : Nat} {l1 l2 : List (Mk k)} (heq : l1 = l2)
    (h1 : l1 ≠ []) (h2 : l2 ≠ []) : meetNonEmpty l1 h1 = meetNonEmpty l2 h2 := by
  subst heq; rfl

private theorem meetNonEmpty_insertDesc {k n : Nat} (f : WRef n × Nat → Mk k)
    (x : WRef n × Nat) (ls : List (WRef n × Nat)) (hne : ls ≠ []) :
    meetNonEmpty ((insertDesc x ls).map f) (by intro h; have := congrArg List.length h; simp [insertDesc_length] at this) =
    Mk.meet (f x) (meetNonEmpty (ls.map f) (by intro h; cases ls <;> simp at h hne)) := by
  induction ls with
  | nil => exact absurd rfl hne
  | cons y ys ih =>
      by_cases h : y.2 ≤ x.2
      · have hins : (insertDesc x (y :: ys)).map f = f x :: f y :: ys.map f := by
          simp [insertDesc, h]
        rw [meetNonEmpty_congr hins _ (List.cons_ne_nil _ _)]
        exact meetList_append_ne (f x) [] (f y) (ys.map f)
      · simp only [insertDesc, h, ite_false, List.map_cons]
        cases ys with
        | nil =>
            simp only [insertDesc, List.map_cons, List.map_nil, meetNonEmpty, meetList]
            exact Mk.meet_comm (f y) (f x)
        | cons z zs =>
            have hne' : z :: zs ≠ [] := List.cons_ne_nil z zs
            have h1 := ih hne'
            have hstep : ∀ (a : Mk k) (l : List (Mk k)) (hl : l ≠ []),
                meetNonEmpty (a :: l) (List.cons_ne_nil _ _) = Mk.meet a (meetNonEmpty l hl) := fun a l hl => by
              cases l with
              | nil => exact absurd rfl hl
              | cons b bs =>
                  have h' := meetList_append_ne a [] b bs
                  simpa [meetNonEmpty, meetList] using h'
            rw [hstep (f y) ((insertDesc x (z :: zs)).map f) (by intro hc; have := congrArg List.length hc; simp [insertDesc_length] at this),
                h1, hstep (f y) ((z :: zs).map f) (by simp), ← Mk.meet_assoc, Mk.meet_comm (f y) (f x), Mk.meet_assoc]

private theorem meetNonEmpty_sortDesc {k n : Nat} (f : WRef n × Nat → Mk k)
    (ls : List (WRef n × Nat)) (hne : ls ≠ []) :
    meetNonEmpty ((sortDesc ls).map f) (by intro h; have := congrArg List.length h; simp [sortDesc_length] at this; exact hne this) =
    meetNonEmpty (ls.map f) (by intro h; cases ls <;> simp at h hne) := by
  induction ls with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          have hne' : y :: ys ≠ [] := List.cons_ne_nil y ys
          have hsne : sortDesc (y :: ys) ≠ [] := by
            intro h; have := congrArg List.length h; simp [sortDesc_length] at this
          have hsd : (sortDesc (x :: y :: ys)).map f = (insertDesc x (sortDesc (y :: ys))).map f := rfl
          rw [meetNonEmpty_congr hsd _ (by intro h; have := congrArg List.length h; simp [insertDesc_length] at this),
              meetNonEmpty_insertDesc f x (sortDesc (y :: ys)) hsne, ih hne']
          have h' := meetList_append_ne (f x) [] (f y) (ys.map f)
          exact h'.symm

private def splitKraftAux {n : Nat} (cap acc : Nat) : List (WRef n × Nat) → List (WRef n × Nat) × List (WRef n × Nat)
  | [] => ([], [])
  | [x] => ([], [x])
  | x :: tl =>
      if acc + 2 ^ x.2 ≤ cap then
        let res := splitKraftAux cap (acc + 2 ^ x.2) tl
        (x :: res.1, res.2)
      else
        ([], x :: tl)

private theorem splitKraftAux_spec {n : Nat} (cap acc : Nat) (ls : List (WRef n × Nat))
    (hne : ls ≠ []) (hacc : acc ≤ cap) :
    let res := splitKraftAux cap acc ls
    res.1 ++ res.2 = ls ∧ res.2 ≠ [] ∧ acc + kraftWeight res.1 ≤ cap ∧
    (res.2.length = 1 ∨ ∃ y rRest, res.2 = y :: rRest ∧ cap < acc + kraftWeight res.1 + 2 ^ y.2) := by
  induction ls generalizing acc with
  | nil => exact absurd rfl hne
  | cons x tl ih =>
      cases tl with
      | nil =>
          dsimp only [splitKraftAux, List.nil_append, kraftWeight_nil, Nat.add_zero]
          exact ⟨rfl, List.cons_ne_nil _ _, hacc, Or.inl rfl⟩
      | cons y ys =>
          dsimp only [splitKraftAux]
          by_cases hle : acc + 2 ^ x.2 ≤ cap
          · simp only [hle, ite_true]
            have hsub := ih (acc + 2 ^ x.2) (List.cons_ne_nil y ys) hle
            refine ⟨by simp [hsub.1], hsub.2.1, by rw [kraftWeight_cons]; omega, ?_⟩
            rcases hsub.2.2.2 with h1 | ⟨z, rz, hzr, hgt⟩
            · exact Or.inl h1
            · exact Or.inr ⟨z, rz, hzr, by rw [kraftWeight_cons]; omega⟩
          · simp only [hle, ite_false]
            dsimp only [List.nil_append, kraftWeight_nil, Nat.add_zero]
            exact ⟨rfl, List.cons_ne_nil _ _, hacc, Or.inr ⟨x, y :: ys, rfl, by omega⟩⟩

private theorem dvd_kraftWeight_of_le {n : Nat} (d : Nat) (ls : List (WRef n × Nat))
    (hle : ∀ p ∈ ls, d ≤ p.2) : 2 ^ d ∣ kraftWeight ls := by
  induction ls with
  | nil => exact ⟨0, rfl⟩
  | cons x xs ih =>
      rw [kraftWeight_cons]
      have h1 : 2 ^ d ∣ 2 ^ x.2 := by
        have hxd : d ≤ x.2 := hle x (List.Mem.head _)
        refine ⟨2 ^ (x.2 - d), ?_⟩
        rw [← Nat.pow_add, Nat.add_sub_cancel' hxd]
      have h2 : 2 ^ d ∣ kraftWeight xs := ih (fun p hp => hle p (List.Mem.tail _ hp))
      exact Nat.dvd_add h1 h2

private def splitKraft {n : Nat} (ls : List (WRef n × Nat)) : List (WRef n × Nat) × List (WRef n × Nat) :=
  match ls with
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: ys =>
      let D := ceilLog2 (kraftWeight (x :: y :: ys))
      let cap := 2 ^ (D - 1)
      if cap ≤ 2 ^ x.2 then ([x], y :: ys)
      else splitKraftAux cap 0 (x :: y :: ys)

private theorem splitKraft_spec {n : Nat} (ls : List (WRef n × Nat))
    (hlen : 2 ≤ ls.length) (hsort : IsSortedDesc ls) :
    let res := splitKraft ls
    let D := ceilLog2 (kraftWeight ls)
    res.1 ++ res.2 = ls ∧ res.1 ≠ [] ∧ res.2 ≠ [] ∧
    res.1.length < ls.length ∧ res.2.length < ls.length ∧
    1 ≤ D ∧ kraftWeight res.1 ≤ 2 ^ (D - 1) ∧ kraftWeight res.2 ≤ 2 ^ (D - 1) := by
  cases ls with
  | nil => simp only [List.length_nil] at hlen; omega
  | cons x tl =>
      cases tl with
      | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
      | cons y ys =>
          dsimp only [splitKraft]
          let W := kraftWeight (x :: y :: ys)
          let D := ceilLog2 W
          let cap := 2 ^ (D - 1)
          have hW_ge2 : 2 ≤ W := by
            have := kraftWeight_ge_length (x :: y :: ys); simp only [List.length_cons] at this; omega
          have hD_pos : 1 ≤ D := by
            rw [show D = ceilLog2 W from rfl, ceilLog2_eq_succ hW_ge2]; omega
          have hW_le : W ≤ 2 * cap := by
            have h1 : W ≤ 2 ^ D := le_pow_ceilLog2 W
            have h2 : 2 ^ D = 2 * cap := by
              show 2 ^ D = 2 * 2 ^ (D - 1)
              conv => lhs; rw [show D = (D - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
            omega
          by_cases hbig : cap ≤ 2 ^ x.2
          · simp only [show (2 ^ (ceilLog2 (kraftWeight (x :: y :: ys)) - 1) ≤ 2 ^ x.2) ↔ (cap ≤ 2 ^ x.2) from Iff.rfl, hbig, ite_true]
            have htl_pos : 1 ≤ kraftWeight (y :: ys) := by
              have := kraftWeight_ge_length (y :: ys); simp only [List.length_cons] at this; omega
            have hx_lt : 2 ^ x.2 < 2 * cap := by
              have hW_eq : W = 2 ^ x.2 + kraftWeight (y :: ys) := kraftWeight_cons x (y :: ys)
              omega
            have hx_le_cap : 2 ^ x.2 ≤ cap := by
              have hlt_exp : x.2 < D := by
                by_cases hge : D ≤ x.2
                · exfalso; have hpow := Nat.pow_le_pow_right (n := 2) (by omega) hge
                  have h2 : 2 ^ D = 2 * cap := by
                    show 2 ^ D = 2 * 2 ^ (D - 1)
                    conv => lhs; rw [show D = (D - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
                  omega
                · omega
              exact Nat.pow_le_pow_right (by omega) (by omega)
            have hW_eq : W = 2 ^ x.2 + kraftWeight (y :: ys) := kraftWeight_cons x (y :: ys)
            refine ⟨rfl, List.cons_ne_nil _ _, List.cons_ne_nil _ _,
              by simp only [List.length_cons, List.length_nil]; omega,
              by simp only [List.length_cons]; omega, hD_pos, ?_, ?_⟩
            · dsimp only [kraftWeight, sumNat]; rw [Nat.add_zero]; exact hx_le_cap
            · change kraftWeight (y :: ys) ≤ cap; omega
          · simp only [show (2 ^ (ceilLog2 (kraftWeight (x :: y :: ys)) - 1) ≤ 2 ^ x.2) ↔ (cap ≤ 2 ^ x.2) from Iff.rfl, hbig, ite_false]
            have haux := splitKraftAux_spec cap 0 (x :: y :: ys) (List.cons_ne_nil _ _) (Nat.zero_le _)
            have hLne : (splitKraftAux cap 0 (x :: y :: ys)).1 ≠ [] := by
              have hle' : 0 + 2 ^ x.2 ≤ cap := by omega
              unfold splitKraftAux; dsimp only; simp only [hle', ite_true]; exact List.cons_ne_nil _ _
            have hlen_sum : (splitKraftAux cap 0 (x :: y :: ys)).1.length + (splitKraftAux cap 0 (x :: y :: ys)).2.length = (x :: y :: ys).length := by
              rw [← List.length_append, haux.1]
            have hLpos : 1 ≤ (splitKraftAux cap 0 (x :: y :: ys)).1.length := by
              cases h : (splitKraftAux cap 0 (x :: y :: ys)).1 with
              | nil => exact absurd h hLne
              | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
            have hRpos : 1 ≤ (splitKraftAux cap 0 (x :: y :: ys)).2.length := by
              cases h : (splitKraftAux cap 0 (x :: y :: ys)).2 with
              | nil => exact absurd h haux.2.1
              | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
            have hR_le : kraftWeight (splitKraftAux cap 0 (x :: y :: ys)).2 ≤ cap := by
              rcases haux.2.2.2 with h1 | ⟨z, rz, hzr, hgt⟩
              · cases hR : (splitKraftAux cap 0 (x :: y :: ys)).2 with
                | nil => rw [hR] at h1; simp only [List.length_nil] at h1; cases h1
                | cons u us =>
                    cases us with
                    | cons _ _ => rw [hR] at h1; simp only [List.length_cons] at h1; omega
                    | nil =>
                        have hu_mem : u ∈ x :: y :: ys := by
                          rw [← haux.1, hR]; exact List.mem_append_right _ (List.Mem.head _)
                        have hu_le : u.2 ≤ x.2 := by
                          rcases List.mem_cons.mp hu_mem with rfl | hm
                          · exact Nat.le_refl _
                          · exact hsort.1 u hm
                        have hpow : 2 ^ u.2 ≤ 2 ^ x.2 := Nat.pow_le_pow_right (by omega) hu_le
                        simp only [kraftWeight, sumNat, Nat.add_zero]; omega
              · have hsort' : IsSortedDesc ((splitKraftAux cap 0 (x :: y :: ys)).1 ++ (z :: rz)) := by
                  rw [← hzr, haux.1]; exact hsort
                have ⟨_, _, hge⟩ := isSortedDesc_append hsort'
                have hdvdL : 2 ^ z.2 ∣ kraftWeight (splitKraftAux cap 0 (x :: y :: ys)).1 :=
                  dvd_kraftWeight_of_le z.2 _ (fun p hp => hge p hp z (List.Mem.head _))
                have hz_mem : z ∈ x :: y :: ys := by
                  rw [← haux.1, hzr]; exact List.mem_append_right _ (List.Mem.head _)
                have hz_le_x : z.2 ≤ x.2 := by
                  rcases List.mem_cons.mp hz_mem with rfl | hm
                  · exact Nat.le_refl _
                  · exact hsort.1 z hm
                have hzx : 2 ^ z.2 < cap := by
                  have := Nat.pow_le_pow_right (n := 2) (by omega) hz_le_x; omega
                have hz_lt_D1 : z.2 < D - 1 := by
                  by_cases hge' : D - 1 ≤ z.2
                  · exfalso; have := Nat.pow_le_pow_right (n := 2) (by omega) hge'; omega
                  · omega
                have hdvdCap : 2 ^ z.2 ∣ cap := by
                  refine ⟨2 ^ ((D - 1) - z.2), ?_⟩
                  show cap = 2 ^ z.2 * 2 ^ ((D - 1) - z.2)
                  rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hz_lt_D1)]
                obtain ⟨q1, hq1⟩ := hdvdL
                obtain ⟨q2, hq2⟩ := hdvdCap
                have hm_pos : 0 < 2 ^ z.2 := Nat.one_le_two_pow
                have hL_le_cap : kraftWeight (splitKraftAux cap 0 (x :: y :: ys)).1 ≤ cap := by
                  have := haux.2.2.1; omega
                have hq1_le : q1 ≤ q2 := by
                  by_cases hlt : q2 < q1
                  · exfalso; have : q2 * 2 ^ z.2 < q1 * 2 ^ z.2 := Nat.mul_lt_mul_of_pos_right hlt hm_pos
                    rw [Nat.mul_comm q1 _, Nat.mul_comm q2 _] at this; omega
                  · omega
                have hq2_lt : q2 < q1 + 1 := by
                  by_cases hge' : q1 + 1 ≤ q2
                  · exfalso; have : (q1 + 1) * 2 ^ z.2 ≤ q2 * 2 ^ z.2 := Nat.mul_le_mul_right _ hge'
                    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q1 _, Nat.mul_comm q2 _] at this; omega
                  · omega
                have hL_eq_cap : kraftWeight (splitKraftAux cap 0 (x :: y :: ys)).1 = cap := by
                  rw [hq1, hq2, show q1 = q2 by omega]
                have hW_split : W = kraftWeight (splitKraftAux cap 0 (x :: y :: ys)).1 + kraftWeight (splitKraftAux cap 0 (x :: y :: ys)).2 := by
                  show kraftWeight (x :: y :: ys) = _
                  conv => lhs; rw [← haux.1]
                  exact kraftWeight_append _ _
                omega
            refine ⟨haux.1, hLne, haux.2.1, ?_, ?_, hD_pos, ?_, hR_le⟩
            · change (splitKraftAux cap 0 (x :: y :: ys)).1.length < (x :: y :: ys).length; omega
            · change (splitKraftAux cap 0 (x :: y :: ys)).2.length < (x :: y :: ys).length; omega
            · have := haux.2.2.1; change kraftWeight (splitKraftAux cap 0 (x :: y :: ys)).1 ≤ cap; omega

private def pushMeetWKraftSorted {n : Nat} (gs : List (WGate n)) (ls : List (WRef n × Nat))
    (hne : ls ≠ []) : List (WGate n) × WRef n :=
  match hls : ls with
  | [] => absurd rfl hne
  | [p] => (gs, p.1)
  | x :: y :: ys =>
      let sp := splitKraft (x :: y :: ys)
      if h : sp.1 ≠ [] ∧ sp.2 ≠ [] ∧ sp.1.length < (x :: y :: ys).length ∧ sp.2.length < (x :: y :: ys).length then
        let r1 := pushMeetWKraftSorted gs sp.1 h.1
        let r2 := pushMeetWKraftSorted r1.1 sp.2 h.2.1
        (r2.1 ++ [⟨false, r1.2, r2.2⟩], (.inr r2.1.length, false))
      else
        (gs, x.1)
termination_by ls.length
decreasing_by
  · exact h.2.2.1
  · exact h.2.2.2

/-- Kraft-weighted balanced binary meet scheduler: given a non-empty list of `(wire, depth_bound)` pairs,
    appends exactly `tl.length` meet gates computing their exact meet at binary depth
    `≤ ceilLog2 (2 ^ hd.2 + sumNat (fun p => 2 ^ p.2) tl)`. -/
def pushMeetWKraft {n : Nat} (gs : List (WGate n)) (hd : WRef n × Nat) (tl : List (WRef n × Nat)) :
    List (WGate n) × WRef n :=
  pushMeetWKraftSorted gs (sortDesc (hd :: tl)) (by
    intro h; have := congrArg List.length h; simp [sortDesc_length] at this)

private theorem pushMeetWKraftSorted_spec {n : Nat} (ls : List (WRef n × Nat)) (hne : ls ≠ [])
    (hsort : IsSortedDesc ls) (gs : List (WGate n)) (hwf : wfWList gs)
    (hrefs : ∀ p ∈ ls, p.1.wf gs.length ∧ wRefDepth gs p.1 ≤ p.2) :
    let res := pushMeetWKraftSorted gs ls hne
    (∃ suf, res.1 = gs ++ suf ∧ suf.length = ls.length - 1) ∧
    wfWList res.1 ∧ res.2.wf res.1.length ∧
    wRefDepth res.1 res.2 ≤ ceilLog2 (kraftWeight ls) ∧
    (∀ (k : Nat) (env : Fin n → Mk k),
      evalWRef env res.1 res.2 =
        meetNonEmpty (ls.map (fun p => evalWRef env gs p.1))
          (by intro h; cases ls <;> simp at h hne)) := by
  induction hlen : ls.length using Nat.strongRecOn generalizing gs ls with
  | ind m ih =>
      cases ls with
      | nil => exact absurd rfl hne
      | cons x tl =>
          cases tl with
          | nil =>
              have hres1 : pushMeetWKraftSorted gs [x] hne = (gs, x.1) := by
                rw [pushMeetWKraftSorted]
              rw [hres1]
              have hx := hrefs x (List.Mem.head _)
              refine ⟨⟨[], by simp, by simp [← hlen]⟩, hwf, hx.1, ?_, fun _ _ => rfl⟩
              rw [show kraftWeight [x] = 2 ^ x.2 by simp [kraftWeight, sumNat], ceilLog2_pow_two]
              exact hx.2
          | cons y ys =>
              have hge2 : 2 ≤ (x :: y :: ys).length := by simp
              have hsp := splitKraft_spec (x :: y :: ys) hge2 hsort
              let sp := splitKraft (x :: y :: ys)
              have hcond : sp.1 ≠ [] ∧ sp.2 ≠ [] ∧ sp.1.length < (x :: y :: ys).length ∧ sp.2.length < (x :: y :: ys).length :=
                ⟨hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩
              have hsort_both : IsSortedDesc sp.1 ∧ IsSortedDesc sp.2 := by
                have h := isSortedDesc_append (l1 := sp.1) (l2 := sp.2) (by rw [hsp.1]; exact hsort)
                exact ⟨h.1, h.2.1⟩
              obtain ⟨⟨suf1, hsuf1, hlen1⟩, h1_wf, h1_rwf, h1_dep, h1_ev⟩ := ih sp.1.length (by rw [← hlen]; exact hcond.2.2.1) sp.1 hcond.1 hsort_both.1 gs hwf
                (fun p hp => hrefs p (by rw [← hsp.1]; exact List.mem_append_left sp.2 hp)) rfl
              let r1 := pushMeetWKraftSorted gs sp.1 hcond.1
              have hle1 : gs.length ≤ r1.1.length := by rw [hsuf1, List.length_append]; exact Nat.le_add_right _ _
              obtain ⟨⟨suf2, hsuf2, hlen2⟩, h2_wf, h2_rwf, h2_dep, h2_ev⟩ := ih sp.2.length (by rw [← hlen]; exact hcond.2.2.2) sp.2 hcond.2.1 hsort_both.2 r1.1 h1_wf
                (fun p hp => by
                  have h0 := hrefs p (by rw [← hsp.1]; exact List.mem_append_right sp.1 hp)
                  exact ⟨WRef.wf_mono hle1 h0.1, by rw [hsuf1, wRefDepth_append_left gs suf1 h0.1]; exact h0.2⟩) rfl
              let r2 := pushMeetWKraftSorted r1.1 sp.2 hcond.2.1
              have hle2 : r1.1.length ≤ r2.1.length := by rw [hsuf2, List.length_append]; exact Nat.le_add_right _ _
              have hsp_len : sp.1.length + sp.2.length = (x :: y :: ys).length := by
                rw [← List.length_append, hsp.1]
              have hLpos : 1 ≤ sp.1.length := by
                cases h' : sp.1 with
                | nil => exact absurd h' hcond.1
                | cons _ _ => simp
              have hRpos : 1 ≤ sp.2.length := by
                cases h' : sp.2 with
                | nil => exact absurd h' hcond.2.1
                | cons _ _ => simp
              have hr1_wf2 : r1.2.wf r2.1.length := WRef.wf_mono hle2 h1_rwf
              have hgt_wf : wfWList (r2.1 ++ [⟨false, r1.2, r2.2⟩]) :=
                wfWList_snoc h2_wf hr1_wf2 h2_rwf
              have hres_eq : pushMeetWKraftSorted gs (x :: y :: ys) hne =
                  (r2.1 ++ [⟨false, r1.2, r2.2⟩], (.inr r2.1.length, false)) := by
                conv => lhs; unfold pushMeetWKraftSorted
                dsimp only; rw [dite_eq_left hcond]
              rw [hres_eq]
              refine ⟨⟨suf1 ++ suf2 ++ [⟨false, r1.2, r2.2⟩],
                  by rw [hsuf2, hsuf1]; simp [List.append_assoc],
                  by simp [hlen1, hlen2]; omega⟩,
                hgt_wf, by simp [WRef.wf], ?_, ?_⟩
              · simp only [wRefDepth]
                rw [wGateDepth_snoc_last r2.1 ⟨false, r1.2, r2.2⟩ hr1_wf2 h2_rwf]
                have hd1 : wRefDepth r2.1 r1.2 ≤ ceilLog2 (kraftWeight (x :: y :: ys)) - 1 := by
                  rw [hsuf2, wRefDepth_append_left r1.1 suf2 h1_rwf]
                  exact Nat.le_trans h1_dep (ceilLog2_le_of_le_pow hsp.2.2.2.2.2.2.1)
                have hd2 : wRefDepth r2.1 r2.2 ≤ ceilLog2 (kraftWeight (x :: y :: ys)) - 1 :=
                  Nat.le_trans h2_dep (ceilLog2_le_of_le_pow hsp.2.2.2.2.2.2.2)
                have hD1 : 1 ≤ ceilLog2 (kraftWeight (x :: y :: ys)) := hsp.2.2.2.2.2.1
                have hmx := Nat.max_le.mpr ⟨hd1, hd2⟩
                dsimp only; omega
              · intro k env
                simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
                rw [evalWList_snoc_last env r2.1 ⟨false, r1.2, r2.2⟩ hr1_wf2 h2_rwf]
                simp only [Bool.false_eq_true, ite_false]
                rw [hsuf2, evalWRef_append_left env r1.1 suf2 h1_rwf, ← hsuf2]
                rw [h1_ev k env, h2_ev k env]
                have hmap2 : sp.2.map (fun p => evalWRef env r1.1 p.1) = sp.2.map (fun p => evalWRef env gs p.1) := by
                  apply List.map_congr_left; intro p hp
                  rw [hsuf1, evalWRef_append_left env gs suf1 (hrefs p (by rw [← hsp.1]; exact List.mem_append_right sp.1 hp)).1]
                have hne1m : sp.1.map (fun p => evalWRef env gs p.1) ≠ [] := by
                  intro h; cases h' : sp.1 <;> simp [h'] at h hcond
                have hne2m : sp.2.map (fun p => evalWRef env gs p.1) ≠ [] := by
                  intro h; cases h' : sp.2 <;> simp [h'] at h hcond
                have hmeq : meetNonEmpty (sp.2.map (fun p => evalWRef env r1.1 p.1)) (by intro h; cases h' : sp.2 <;> simp [h'] at h hcond) =
                    meetNonEmpty (sp.2.map (fun p => evalWRef env gs p.1)) hne2m := by
                  congr 1
                rw [hmeq, ← meetNonEmpty_append _ _ hne1m hne2m]
                have hlist : sp.1.map (fun p => evalWRef env gs p.1) ++ sp.2.map (fun p => evalWRef env gs p.1) =
                    (x :: y :: ys).map (fun p => evalWRef env gs p.1) := by
                  rw [← List.map_append, hsp.1]
                congr 1

theorem pushMeetWKraft_spec {n : Nat} (gs : List (WGate n)) (hd : WRef n × Nat) (tl : List (WRef n × Nat))
    (hwf : wfWList gs) (hhd : hd.1.wf gs.length ∧ wRefDepth gs hd.1 ≤ hd.2)
    (htl : ∀ p ∈ tl, p.1.wf gs.length ∧ wRefDepth gs p.1 ≤ p.2) :
    let res := pushMeetWKraft gs hd tl
    (∃ suf, res.1 = gs ++ suf ∧ suf.length = tl.length) ∧
    wfWList res.1 ∧ res.2.wf res.1.length ∧
    wRefDepth res.1 res.2 ≤ ceilLog2 (2 ^ hd.2 + sumNat (fun p => 2 ^ p.2) tl) ∧
    (∀ (k : Nat) (env : Fin n → Mk k),
      evalWRef env res.1 res.2 =
        meetList (evalWRef env gs hd.1) (tl.map (fun p => evalWRef env gs p.1))) := by
  have hspec := pushMeetWKraftSorted_spec (sortDesc (hd :: tl))
    (by intro h; have := congrArg List.length h; simp [sortDesc_length] at this)
    (sortDesc_sorted (hd :: tl)) gs hwf (fun p hp => by
      rcases List.mem_cons.mp ((sortDesc_mem_iff _ p).mp hp) with rfl | hm
      · exact hhd
      · exact htl p hm)
  obtain ⟨⟨suf, hsuf, hlen⟩, hwf', hrwf, hdep, hev⟩ := hspec
  refine ⟨⟨suf, hsuf, by rw [hlen, sortDesc_length]; simp⟩, hwf', hrwf, ?_, ?_⟩
  · rw [sortDesc_kraftWeight] at hdep; exact hdep
  · intro k env
    unfold pushMeetWKraft
    rw [hev k env, meetNonEmpty_sortDesc (fun p => evalWRef env gs p.1) (hd :: tl) (List.cons_ne_nil _ _)]
    rfl

private theorem list_getElem_of_append {α : Type} {l a b : List α} (h : l = a ++ b)
    {i : Nat} (hi : i < l.length) (ha : i < a.length) : l[i]'hi = a[i]'ha := by
  subst h; exact List.getElem_append_left ha

private theorem pushMeetWKraftSorted_lp_and_no_join {n : Nat} (ls : List (WRef n × Nat)) (hne : ls ≠ [])
    (hsort : IsSortedDesc ls) (gs : List (WGate n)) (hwf : wfWList gs)
    (hrefs : ∀ p ∈ ls, p.1.wf gs.length ∧ wRefDepth gs p.1 ≤ p.2) :
    let res := pushMeetWKraftSorted gs ls hne
    (lpWList gs → (∀ p ∈ ls, p.1.lp) → lpWList res.1 ∧ res.2.lp) ∧
    (∀ (j : Nat) (hj : j < res.1.length), gs.length ≤ j → (res.1[j]'hj).isJoin = false) := by
  induction hlen : ls.length using Nat.strongRecOn generalizing gs ls with
  | ind m ih =>
      cases ls with
      | nil => exact absurd rfl hne
      | cons x tl =>
          cases tl with
          | nil =>
              have hres1 : pushMeetWKraftSorted gs [x] hne = (gs, x.1) := by rw [pushMeetWKraftSorted]
              rw [hres1]
              exact ⟨fun hlp hls => ⟨hlp, hls x (List.Mem.head _)⟩, fun j hj hge => absurd hge (Nat.not_le_of_lt hj)⟩
          | cons y ys =>
              have hge2 : 2 ≤ (x :: y :: ys).length := by simp
              have hsp := splitKraft_spec (x :: y :: ys) hge2 hsort
              let sp := splitKraft (x :: y :: ys)
              have hcond : sp.1 ≠ [] ∧ sp.2 ≠ [] ∧ sp.1.length < (x :: y :: ys).length ∧ sp.2.length < (x :: y :: ys).length :=
                ⟨hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩
              have hsort_both : IsSortedDesc sp.1 ∧ IsSortedDesc sp.2 := by
                have h := isSortedDesc_append (l1 := sp.1) (l2 := sp.2) (by rw [hsp.1]; exact hsort)
                exact ⟨h.1, h.2.1⟩
              obtain ⟨⟨suf1, hsuf1, _⟩, h1_wf, h1_rwf, _, _⟩ := pushMeetWKraftSorted_spec sp.1 hcond.1 hsort_both.1 gs hwf
                (fun p hp => hrefs p (by rw [← hsp.1]; exact List.mem_append_left sp.2 hp))
              let r1 := pushMeetWKraftSorted gs sp.1 hcond.1
              have hle1 : gs.length ≤ r1.1.length := by rw [hsuf1, List.length_append]; exact Nat.le_add_right _ _
              have hih1 := ih sp.1.length (by rw [← hlen]; exact hcond.2.2.1) sp.1 hcond.1 hsort_both.1 gs hwf
                (fun p hp => hrefs p (by rw [← hsp.1]; exact List.mem_append_left sp.2 hp)) rfl
              obtain ⟨⟨suf2, hsuf2, _⟩, _, _, _, _⟩ := pushMeetWKraftSorted_spec sp.2 hcond.2.1 hsort_both.2 r1.1 h1_wf
                (fun p hp => by
                  have h0 := hrefs p (by rw [← hsp.1]; exact List.mem_append_right sp.1 hp)
                  exact ⟨WRef.wf_mono hle1 h0.1, by rw [hsuf1, wRefDepth_append_left gs suf1 h0.1]; exact h0.2⟩)
              let r2 := pushMeetWKraftSorted r1.1 sp.2 hcond.2.1
              have hih2 := ih sp.2.length (by rw [← hlen]; exact hcond.2.2.2) sp.2 hcond.2.1 hsort_both.2 r1.1 h1_wf
                (fun p hp => by
                  have h0 := hrefs p (by rw [← hsp.1]; exact List.mem_append_right sp.1 hp)
                  exact ⟨WRef.wf_mono hle1 h0.1, by rw [hsuf1, wRefDepth_append_left gs suf1 h0.1]; exact h0.2⟩) rfl
              have hres_eq : pushMeetWKraftSorted gs (x :: y :: ys) hne =
                  (r2.1 ++ [⟨false, r1.2, r2.2⟩], (.inr r2.1.length, false)) := by
                conv => lhs; unfold pushMeetWKraftSorted
                dsimp only; rw [dite_eq_left hcond]
              rw [hres_eq]
              refine ⟨fun hlp hls => ?_, fun j hj hge => ?_⟩
              · have ⟨h1_lp, h1_rlp⟩ := hih1.1 hlp (fun p hp => hls p (by rw [← hsp.1]; exact List.mem_append_left sp.2 hp))
                have ⟨h2_lp, h2_rlp⟩ := hih2.1 h1_lp (fun p hp => hls p (by rw [← hsp.1]; exact List.mem_append_right sp.1 hp))
                exact ⟨lpWList_snoc h2_lp h1_rlp h2_rlp, rfl⟩
              · by_cases hlt2 : j < r2.1.length
                · rw [List.getElem_append_left hlt2]
                  by_cases hlt1 : j < r1.1.length
                  · have hget : r2.1[j]'hlt2 = r1.1[j]'hlt1 := list_getElem_of_append hsuf2 hlt2 hlt1
                    rw [hget]; exact hih1.2 j hlt1 hge
                  · exact hih2.2 j hlt2 (Nat.le_of_not_lt hlt1)
                · simp only [List.length_append, List.length_singleton] at hj
                  have heq : j = r2.1.length := by omega
                  subst heq; rw [List.getElem_append_right (Nat.le_refl _)]; simp

private theorem pushMeetWKraft_lp_and_no_join {n : Nat} (gs : List (WGate n)) (hd : WRef n × Nat)
    (tl : List (WRef n × Nat)) (hwf : wfWList gs)
    (hhd : hd.1.wf gs.length ∧ wRefDepth gs hd.1 ≤ hd.2)
    (htl : ∀ p ∈ tl, p.1.wf gs.length ∧ wRefDepth gs p.1 ≤ p.2) :
    let res := pushMeetWKraft gs hd tl
    (lpWList gs → hd.1.lp → (∀ p ∈ tl, p.1.lp) → lpWList res.1 ∧ res.2.lp) ∧
    (∀ (j : Nat) (hj : j < res.1.length), gs.length ≤ j → (res.1[j]'hj).isJoin = false) := by
  have hspec := pushMeetWKraftSorted_lp_and_no_join (sortDesc (hd :: tl))
    (by intro h; have := congrArg List.length h; simp [sortDesc_length] at this)
    (sortDesc_sorted (hd :: tl)) gs hwf (fun p hp => by
      rcases List.mem_cons.mp ((sortDesc_mem_iff _ p).mp hp) with rfl | hm
      · exact hhd
      · exact htl p hm)
  refine ⟨fun hlp hhd_lp htl_lp => hspec.1 hlp (fun p hp => by
    rcases List.mem_cons.mp ((sortDesc_mem_iff _ p).mp hp) with rfl | hm
    · exact hhd_lp
    · exact htl_lp p hm), hspec.2⟩

private def pushBlockConjKraft {k n : Nat} (g : Cell k n) (neg : Bool) (r : Fin g.blocks)
    (gs : List (WGate n)) : List (WGate n) × WRef n :=
  let bl := blockLitRefs g neg r
  pushMeetWKraft gs (bl.1, 0) (bl.2.map (fun wr => (wr, 0)))

private theorem pushBlockConjKraft_spec {k n : Nat} (g : Cell k n) (neg : Bool) (r : Fin g.blocks)
    (gs : List (WGate n)) (hwf : wfWList gs) :
    let res := pushBlockConjKraft g neg r gs
    (∃ suf, res.1 = gs ++ suf ∧ suf.length = g.blockSize r - 1) ∧
    wfWList res.1 ∧ res.2.wf res.1.length ∧
    wRefDepth res.1 res.2 ≤ ceilLog2 (g.blockSize r) ∧
    (∀ x : Word k n, evalWRef (embed x) res.1 res.2 = Mk.invPBool neg (blockVal g x r)) := by
  have hbl0 : ((blockLitRefs g neg r).1, 0).1.wf gs.length ∧ wRefDepth gs ((blockLitRefs g neg r).1, 0).1 ≤ 0 := by
    unfold blockLitRefs; cases g.blockList r <;> exact ⟨trivial, Nat.le_refl 0⟩
  have hblt : ∀ p ∈ (blockLitRefs g neg r).2.map (fun wr => (wr, 0)), p.1.wf gs.length ∧ wRefDepth gs p.1 ≤ p.2 := by
    intro p hp; rcases List.mem_map.mp hp with ⟨wr, hwr, rfl⟩
    unfold blockLitRefs at hwr; cases hbl : g.blockList r with
    | nil => rw [hbl] at hwr; cases hwr
    | cons _ _ => rw [hbl] at hwr; rcases List.mem_map.mp hwr with ⟨_, _, rfl⟩; exact ⟨trivial, Nat.le_refl 0⟩
  have hspec := pushMeetWKraft_spec gs ((blockLitRefs g neg r).1, 0) ((blockLitRefs g neg r).2.map (fun wr => (wr, 0))) hwf hbl0 hblt
  obtain ⟨⟨suf, hsuf, hlen⟩, hwf', hrwf, hdep, hev⟩ := hspec
  have hlen_bl : (blockLitRefs g neg r).2.length = g.blockSize r - 1 := by
    unfold blockLitRefs Cell.blockSize; cases g.blockList r <;> simp
  have hsum_one : sumNat (fun p : WRef n × Nat => 2 ^ p.2) ((blockLitRefs g neg r).2.map (fun wr => (wr, 0))) =
      (blockLitRefs g neg r).2.length := by
    have haux : ∀ l : List (WRef n), sumNat (fun p : WRef n × Nat => 2 ^ p.2) (l.map (fun wr => (wr, 0))) = l.length := fun l => by
      induction l with | nil => rfl | cons _ tl ih => simp [sumNat, ih]; omega
    exact haux _
  refine ⟨⟨suf, hsuf, by rw [hlen, List.length_map, hlen_bl]⟩, hwf', hrwf, ?_, ?_⟩
  · have hpos := g.blockSize_pos r
    rw [hsum_one, hlen_bl, Nat.pow_zero, show 1 + (g.blockSize r - 1) = g.blockSize r by omega] at hdep
    exact hdep
  · intro x
    unfold pushBlockConjKraft
    rw [hev k (embed x), List.map_map]
    unfold blockLitRefs blockVal
    cases hbl : g.blockList r with
    | nil => exact absurd hbl (g.blockList_ne_nil r)
    | cons j js =>
        have heq1 : evalWRef (embed x) gs (.inl j, xor neg (g.coordSign j)) = Mk.invPBool neg (normVal g x j) := by
          dsimp only [evalWRef, normVal]; rw [Mk.invPBool_invPBool]
        have heq2 : (js.map (fun u => (.inl u, xor neg (g.coordSign u)))).map ((fun p : WRef n × Nat => evalWRef (embed x) gs p.1) ∘ fun wr => (wr, 0)) =
            (js.map (normVal g x)).map (Mk.invPBool neg) := by
          rw [List.map_map, List.map_map]; apply List.map_congr_left; intro u _
          dsimp only [Function.comp, evalWRef, normVal]; rw [Mk.invPBool_invPBool]
        rw [heq1, heq2, ← meetList_invPBool]

private def pushNeutGuardKraft {n : Nat} (gs : List (WGate n)) (v0 : Fin n) (vs : List (Fin n)) :
    List (WGate n) × WRef n :=
  pushMeetWKraft gs ((.inl v0, true), 0) (((.inl v0, false), 0) :: vs.map (fun v => ((.inl v, false), 0)))

private theorem pushNeutGuardKraft_spec {n : Nat} (gs : List (WGate n)) (v0 : Fin n) (vs : List (Fin n))
    (hwf : wfWList gs) :
    let res := pushNeutGuardKraft gs v0 vs
    (∃ suf, res.1 = gs ++ suf ∧ suf.length = vs.length + 1) ∧
    wfWList res.1 ∧ res.2.wf res.1.length ∧
    wRefDepth res.1 res.2 ≤ ceilLog2 (vs.length + 2) ∧
    (∀ (k : Nat) (x : Word k n), evalWRef (embed x) res.1 res.2 = neutVal x v0 vs) := by
  have hspec := pushMeetWKraft_spec gs ((.inl v0, true), 0)
    (((.inl v0, false), 0) :: vs.map (fun v => ((.inl v, false), 0))) hwf ⟨trivial, Nat.le_refl 0⟩
    (fun p hp => by
      cases hp with
      | head => exact ⟨trivial, Nat.le_refl 0⟩
      | tail _ hm => rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; exact ⟨trivial, Nat.le_refl 0⟩)
  obtain ⟨⟨suf, hsuf, hlen⟩, hwf', hrwf, hdep, hev⟩ := hspec
  have hsum : sumNat (fun p : WRef n × Nat => 2 ^ p.2) (((.inl v0, false), 0) :: vs.map (fun v => ((.inl v, false), 0))) = vs.length + 1 := by
    have haux : ∀ l : List (Fin n), sumNat (fun p : WRef n × Nat => 2 ^ p.2) (l.map (fun v => ((.inl v, false), 0))) = l.length := fun l => by
      induction l with | nil => rfl | cons _ tl ih => simp [sumNat, ih]; omega
    simp [sumNat, haux]; omega
  refine ⟨⟨suf, hsuf, by simpa using hlen⟩, hwf', hrwf, ?_, ?_⟩
  · rw [hsum, Nat.pow_zero, show 1 + (vs.length + 1) = vs.length + 2 by omega] at hdep
    exact hdep
  · intro k x; unfold pushNeutGuardKraft; rw [hev k (embed x)]; unfold neutVal
    simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map]; rfl

private theorem pushBlockConjKraft_lp_and_no_join {k n : Nat} (g : Cell k n) (neg : Bool) (r : Fin g.blocks)
    (gs : List (WGate n)) (hwf : wfWList gs) :
    let res := pushBlockConjKraft g neg r gs
    (lpWList gs → lpWList res.1 ∧ res.2.lp) ∧
    (∀ (j : Nat) (hj : j < res.1.length), gs.length ≤ j → (res.1[j]'hj).isJoin = false) := by
  have hbl0 : ((blockLitRefs g neg r).1, 0).1.wf gs.length ∧ wRefDepth gs ((blockLitRefs g neg r).1, 0).1 ≤ 0 := by
    unfold blockLitRefs; cases g.blockList r <;> exact ⟨trivial, Nat.le_refl 0⟩
  have hbl0_lp : (blockLitRefs g neg r).1.lp := by
    unfold blockLitRefs; cases g.blockList r <;> trivial
  have hblt : ∀ p ∈ (blockLitRefs g neg r).2.map (fun wr => (wr, 0)), p.1.wf gs.length ∧ wRefDepth gs p.1 ≤ p.2 := by
    intro p hp; rcases List.mem_map.mp hp with ⟨wr, hwr, rfl⟩
    unfold blockLitRefs at hwr; cases hbl : g.blockList r with
    | nil => rw [hbl] at hwr; cases hwr
    | cons _ _ => rw [hbl] at hwr; rcases List.mem_map.mp hwr with ⟨_, _, rfl⟩; exact ⟨trivial, Nat.le_refl 0⟩
  have hblt_lp : ∀ p ∈ (blockLitRefs g neg r).2.map (fun wr => (wr, 0)), p.1.lp := by
    intro p hp; rcases List.mem_map.mp hp with ⟨wr, hwr, rfl⟩
    unfold blockLitRefs at hwr; cases hbl : g.blockList r with
    | nil => rw [hbl] at hwr; cases hwr
    | cons _ _ => rw [hbl] at hwr; rcases List.mem_map.mp hwr with ⟨_, _, rfl⟩; trivial
  have h := pushMeetWKraft_lp_and_no_join gs ((blockLitRefs g neg r).1, 0) ((blockLitRefs g neg r).2.map (fun wr => (wr, 0))) hwf hbl0 hblt
  exact ⟨fun hlp => h.1 hlp hbl0_lp hblt_lp, h.2⟩

private theorem pushNeutGuardKraft_lp_and_no_join {n : Nat} (gs : List (WGate n)) (v0 : Fin n) (vs : List (Fin n))
    (hwf : wfWList gs) :
    let res := pushNeutGuardKraft gs v0 vs
    (lpWList gs → lpWList res.1 ∧ res.2.lp) ∧
    (∀ (j : Nat) (hj : j < res.1.length), gs.length ≤ j → (res.1[j]'hj).isJoin = false) := by
  have h := pushMeetWKraft_lp_and_no_join gs ((.inl v0, true), 0)
    (((.inl v0, false), 0) :: vs.map (fun v => ((.inl v, false), 0))) hwf ⟨trivial, Nat.le_refl 0⟩
    (fun p hp => by cases hp with | head => exact ⟨trivial, Nat.le_refl 0⟩ | tail _ hm => rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; exact ⟨trivial, Nat.le_refl 0⟩)
  exact ⟨fun hlp => h.1 hlp trivial (fun p hp => by cases hp with | head => trivial | tail _ hm => rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; trivial), h.2⟩

private def pushBlockConjLoopKraft {k n : Nat} (g : Cell k n) :
    List (Fin g.blocks) → List (WGate n) → List (WGate n) × List (WRef n × Nat)
  | [], gs => (gs, [])
  | r :: rs, gs =>
      let res1 := pushBlockConjKraft g false r gs
      let res2 := pushBlockConjLoopKraft g rs res1.1
      (res2.1, (res1.2, ceilLog2 (g.blockSize r)) :: res2.2)

private theorem pushBlockConjLoopKraft_spec {k n : Nat} (g : Cell k n) :
    ∀ (rs : List (Fin g.blocks)) (gs : List (WGate n)), wfWList gs →
      let res := pushBlockConjLoopKraft g rs gs
      (∃ suf, res.1 = gs ++ suf ∧ suf.length = sumNat (fun r => g.blockSize r - 1) rs) ∧
      wfWList res.1 ∧ res.2.length = rs.length ∧
      (∀ (j : Nat) (hj1 : j < rs.length) (hj2 : j < res.2.length),
        (res.2[j]'hj2).1.wf res.1.length ∧ (res.2[j]'hj2).2 = ceilLog2 (g.blockSize (rs[j]'hj1)) ∧
        wRefDepth res.1 (res.2[j]'hj2).1 ≤ (res.2[j]'hj2).2 ∧
        (∀ x : Word k n, evalWRef (embed x) res.1 (res.2[j]'hj2).1 = blockVal g x (rs[j]'hj1)))
  | [], gs, hwf =>
      ⟨⟨[], by simp [pushBlockConjLoopKraft], rfl⟩, hwf, rfl, fun _ h _ => absurd h (Nat.not_lt_zero _)⟩
  | r :: rs, gs, hwf => by
      dsimp only [pushBlockConjLoopKraft]
      obtain ⟨⟨suf1, hsuf1, hlen1⟩, h1_wf, h1_rwf, h1_dep, h1_ev⟩ := pushBlockConjKraft_spec g false r gs hwf
      let res1 := pushBlockConjKraft g false r gs
      obtain ⟨⟨suf2, hsuf2, hlen2⟩, h2_wf, h2_len, h2_get⟩ := pushBlockConjLoopKraft_spec g rs res1.1 h1_wf
      let res2 := pushBlockConjLoopKraft g rs res1.1
      have hle2 : res1.1.length ≤ res2.1.length := by rw [hsuf2, List.length_append]; exact Nat.le_add_right _ _
      refine ⟨⟨suf1 ++ suf2, by rw [hsuf2, hsuf1, List.append_assoc],
          by simp [sumNat, hlen1, hlen2]⟩,
        h2_wf, congrArg Nat.succ h2_len, fun j hj1 hj2 => ?_⟩
      cases j with
      | zero =>
          simp only [List.getElem_cons_zero]
          refine ⟨WRef.wf_mono hle2 h1_rwf, trivial,
            by rw [hsuf2, wRefDepth_append_left res1.1 suf2 h1_rwf]; exact h1_dep,
            fun x => by
              rw [hsuf2, evalWRef_append_left (embed x) res1.1 suf2 h1_rwf]
              simpa [Mk.invPBool] using h1_ev x⟩
      | succ j' =>
          simp only [List.getElem_cons_succ]
          exact h2_get j' (Nat.lt_of_succ_lt_succ hj1) (Nat.lt_of_succ_lt_succ hj2)

/-! #### Regime A: `b = 1` balanced optimal-size constructions -/

private theorem theorem_H_b1 {k n : Nat} (g : Cell k n) (hb1 : g.blocks = 1) :
    ∃ d : Dag n, IsExactGuardDag g d ∧ d.size = exactUnrestrictedDagSize g ∧
      dagDepth d ≤ ceilLog2 (d.size + 1) + 3 := by
  let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  have hr_all : ∀ r : Fin g.blocks, r = r0 := fun r => Fin.ext (by have := r.isLt; simp [r0]; omega)
  have hrm : g.mLen = g.blockSize r0 := by
    have hs := g.sum_blockSize
    have hfr : List.finRange g.blocks = [r0] := by
      refine List.ext_getElem (by simp [hb1]) fun j h1 h2 => ?_
      have hj0 : j = 0 := by simp at h2; exact h2
      subst hj0; exact Fin.ext (by simp [r0])
    rw [hfr] at hs; simp [sumNat] at hs; exact hs.symm
  have hmn := g.hLen_add_mLen
  have hc0_pos : 1 ≤ g.blockSize r0 := g.blockSize_pos r0
  by_cases hh0 : g.hLen = 0
  · -- Subcase `h = 0`: balanced `Z_0`, `G = Z_0 ∨ P Z_0` (`n` gates).
    have hsz_eq : exactUnrestrictedDagSize g = n := by
      unfold exactUnrestrictedDagSize; simp [hb1, hh0]
    obtain ⟨⟨sufZ, hsufZ, hlenZ⟩, h1_wf, h1_rwf, h1_dep, h1_ev⟩ := pushBlockConjKraft_spec g false r0 [] wfWList_nil
    let resZ := pushBlockConjKraft g false r0 []
    let gt : WGate n := ⟨true, resZ.2, resZ.2.flip⟩
    let gs' := resZ.1 ++ [gt]
    have hwf' : wfWList gs' := wfWList_snoc h1_wf h1_rwf (WRef.flip_wf h1_rwf)
    let outR : WRef n := (.inr resZ.1.length, false)
    have houtR : outR.wf gs'.length := by simp [outR, WRef.wf, gs']
    have hlen_gs' : gs'.length = n := by
      dsimp only [gs']; rw [List.length_append, List.length_singleton, hsufZ, List.nil_append, hlenZ]; omega
    refine ⟨compileDag gs' hwf' outR houtR, ?_, by rw [hsz_eq]; exact hlen_gs', ?_⟩
    · apply isExactGuardDag_of_cases
      · intro x hsc
        have ⟨_, hcls, hnf, _⟩ := (sameCell_iff_normVal g x).mp hsc
        rw [eval_compileDag]; simp only [outR, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
        rw [evalWList_snoc_last (embed x) resZ.1 gt h1_rwf (WRef.flip_wf h1_rwf)]
        simp only [gt, ite_true, evalWRef_flip]
        have hz : evalWRef (embed x) resZ.1 resZ.2 = embed x (g.repCoord r0) := by
          have he := h1_ev x; dsimp only [Mk.invPBool] at he; rw [he]
          unfold blockVal; cases hbl : g.blockList r0 with
          | nil => exact absurd hbl (g.blockList_ne_nil r0)
          | cons j js =>
              exact meetList_eq_const (embed x (g.repCoord r0)) (normVal g x j) (js.map (normVal g x))
                (hcls r0 j (by rw [hbl]; exact List.Mem.head _))
                (fun v hv => by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact hcls r0 u (by rw [hbl]; exact List.Mem.tail _ hu))
        rw [hz]; exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf r0))
          (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf r0))) (Mk.invP_ne_self_of_nonFixed _ (hnf r0)).symm
      · intro x hdisj
        rw [eval_compileDag]; simp only [outR, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
        rw [evalWList_snoc_last (embed x) resZ.1 gt h1_rwf (WRef.flip_wf h1_rwf)]
        simp only [gt, ite_true, evalWRef_flip]
        have hz : evalWRef (embed x) resZ.1 resZ.2 = .neut := by
          have he := h1_ev x; dsimp only [Mk.invPBool] at he; rw [he]
          unfold blockVal; cases hbl : g.blockList r0 with
          | nil => exact absurd hbl (g.blockList_ne_nil r0)
          | cons j js =>
              have hme : ∀ u ∈ g.blockList r0, normVal g x u = .neut := fun u hu =>
                (normVal_eq_neut_iff g x u).mpr (hdisj u (g.inBlock_inB_false (List.mem_filter.mp hu).2))
              exact meetList_eq_const .neut (normVal g x j) (js.map (normVal g x))
                (hme j (by rw [hbl]; exact List.Mem.head _))
                (fun v hv => by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact hme u (by rw [hbl]; exact List.Mem.tail _ hu))
        rw [hz]; rfl
      · intro x hns hnd
        rw [eval_compileDag]; simp only [outR, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
        rw [evalWList_snoc_last (embed x) resZ.1 gt h1_rwf (WRef.flip_wf h1_rwf)]
        simp only [gt, ite_true, evalWRef_flip]
        have hz : evalWRef (embed x) resZ.1 resZ.2 = .bot := by
          have he := h1_ev x; dsimp only [Mk.invPBool] at he; rw [he]
          rcases eval_blockVal_cases g x r0 with ⟨hcls, _⟩ | hbot
          · exfalso; apply hns; apply (sameCell_iff_normVal g x).mpr
            refine ⟨(fun v hv => by rw [g.inB_false_of_hLen_zero hh0 v] at hv; cases hv),
                    (fun r => by rw [hr_all r]; exact hcls), fun r => ?_,
                    fun r1 r2 hne => absurd ((hr_all r1).trans (hr_all r2).symm) hne⟩
            rw [hr_all r]
            cases hxr : x (g.repCoord r0) with
            | none =>
                exfalso; apply hnd; intro j hj
                have hjb : g.inBlock r0 j = true := by
                  cases hrj : g.rep j with
                  | none => unfold Cell.inB at hj; rw [hrj] at hj; cases hj
                  | some ob => have hlt := g.orbit_lt_blocks j ob.1 ob.2 hrj; simp [Cell.inBlock, hrj, r0]; omega
                have heq := hcls j (List.mem_filter.mpr ⟨List.mem_finRange j, hjb⟩)
                rw [embed, hxr, embedAtom] at heq; exact (normVal_eq_neut_iff g x j).mp heq
            | some _ => simp [embed, hxr, embedAtom, Mk.isNonFixed]
          · exact hbot
        rw [hz]; rfl
    · rw [dagDepth_compileDag]; simp only [outR, wRefDepth]
      rw [wGateDepth_snoc_last resZ.1 gt h1_rwf (WRef.flip_wf h1_rwf)]
      simp only [gt, wRefDepth_flip, Nat.max_self]
      have hle : g.blockSize r0 ≤ gs'.length + 1 := by omega
      have hdep1 : wRefDepth resZ.1 resZ.2 ≤ ceilLog2 (g.blockSize r0) := h1_dep
      have hmono := ceilLog2_mono hle
      change 1 + wRefDepth resZ.1 resZ.2 ≤ ceilLog2 (gs'.length + 1) + 3
      omega
  · -- Subcases `h ≥ 1`
    cases hnl : g.neutralList with
    | nil => exfalso; apply hh0; unfold Cell.hLen; rw [hnl]; rfl
    | cons v0 vs =>
        have hhh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
        have hnl_iff : ∀ v : Fin n, g.inB v = true ↔ v ∈ v0 :: vs := fun v => by
          rw [← hnl]; exact ⟨fun h => List.mem_filter.mpr ⟨List.mem_finRange v, h⟩, fun h => (List.mem_filter.mp h).2⟩
        obtain ⟨⟨sufE, hsufE, hlenE⟩, hE_wf, hE_rwf, hE_dep, hE_ev⟩ := pushNeutGuardKraft_spec ([] : List (WGate n)) v0 vs wfWList_nil
        let resE := pushNeutGuardKraft ([] : List (WGate n)) v0 vs
        by_cases hc1 : g.mLen = 1
        · -- Subcase `h ≥ 1, c_0 = 1`: `J = E ∨ u_0`, `G = J ∧ P J` (`n + 1` gates).
          have hsz_eq : exactUnrestrictedDagSize g = n + 1 := by
            have hrm0 : g.blockSize ⟨0, g.hblocks_pos⟩ = g.mLen := hrm.symm
            unfold exactUnrestrictedDagSize; simp [hb1, hh0, hrm0, hc1]
          let yr : WRef n := (.inl (g.repCoord r0), false)
          let gt1 : WGate n := ⟨true, resE.2, yr⟩
          let gs1 := resE.1 ++ [gt1]
          have hwf1 : wfWList gs1 := wfWList_snoc hE_wf hE_rwf trivial
          let gt2 : WGate n := ⟨false, (.inr resE.1.length, false), (.inr resE.1.length, true)⟩
          let gs2 := gs1 ++ [gt2]
          have hwf2 : wfWList gs2 := wfWList_snoc hwf1 (by simp [gt2, WRef.wf, gs1]) (by simp [gt2, WRef.wf, gs1])
          let outR : WRef n := (.inr gs1.length, false)
          have houtR : outR.wf gs2.length := by simp [outR, WRef.wf, gs2]
          have hlen_gs2 : gs2.length = n + 1 := by
            dsimp only [gs2, gs1]; rw [List.length_append, List.length_append, List.length_singleton, List.length_singleton, hsufE, List.nil_append, hlenE]; omega
          have hev_g : ∀ x : Word k n, evalDag (embed x) (compileDag gs2 hwf2 outR houtR) =
              Mk.meet (Mk.join (neutVal x v0 vs) (embed x (g.repCoord r0)))
                      (Mk.invP (Mk.join (neutVal x v0 vs) (embed x (g.repCoord r0)))) := fun x => by
            rw [eval_compileDag]; simp only [outR, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
            rw [evalWList_snoc_last (embed x) gs1 gt2 (by simp [gt2, WRef.wf, gs1]) (by simp [gt2, WRef.wf, gs1])]
            simp only [gt2, Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool, ite_true]
            rw [evalWList_snoc_last (embed x) resE.1 gt1 hE_rwf trivial]
            have hEv : evalWRef (embed x) resE.1 resE.2 = neutVal x v0 vs := hE_ev k x
            simp only [gt1, yr, ite_true]; rw [hEv]; rfl
          have honly : ∀ j ∈ g.blockList r0, j = g.repCoord r0 := by
            intro j hj; by_cases he : j = g.repCoord r0; exact he
            exfalso
            have hrep_in : g.repCoord r0 ∈ g.blockList r0 := List.mem_filter.mpr ⟨List.mem_finRange _, g.repCoord_inBlock r0⟩
            have hnd : (g.blockList r0).Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
            have h2 : 2 ≤ (g.blockList r0).length := by
              have hle := sumNat_le (fun u : Fin n => (if u = j then 1 else 0) + (if u = g.repCoord r0 then 1 else 0))
                (fun _ => 1) (g.blockList r0) (fun u _ => by by_cases h1 : u = j <;> by_cases h2 : u = g.repCoord r0 <;> simp_all)
              rw [sumNat_add, sumNat_ite_eq_of_mem j 1 _ hnd hj, sumNat_ite_eq_of_mem (g.repCoord r0) 1 _ hnd hrep_in,
                  sumNat_const, Nat.one_mul] at hle; omega
            change g.mLen = (g.blockList r0).length at hrm; omega
          refine ⟨compileDag gs2 hwf2 outR houtR, ?_, by rw [hsz_eq]; exact hlen_gs2, ?_⟩
          · apply isExactGuardDag_of_cases
            · intro x hsc; rw [hev_g]
              have ⟨hB, _, hnf, _⟩ := (sameCell_iff_normVal g x).mp hsc
              have he : neutVal x v0 vs = .neut := (eval_neutVal x v0 vs).1 (fun v hv => hB v ((hnl_iff v).mpr hv))
              have hne_e : Mk.neut ≠ embed x (g.repCoord r0) := by
                have h0 := hnf r0; cases h : embed x (g.repCoord r0) with
                | bot | top | neut => rw [h] at h0; cases h0
                | atom _ _ => exact fun hc => nomatch hc
              rw [he, Mk.join_ne_atoms .neut _ trivial (Mk.isCarrierAtom_of_nonFixed (hnf r0)) hne_e]; rfl
            · intro x hdisj; rw [hev_g]
              have hu : embed x (g.repCoord r0) = .neut := by simp [embed, hdisj _ (g.repCoord_inB_false r0), embedAtom]
              rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
              · rw [(eval_neutVal x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (hall w hw)), hu]; rfl
              · rw [(eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩, hu]; rfl
            · intro x hns hnd; rw [hev_g]
              have hxr_nf : Mk.isNonFixed (embed x (g.repCoord r0)) := by
                cases hxr : x (g.repCoord r0) with
                | some _ => simp [embed, hxr, embedAtom, Mk.isNonFixed]
                | none =>
                    exfalso; apply hnd; intro j hj
                    have hjb : g.inBlock r0 j = true := by
                      cases hrj : g.rep j with
                      | none => unfold Cell.inB at hj; rw [hrj] at hj; cases hj
                      | some ob => have hlt := g.orbit_lt_blocks j ob.1 ob.2 hrj; simp [Cell.inBlock, hrj, r0]; omega
                    rw [honly j (List.mem_filter.mpr ⟨List.mem_finRange j, hjb⟩), hxr]
              have he_bot : neutVal x v0 vs = .bot := by
                rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
                · exfalso; apply hns; apply (sameCell_iff_normVal g x).mpr
                  refine ⟨fun v hv => Option.isNone_iff_eq_none.mp (hall v ((hnl_iff v).mp hv)),
                          fun r j hj => by rw [hr_all r] at hj ⊢; rw [honly j hj, normVal_repCoord],
                          fun r => by rw [hr_all r]; exact hxr_nf,
                          fun r1 r2 hne => absurd ((hr_all r1).trans (hr_all r2).symm) hne⟩
                · exact (eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩
              rw [he_bot, Mk.join_bot_left]
              exact Mk.meet_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed hxr_nf)
                (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hxr_nf)) (Mk.invP_ne_self_of_nonFixed _ hxr_nf).symm
          · rw [dagDepth_compileDag]; simp only [outR, wRefDepth]
            rw [wGateDepth_snoc_last gs1 gt2 (by simp [gt2, WRef.wf, gs1]) (by simp [gt2, WRef.wf, gs1])]
            simp only [gt2, wRefDepth, Nat.max_self]
            rw [wGateDepth_snoc_last resE.1 gt1 hE_rwf trivial]
            simp only [gt1, yr, wRefDepth, Nat.max_zero]
            have hle : vs.length + 2 ≤ gs2.length + 1 := by omega
            have hdepE : wRefDepth resE.1 resE.2 ≤ ceilLog2 (vs.length + 2) := hE_dep
            have hmono := ceilLog2_mono hle
            change 1 + (1 + wRefDepth resE.1 resE.2) ≤ ceilLog2 (gs2.length + 1) + 3
            omega
        · -- Subcase `h ≥ 1, c_0 ≥ 2`: balanced `E`, balanced `Z_0`, `J = E ∨ P u_0`, `A = Z_0 ∧ J`, `G = A ∨ P A` (`n + 2` gates).
          have hsz_eq : exactUnrestrictedDagSize g = n + 2 := by
            have hrm0 : g.blockSize ⟨0, g.hblocks_pos⟩ = g.mLen := hrm.symm
            unfold exactUnrestrictedDagSize; simp [hb1, hh0, hrm0, hc1]
          obtain ⟨⟨sufZ, hsufZ, hlenZ⟩, hZ_wf, hZ_rwf, hZ_dep, hZ_ev⟩ := pushBlockConjKraft_spec g false r0 resE.1 hE_wf
          let resZ := pushBlockConjKraft g false r0 resE.1
          have hleZ : resE.1.length ≤ resZ.1.length := by rw [hsufZ, List.length_append]; exact Nat.le_add_right _ _
          have hewz : resE.2.wf resZ.1.length := WRef.wf_mono hleZ hE_rwf
          let pu0 : WRef n := (.inl (g.repCoord r0), true)
          let gt1 : WGate n := ⟨true, resE.2, pu0⟩
          let gs1 := resZ.1 ++ [gt1]
          let gt2 : WGate n := ⟨false, resZ.2, (.inr resZ.1.length, false)⟩
          let gs2 := gs1 ++ [gt2]
          let gt3 : WGate n := ⟨true, (.inr gs1.length, false), (.inr gs1.length, true)⟩
          let gs3 := gs2 ++ [gt3]
          have hwf1 : wfWList gs1 := wfWList_snoc hZ_wf hewz trivial
          have hzw1 : resZ.2.wf gs1.length := WRef.wf_mono (by dsimp only [gs1, resZ]; rw [List.length_append]; exact Nat.le_add_right _ _) hZ_rwf
          have hwf2 : wfWList gs2 := wfWList_snoc hwf1 hzw1 (by simp [gt2, WRef.wf, gs1])
          have hwf3 : wfWList gs3 := wfWList_snoc hwf2 (by simp [gt3, WRef.wf, gs2]) (by simp [gt3, WRef.wf, gs2])
          let outR : WRef n := (.inr gs2.length, false)
          have houtR : outR.wf gs3.length := by simp [outR, WRef.wf, gs3]
          have hlen_gs3 : gs3.length = n + 2 := by
            dsimp only [gs3, gs2, gs1, resZ, resE]; simp only [List.length_append, List.length_singleton]
            rw [hsufZ, List.length_append, hlenZ, hsufE, List.nil_append, hlenE]; omega
          have hev_g : ∀ x : Word k n, evalDag (embed x) (compileDag gs3 hwf3 outR houtR) =
              let A := Mk.meet (blockVal g x r0) (Mk.join (neutVal x v0 vs) (Mk.invP (embed x (g.repCoord r0))))
              Mk.join A (Mk.invP A) := fun x => by
            rw [eval_compileDag]; simp only [outR, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
            rw [evalWList_snoc_last (embed x) gs2 gt3 (by simp [gt3, WRef.wf, gs2]) (by simp [gt3, WRef.wf, gs2])]
            simp only [gt3, ite_true, evalWRef, Mk.invPBool]
            rw [evalWList_snoc_last (embed x) gs1 gt2 hzw1 (by simp [gt2, WRef.wf, gs1])]
            simp only [gt2, Bool.false_eq_true, ite_false]
            have hzr_ev : evalWRef (embed x) gs1 resZ.2 = blockVal g x r0 := by
              dsimp only [gs1]; rw [evalWRef_append_left _ resZ.1 _ hZ_rwf]; simpa [Mk.invPBool] using hZ_ev x
            have hj_ev : evalWRef (embed x) gs1 (.inr resZ.1.length, false) = Mk.join (neutVal x v0 vs) (Mk.invP (embed x (g.repCoord r0))) := by
              simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
              rw [evalWList_snoc_last (embed x) resZ.1 gt1 hewz trivial]; simp only [gt1, ite_true]
              rw [hsufZ, evalWRef_append_left _ resE.1 sufZ hE_rwf, hE_ev k x]; rfl
            rw [hzr_ev, hj_ev]
          refine ⟨compileDag gs3 hwf3 outR houtR, ?_, by rw [hsz_eq]; exact hlen_gs3, ?_⟩
          · apply isExactGuardDag_of_cases
            · intro x hsc; rw [hev_g]
              have ⟨hB, hcls, hnf, _⟩ := (sameCell_iff_normVal g x).mp hsc
              have he : neutVal x v0 vs = .neut := (eval_neutVal x v0 vs).1 (fun v hv => hB v ((hnl_iff v).mpr hv))
              have hbv : blockVal g x r0 = embed x (g.repCoord r0) := by
                unfold blockVal; cases hbl : g.blockList r0 with
                | nil => exact absurd hbl (g.blockList_ne_nil r0)
                | cons j js =>
                    exact meetList_eq_const (embed x (g.repCoord r0)) (normVal g x j) (js.map (normVal g x))
                      (hcls r0 j (by rw [hbl]; exact List.Mem.head _))
                      (fun v hv => by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact hcls r0 u (by rw [hbl]; exact List.Mem.tail _ hu))
              have hne_e : Mk.neut ≠ Mk.invP (embed x (g.repCoord r0)) := by
                have h0 := Mk.isNonFixed_invP (hnf r0)
                cases h : Mk.invP (embed x (g.repCoord r0)) with
                | bot | top | neut => rw [h] at h0; cases h0
                | atom _ _ => exact fun hc => nomatch hc
              dsimp only; rw [he, hbv, Mk.join_ne_atoms .neut _ trivial (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf r0))) hne_e, Mk.meet_top_right]
              exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf r0))
                (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf r0))) (Mk.invP_ne_self_of_nonFixed _ (hnf r0)).symm
            · intro x hdisj; rw [hev_g]
              have hu : embed x (g.repCoord r0) = .neut := by simp [embed, hdisj _ (g.repCoord_inB_false r0), embedAtom]
              have hbv : blockVal g x r0 = .neut := by
                unfold blockVal; cases hbl : g.blockList r0 with
                | nil => exact absurd hbl (g.blockList_ne_nil r0)
                | cons j js =>
                    have hme : ∀ u ∈ g.blockList r0, normVal g x u = .neut := fun u hu' =>
                      (normVal_eq_neut_iff g x u).mpr (hdisj u (g.inBlock_inB_false (List.mem_filter.mp hu').2))
                    exact meetList_eq_const .neut (normVal g x j) (js.map (normVal g x))
                      (hme j (by rw [hbl]; exact List.Mem.head _))
                      (fun v hv => by rcases List.mem_map.mp hv with ⟨u, hu', rfl⟩; exact hme u (by rw [hbl]; exact List.Mem.tail _ hu'))
              dsimp only; rw [hbv, hu, Mk.invP]
              rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
              · rw [(eval_neutVal x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (hall w hw))]; rfl
              · rw [(eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩]; rfl
            · intro x hns hnd; rw [hev_g]; dsimp only
              rcases eval_blockVal_cases g x r0 with ⟨hcls, hbv⟩ | hbot
              · have hxr_nf : Mk.isNonFixed (embed x (g.repCoord r0)) := by
                  cases hxr : x (g.repCoord r0) with
                  | some _ => simp [embed, hxr, embedAtom, Mk.isNonFixed]
                  | none =>
                      exfalso; apply hnd; intro j hj
                      have hjb : g.inBlock r0 j = true := by
                        cases hrj : g.rep j with
                        | none => unfold Cell.inB at hj; rw [hrj] at hj; cases hj
                        | some ob => have hlt := g.orbit_lt_blocks j ob.1 ob.2 hrj; simp [Cell.inBlock, hrj, r0]; omega
                      have heq := hcls j (List.mem_filter.mpr ⟨List.mem_finRange j, hjb⟩)
                      rw [embed, hxr, embedAtom] at heq; exact (normVal_eq_neut_iff g x j).mp heq
                have he_bot : neutVal x v0 vs = .bot := by
                  rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
                  · exfalso; apply hns; apply (sameCell_iff_normVal g x).mpr
                    refine ⟨fun v hv => Option.isNone_iff_eq_none.mp (hall v ((hnl_iff v).mp hv)),
                            fun r => by rw [hr_all r]; exact hcls,
                            fun r => by rw [hr_all r]; exact hxr_nf,
                            fun r1 r2 hne => absurd ((hr_all r1).trans (hr_all r2).symm) hne⟩
                  · exact (eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩
                rw [hbv, he_bot, Mk.join_bot_left,
                    Mk.meet_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed hxr_nf)
                      (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hxr_nf)) (Mk.invP_ne_self_of_nonFixed _ hxr_nf).symm]; rfl
              · rw [hbot, Mk.meet_bot_left]; rfl
          · rw [dagDepth_compileDag]; simp only [outR, wRefDepth]
            rw [wGateDepth_snoc_last gs2 gt3 (by simp [gt3, WRef.wf, gs2]) (by simp [gt3, WRef.wf, gs2])]
            simp only [gt3, wRefDepth, Nat.max_self]
            rw [wGateDepth_snoc_last gs1 gt2 hzw1 (by simp [gt2, WRef.wf, gs1])]
            simp only [gt2, wRefDepth]
            rw [wGateDepth_snoc_last resZ.1 gt1 hewz trivial]
            simp only [gt1, pu0, wRefDepth, Nat.max_zero]
            have hdE : wRefDepth resZ.1 resE.2 ≤ ceilLog2 (vs.length + 2) := by
              rw [hsufZ, wRefDepth_append_left resE.1 sufZ hE_rwf]; exact hE_dep
            have hdZ : wRefDepth gs1 resZ.2 ≤ ceilLog2 (g.blockSize r0) := by
              dsimp only [gs1]; rw [wRefDepth_append_left resZ.1 [gt1] hZ_rwf]; exact hZ_dep
            have hleE : vs.length + 2 ≤ gs3.length + 1 := by omega
            have hleZ' : g.blockSize r0 ≤ gs3.length + 1 := by omega
            have hmonoE := ceilLog2_mono hleE; have hmonoZ := ceilLog2_mono hleZ'
            change 1 + (1 + max (wRefDepth gs1 resZ.2) (1 + wRefDepth resZ.1 resE.2)) ≤ ceilLog2 (gs3.length + 1) + 3
            omega

/-! #### Regime B: Parallel Unrestricted Mixed Construction (`buildParallelMixedGates`, `b ≥ 2, h ≥ 1` or `b = 2, h = 0`) -/

private def pmIdxGe1 (b : Nat) : List (Fin b) := (List.finRange b).drop 1
private def pmIdxGe2 (b : Nat) : List (Fin b) := (List.finRange b).drop 2

private def pmRemCrossTriples (b : Nat) : List (Fin b × Fin b × Bool) :=
  ((allPairs (List.finRange b)).flatMap (fun p => [(p.1, p.2, false), (p.1, p.2, true)])).filter
    (fun t => !(decide (t.1.val = 0 ∧ t.2.1.val < b - 1 ∧ t.2.2 = false)))

private theorem pmRemCrossTriples_length (b : Nat) (hb : 2 ≤ b) :
    (pmRemCrossTriples b).length + (b - 2) = b * (b - 1) := by
  let all := (allPairs (List.finRange b)).flatMap (fun p => [(p.1, p.2, false), (p.1, p.2, true)])
  let pred : Fin b × Fin b × Bool → Bool := fun t => decide (t.1.val = 0 ∧ t.2.1.val < b - 1 ∧ t.2.2 = false)
  have hall_len : all.length = b * (b - 1) := by
    have h2 : ∀ (l : List (Fin b × Fin b)), (l.flatMap (fun p => [(p.1, p.2, false), (p.1, p.2, true)])).length = 2 * l.length := fun l => by
      induction l with | nil => rfl | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [h2, allPairs_length_twice (List.finRange b), List.length_finRange]
  have hsplit : (all.filter (fun t => !pred t)).length + (all.filter pred).length = all.length := by
    clear hall_len; induction all with
    | nil => rfl
    | cons x xs ih => by_cases h : pred x = true <;> simp [h] <;> omega
  have hflt_len : (all.filter pred).length = b - 2 := by
    have hnd_all : all.Nodup := by
      have hnd_p : (allPairs (List.finRange b)).Nodup := allPairs_nodup (List.nodup_finRange b)
      have haux : ∀ (l : List (Fin b × Fin b)), l.Nodup → (l.flatMap (fun p => [(p.1, p.2, false), (p.1, p.2, true)])).Nodup := fun l hnd => by
        induction l with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
            rcases List.nodup_cons.mp hnd with ⟨hxn, hxs⟩
            simp only [List.flatMap_cons, List.cons_append, List.nil_append]
            refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ih hxs⟩⟩
            · intro hm; rcases List.mem_cons.mp hm with hc | hm'
              · injection hc with _ hc2; injection hc2 with _ hbf; cases hbf
              · rcases List.mem_flatMap.mp hm' with ⟨p, hp, hq⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with h' | h'
                · injection h' with h1 h2; injection h2 with h2' _; exact hxn (Prod.ext h1 h2' ▸ hp)
                · injection h' with _ h2; injection h2 with _ hbf; cases hbf
            · intro hm; rcases List.mem_flatMap.mp hm with ⟨p, hp, hq⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with h' | h'
              · injection h' with _ h2; injection h2 with _ hbf; cases hbf
              · injection h' with h1 h2; injection h2 with h2' _; exact hxn (Prod.ext h1 h2' ▸ hp)
      exact haux _ hnd_p
    let target : List (Fin b × Fin b × Bool) :=
      (List.finRange (b - 2)).map (fun j => (⟨0, by omega⟩, ⟨j.val + 1, by omega⟩, false))
    have hnd_t : target.Nodup :=
      nodup_map_of_inj (fun j : Fin (b - 2) => ((⟨0, by omega⟩ : Fin b), (⟨j.val + 1, by omega⟩ : Fin b), false))
        (fun a c h => by
          injection h with _ h2; injection h2 with h2' _; have hval := congrArg Fin.val h2'; dsimp only at hval; exact Fin.ext (by omega))
        (List.finRange (b - 2)) (List.nodup_finRange (b - 2))
    have hiff : ∀ t, t ∈ all.filter pred ↔ t ∈ target := fun t => by
      simp only [List.mem_filter, pred, decide_eq_true_eq, all, List.mem_flatMap, target, List.mem_map, List.mem_finRange, true_and]
      constructor
      · intro ⟨⟨p, hp, hq⟩, h0, hlt, hf⟩
        have hplt : p.1.val < p.2.val := allPairs_lt_of_pairwise (List.finRange b) (finRange_pairwise b) hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        have ht : t = (p.1, p.2, false) := by
          rcases hq with h' | h'
          · exact h'
          · rw [h'] at hf; cases hf
        subst ht; simp only at h0 hlt
        refine ⟨⟨p.2.val - 1, by omega⟩, ?_⟩
        exact Prod.ext (Fin.ext h0.symm) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
      · rintro ⟨j, rfl⟩
        refine ⟨⟨(⟨0, by omega⟩, ⟨j.val + 1, by omega⟩),
          mem_allPairs_of_lt _ (finRange_pairwise b) (List.mem_finRange _) (List.mem_finRange _) (by simp), List.Mem.head _⟩,
          rfl, by have := j.isLt; simp; omega, rfl⟩
    have h1 := nodup_length_le_of_subset (List.Pairwise.filter _ hnd_all) (fun a ha => (hiff a).mp ha)
    have h2 := nodup_length_le_of_subset hnd_t (fun a ha => (hiff a).mpr ha)
    have htlen : target.length = b - 2 := by simp [target]
    omega
  change (all.filter (fun t => !pred t)).length + (b - 2) = b * (b - 1); omega

private theorem mem_pmRemCrossTriples_iff {b : Nat} (p q : Fin b) (neg : Bool) :
    (p, q, neg) ∈ pmRemCrossTriples b ↔
      p.val < q.val ∧ ¬ (p.val = 0 ∧ q.val < b - 1 ∧ neg = false) := by
  unfold pmRemCrossTriples
  simp only [List.mem_filter, List.mem_flatMap, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro ⟨⟨pr, hpr, hq⟩, hnot⟩
    have hlt := allPairs_lt_of_pairwise (List.finRange b) (finRange_pairwise b) hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h' | h'
    · injection h' with h1 h2; injection h2 with h2' _; subst h1; subst h2'; exact ⟨hlt, hnot⟩
    · injection h' with h1 h2; injection h2 with h2' _; subst h1; subst h2'; exact ⟨hlt, hnot⟩
  · intro ⟨hlt, hnot⟩
    refine ⟨⟨(p, q), mem_allPairs_of_lt _ (finRange_pairwise b) (List.mem_finRange p) (List.mem_finRange q) hlt, ?_⟩, hnot⟩
    cases neg with
    | false => exact List.Mem.head _
    | true => exact List.Mem.tail _ (List.Mem.head _)

/-- Parallel unrestricted mixed construction (`b ≥ 2, h ≥ 1` or `b = 2, h = 0`):
    produces a gate list and output wire of exact optimal size `2b^2 + n - b + 1` and
    depth `≤ ceilLog2 (S + 1) + 5`. -/
def buildParallelMixedGates {k n : Nat} (g : Cell k n) : List (WGate n) × WRef n :=
  let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  let u0 : WRef n := (.inl (g.repCoord r0), false)
  let resZ := pushBlockConjLoopKraft g (List.finRange g.blocks) []
  let gsZ := resZ.1
  let zRef : Fin g.blocks → WRef n × Nat := fun r => resZ.2.getD r.val ((.inl (g.repCoord r), false), 0)
  let dB1 := ceilLog2 (g.hLen + 1) + 1
  let resB1 : List (WGate n) × WRef n :=
    match g.neutralList with
    | [] => (gsZ ++ [⟨true, u0, u0.flip⟩], (.inr gsZ.length, false))
    | v0 :: vs =>
        let resE := pushNeutGuardKraft gsZ v0 vs
        (resE.1 ++ [⟨true, resE.2, u0⟩], (.inr resE.1.length, false))
  let gsB1 := resB1.1
  let rB1 := resB1.2
  let b2Gates : List (WGate n) :=
    (pmIdxGe2 g.blocks).map (fun i =>
      let prev : Fin g.blocks := ⟨i.val - 1, by omega⟩
      ⟨true, u0, (.inl (g.repCoord prev), false)⟩)
  let gsB := gsB1 ++ b2Gates
  let bRef : Fin g.blocks → WRef n × Nat := fun i =>
    if i.val = 1 then (rB1, dB1)
    else ((.inr (gsB1.length + (i.val - 2)), false), 1)
  let tBase := gsB.length
  let tGates : List (WGate n) :=
    (List.finRange (pmIdxGe1 g.blocks).length).flatMap (fun j =>
      let i := (pmIdxGe1 g.blocks)[j.val]'j.isLt
      let aIdx := tBase + 2 * j.val
      [⟨false, (zRef i).1, (bRef i).1⟩, ⟨true, (.inr aIdx, false), (.inr aIdx, true)⟩])
  let gsT := gsB ++ tGates
  let tItems : List (WRef n × Nat) :=
    (List.finRange (pmIdxGe1 g.blocks).length).map (fun j =>
      let i := (pmIdxGe1 g.blocks)[j.val]'j.isLt
      ((.inr (tBase + 2 * j.val + 1), false), 2 + max (zRef i).2 (bRef i).2))
  let cBase := gsT.length
  let cTriples := pmRemCrossTriples g.blocks
  let cGates : List (WGate n) :=
    cTriples.map (fun t => ⟨true, (.inl (g.repCoord t.1), false), (.inl (g.repCoord t.2.1), t.2.2)⟩)
  let gsC := gsT ++ cGates
  let cItems : List (WRef n × Nat) :=
    (List.finRange cTriples.length).map (fun j => ((.inr (cBase + j.val), false), 1))
  let resW := pushMeetWKraft gsC ((zRef r0).1.flip, (zRef r0).2) (tItems ++ cItems)
  let gsFinal := resW.1 ++ [⟨true, resW.2, resW.2.flip⟩]
  (gsFinal, (.inr resW.1.length, false))

private theorem pm_eval_sem_exact {k n : Nat} (g : Cell k n) (hb : 2 ≤ g.blocks)
    (_hcase : 1 ≤ g.hLen ∨ g.blocks = 2)
    (d : Dag n)
    (hev : ∀ x : Word k n,
      let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
      let u : Fin g.blocks → Mk k := fun r => embed x (g.repCoord r)
      let B1 : Mk k := match g.neutralList with
        | [] => Mk.join (u r0) (Mk.invP (u r0))
        | v0 :: vs => Mk.join (neutVal x v0 vs) (u r0)
      let B : Fin g.blocks → Mk k := fun i =>
        if i.val = 1 then B1 else Mk.join (u r0) (u ⟨i.val - 1, by omega⟩)
      let T : Fin g.blocks → Mk k := fun i =>
        let A := Mk.meet (blockVal g x i) (B i)
        Mk.join A (Mk.invP A)
      let W : Mk k := meetList (Mk.invP (blockVal g x r0))
        ((pmIdxGe1 g.blocks).map T ++
         (pmRemCrossTriples g.blocks).map (fun t => Mk.join (u t.1) (Mk.invPBool t.2.2 (u t.2.1))))
      evalDag (embed x) d = Mk.join W (Mk.invP W)) :
    IsExactGuardDag g d := by
  let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  have hmem_ge1 : ∀ i : Fin g.blocks, 1 ≤ i.val → i ∈ pmIdxGe1 g.blocks := fun i hi => by
    unfold pmIdxGe1
    have hget : ((List.finRange g.blocks).drop 1)[i.val - 1]'(by simp; have := i.isLt; omega) = i :=
      Fin.ext (by simp; omega)
    rw [← hget]; exact List.getElem_mem _
  apply isExactGuardDag_of_cases
  · -- Target cell `SameCell g.rep x`
    intro x hsc; rw [hev x]; dsimp only
    have ⟨hB, hcls, hnf, hdiff⟩ := (sameCell_iff_normVal g x).mp hsc
    have hbv : ∀ r : Fin g.blocks, blockVal g x r = embed x (g.repCoord r) := fun r => by
      unfold blockVal; cases hbl : g.blockList r with
      | nil => exact absurd hbl (g.blockList_ne_nil r)
      | cons j js =>
          exact meetList_eq_const (embed x (g.repCoord r)) (normVal g x j) (js.map (normVal g x))
            (hcls r j (by rw [hbl]; exact List.Mem.head _))
            (fun v hv => by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact hcls r u (by rw [hbl]; exact List.Mem.tail _ hu))
    have hne_u : ∀ (r1 r2 : Fin g.blocks) (fl : Bool), r1 ≠ r2 →
        embed x (g.repCoord r1) ≠ Mk.invPBool fl (embed x (g.repCoord r2)) := fun r1 r2 fl hne heq => by
      cases h1 : x (g.repCoord r1) with
      | none => have := hnf r1; simp [embed, h1, embedAtom, Mk.isNonFixed] at this
      | some ob1 =>
          cases h2 : x (g.repCoord r2) with
          | none => have := hnf r2; simp [embed, h2, embedAtom, Mk.isNonFixed] at this
          | some ob2 =>
              simp only [embed, h1, h2, embedAtom, Mk.invPBool_atom] at heq
              injection heq with ho _
              exact hdiff r1 r2 hne ob1.1 ob1.2 ob2.1 ob2.2 (by simp [embed, h1, embedAtom]) (by simp [embed, h2, embedAtom]) ho
    let B1 : Mk k := match g.neutralList with
      | [] => Mk.join (embed x (g.repCoord r0)) (Mk.invP (embed x (g.repCoord r0)))
      | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord r0))
    have hB1_top : B1 = .top := by
      dsimp only [B1]; cases hnl : g.neutralList with
      | nil =>
          exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf r0))
            (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf r0))) (Mk.invP_ne_self_of_nonFixed _ (hnf r0)).symm
      | cons v0 vs =>
          dsimp only
          have he : neutVal x v0 vs = .neut := (eval_neutVal x v0 vs).1 (fun v hv => by
            have hmem : v ∈ g.neutralList := by rw [hnl]; exact hv
            exact hB v (List.mem_filter.mp hmem).2)
          rw [he]; exact Mk.join_ne_atoms .neut _ trivial (Mk.isCarrierAtom_of_nonFixed (hnf r0)) (fun hc => by
            have h0 := hnf r0; rw [← hc] at h0; cases h0)
    have htl_top : ∀ v ∈ (pmIdxGe1 g.blocks).map (fun i =>
            let A := Mk.meet (blockVal g x i) (if i.val = 1 then B1 else Mk.join (embed x (g.repCoord r0)) (embed x (g.repCoord ⟨i.val - 1, by omega⟩)))
            Mk.join A (Mk.invP A)) ++
          (pmRemCrossTriples g.blocks).map (fun t => Mk.join (embed x (g.repCoord t.1)) (Mk.invPBool t.2.2 (embed x (g.repCoord t.2.1)))),
        v = .top := by
      intro v hv; rcases List.mem_append.mp hv with hm1 | hm2
      · rcases List.mem_map.mp hm1 with ⟨i, hi, rfl⟩
        have hBi : (if i.val = 1 then B1 else Mk.join (embed x (g.repCoord r0)) (embed x (g.repCoord ⟨i.val - 1, by omega⟩))) = .top := by
          by_cases h1 : i.val = 1
          · simp only [h1, ite_true]; exact hB1_top
          · simp only [h1, ite_false]
            have hi2 : 2 ≤ i.val := by
              unfold pmIdxGe1 at hi; rcases List.mem_iff_getElem.mp hi with ⟨idx, hidx, hget⟩
              have := congrArg Fin.val hget; simp at this; omega
            have hne : r0 ≠ ⟨i.val - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp [r0] at this; omega
            exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf r0)) (Mk.isCarrierAtom_of_nonFixed (hnf _))
              (by simpa [Mk.invPBool] using hne_u r0 ⟨i.val - 1, by omega⟩ false hne)
        dsimp only; rw [hBi, Mk.meet_top_right, hbv i]
        exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf i))
          (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf i))) (Mk.invP_ne_self_of_nonFixed _ (hnf i)).symm
      · rcases List.mem_map.mp hm2 with ⟨t, ht, rfl⟩
        have hlt := (mem_pmRemCrossTriples_iff t.1 t.2.1 t.2.2).mp ht
        have hne : t.1 ≠ t.2.1 := fun h => by have := congrArg Fin.val h; omega
        exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf t.1))
          (Mk.isCarrierAtom_of_nonFixed (by cases t.2.2 with | false => exact hnf t.2.1 | true => exact Mk.isNonFixed_invP (hnf t.2.1))) (hne_u t.1 t.2.1 t.2.2 hne)
    have haux : ∀ (a : Mk k) (l : List (Mk k)), (∀ v ∈ l, v = .top) → meetList a l = a := fun a l hl => by
      induction l generalizing a with
      | nil => rfl
      | cons y ys ih => simp only [meetList, hl y (List.Mem.head _), Mk.meet_top_right]; exact ih a (fun v hv => hl v (List.Mem.tail _ hv))
    rw [haux _ _ htl_top, hbv r0]
    exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf r0)))
      (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (Mk.isNonFixed_invP (hnf r0))))
      (Mk.invP_ne_self_of_nonFixed _ (Mk.isNonFixed_invP (hnf r0))).symm
  · -- Disjoint support `g.disjointSupport x`
    intro x hdisj; rw [hev x]; dsimp only
    have hu_e : ∀ r : Fin g.blocks, embed x (g.repCoord r) = .neut := fun r => by
      simp [embed, hdisj _ (g.repCoord_inB_false r), embedAtom]
    have hbv_e : ∀ r : Fin g.blocks, blockVal g x r = .neut := fun r => by
      unfold blockVal; cases hbl : g.blockList r with
      | nil => exact absurd hbl (g.blockList_ne_nil r)
      | cons j js =>
          have hme : ∀ u ∈ g.blockList r, normVal g x u = .neut := fun u hu =>
            (normVal_eq_neut_iff g x u).mpr (hdisj u (g.inBlock_inB_false (List.mem_filter.mp hu).2))
          exact meetList_eq_const .neut (normVal g x j) (js.map (normVal g x))
            (hme j (by rw [hbl]; exact List.Mem.head _))
            (fun v hv => by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact hme u (by rw [hbl]; exact List.Mem.tail _ hu))
    have hB1_e : (match g.neutralList with
        | [] => Mk.join (embed x (g.repCoord r0)) (Mk.invP (embed x (g.repCoord r0)))
        | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord r0))) = .neut := by
      rw [hu_e r0]; cases hnl : g.neutralList with
      | nil => rfl
      | cons v0 vs =>
          dsimp only
          rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
          · rw [(eval_neutVal x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (hall w hw))]; rfl
          · rw [(eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩]; rfl
    dsimp only [r0] at hB1_e
    have hW_e : ∀ (a : Mk k) (l : List (Mk k)), a = .neut → (∀ v ∈ l, v = .neut) →
        Mk.join (meetList a l) (Mk.invP (meetList a l)) = .neut := fun a l ha hl => by
      rw [meetList_eq_const .neut a l ha hl]; rfl
    apply hW_e
    · rw [hbv_e r0]; rfl
    · intro v hv; rcases List.mem_append.mp hv with hm1 | hm2
      · rcases List.mem_map.mp hm1 with ⟨i, _, rfl⟩
        rw [hbv_e i]
        by_cases h1 : i.val = 1
        · simp only [h1, ite_true, hB1_e]; rfl
        · simp only [h1, ite_false, hu_e]; rfl
      · rcases List.mem_map.mp hm2 with ⟨t, _, rfl⟩
        rw [hu_e, hu_e]; cases t.2.2 <;> rfl
  · -- Off-cell non-disjoint: prove `W = .bot`
    intro x hns hnd; rw [hev x]; dsimp only
    suffices hWbot : meetList (Mk.invP (blockVal g x r0))
        ((pmIdxGe1 g.blocks).map (fun i =>
            let A := Mk.meet (blockVal g x i)
              (if i.val = 1 then
                (match g.neutralList with
                 | [] => Mk.join (embed x (g.repCoord r0)) (Mk.invP (embed x (g.repCoord r0)))
                 | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord r0)))
               else Mk.join (embed x (g.repCoord r0)) (embed x (g.repCoord ⟨i.val - 1, by omega⟩)))
            Mk.join A (Mk.invP A)) ++
         (pmRemCrossTriples g.blocks).map (fun t => Mk.join (embed x (g.repCoord t.1)) (Mk.invPBool t.2.2 (embed x (g.repCoord t.2.1))))) = .bot by
      rw [hWbot]; rfl
    let B1 : Mk k := match g.neutralList with
      | [] => Mk.join (embed x (g.repCoord r0)) (Mk.invP (embed x (g.repCoord r0)))
      | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord r0))
    let B : Fin g.blocks → Mk k := fun i =>
      if i.val = 1 then B1 else Mk.join (embed x (g.repCoord r0)) (embed x (g.repCoord ⟨i.val - 1, by omega⟩))
    let T : Fin g.blocks → Mk k := fun i => let A := Mk.meet (blockVal g x i) (B i); Mk.join A (Mk.invP A)
    let tlW : List (Mk k) := (pmIdxGe1 g.blocks).map T ++
      (pmRemCrossTriples g.blocks).map (fun t => Mk.join (embed x (g.repCoord t.1)) (Mk.invPBool t.2.2 (embed x (g.repCoord t.2.1))))
    have hW_bot_of_T : ∀ i : Fin g.blocks, 1 ≤ i.val → T i = .bot → meetList (Mk.invP (blockVal g x r0)) tlW = .bot :=
      fun i hi hTi => meetList_bot_of_mem _ _ (Or.inr ⟨.bot, List.mem_append_left _ (List.mem_map.mpr ⟨i, hmem_ge1 i hi, hTi⟩), rfl⟩)
    -- Step 1: check block consistency
    by_cases hall_con : ∀ r : Fin g.blocks, blockVal g x r ≠ .bot
    · have hall_ok : ∀ r : Fin g.blocks, (∀ j ∈ g.blockList r, normVal g x j = embed x (g.repCoord r)) ∧ blockVal g x r = embed x (g.repCoord r) :=
        fun r => (eval_blockVal_cases g x r).resolve_right (hall_con r)
      have hbv : ∀ r : Fin g.blocks, blockVal g x r = embed x (g.repCoord r) := fun r => (hall_ok r).2
      have hocc_ex : ∃ r : Fin g.blocks, x (g.repCoord r) ≠ none := by
        by_cases hall_n : ∀ r : Fin g.blocks, x (g.repCoord r) = none
        · exfalso; apply hnd; intro j hj
          cases hrj : g.rep j with
          | none => unfold Cell.inB at hj; rw [hrj] at hj; cases hj
          | some ob =>
              have hlt := g.orbit_lt_blocks j ob.1 ob.2 hrj
              let rj : Fin g.blocks := ⟨ob.1.val, hlt⟩
              have hjb : g.inBlock rj j = true := by simp [Cell.inBlock, hrj, rj]
              have heq := (hall_ok rj).1 j (List.mem_filter.mpr ⟨List.mem_finRange j, hjb⟩)
              rw [embed, hall_n rj, embedAtom] at heq; exact (normVal_eq_neut_iff g x j).mp heq
        · have hex : ∃ r ∈ List.finRange g.blocks, x (g.repCoord r) ≠ none := by
            rcases all_true_or_false (fun r : Fin g.blocks => (x (g.repCoord r)).isNone) (List.finRange g.blocks) with h | ⟨r, hr, hnr⟩
            · exfalso; exact hall_n (fun r => Option.isNone_iff_eq_none.mp (h r (List.mem_finRange r)))
            · exact ⟨r, hr, fun hc => by simp [hc] at hnr⟩
          obtain ⟨r, _, hr⟩ := hex; exact ⟨r, hr⟩
      -- Case A: `x (g.repCoord r0) = none` (`u_0 = e`)
      cases hu0 : x (g.repCoord r0) with
      | none =>
          have hu0_e : embed x (g.repCoord r0) = .neut := by simp [embed, hu0, embedAtom]
          have hB1_e : B1 = .neut := by
            dsimp only [B1]; rw [hu0_e]; cases hnl : g.neutralList with
            | nil => rfl
            | cons v0 vs =>
                dsimp only
                rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
                · rw [(eval_neutVal x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (hall w hw))]; rfl
                · rw [(eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩]; rfl
          -- Find smallest `r_min ≥ 1` with `x (repCoord r_min) ≠ none`
          have hmin : ∃ r : Fin g.blocks, 1 ≤ r.val ∧ x (g.repCoord r) ≠ none ∧
              ∀ q : Fin g.blocks, q.val < r.val → x (g.repCoord q) = none := by
            have haux : ∀ (m : Nat) (r : Fin g.blocks), r.val ≤ m → x (g.repCoord r) ≠ none →
                ∃ r' : Fin g.blocks, 1 ≤ r'.val ∧ x (g.repCoord r') ≠ none ∧
                  ∀ q : Fin g.blocks, q.val < r'.val → x (g.repCoord q) = none := by
              intro m; induction m with
              | zero => intro r hr hne; exfalso; exact hne (by rw [show r = r0 from Fin.ext (by dsimp [r0]; omega), hu0])
              | succ m ih =>
                  intro r hr hne
                  by_cases hex_lt : (List.finRange g.blocks).any (fun q => decide (q.val < r.val) && !(x (g.repCoord q)).isNone) = true
                  · obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hex_lt
                    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hq
                    exact ih q (by omega) (fun hc => by simp [hc] at hq)
                  · refine ⟨r, ?_, hne, fun q hq => ?_⟩
                    · by_cases h0 : r.val = 0
                      · exfalso; exact hne (by rw [show r = r0 from Fin.ext h0, hu0])
                      · omega
                    · cases hxq : x (g.repCoord q) with
                      | none => rfl
                      | some _ =>
                          exfalso; apply hex_lt; apply List.any_eq_true.mpr
                          exact ⟨q, List.mem_finRange q, by simp [hq, hxq]⟩
            obtain ⟨r, hr⟩ := hocc_ex; exact haux g.blocks r (Nat.le_of_lt r.isLt) hr
          obtain ⟨r, hr1, hrne, hprev_none⟩ := hmin
          have hBr_e : B r = .neut := by
            dsimp only [B]; by_cases h1 : r.val = 1
            · simp only [h1, ite_true]; exact hB1_e
            · simp only [h1, ite_false, hu0_e]
              have hpn : x (g.repCoord ⟨r.val - 1, by omega⟩) = none := hprev_none ⟨r.val - 1, by omega⟩ (by dsimp; omega)
              simp only [embed, hpn, embedAtom]; rfl
          have hTr_bot : T r = .bot := by
            dsimp only [T]; rw [hbv r, hBr_e]
            cases hxr : x (g.repCoord r) with
            | none => exact absurd hxr hrne
            | some ob =>
                simp only [embed, hxr, embedAtom]
                rw [Mk.meet_ne_atoms (.atom ob.1 ob.2) .neut trivial trivial (fun h => nomatch h)]; rfl
          exact hW_bot_of_T r hr1 hTr_bot
      | some ob0 =>
          have hu0_a : embed x (g.repCoord r0) = .atom ob0.1 ob0.2 := by simp [embed, hu0, embedAtom]
          have hpz0_a : Mk.invP (blockVal g x r0) = .atom ob0.1 (!ob0.2) := by
            rw [hbv r0, hu0_a]; rfl
          have hle_pz0 : Mk.le (meetList (Mk.invP (blockVal g x r0)) tlW) (.atom ob0.1 (!ob0.2)) := by
            rw [← hpz0_a]; exact (meetList_le_elem _ _).1
          -- Helper: if `u_0 = u_j = .atom ob0.1 ob0.2` for some `1 ≤ j ≤ b - 1`, domino gives `W = .bot`!
          have hdomino : ∀ (j : Nat) (hj1 : 1 ≤ j) (hjlt : j < g.blocks),
              embed x (g.repCoord ⟨j, hjlt⟩) = .atom ob0.1 ob0.2 →
              meetList (Mk.invP (blockVal g x r0)) tlW = .bot := by
            intro j hj1 hjlt heqj
            have hstep : ∀ (d : Nat) (idx : Nat) (h1 : 1 ≤ idx) (hlt : idx < g.blocks),
                g.blocks - 1 - idx ≤ d → embed x (g.repCoord ⟨idx, hlt⟩) = .atom ob0.1 ob0.2 →
                meetList (Mk.invP (blockVal g x r0)) tlW = .bot := by
              intro d; induction d with
              | zero =>
                  intro idx h1 hlt hle heq
                  have hlast : idx = g.blocks - 1 := by omega
                  have hmem_c : (r0, ⟨idx, hlt⟩, false) ∈ pmRemCrossTriples g.blocks :=
                    (mem_pmRemCrossTriples_iff r0 ⟨idx, hlt⟩ false).mpr ⟨by dsimp [r0]; omega, by dsimp [r0]; omega⟩
                  have hval_c : Mk.join (embed x (g.repCoord r0)) (Mk.invPBool false (embed x (g.repCoord ⟨idx, hlt⟩))) = .atom ob0.1 ob0.2 := by
                    rw [hu0_a, heq]; exact Mk.join_self _
                  have hle_c := (meetList_le_elem (Mk.invP (blockVal g x r0)) tlW).2 _
                    (List.mem_append_right _ (List.mem_map.mpr ⟨(r0, ⟨idx, hlt⟩, false), hmem_c, hval_c⟩))
                  rcases hle_pz0 with hb1 | htop | he1
                  · exact hb1
                  · cases htop
                  · rw [he1] at hle_c; rcases hle_c with hc | hc | he2
                    · cases hc
                    · cases hc
                    · injection he2 with _ hs; cases ob0.2 <;> simp at hs
              | succ d ih =>
                  intro idx h1 hlt hle heq
                  by_cases hlast : idx = g.blocks - 1
                  · exact ih idx h1 hlt (by omega) heq
                  · let nxt : Fin g.blocks := ⟨idx + 1, by omega⟩
                    have hBnxt : B nxt = .atom ob0.1 ob0.2 := by
                      dsimp only [B, nxt]; have hne1 : idx + 1 ≠ 1 := by omega
                      simp only [hne1, ite_false, hu0_a]
                      have hpr : (⟨idx + 1 - 1, by omega⟩ : Fin g.blocks) = ⟨idx, hlt⟩ := Fin.ext (by simp)
                      rw [hpr, heq]; exact Mk.join_self _
                    by_cases hsame : embed x (g.repCoord nxt) = .atom ob0.1 ob0.2
                    · exact ih (idx + 1) (by omega) (by omega) (by omega) hsame
                    · have hTnxt_bot : T nxt = .bot := by
                        dsimp only [T]; rw [hbv nxt, hBnxt]
                        have hat : Mk.isCarrierAtom (embed x (g.repCoord nxt)) := embedAtom_isCarrierAtom _
                        rw [Mk.meet_ne_atoms (embed x (g.repCoord nxt)) (.atom ob0.1 ob0.2) hat trivial hsame]; rfl
                      exact hW_bot_of_T nxt (by dsimp [nxt]; omega) hTnxt_bot
            exact hstep g.blocks j hj1 hjlt (by omega) heqj
          -- Case B: some block `r ≥ 1` is missing (`x (repCoord r) = none`)
          by_cases hmiss : ∃ r : Fin g.blocks, x (g.repCoord r) = none
          · obtain ⟨rm, hrm⟩ := hmiss
            have hrm1 : 1 ≤ rm.val := by
              by_cases h0 : rm.val = 0
              · exfalso; rw [show rm = r0 from Fin.ext h0, hu0] at hrm; cases hrm
              · omega
            have hTrm : T rm = .neut ∨ T rm = .bot := by
              dsimp only [T]; rw [hbv rm, show embed x (g.repCoord rm) = .neut by simp [embed, hrm, embedAtom]]
              cases hBr : B rm with
              | bot => exact Or.inr rfl
              | neut => exact Or.inl rfl
              | top => exact Or.inl rfl
              | atom o s => exact Or.inr rfl
            have hle_T := (meetList_le_elem (Mk.invP (blockVal g x r0)) tlW).2 (T rm)
              (List.mem_append_left _ (List.mem_map.mpr ⟨rm, hmem_ge1 rm hrm1, rfl⟩))
            rcases hTrm with he | hbt
            · rw [he] at hle_T
              rcases hle_pz0 with hb1 | htop | he1
              · exact hb1
              · cases htop
              · rw [he1] at hle_T; rcases hle_T with hc | hc | hc <;> cases hc
            · exact hW_bot_of_T rm hrm1 hbt
          · -- All blocks are occupied!
            have hall_occ : ∀ r : Fin g.blocks, x (g.repCoord r) ≠ none := fun r hr => hmiss ⟨r, hr⟩
            -- Case C: some two blocks `p < q` collide on the same orbit!
            by_cases hcoll : ∃ (p q : Fin g.blocks), p.val < q.val ∧
                ∃ (o : Fin k) (sp sq : Bool), x (g.repCoord p) = some (o, sp) ∧ x (g.repCoord q) = some (o, sq)
            · obtain ⟨p, q, hltpq, o, sp, sq, hxp, hxq⟩ := hcoll
              have hup : embed x (g.repCoord p) = .atom o sp := by simp [embed, hxp, embedAtom]
              have huq : embed x (g.repCoord q) = .atom o sq := by simp [embed, hxq, embedAtom]
              let fl : Bool := xor sp sq
              by_cases homit : p.val = 0 ∧ q.val < g.blocks - 1 ∧ fl = false
              · have hp0 : p = r0 := Fin.ext homit.1
                have hob : o = ob0.1 ∧ sp = ob0.2 := by
                  rw [hp0, hu0] at hxp; injection hxp with hpr
                  exact ⟨(congrArg Prod.fst hpr).symm, (congrArg Prod.snd hpr).symm⟩
                have hsq : sq = ob0.2 := by
                  have : xor sp sq = false := homit.2.2
                  rw [hob.2] at this; cases h2 : ob0.2 <;> rw [h2] at this <;> cases sq <;> first | rfl | exact absurd this (by decide)
                have hqeq : embed x (g.repCoord ⟨q.val, q.isLt⟩) = .atom ob0.1 ob0.2 := by
                  rw [huq, hob.1, hsq]
                exact hdomino q.val (by omega) q.isLt hqeq
              · have hmem_c : (p, q, fl) ∈ pmRemCrossTriples g.blocks :=
                  (mem_pmRemCrossTriples_iff p q fl).mpr ⟨hltpq, homit⟩
                have hval_c : Mk.join (embed x (g.repCoord p)) (Mk.invPBool fl (embed x (g.repCoord q))) = .atom o sp := by
                  rw [hup, huq, Mk.invPBool_atom]; have hxf : xor fl sq = sp := by dsimp [fl]; cases sp <;> cases sq <;> rfl
                  rw [hxf, Mk.join_self]
                have hle_c := (meetList_le_elem (Mk.invP (blockVal g x r0)) tlW).2 _
                  (List.mem_append_right _ (List.mem_map.mpr ⟨(p, q, fl), hmem_c, hval_c⟩))
                by_cases hsame0 : (Mk.atom ob0.1 (!ob0.2) : Mk k) = .atom o sp
                · injection hsame0 with ho_eq hs_eq
                  subst ho_eq
                  have hp_pos : 0 < p.val := by
                    by_cases h0 : p.val = 0
                    · exfalso; rw [show p = r0 from Fin.ext h0, hu0] at hxp; injection hxp with hpr
                      have h2 := congrArg Prod.snd hpr
                      rw [← hs_eq] at h2; cases ob0.2 <;> simp at h2
                    · omega
                  have hmem_c0 : (r0, p, true) ∈ pmRemCrossTriples g.blocks :=
                    (mem_pmRemCrossTriples_iff r0 p true).mpr ⟨by dsimp [r0]; omega, by simp⟩
                  have hval_c0 : Mk.join (embed x (g.repCoord r0)) (Mk.invPBool true (embed x (g.repCoord p))) = .atom ob0.1 ob0.2 := by
                    rw [hu0_a, hup, Mk.invPBool_atom, ← hs_eq]
                    have hxb : xor true (!ob0.2) = ob0.2 := by cases ob0.2 <;> rfl
                    rw [hxb, Mk.join_self]
                  have hle_c0 := (meetList_le_elem (Mk.invP (blockVal g x r0)) tlW).2 _
                    (List.mem_append_right _ (List.mem_map.mpr ⟨(r0, p, true), hmem_c0, hval_c0⟩))
                  rcases hle_pz0 with hb1 | htop | he1
                  · exact hb1
                  · cases htop
                  · rw [he1] at hle_c0; rcases hle_c0 with hc | hc | he2
                    · cases hc
                    · cases hc
                    · injection he2 with _ hs; cases ob0.2 <;> simp at hs
                · rcases hle_pz0 with hb1 | htop | he1
                  · exact hb1
                  · cases htop
                  · rw [he1] at hle_c; rcases hle_c with hc | hc | he2
                    · cases hc
                    · cases hc
                    · exact absurd he2 hsame0
            · -- All blocks occupied and pairwise distinct orbits! So `g.neutralList` must be non-empty and `E = .bot`!
              have hdiff : ∀ (r1 r2 : Fin g.blocks), r1 ≠ r2 → ∀ (o1 : Fin k) (s1 : Bool) (o2 : Fin k) (s2 : Bool),
                  x (g.repCoord r1) = some (o1, s1) → x (g.repCoord r2) = some (o2, s2) → o1 ≠ o2 := by
                intro r1 r2 hne o1 s1 o2 s2 h1 h2 ho; subst ho; apply hcoll
                have hne_v : r1.val ≠ r2.val := fun h => hne (Fin.ext h)
                by_cases hlt : r1.val < r2.val
                · exact ⟨r1, r2, hlt, o1, s1, s2, h1, h2⟩
                · exact ⟨r2, r1, by omega, o1, s2, s1, h2, h1⟩
              have hdiff_emb : ∀ (r1 r2 : Fin g.blocks), r1 ≠ r2 → ∀ (o1 : Fin k) (s1 : Bool) (o2 : Fin k) (s2 : Bool),
                  embed x (g.repCoord r1) = .atom o1 s1 → embed x (g.repCoord r2) = .atom o2 s2 → o1 ≠ o2 := by
                intro r1 r2 hne o1 s1 o2 s2 h1 h2 ho
                cases hx1 : x (g.repCoord r1) with
                | none => simp [embed, hx1, embedAtom] at h1
                | some ob1 =>
                    cases hx2 : x (g.repCoord r2) with
                    | none => simp [embed, hx2, embedAtom] at h2
                    | some ob2 =>
                        simp only [embed, hx1, hx2, embedAtom] at h1 h2
                        injection h1 with ho1 hs1; injection h2 with ho2 hs2
                        exact hdiff r1 r2 hne ob1.1 ob1.2 ob2.1 ob2.2 hx1 hx2 (ho1.trans (ho.trans ho2.symm))
              cases hnl : g.neutralList with
              | nil =>
                  exfalso; apply hns; apply (sameCell_iff_normVal g x).mpr
                  have hh0 : g.hLen = 0 := by unfold Cell.hLen; rw [hnl]; rfl
                  refine ⟨(fun v hv => by rw [g.inB_false_of_hLen_zero hh0 v] at hv; cases hv),
                          (fun r => (hall_ok r).1),
                          (fun r => by cases h : x (g.repCoord r) with | none => exact absurd h (hall_occ r) | some _ => simp [embed, h, embedAtom, Mk.isNonFixed]),
                          hdiff_emb⟩
              | cons v0 vs =>
                  have he_bot : neutVal x v0 vs = .bot := by
                    rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
                    · exfalso; apply hns; apply (sameCell_iff_normVal g x).mpr
                      refine ⟨(fun v hv => Option.isNone_iff_eq_none.mp (hall v (by rw [← hnl]; exact List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩))),
                              (fun r => (hall_ok r).1),
                              (fun r => by cases h : x (g.repCoord r) with | none => exact absurd h (hall_occ r) | some _ => simp [embed, h, embedAtom, Mk.isNonFixed]),
                              hdiff_emb⟩
                    · exact (eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩
                  let r1 : Fin g.blocks := ⟨1, by omega⟩
                  have hB1_a : B1 = .atom ob0.1 ob0.2 := by dsimp only [B1]; rw [hnl]; dsimp only; rw [he_bot, hu0_a, Mk.join_bot_left]
                  have hT1_bot : T r1 = .bot := by
                    have hBr1 : B r1 = B1 := by dsimp only [B]; simp only [show r1.val = 1 from rfl, ite_true]
                    dsimp only [T]; rw [hBr1, hB1_a, hbv r1]
                    cases h1 : x (g.repCoord r1) with
                    | none => exact absurd h1 (hall_occ r1)
                    | some ob1 =>
                        have hne_o := hdiff r1 r0 (fun h => by have := congrArg Fin.val h; dsimp [r1, r0] at this; omega)
                          ob1.1 ob1.2 ob0.1 ob0.2 h1 hu0
                        simp only [embed, h1, embedAtom]
                        rw [Mk.meet_ne_atoms (.atom ob1.1 ob1.2) (.atom ob0.1 ob0.2) trivial trivial (fun h => hne_o (by injection h))]; rfl
                  have hW := hW_bot_of_T r1 (by simp [r1]) hT1_bot
                  simpa only [tlW, T, B, B1, hnl] using hW
    · -- Some block `r` has `blockVal g x r = .bot`
      have hex : ∃ r : Fin g.blocks, blockVal g x r = .bot := by
        rcases all_true_or_false (fun r : Fin g.blocks => decide (blockVal g x r ≠ .bot)) (List.finRange g.blocks) with h | ⟨r, _, hr⟩
        · exfalso; exact hall_con (fun r => of_decide_eq_true (h r (List.mem_finRange r)))
        · exact ⟨r, by by_cases hb' : blockVal g x r = .bot; exact hb'; exfalso; simp [hb'] at hr⟩
      obtain ⟨r, hr⟩ := hex
      by_cases h0 : r.val = 0
      · have hr0 : r = r0 := Fin.ext h0; rw [hr0] at hr; exact meetList_bot_of_mem _ _ (Or.inl (by rw [hr]; rfl))
      · exact hW_bot_of_T r (by omega) (by dsimp only [T]; rw [hr, Mk.meet_bot_left]; rfl)

private theorem theorem_H_mixed {k n : Nat} (g : Cell k n) (hb : 2 ≤ g.blocks)
    (hcase : 1 ≤ g.hLen ∨ g.blocks = 2) :
    ∃ d : Dag n, IsExactGuardDag g d ∧ d.size = exactUnrestrictedDagSize g ∧
      dagDepth d ≤ ceilLog2 (d.size + 1) + 5 := by
  let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  let u0 : WRef n := (.inl (g.repCoord r0), false)
  obtain ⟨⟨sufZ, hsufZ, hlenZ⟩, hZ_wf, hZ_len2, hZ_get⟩ := pushBlockConjLoopKraft_spec g (List.finRange g.blocks) [] wfWList_nil
  let resZ := pushBlockConjLoopKraft g (List.finRange g.blocks) []
  let gsZ := resZ.1
  let zRef : Fin g.blocks → WRef n × Nat := fun r => resZ.2.getD r.val ((.inl (g.repCoord r), false), 0)
  have hz_len : gsZ.length = g.mLen - g.blocks := by
    rw [show gsZ = resZ.1 from rfl, hsufZ, List.nil_append, hlenZ]
    have hsum1 : sumNat (fun r : Fin g.blocks => g.blockSize r - 1) (List.finRange g.blocks) + g.blocks = g.mLen := by
      have h1 := sumNat_congr (fun r : Fin g.blocks => (g.blockSize r - 1) + 1) (fun r => g.blockSize r)
        (List.finRange g.blocks) (fun r _ => by have := g.blockSize_pos r; omega)
      rw [sumNat_add, sumNat_const, List.length_finRange, Nat.one_mul, g.sum_blockSize] at h1; exact h1
    have := g.blocks_le_mLen; omega
  have hz_spec : ∀ r : Fin g.blocks, (zRef r).1.wf gsZ.length ∧ (zRef r).2 = ceilLog2 (g.blockSize r) ∧
      wRefDepth gsZ (zRef r).1 ≤ (zRef r).2 ∧ (∀ x : Word k n, evalWRef (embed x) gsZ (zRef r).1 = blockVal g x r) := fun r => by
    have hlt1 : r.val < (List.finRange g.blocks).length := by simp
    have hlt2 : r.val < resZ.2.length := by rw [hZ_len2]; exact hlt1
    have hget : zRef r = resZ.2[r.val]'hlt2 := list_getD_eq_getElem _ _ _ hlt2
    rw [hget]
    have h := hZ_get r.val hlt1 hlt2
    have hfr : (List.finRange g.blocks)[r.val]'hlt1 = r := Fin.ext (by simp)
    rw [hfr] at h; exact h
  let dB1 := ceilLog2 (g.hLen + 1) + 1
  let resB1 : List (WGate n) × WRef n :=
    match g.neutralList with
    | [] => (gsZ ++ [⟨true, u0, u0.flip⟩], (.inr gsZ.length, false))
    | v0 :: vs =>
        let resE := pushNeutGuardKraft gsZ v0 vs
        (resE.1 ++ [⟨true, resE.2, u0⟩], (.inr resE.1.length, false))
  have hB1_spec : (∃ sufB1, resB1.1 = gsZ ++ sufB1 ∧ sufB1.length = g.hLen + 1) ∧
      wfWList resB1.1 ∧ resB1.2.wf resB1.1.length ∧ wRefDepth resB1.1 resB1.2 ≤ dB1 ∧
      (∀ x : Word k n, evalWRef (embed x) resB1.1 resB1.2 =
        match g.neutralList with
        | [] => Mk.join (embed x (g.repCoord r0)) (Mk.invP (embed x (g.repCoord r0)))
        | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord r0))) := by
    dsimp only [resB1]; cases hnl : g.neutralList with
    | nil =>
        have hh0 : g.hLen = 0 := by unfold Cell.hLen; rw [hnl]; rfl
        refine ⟨⟨[⟨true, u0, u0.flip⟩], rfl, by simp [hh0]⟩, wfWList_snoc hZ_wf trivial trivial,
          by simp [WRef.wf], ?_, fun x => ?_⟩
        · simp only [wRefDepth]; rw [wGateDepth_snoc_last gsZ ⟨true, u0, u0.flip⟩ trivial trivial]
          simp [u0, WRef.flip, wRefDepth, dB1]
        · simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
          rw [evalWList_snoc_last (embed x) gsZ ⟨true, u0, u0.flip⟩ trivial trivial]; rfl
    | cons v0 vs =>
        dsimp only
        have hhh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
        obtain ⟨⟨sufE, hsufE, hlenE⟩, hE_wf, hE_rwf, hE_dep, hE_ev⟩ := pushNeutGuardKraft_spec gsZ v0 vs hZ_wf
        let resE := pushNeutGuardKraft gsZ v0 vs
        refine ⟨⟨sufE ++ [⟨true, resE.2, u0⟩], by rw [hsufE, List.append_assoc], by simp [hlenE, hhh]⟩,
          wfWList_snoc hE_wf hE_rwf trivial, by simp [WRef.wf], ?_, fun x => ?_⟩
        · simp only [wRefDepth]; rw [wGateDepth_snoc_last resE.1 ⟨true, resE.2, u0⟩ hE_rwf trivial]
          simp only [u0, wRefDepth, Nat.max_zero]
          have hdepE : wRefDepth resE.1 resE.2 ≤ ceilLog2 (vs.length + 2) := hE_dep
          rw [show vs.length + 2 = g.hLen + 1 by omega] at hdepE
          change 1 + wRefDepth resE.1 resE.2 ≤ ceilLog2 (g.hLen + 1) + 1; omega
        · simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
          rw [evalWList_snoc_last (embed x) resE.1 ⟨true, resE.2, u0⟩ hE_rwf trivial]
          have hEv : evalWRef (embed x) resE.1 resE.2 = neutVal x v0 vs := hE_ev k x
          simp only [ite_true, hEv]; rfl
  obtain ⟨⟨sufB1, hsufB1, hlenB1⟩, hwfB1, hrB1wf, hdB1, hevB1⟩ := hB1_spec
  let gsB1 := resB1.1
  let rB1 := resB1.2
  have hle_ZB1 : gsZ.length ≤ gsB1.length := by dsimp only [gsB1]; rw [hsufB1, List.length_append]; omega
  let b2Gates : List (WGate n) :=
    (pmIdxGe2 g.blocks).map (fun i =>
      let prev : Fin g.blocks := ⟨i.val - 1, by omega⟩
      ⟨true, u0, (.inl (g.repCoord prev), false)⟩)
  let gsB := gsB1 ++ b2Gates
  have hb2_len : b2Gates.length = g.blocks - 2 := by simp [b2Gates, pmIdxGe2]
  have hwfB : wfWList gsB := by
    intro j hj; by_cases hlt : j < gsB1.length
    · rw [List.getElem_append_left hlt]; exact hwfB1 j hlt
    · rw [List.getElem_append_right (by omega)]
      have hmem := List.getElem_mem (show j - gsB1.length < b2Gates.length by rw [List.length_append] at hj; omega)
      rcases List.mem_map.mp hmem with ⟨i, _, heq⟩; rw [← heq]; exact ⟨trivial, trivial⟩
  let bRef : Fin g.blocks → WRef n × Nat := fun i =>
    if i.val = 1 then (rB1, dB1) else ((.inr (gsB1.length + (i.val - 2)), false), 1)
  have hB_spec : ∀ (i : Fin g.blocks), 1 ≤ i.val →
      (bRef i).1.wf gsB.length ∧ wRefDepth gsB (bRef i).1 ≤ (bRef i).2 ∧
      (∀ x : Word k n, evalWRef (embed x) gsB (bRef i).1 =
        if i.val = 1 then
          match g.neutralList with
          | [] => Mk.join (embed x (g.repCoord r0)) (Mk.invP (embed x (g.repCoord r0)))
          | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord r0))
        else Mk.join (embed x (g.repCoord r0)) (embed x (g.repCoord ⟨i.val - 1, by omega⟩))) := fun i hi => by
    dsimp only [bRef]; by_cases h1 : i.val = 1
    · simp only [h1, ite_true]
      refine ⟨WRef.wf_mono (by dsimp [gsB, gsB1]; rw [List.length_append]; omega) hrB1wf,
        by rw [wRefDepth_append_left gsB1 b2Gates hrB1wf]; exact hdB1,
        fun x => by rw [evalWRef_append_left (embed x) gsB1 b2Gates hrB1wf]; exact hevB1 x⟩
    · simp only [h1, ite_false]
      have hlt2 : i.val - 2 < (pmIdxGe2 g.blocks).length := by simp [pmIdxGe2]; have := i.isLt; omega
      have hbd : gsB1.length + (i.val - 2) < gsB.length := by dsimp only [gsB]; rw [List.length_append, hb2_len]; have := i.isLt; omega
      have hget_i : (pmIdxGe2 g.blocks)[i.val - 2]'hlt2 = i := Fin.ext (by simp [pmIdxGe2]; omega)
      have hget_g : gsB[gsB1.length + (i.val - 2)]'hbd = ⟨true, u0, (.inl (g.repCoord ⟨i.val - 1, by omega⟩), false)⟩ := by
        dsimp only [gsB]; rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left, b2Gates, List.getElem_map, hget_i]
      refine ⟨hbd, ?_, fun x => ?_⟩
      · simp only [wRefDepth]; rw [wGateDepth_eq_step gsB hwfB _ hbd, hget_g]; simp [u0, wRefDepth]
      · simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
        have hstep := eval_compileDag_gate (embed x) gsB hwfB u0 trivial (gsB1.length + (i.val - 2)) hbd
        rw [← hstep, evalDagGate_eq (embed x) (compileDag gsB hwfB u0 trivial) ⟨_, hbd⟩]
        dsimp only [compileDag]; simp only [hget_g, ite_true]; rfl
  -- Step 4: `tGates` (`2 * (b - 1)` gates)
  let tBase := gsB.length
  let tGates : List (WGate n) :=
    (List.finRange (pmIdxGe1 g.blocks).length).flatMap (fun j =>
      let i := (pmIdxGe1 g.blocks)[j.val]'j.isLt
      let aIdx := tBase + 2 * j.val
      [⟨false, (zRef i).1, (bRef i).1⟩, ⟨true, (.inr aIdx, false), (.inr aIdx, true)⟩])
  let gsT := gsB ++ tGates
  have hge1_len : (pmIdxGe1 g.blocks).length = g.blocks - 1 := by simp [pmIdxGe1]
  have htGates_len : tGates.length = 2 * (g.blocks - 1) := by
    have haux : ∀ (l : List (Fin (pmIdxGe1 g.blocks).length)),
        (l.flatMap (fun j => let i := (pmIdxGe1 g.blocks)[j.val]'j.isLt; let aIdx := tBase + 2 * j.val;
          ([⟨false, (zRef i).1, (bRef i).1⟩, ⟨true, (.inr aIdx, false), (.inr aIdx, true)⟩] : List (WGate n)))).length = 2 * l.length := fun l => by
      induction l with | nil => rfl | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [haux, List.length_finRange, hge1_len]
  have htGates_get : ∀ (j : Nat) (hj : j < (pmIdxGe1 g.blocks).length),
      let i := (pmIdxGe1 g.blocks)[j]'hj
      tGates[2 * j]'(by rw [htGates_len, ← hge1_len]; omega) = ⟨false, (zRef i).1, (bRef i).1⟩ ∧
      tGates[2 * j + 1]'(by rw [htGates_len, ← hge1_len]; omega) = ⟨true, (.inr (tBase + 2 * j), false), (.inr (tBase + 2 * j), true)⟩ := by
    intro j hj
    have hgen : ∀ (m : Nat) (f : Fin m → WGate n × WGate n) (q : Nat) (hq : q < m),
        ((List.finRange m).flatMap (fun u => [(f u).1, (f u).2]))[2 * q]'(by
          have hl : ∀ (l : List (Fin m)), (l.flatMap (fun u => [(f u).1, (f u).2])).length = 2 * l.length := fun l => by
            induction l with | nil => rfl | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
          rw [hl, List.length_finRange]; omega) = (f ⟨q, hq⟩).1 ∧
        ((List.finRange m).flatMap (fun u => [(f u).1, (f u).2]))[2 * q + 1]'(by
          have hl : ∀ (l : List (Fin m)), (l.flatMap (fun u => [(f u).1, (f u).2])).length = 2 * l.length := fun l => by
            induction l with | nil => rfl | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
          rw [hl, List.length_finRange]; omega) = (f ⟨q, hq⟩).2 := by
      intro m; induction m with
      | zero => intro _ _ hq; exact absurd hq (Nat.not_lt_zero _)
      | succ m ih =>
          intro f q hq
          have hlist : (List.finRange (m + 1)).flatMap (fun u => [(f u).1, (f u).2]) =
              (List.finRange m).flatMap (fun u => [(f u.castSucc).1, (f u.castSucc).2]) ++
                [(f (Fin.last m)).1, (f (Fin.last m)).2] := by
            rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]
          have hlen_l : ((List.finRange m).flatMap (fun u => [(f u.castSucc).1, (f u.castSucc).2])).length = 2 * m := by
            clear ih hq hlist; have hl : ∀ (l : List (Fin m)), (l.flatMap (fun u => [(f u.castSucc).1, (f u.castSucc).2])).length = 2 * l.length := fun l => by
              induction l with | nil => rfl | cons _ tl ih' => simp [List.flatMap_cons, ih']; omega
            rw [hl, List.length_finRange]
          have hge_eq : ∀ (l1 l2 : List (WGate n)) (h : l1 = l2) (k' : Nat) (h1 : k' < l1.length), l1[k']'h1 = l2[k']'(h ▸ h1) := fun _ _ h _ _ => by subst h; rfl
          rw [hge_eq _ _ hlist (2 * q), hge_eq _ _ hlist (2 * q + 1)]
          by_cases hlt : q < m
          · rw [List.getElem_append_left (by rw [hlen_l]; omega), List.getElem_append_left (by rw [hlen_l]; omega)]
            exact ih (fun u => f u.castSucc) q hlt
          · have hqm : q = m := by omega
            subst hqm
            rw [List.getElem_append_right (by rw [hlen_l]; omega), List.getElem_append_right (by rw [hlen_l]; omega)]
            simp only [hlen_l, Nat.sub_self, show 2 * q + 1 - 2 * q = 1 by omega, List.getElem_cons_zero, List.getElem_cons_succ]
            exact ⟨rfl, rfl⟩
    exact hgen (pmIdxGe1 g.blocks).length
      (fun u => let i := (pmIdxGe1 g.blocks)[u.val]'u.isLt; let aIdx := tBase + 2 * u.val;
        (⟨false, (zRef i).1, (bRef i).1⟩, ⟨true, (.inr aIdx, false), (.inr aIdx, true)⟩)) j hj
  have hle_ZB : gsZ.length ≤ tBase := by
    dsimp only [tBase, gsB]; rw [List.length_append]; omega
  have hwfT : wfWList gsT := by
    intro idx hidx; by_cases hlt : idx < tBase
    · rw [List.getElem_append_left hlt]; exact hwfB idx hlt
    · rw [List.getElem_append_right (by omega)]
      let q := (idx - tBase) / 2
      have hq : q < (pmIdxGe1 g.blocks).length := by dsimp only [gsT] at hidx; rw [List.length_append, htGates_len] at hidx; rw [hge1_len]; dsimp [q]; omega
      have hi1 : 1 ≤ ((pmIdxGe1 g.blocks)[q]'hq).val := by simp [pmIdxGe1]
      by_cases hev : (idx - tBase) % 2 = 0
      · have hidx_eq : idx - tBase = 2 * q := by dsimp [q]; omega
        have hget : tGates[idx - tBase]'(by dsimp only [gsT] at hidx; rw [List.length_append] at hidx; omega) = tGates[2 * q]'(by rw [htGates_len, ← hge1_len]; omega) := by congr 1
        rw [hget, (htGates_get q hq).1]
        exact ⟨WRef.wf_mono (by omega) (hz_spec _).1, WRef.wf_mono (by omega) (hB_spec _ hi1).1⟩
      · have hidx_eq : idx - tBase = 2 * q + 1 := by dsimp [q]; omega
        have hget : tGates[idx - tBase]'(by dsimp only [gsT] at hidx; rw [List.length_append] at hidx; omega) = tGates[2 * q + 1]'(by rw [htGates_len, ← hge1_len]; omega) := by congr 1
        rw [hget, (htGates_get q hq).2]; simp only [WRef.wf]; exact ⟨by omega, by omega⟩
  let tItems : List (WRef n × Nat) :=
    (List.finRange (pmIdxGe1 g.blocks).length).map (fun j =>
      let i := (pmIdxGe1 g.blocks)[j.val]'j.isLt
      ((.inr (tBase + 2 * j.val + 1), false), 2 + max (zRef i).2 (bRef i).2))
  -- Step 5: `cGates` (`b*(b-1) - (b-2)` gates)
  let cBase := gsT.length
  let cTriples := pmRemCrossTriples g.blocks
  let cGates : List (WGate n) :=
    cTriples.map (fun t => ⟨true, (.inl (g.repCoord t.1), false), (.inl (g.repCoord t.2.1), t.2.2)⟩)
  let gsC := gsT ++ cGates
  have hwfC : wfWList gsC := by
    intro idx hidx; by_cases hlt : idx < cBase
    · rw [List.getElem_append_left hlt]; exact hwfT idx hlt
    · rw [List.getElem_append_right (by omega)]
      have hmem := List.getElem_mem (show idx - cBase < cGates.length by dsimp only [gsC] at hidx; rw [List.length_append] at hidx; omega)
      rcases List.mem_map.mp hmem with ⟨_, _, heq⟩; rw [← heq]; exact ⟨trivial, trivial⟩
  let cItems : List (WRef n × Nat) :=
    (List.finRange cTriples.length).map (fun j => ((.inr (cBase + j.val), false), 1))
  have hle_ZC : gsZ.length ≤ gsC.length := by
    dsimp only [gsC, gsT]; rw [List.length_append, List.length_append]; omega
  have hle_BC : tBase ≤ gsC.length := by
    dsimp only [gsC, gsT]; rw [List.length_append, List.length_append]; omega
  -- Depth & eval of every item in `tItems ++ cItems` inside `gsC`
  have htItem_ok : ∀ (j : Nat) (hj : j < (pmIdxGe1 g.blocks).length),
      let i := (pmIdxGe1 g.blocks)[j]'hj
      WRef.wf gsC.length ((.inr (tBase + 2 * j + 1), false) : WRef n) ∧
      wRefDepth gsC (.inr (tBase + 2 * j + 1), false) ≤ 2 + max (zRef i).2 (bRef i).2 ∧
      (∀ x : Word k n, evalWRef (embed x) gsC (.inr (tBase + 2 * j + 1), false) =
        let A := Mk.meet (blockVal g x i)
          (if i.val = 1 then
            match g.neutralList with
            | [] => Mk.join (embed x (g.repCoord r0)) (Mk.invP (embed x (g.repCoord r0)))
            | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord r0))
           else Mk.join (embed x (g.repCoord r0)) (embed x (g.repCoord ⟨i.val - 1, by omega⟩)))
        Mk.join A (Mk.invP A)) := fun j hj => by
    let i := (pmIdxGe1 g.blocks)[j]'hj
    have hi1 : 1 ≤ i.val := by
      have : ((pmIdxGe1 g.blocks)[j]'hj).val = j + 1 := by simp [pmIdxGe1]
      dsimp only [i]; omega
    have hbd0 : tBase + 2 * j < gsT.length := by dsimp only [gsT]; rw [List.length_append, htGates_len, ← hge1_len]; omega
    have hbd1 : tBase + 2 * j + 1 < gsT.length := by dsimp only [gsT]; rw [List.length_append, htGates_len, ← hge1_len]; omega
    have hbd0C : tBase + 2 * j < gsC.length := by dsimp only [gsC]; rw [List.length_append]; omega
    have hbd1C : tBase + 2 * j + 1 < gsC.length := by dsimp only [gsC]; rw [List.length_append]; omega
    have hget0 : gsC[tBase + 2 * j]'hbd0C = ⟨false, (zRef i).1, (bRef i).1⟩ := by
      rw [show gsC[tBase + 2 * j]'hbd0C = gsT[tBase + 2 * j]'hbd0 from List.getElem_append_left hbd0]
      dsimp only [gsT]; rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]; exact (htGates_get j hj).1
    have hget1 : gsC[tBase + 2 * j + 1]'hbd1C = ⟨true, (.inr (tBase + 2 * j), false), (.inr (tBase + 2 * j), true)⟩ := by
      rw [show gsC[tBase + 2 * j + 1]'hbd1C = gsT[tBase + 2 * j + 1]'hbd1 from List.getElem_append_left hbd1]
      dsimp only [gsT, tBase]; rw [List.getElem_append_right (show gsB.length ≤ gsB.length + 2 * j + 1 by omega)]
      have hsub : gsB.length + 2 * j + 1 - gsB.length = 2 * j + 1 := by omega
      simp only [hsub]; exact (htGates_get j hj).2
    have hgsC_Z : gsC = gsZ ++ (sufB1 ++ b2Gates ++ tGates ++ cGates) := by
      dsimp only [gsC, gsT, gsB, gsB1]; rw [hsufB1]; simp [List.append_assoc]
    have hgsC_B : gsC = gsB ++ (tGates ++ cGates) := by dsimp only [gsC, gsT]; simp [List.append_assoc]
    refine ⟨hbd1C, ?_, fun x => ?_⟩
    · simp only [wRefDepth]
      rw [wGateDepth_eq_step gsC hwfC _ hbd1C, hget1]
      simp only [wRefDepth, Nat.max_self]
      rw [wGateDepth_eq_step gsC hwfC _ hbd0C, hget0]
      have hdz : wRefDepth gsC (zRef i).1 ≤ (zRef i).2 := by
        rw [hgsC_Z, wRefDepth_append_left gsZ _ (hz_spec i).1]; exact (hz_spec i).2.2.1
      have hdb : wRefDepth gsC (bRef i).1 ≤ (bRef i).2 := by
        rw [hgsC_B, wRefDepth_append_left gsB _ (hB_spec i hi1).1]; exact (hB_spec i hi1).2.1
      have hmx : max (wRefDepth gsC (zRef i).1) (wRefDepth gsC (bRef i).1) ≤ max (zRef i).2 (bRef i).2 :=
        Nat.max_le.mpr ⟨Nat.le_trans hdz (Nat.le_max_left _ _), Nat.le_trans hdb (Nat.le_max_right _ _)⟩
      change 1 + (1 + max (wRefDepth gsC (zRef i).1) (wRefDepth gsC (bRef i).1)) ≤ 2 + max (zRef i).2 (bRef i).2
      omega
    · have hstepC : ∀ (idx : Nat) (hidx : idx < gsC.length),
          evalWList (embed x) gsC idx =
            let gt := gsC[idx]'hidx
            if gt.isJoin then Mk.join (evalWRef (embed x) gsC gt.l) (evalWRef (embed x) gsC gt.r)
            else Mk.meet (evalWRef (embed x) gsC gt.l) (evalWRef (embed x) gsC gt.r) := fun idx hidx => by
        have h1 := eval_compileDag_gate (embed x) gsC hwfC u0 trivial idx hidx
        rw [← h1, evalDagGate_eq (embed x) (compileDag gsC hwfC u0 trivial) ⟨idx, hidx⟩]
        have href : ∀ (r : WRef n) (hr : r.wf idx),
            evalDagRef (embed x) (compileDag gsC hwfC u0 trivial) (Nat.le_of_lt hidx) (r.toDagRef hr) = evalWRef (embed x) gsC r := by
          intro r hr; rcases r with ⟨v | m, f⟩
          · rfl
          · simp only [WRef.toDagRef, evalDagRef, evalWRef]
            rw [eval_compileDag_gate (embed x) gsC hwfC u0 trivial m (Nat.lt_trans hr hidx)]
        change (if (gsC[idx]'hidx).isJoin then
                  Mk.join (evalDagRef (embed x) _ (Nat.le_of_lt hidx) ((gsC[idx]'hidx).l.toDagRef (hwfC idx hidx).1))
                          (evalDagRef (embed x) _ (Nat.le_of_lt hidx) ((gsC[idx]'hidx).r.toDagRef (hwfC idx hidx).2))
                else
                  Mk.meet (evalDagRef (embed x) _ (Nat.le_of_lt hidx) ((gsC[idx]'hidx).l.toDagRef (hwfC idx hidx).1))
                          (evalDagRef (embed x) _ (Nat.le_of_lt hidx) ((gsC[idx]'hidx).r.toDagRef (hwfC idx hidx).2))) = _
        rw [href _ (hwfC idx hidx).1, href _ (hwfC idx hidx).2]
      have ha_ev : evalWList (embed x) gsC (tBase + 2 * j) =
          Mk.meet (blockVal g x i)
            (if i.val = 1 then
              match g.neutralList with
              | [] => Mk.join (embed x (g.repCoord r0)) (Mk.invP (embed x (g.repCoord r0)))
              | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord r0))
             else Mk.join (embed x (g.repCoord r0)) (embed x (g.repCoord ⟨i.val - 1, by omega⟩))) := by
        rw [hstepC _ hbd0C, hget0]; simp only [Bool.false_eq_true, ite_false]
        rw [hgsC_Z, evalWRef_append_left (embed x) gsZ _ (hz_spec i).1, (hz_spec i).2.2.2 x, ← hgsC_Z,
            hgsC_B, evalWRef_append_left (embed x) gsB _ (hB_spec i hi1).1, (hB_spec i hi1).2.2 x]
      simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      rw [hstepC _ hbd1C, hget1]; simp only [ite_true, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, ha_ev]; rfl
  have hcItem_ok : ∀ (j : Nat) (hj : j < cTriples.length),
      WRef.wf gsC.length ((.inr (cBase + j), false) : WRef n) ∧
      wRefDepth gsC (.inr (cBase + j), false) ≤ 1 ∧
      (∀ x : Word k n, evalWRef (embed x) gsC (.inr (cBase + j), false) =
        let t := cTriples[j]'hj
        Mk.join (embed x (g.repCoord t.1)) (Mk.invPBool t.2.2 (embed x (g.repCoord t.2.1)))) := fun j hj => by
    have hbdC : cBase + j < gsC.length := by dsimp only [gsC, cGates]; rw [List.length_append, List.length_map]; omega
    have hgetC : gsC[cBase + j]'hbdC = ⟨true, (.inl (g.repCoord (cTriples[j]'hj).1), false), (.inl (g.repCoord (cTriples[j]'hj).2.1), (cTriples[j]'hj).2.2)⟩ := by
      dsimp only [gsC]; rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left, cGates, List.getElem_map]
    refine ⟨hbdC, ?_, fun x => ?_⟩
    · simp only [wRefDepth]; rw [wGateDepth_eq_step gsC hwfC _ hbdC, hgetC]; simp [wRefDepth]
    · simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      have h1 := eval_compileDag_gate (embed x) gsC hwfC u0 trivial (cBase + j) hbdC
      rw [← h1, evalDagGate_eq (embed x) (compileDag gsC hwfC u0 trivial) ⟨_, hbdC⟩]
      dsimp only [compileDag]; simp only [hgetC, ite_true]; rfl
  -- Step 6: `pushMeetWKraft` for `W` and final `G = W ∨ P W`
  have hgsC_Z : gsC = gsZ ++ (sufB1 ++ b2Gates ++ tGates ++ cGates) := by
    dsimp only [gsC, gsT, gsB, gsB1]; rw [hsufB1]; simp [List.append_assoc]
  have hz0C_ok : (zRef r0).1.flip.wf gsC.length ∧ wRefDepth gsC (zRef r0).1.flip ≤ (zRef r0).2 :=
    ⟨WRef.flip_wf (WRef.wf_mono hle_ZC (hz_spec r0).1),
     by rw [wRefDepth_flip, hgsC_Z, wRefDepth_append_left gsZ _ (hz_spec r0).1]; exact (hz_spec r0).2.2.1⟩
  obtain ⟨⟨sufW, hsufW, hlenW⟩, hW_wf, hW_rwf, hW_dep, hW_ev⟩ := pushMeetWKraft_spec gsC ((zRef r0).1.flip, (zRef r0).2) (tItems ++ cItems) hwfC hz0C_ok
    (fun p hp => by
      rcases List.mem_append.mp hp with hm1 | hm2
      · rcases List.mem_map.mp hm1 with ⟨j, _, rfl⟩; exact ⟨(htItem_ok j.val j.isLt).1, (htItem_ok j.val j.isLt).2.1⟩
      · rcases List.mem_map.mp hm2 with ⟨j, _, rfl⟩; exact ⟨(hcItem_ok j.val j.isLt).1, (hcItem_ok j.val j.isLt).2.1⟩)
  let resW := pushMeetWKraft gsC ((zRef r0).1.flip, (zRef r0).2) (tItems ++ cItems)
  let gtG : WGate n := ⟨true, resW.2, resW.2.flip⟩
  let gsFinal := resW.1 ++ [gtG]
  have hwfF : wfWList gsFinal := wfWList_snoc hW_wf hW_rwf (WRef.flip_wf hW_rwf)
  let outR : WRef n := (.inr resW.1.length, false)
  have houtR : outR.wf gsFinal.length := by simp [outR, WRef.wf, gsFinal]
  have hcT_len := pmRemCrossTriples_length g.blocks hb
  have hlen_final : gsFinal.length = exactUnrestrictedDagSize g := by
    have hsz : exactUnrestrictedDagSize g = 2 * g.blocks * g.blocks + n - g.blocks + 1 := by
      unfold exactUnrestrictedDagSize
      have hb1 : g.blocks ≠ 1 := by omega
      by_cases hb2 : g.blocks = 2
      · simp [hb2]; omega
      · have hh_ne : g.hLen ≠ 0 := by rcases hcase with h1 | h2 <;> omega
        simp [hb1, hb2, hh_ne]
    have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
    have hmul : g.blocks * (g.blocks - 1) + g.blocks = g.blocks * g.blocks := by
      calc g.blocks * (g.blocks - 1) + g.blocks = g.blocks * (g.blocks - 1) + g.blocks * 1 := by simp
        _ = g.blocks * ((g.blocks - 1) + 1) := (Nat.mul_add _ _ _).symm
        _ = g.blocks * g.blocks := by rw [Nat.sub_add_cancel g.hblocks_pos]
    have h2b : 2 * g.blocks * g.blocks = 2 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
    have hlen_gsC : gsC.length = (g.mLen - g.blocks) + (g.hLen + 1) + (g.blocks - 2) + 2 * (g.blocks - 1) + cTriples.length := by
      dsimp only [gsC, gsT, gsB, gsB1, cGates]
      rw [List.length_append, List.length_append, List.length_append, hsufB1, List.length_append,
          hb2_len, List.length_map, hz_len, hlenB1, htGates_len]
    have hlen_resW : resW.1.length = gsC.length + (g.blocks - 1) + cTriples.length := by
      have h1 : resW.1 = gsC ++ sufW := hsufW
      have ht_l : tItems.length = g.blocks - 1 := by simp [tItems, hge1_len]
      have hc_l : cItems.length = cTriples.length := by simp [cItems]
      rw [h1, List.length_append, hlenW, List.length_append (as := tItems), ht_l, hc_l]; omega
    rw [hsz]; dsimp only [gsFinal]; rw [List.length_append, List.length_singleton, hlen_resW, hlen_gsC]
    change (g.mLen - g.blocks) + (g.hLen + 1) + (g.blocks - 2) + 2 * (g.blocks - 1) + (pmRemCrossTriples g.blocks).length + (g.blocks - 1) + (pmRemCrossTriples g.blocks).length + 1 = _
    omega
  refine ⟨compileDag (buildParallelMixedGates g).1 hwfF (buildParallelMixedGates g).2 houtR, ?_, hlen_final, ?_⟩
  · apply pm_eval_sem_exact g hb hcase
    intro x
    change evalDag (embed x) (compileDag gsFinal hwfF outR houtR) = _
    rw [eval_compileDag]; simp only [outR, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
    rw [evalWList_snoc_last (embed x) resW.1 gtG hW_rwf (WRef.flip_wf hW_rwf)]
    have hWv : evalWRef (embed x) resW.1 resW.2 =
        meetList (evalWRef (embed x) gsC (zRef r0).1.flip) ((tItems ++ cItems).map (fun p => evalWRef (embed x) gsC p.1)) :=
      hW_ev k (embed x)
    simp only [gtG, ite_true]; rw [evalWRef_flip, hWv]
    have hz0_ev : evalWRef (embed x) gsC (zRef r0).1.flip = Mk.invP (blockVal g x r0) := by
      rw [evalWRef_flip, hgsC_Z, evalWRef_append_left (embed x) gsZ _ (hz_spec r0).1, (hz_spec r0).2.2.2 x]
    have ht_ev : tItems.map (fun p => evalWRef (embed x) gsC p.1) =
        (pmIdxGe1 g.blocks).map (fun i =>
          let A := Mk.meet (blockVal g x i)
            (if i.val = 1 then
              match g.neutralList with
              | [] => Mk.join (embed x (g.repCoord r0)) (Mk.invP (embed x (g.repCoord r0)))
              | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord r0))
             else Mk.join (embed x (g.repCoord r0)) (embed x (g.repCoord ⟨i.val - 1, by omega⟩)))
          Mk.join A (Mk.invP A)) := by
      refine List.ext_getElem (by simp [tItems]) fun j h1 h2 => ?_
      simp only [tItems, List.getElem_map, List.getElem_finRange]
      have hj : j < (pmIdxGe1 g.blocks).length := by simp at h2; exact h2
      exact (htItem_ok j hj).2.2 x
    have hc_ev : cItems.map (fun p => evalWRef (embed x) gsC p.1) =
        cTriples.map (fun t => Mk.join (embed x (g.repCoord t.1)) (Mk.invPBool t.2.2 (embed x (g.repCoord t.2.1)))) := by
      refine List.ext_getElem (by simp [cItems]) fun j h1 h2 => ?_
      simp only [cItems, List.getElem_map, List.getElem_finRange]
      have hj : j < cTriples.length := by simp at h2; exact h2
      exact (hcItem_ok j hj).2.2 x
    rw [hz0_ev, List.map_append, ht_ev, hc_ev]; rfl
  · -- Depth bound: `dagDepth ≤ ceilLog2 (S + 1) + 5 ≤ ceilLog2 (S + 1) + 8`
    change dagDepth (compileDag gsFinal hwfF outR houtR) ≤ _
    rw [dagDepth_compileDag]; simp only [outR, wRefDepth]
    rw [wGateDepth_snoc_last resW.1 gtG hW_rwf (WRef.flip_wf hW_rwf)]
    simp only [gtG, wRefDepth_flip, Nat.max_self]
    have hdW := hW_dep
    -- Bound Kraft weight: `≤ (S + 1) * 2 ^ 4`
    have hw_z0 : 2 ^ (zRef r0).2 ≤ 8 * g.blockSize r0 := by
      rw [(hz_spec r0).2.1]
      have := pow_ceilLog2_lt_two_mul (g.blockSize_pos r0); omega
    have hw_t : sumNat (fun p : WRef n × Nat => 2 ^ p.2) tItems ≤
        sumNat (fun i : Fin g.blocks => 8 * g.blockSize i) (pmIdxGe1 g.blocks) + 16 * (g.hLen + 1) := by
      have hmap_t : sumNat (fun p : WRef n × Nat => 2 ^ p.2) tItems =
          sumNat (fun i : Fin g.blocks => 2 ^ (2 + max (zRef i).2 (bRef i).2)) (pmIdxGe1 g.blocks) := by
        dsimp only [tItems]
        have hgen : ∀ (l : List (Fin g.blocks)) (f : Fin g.blocks → Nat),
            sumNat (fun p : WRef n × Nat => 2 ^ p.2) ((List.finRange l.length).map (fun j => ((.inr (tBase + 2 * j.val + 1), false), f (l[j.val]'j.isLt)))) =
            sumNat (fun i => 2 ^ f i) l := fun l f => by
          induction l with
          | nil => rfl
          | cons a tl ih =>
              simp only [List.length_cons, List.finRange_succ, List.map_cons, sumNat_cons, Fin.val_zero, List.getElem_cons_zero]
              congr 1
              have hshift : ∀ (ls : List (Fin tl.length)),
                  sumNat (fun p : WRef n × Nat => 2 ^ p.2) ((ls.map Fin.succ).map (fun j => ((.inr (tBase + 2 * j.val + 1), false), f ((a :: tl)[j.val]'j.isLt)))) =
                  sumNat (fun p : WRef n × Nat => 2 ^ p.2) (ls.map (fun j => ((.inr (tBase + 2 * j.val + 1), false), f (tl[j.val]'j.isLt)))) := fun ls => by
                induction ls with | nil => rfl | cons y ys ih' => simp only [List.map_cons, sumNat]; congr 1
              rw [hshift, ih]
        exact hgen (pmIdxGe1 g.blocks) (fun i => 2 + max (zRef i).2 (bRef i).2)
      rw [hmap_t]
      have hpt : ∀ i ∈ pmIdxGe1 g.blocks,
          2 ^ (2 + max (zRef i).2 (bRef i).2) ≤ 8 * g.blockSize i + (if i.val = 1 then 16 * (g.hLen + 1) else 0) := fun i _ => by
        rw [(hz_spec i).2.1, Nat.pow_add]
        have hcz := pow_ceilLog2_lt_two_mul (g.blockSize_pos i)
        have hci_pos := g.blockSize_pos i
        dsimp only [bRef]; by_cases h1 : i.val = 1
        · simp only [h1, ite_true]
          have hch := pow_ceilLog2_lt_two_mul (show 1 ≤ g.hLen + 1 by omega)
          have hdB1_pow : 2 ^ dB1 < 4 * (g.hLen + 1) := by dsimp only [dB1]; rw [Nat.pow_add, Nat.pow_one]; omega
          have hmax : 2 ^ max (ceilLog2 (g.blockSize i)) dB1 ≤ 2 ^ ceilLog2 (g.blockSize i) + 2 ^ dB1 := by
            by_cases hm : ceilLog2 (g.blockSize i) ≤ dB1
            · rw [Nat.max_eq_right hm]; exact Nat.le_add_left _ _
            · rw [Nat.max_eq_left (Nat.le_of_not_le hm)]; exact Nat.le_add_right _ _
          have : 2 ^ 2 = 4 := rfl; omega
        · simp only [h1, ite_false]
          have hmax : 2 ^ max (ceilLog2 (g.blockSize i)) 1 ≤ 2 * g.blockSize i := by
            by_cases hm : ceilLog2 (g.blockSize i) ≤ 1
            · rw [Nat.max_eq_right hm]; simp; omega
            · rw [Nat.max_eq_left (Nat.le_of_not_le hm)]; omega
          have : 2 ^ 2 = 4 := rfl; omega
      have hle := sumNat_le _ _ (pmIdxGe1 g.blocks) hpt
      rw [sumNat_add] at hle
      have hite_le : sumNat (fun i : Fin g.blocks => if i.val = 1 then 16 * (g.hLen + 1) else 0) (pmIdxGe1 g.blocks) ≤ 16 * (g.hLen + 1) := by
        have hnd : (pmIdxGe1 g.blocks).Nodup := by
          have hdrop : ∀ {α : Type} (m : Nat) (l : List α), l.Nodup → (l.drop m).Nodup := by
            intro α m; induction m with
            | zero => intro l h; exact h
            | succ m ih => intro l h; cases l with | nil => exact List.nodup_nil | cons _ tl => exact ih tl (List.nodup_cons.mp h).2
          exact hdrop 1 (List.finRange g.blocks) (List.nodup_finRange g.blocks)
        have heq_f : sumNat (fun i : Fin g.blocks => if i.val = 1 then 16 * (g.hLen + 1) else 0) (pmIdxGe1 g.blocks) =
            sumNat (fun i : Fin g.blocks => if i = ⟨1, by omega⟩ then 16 * (g.hLen + 1) else 0) (pmIdxGe1 g.blocks) :=
          sumNat_congr _ _ _ (fun i _ => by
            by_cases h : i.val = 1
            · have hi : i = ⟨1, by omega⟩ := Fin.ext h; simp [hi]
            · have hi : i ≠ ⟨1, by omega⟩ := fun hc => h (congrArg Fin.val hc); simp [h, hi])
        rw [heq_f, sumNat_ite_eq_of_mem ⟨1, by omega⟩ _ _ hnd]
        · exact Nat.le_refl _
        · unfold pmIdxGe1
          have hget : ((List.finRange g.blocks).drop 1)[0]'(by simp; omega) = ⟨1, by omega⟩ := Fin.ext (by simp)
          rw [← hget]; exact List.getElem_mem _
      omega
    have hw_c : sumNat (fun p : WRef n × Nat => 2 ^ p.2) cItems = 2 * cTriples.length := by
      dsimp only [cItems]
      have haux : ∀ (l : List (Fin cTriples.length)),
          sumNat (fun p : WRef n × Nat => 2 ^ p.2) (l.map (fun j => ((.inr (cBase + j.val), false), 1))) = 2 * l.length := fun l => by
        induction l with | nil => rfl | cons _ tl ih => simp [sumNat, ih]; omega
      rw [haux, List.length_finRange]
    have hsum_m : 8 * g.blockSize r0 + sumNat (fun i : Fin g.blocks => 8 * g.blockSize i) (pmIdxGe1 g.blocks) = 8 * g.mLen := by
      have hfr : List.finRange g.blocks = r0 :: pmIdxGe1 g.blocks := by
        refine List.ext_getElem (by simp [pmIdxGe1]; omega) fun j h1 h2 => ?_
        cases j with | zero => exact Fin.ext (by simp [r0]) | succ j' => exact Fin.ext (by simp [pmIdxGe1])
      have hs : sumNat (fun i : Fin g.blocks => 8 * g.blockSize i) (List.finRange g.blocks) = 8 * g.mLen := by
        have hmul : ∀ l : List (Fin g.blocks), sumNat (fun i => 8 * g.blockSize i) l = 8 * sumNat g.blockSize l := fun l => by
          induction l with | nil => rfl | cons a tl ih => simp [sumNat, ih, Nat.mul_add]
        rw [hmul, g.sum_blockSize]
      rw [← hs, hfr]; rfl
    have hW_tot : 2 ^ (zRef r0).2 + sumNat (fun p => 2 ^ p.2) (tItems ++ cItems) ≤ (gsFinal.length + 1) * 2 ^ 4 := by
      rw [sumNat_append, hw_c]
      have hsz : gsFinal.length = 2 * g.blocks * g.blocks + n - g.blocks + 1 := by
        rw [hlen_final]; unfold exactUnrestrictedDagSize
        have hb1 : g.blocks ≠ 1 := by omega
        by_cases hb2 : g.blocks = 2
        · simp [hb2]; omega
        · have hh_ne : g.hLen ≠ 0 := by rcases hcase with h1 | h2 <;> omega
          simp [hb1, hb2, hh_ne]
      have hmn := g.hLen_add_mLen
      have hbb : g.blocks * g.blocks ≥ 4 := by
        have := Nat.mul_le_mul hb hb; omega
      have hmul : g.blocks * (g.blocks - 1) ≤ g.blocks * g.blocks := Nat.mul_le_mul_left _ (by omega)
      have h2b : 2 * g.blocks * g.blocks = 2 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
      have hb_le_bb : 2 * g.blocks ≤ g.blocks * g.blocks := Nat.mul_le_mul_right _ hb
      have hcT_le : cTriples.length ≤ g.blocks * g.blocks := by dsimp only [cTriples]; omega
      have : 2 ^ 4 = 16 := rfl
      omega
    have hlog := Nat.le_trans (ceilLog2_mono hW_tot) ceilLog2_mul_pow_le
    have hdW' : wRefDepth resW.1 resW.2 ≤ ceilLog2 (2 ^ (zRef r0).2 + sumNat (fun p => 2 ^ p.2) (tItems ++ cItems)) := hdW
    change 1 + wRefDepth resW.1 resW.2 ≤ ceilLog2 (gsFinal.length + 1) + 5
    omega

/-! #### Regime C: Balanced Cyclic Construction (`b ≥ 3, h = 0`, reusing `bGe3Sem_is_exact_guard`) -/

private theorem sumNat_cycShift {b : Nat} (hbpos : 0 < b) (f : Fin b → Nat) (d : Nat) :
    sumNat (fun i : Fin b => f (cycShift hbpos i d)) (List.finRange b) = sumNat f (List.finRange b) := by
  have h1 : sumNat (fun i : Fin b => f (cycShift hbpos i d)) (List.finRange b) =
      sumNat f ((List.finRange b).map (fun i => cycShift hbpos i d)) := by
    have hgen : ∀ l : List (Fin b), sumNat (fun i => f (cycShift hbpos i d)) l = sumNat f (l.map (fun i => cycShift hbpos i d)) := fun l => by
      induction l with | nil => rfl | cons a tl ih => simp [sumNat, ih]
    exact hgen _
  rw [h1]
  -- Both `((List.finRange b).map (cycShift · d))` and `List.finRange b` are `Nodup` with the same elements!
  have hnd1 : ((List.finRange b).map (fun i => cycShift hbpos i d)).Nodup :=
    nodup_map_of_inj (fun i : Fin b => cycShift hbpos i d) (fun i j hij => by
      have hinv : ∀ u : Fin b, cycShift hbpos (cycShift hbpos u d) (b - d % b) = u := fun u => Fin.ext (by
        simp only [cycShift]
        rw [Nat.mod_add_mod, Nat.add_assoc, show d + (b - d % b) = d / b * b + b by have := Nat.div_add_mod d b; rw [Nat.mul_comm b (d / b)] at this; have := Nat.mod_lt d hbpos; omega]
        rw [show u.val + (d / b * b + b) = u.val + (d / b + 1) * b by rw [Nat.add_mul, Nat.one_mul],
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt])
      rw [← hinv i, hij, hinv j]) (List.finRange b) (List.nodup_finRange b)
  have hmem_iff : ∀ u : Fin b, u ∈ (List.finRange b).map (fun i => cycShift hbpos i d) ↔ u ∈ List.finRange b := fun u => by
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    refine ⟨cycShift hbpos u (b - d % b), Fin.ext ?_⟩
    simp only [cycShift]
    rw [Nat.mod_add_mod, Nat.add_assoc, show (b - d % b) + d = d / b * b + b by have := Nat.div_add_mod d b; rw [Nat.mul_comm b (d / b)] at this; have := Nat.mod_lt d hbpos; omega]
    rw [show u.val + (d / b * b + b) = u.val + (d / b + 1) * b by rw [Nat.add_mul, Nat.one_mul],
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
  -- Double counting via `sumNat_swap` on `Fin b × Fin b`
  have hperm : ∀ (l1 l2 : List (Fin b)), l1.Nodup → l2.Nodup → (∀ a, a ∈ l1 ↔ a ∈ l2) → sumNat f l1 = sumNat f l2 := by
    intro l1 l2 h1' h2' hiff
    have hL : sumNat (fun a => sumNat (fun c => if a = c then f a else 0) l2) l1 = sumNat f l1 :=
      sumNat_congr _ _ l1 (fun a ha => by
        rw [sumNat_congr (fun c => if a = c then f a else 0) (fun c => if c = a then f a else 0) l2
          (fun c _ => by
            by_cases h : a = c
            · subst h; simp
            · simp [h, Ne.symm h])]
        exact sumNat_ite_eq_of_mem a (f a) l2 h2' ((hiff a).mp ha))
    have hR : sumNat (fun c => sumNat (fun a => if a = c then f a else 0) l1) l2 = sumNat f l2 :=
      sumNat_congr _ _ l2 (fun c hc => by
        rw [sumNat_congr (fun a => if a = c then f a else 0) (fun a => if a = c then f c else 0) l1
          (fun a _ => by
            by_cases h : a = c
            · subst h; simp
            · simp [h])]
        exact sumNat_ite_eq_of_mem c (f c) l1 h1' ((hiff c).mpr hc))
    rw [← hL, ← hR, sumNat_swap]
  exact hperm _ _ hnd1 (List.nodup_finRange b) hmem_iff

private theorem theorem_H_b_ge3_h0 {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (hh0 : g.hLen = 0) :
    ∃ d : Dag n, IsExactGuardDag g d ∧ d.size = exactUnrestrictedDagSize g ∧
      dagDepth d ≤ ceilLog2 (d.size + 1) + 8 := by
  have hbpos := g.hblocks_pos
  obtain ⟨⟨sufZ, hsufZ, hlenZ⟩, hZ_wf, hZ_len2, hZ_get⟩ := pushBlockConjLoopKraft_spec g (List.finRange g.blocks) [] wfWList_nil
  let resZ := pushBlockConjLoopKraft g (List.finRange g.blocks) []
  let gsZ := resZ.1
  let zRef : Fin g.blocks → WRef n × Nat := fun r => resZ.2.getD r.val ((.inl (g.repCoord r), false), 0)
  have hz_len : gsZ.length = g.mLen - g.blocks := by
    rw [show gsZ = resZ.1 from rfl, hsufZ, List.nil_append, hlenZ]
    have hsum1 : sumNat (fun r : Fin g.blocks => g.blockSize r - 1) (List.finRange g.blocks) + g.blocks = g.mLen := by
      have h1 := sumNat_congr (fun r : Fin g.blocks => (g.blockSize r - 1) + 1) (fun r => g.blockSize r)
        (List.finRange g.blocks) (fun r _ => by have := g.blockSize_pos r; omega)
      rw [sumNat_add, sumNat_const, List.length_finRange, Nat.one_mul, g.sum_blockSize] at h1; exact h1
    have := g.blocks_le_mLen; omega
  have hz_spec : ∀ r : Fin g.blocks, (zRef r).1.wf gsZ.length ∧ (zRef r).2 = ceilLog2 (g.blockSize r) ∧
      wRefDepth gsZ (zRef r).1 ≤ (zRef r).2 ∧ (∀ x : Word k n, evalWRef (embed x) gsZ (zRef r).1 = blockVal g x r) := fun r => by
    have hlt1 : r.val < (List.finRange g.blocks).length := by simp
    have hlt2 : r.val < resZ.2.length := by rw [hZ_len2]; exact hlt1
    have hget : zRef r = resZ.2[r.val]'hlt2 := list_getD_eq_getElem _ _ _ hlt2
    rw [hget]
    have h := hZ_get r.val hlt1 hlt2
    have hfr : (List.finRange g.blocks)[r.val]'hlt1 = r := Fin.ext (by simp)
    rw [hfr] at h; exact h
  -- Step 2: 4 gates per block `i ∈ Fin b`: `F1, F2, F_i, S_i` (`4 * b` gates)
  let fBase := gsZ.length
  let fsGates : List (WGate n) :=
    (List.finRange g.blocks).flatMap (fun i =>
      let off := fBase + 4 * i.val
      let i1 := cycShift hbpos i 1
      let i2 := cycShift hbpos i 2
      [⟨true, (.inl (g.repCoord i1), false), (.inl (g.repCoord i2), false)⟩,
       ⟨false, (zRef i).1.flip, (.inr off, false)⟩,
       ⟨true, (zRef i).1, (.inr (off + 1), false)⟩,
       ⟨false, (zRef i1).1.flip, (.inr (off + 2), false)⟩])
  let gsFS := gsZ ++ fsGates
  have hfs_len : fsGates.length = 4 * g.blocks := by
    have haux : ∀ l : List (Fin g.blocks), (l.flatMap (fun i =>
        let off := fBase + 4 * i.val; let i1 := cycShift hbpos i 1; let i2 := cycShift hbpos i 2;
        ([⟨true, (.inl (g.repCoord i1), false), (.inl (g.repCoord i2), false)⟩,
          ⟨false, (zRef i).1.flip, (.inr off, false)⟩,
          ⟨true, (zRef i).1, (.inr (off + 1), false)⟩,
          ⟨false, (zRef i1).1.flip, (.inr (off + 2), false)⟩] : List (WGate n)))).length = 4 * l.length := fun l => by
      induction l with | nil => rfl | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [haux, List.length_finRange]
  have hfs_get : ∀ (i : Fin g.blocks),
      let off := fBase + 4 * i.val
      let i1 := cycShift hbpos i 1
      let i2 := cycShift hbpos i 2
      fsGates[4 * i.val + 0]'(by rw [hfs_len]; have := i.isLt; omega) = ⟨true, (.inl (g.repCoord i1), false), (.inl (g.repCoord i2), false)⟩ ∧
      fsGates[4 * i.val + 1]'(by rw [hfs_len]; have := i.isLt; omega) = ⟨false, (zRef i).1.flip, (.inr off, false)⟩ ∧
      fsGates[4 * i.val + 2]'(by rw [hfs_len]; have := i.isLt; omega) = ⟨true, (zRef i).1, (.inr (off + 1), false)⟩ ∧
      fsGates[4 * i.val + 3]'(by rw [hfs_len]; have := i.isLt; omega) = ⟨false, (zRef i1).1.flip, (.inr (off + 2), false)⟩ := by
    intro i
    have hgen : ∀ (m : Nat) (f : Fin m → List (WGate n)) (hf : ∀ u, (f u).length = 4) (q : Nat) (hq : q < m) (t : Nat) (ht : t < 4),
        ((List.finRange m).flatMap f)[4 * q + t]'(by
          have hl : ∀ l : List (Fin m), (l.flatMap f).length = 4 * l.length := fun l => by
            induction l with | nil => rfl | cons a tl ih => simp [List.flatMap_cons, hf a, ih]; omega
          rw [hl, List.length_finRange]; omega) = (f ⟨q, hq⟩)[t]'(by rw [hf]; exact ht) := by
      intro m; induction m with
      | zero => intro _ _ _ hq; exact absurd hq (Nat.not_lt_zero _)
      | succ m ih =>
          intro f hf q hq t ht
          have hlist : (List.finRange (m + 1)).flatMap f =
              (List.finRange m).flatMap (fun u => f u.castSucc) ++ f (Fin.last m) := by
            rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]
          have hlen_l : ((List.finRange m).flatMap (fun u => f u.castSucc)).length = 4 * m := by
            clear ih hq hlist; have hl : ∀ l : List (Fin m), (l.flatMap (fun u => f u.castSucc)).length = 4 * l.length := fun l => by
              induction l with | nil => rfl | cons a tl ih' => simp [List.flatMap_cons, hf, ih']; omega
            rw [hl, List.length_finRange]
          have hge_eq : ∀ (l1 l2 : List (WGate n)) (h : l1 = l2) (k' : Nat) (h1 : k' < l1.length), l1[k']'h1 = l2[k']'(h ▸ h1) := fun _ _ h _ _ => by subst h; rfl
          rw [hge_eq _ _ hlist (4 * q + t)]
          by_cases hlt : q < m
          · rw [List.getElem_append_left (by rw [hlen_l]; omega)]
            exact ih (fun u => f u.castSucc) (fun u => hf u.castSucc) q hlt t ht
          · have hqm : q = m := by omega
            subst hqm
            rw [List.getElem_append_right (by rw [hlen_l]; omega)]
            simp only [hlen_l, show 4 * q + t - 4 * q = t by omega]; rfl
    let fn : Fin g.blocks → List (WGate n) := fun u =>
      let off := fBase + 4 * u.val; let u1 := cycShift hbpos u 1; let u2 := cycShift hbpos u 2
      [⟨true, (.inl (g.repCoord u1), false), (.inl (g.repCoord u2), false)⟩,
       ⟨false, (zRef u).1.flip, (.inr off, false)⟩,
       ⟨true, (zRef u).1, (.inr (off + 1), false)⟩,
       ⟨false, (zRef u1).1.flip, (.inr (off + 2), false)⟩]
    exact ⟨hgen g.blocks fn (fun _ => rfl) i.val i.isLt 0 (by omega),
           hgen g.blocks fn (fun _ => rfl) i.val i.isLt 1 (by omega),
           hgen g.blocks fn (fun _ => rfl) i.val i.isLt 2 (by omega),
           hgen g.blocks fn (fun _ => rfl) i.val i.isLt 3 (by omega)⟩
  have hwfFS : wfWList gsFS := by
    intro idx hidx; by_cases hlt : idx < fBase
    · rw [List.getElem_append_left hlt]; exact hZ_wf idx hlt
    · rw [List.getElem_append_right (by omega)]
      let q := (idx - fBase) / 4; let t := (idx - fBase) % 4
      have hq : q < g.blocks := by dsimp only [gsFS] at hidx; rw [List.length_append, hfs_len] at hidx; dsimp [q]; omega
      let qi : Fin g.blocks := ⟨q, hq⟩
      have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by dsimp [t]; omega
      have hsub : idx - fBase = 4 * q + t := by dsimp [q, t]; omega
      rcases htc with h | h | h | h
      · have hget : fsGates[idx - fBase]'(by dsimp only [gsFS] at hidx; rw [List.length_append] at hidx; omega) = fsGates[4 * qi.val + 0]'(by rw [hfs_len]; exact by dsimp [qi]; omega) := by congr 1; dsimp [qi]; omega
        rw [hget, (hfs_get qi).1]; exact ⟨trivial, trivial⟩
      · have hget : fsGates[idx - fBase]'(by dsimp only [gsFS] at hidx; rw [List.length_append] at hidx; omega) = fsGates[4 * qi.val + 1]'(by rw [hfs_len]; exact by dsimp [qi]; omega) := by congr 1; dsimp [qi]; omega
        rw [hget, (hfs_get qi).2.1]
        exact ⟨WRef.flip_wf (WRef.wf_mono (by omega) (hz_spec qi).1), by simp only [WRef.wf, qi]; omega⟩
      · have hget : fsGates[idx - fBase]'(by dsimp only [gsFS] at hidx; rw [List.length_append] at hidx; omega) = fsGates[4 * qi.val + 2]'(by rw [hfs_len]; exact by dsimp [qi]; omega) := by congr 1; dsimp [qi]; omega
        rw [hget, (hfs_get qi).2.2.1]
        exact ⟨WRef.wf_mono (by omega) (hz_spec qi).1, by simp only [WRef.wf, qi]; omega⟩
      · have hget : fsGates[idx - fBase]'(by dsimp only [gsFS] at hidx; rw [List.length_append] at hidx; omega) = fsGates[4 * qi.val + 3]'(by rw [hfs_len]; exact by dsimp [qi]; omega) := by congr 1; dsimp [qi]; omega
        rw [hget, (hfs_get qi).2.2.2]
        exact ⟨WRef.flip_wf (WRef.wf_mono (by omega) (hz_spec _).1), by simp only [WRef.wf, qi]; omega⟩
  -- Step 3: `H_i = P S_{i-1} ∨ S_i` (`b` gates)
  let hBase := gsFS.length
  let hGates : List (WGate n) :=
    (List.finRange g.blocks).map (fun i =>
      let prev := cycShift hbpos i (g.blocks - 1)
      ⟨true, (.inr (fBase + 4 * prev.val + 3), true), (.inr (fBase + 4 * i.val + 3), false)⟩)
  let gsH := gsFS ++ hGates
  have hh_len : hGates.length = g.blocks := by simp [hGates]
  have hwfH : wfWList gsH := by
    intro idx hidx; by_cases hlt : idx < hBase
    · rw [List.getElem_append_left hlt]; exact hwfFS idx hlt
    · rw [List.getElem_append_right (by omega)]
      have hlt2 : idx - hBase < g.blocks := by dsimp only [gsH] at hidx; rw [List.length_append, hh_len] at hidx; omega
      simp only [hGates, List.getElem_map, List.getElem_finRange, WRef.wf]
      have h1 : hBase = fBase + 4 * g.blocks := by dsimp only [hBase, gsFS]; rw [List.length_append, hfs_len]
      have := (cycShift hbpos ⟨idx - hBase, hlt2⟩ (g.blocks - 1)).isLt
      exact ⟨by omega, by omega⟩
  -- Step 4: `C_{p,r}` for `(p, r) ∈ nonAdjPairs g.blocks` (`3 * len` gates, depth `3`)
  let cBase := gsH.length
  let naPairs := nonAdjPairs g.blocks
  let cGates : List (WGate n) :=
    (List.finRange naPairs.length).flatMap (fun j =>
      let q := naPairs[j.val]'j.isLt
      let off := cBase + 3 * j.val
      [⟨true, (.inl (g.repCoord q.1), false), (.inl (g.repCoord q.2), false)⟩,
       ⟨false, (.inl (g.repCoord (cycShift hbpos q.2 1)), true), (.inr off, false)⟩,
       ⟨true, (.inl (g.repCoord (cycShift hbpos q.1 1)), false), (.inr (off + 1), false)⟩])
  let gsC := gsH ++ cGates
  have hc_len : cGates.length = 3 * naPairs.length := by
    have haux : ∀ l : List (Fin naPairs.length), (l.flatMap (fun j =>
        let q := naPairs[j.val]'j.isLt; let off := cBase + 3 * j.val
        ([⟨true, (.inl (g.repCoord q.1), false), (.inl (g.repCoord q.2), false)⟩,
          ⟨false, (.inl (g.repCoord (cycShift hbpos q.2 1)), true), (.inr off, false)⟩,
          ⟨true, (.inl (g.repCoord (cycShift hbpos q.1 1)), false), (.inr (off + 1), false)⟩] : List (WGate n)))).length = 3 * l.length := fun l => by
      induction l with | nil => rfl | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [haux, List.length_finRange]
  have hc_get : ∀ (j : Nat) (hj : j < naPairs.length),
      let q := naPairs[j]'hj; let off := cBase + 3 * j
      cGates[3 * j + 0]'(by rw [hc_len]; omega) = ⟨true, (.inl (g.repCoord q.1), false), (.inl (g.repCoord q.2), false)⟩ ∧
      cGates[3 * j + 1]'(by rw [hc_len]; omega) = ⟨false, (.inl (g.repCoord (cycShift hbpos q.2 1)), true), (.inr off, false)⟩ ∧
      cGates[3 * j + 2]'(by rw [hc_len]; omega) = ⟨true, (.inl (g.repCoord (cycShift hbpos q.1 1)), false), (.inr (off + 1), false)⟩ := by
    intro j hj
    have hgen : ∀ (m : Nat) (f : Fin m → List (WGate n)) (hf : ∀ u, (f u).length = 3) (q : Nat) (hq : q < m) (t : Nat) (ht : t < 3),
        ((List.finRange m).flatMap f)[3 * q + t]'(by
          have hl : ∀ l : List (Fin m), (l.flatMap f).length = 3 * l.length := fun l => by
            induction l with | nil => rfl | cons a tl ih => simp [List.flatMap_cons, hf a, ih]; omega
          rw [hl, List.length_finRange]; omega) = (f ⟨q, hq⟩)[t]'(by rw [hf]; exact ht) := by
      intro m; induction m with
      | zero => intro _ _ _ hq; exact absurd hq (Nat.not_lt_zero _)
      | succ m ih =>
          intro f hf q hq t ht
          have hlist : (List.finRange (m + 1)).flatMap f =
              (List.finRange m).flatMap (fun u => f u.castSucc) ++ f (Fin.last m) := by
            rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]
          have hlen_l : ((List.finRange m).flatMap (fun u => f u.castSucc)).length = 3 * m := by
            clear ih hq hlist; have hl : ∀ l : List (Fin m), (l.flatMap (fun u => f u.castSucc)).length = 3 * l.length := fun l => by
              induction l with | nil => rfl | cons a tl ih' => simp [List.flatMap_cons, hf, ih']; omega
            rw [hl, List.length_finRange]
          have hge_eq : ∀ (l1 l2 : List (WGate n)) (h : l1 = l2) (k' : Nat) (h1 : k' < l1.length), l1[k']'h1 = l2[k']'(h ▸ h1) := fun _ _ h _ _ => by subst h; rfl
          rw [hge_eq _ _ hlist (3 * q + t)]
          by_cases hlt : q < m
          · rw [List.getElem_append_left (by rw [hlen_l]; omega)]
            exact ih (fun u => f u.castSucc) (fun u => hf u.castSucc) q hlt t ht
          · have hqm : q = m := by omega
            subst hqm
            rw [List.getElem_append_right (by rw [hlen_l]; omega)]
            simp only [hlen_l, show 3 * q + t - 3 * q = t by omega]; rfl
    let fn : Fin naPairs.length → List (WGate n) := fun u =>
      let q := naPairs[u.val]'u.isLt; let off := cBase + 3 * u.val
      [⟨true, (.inl (g.repCoord q.1), false), (.inl (g.repCoord q.2), false)⟩,
       ⟨false, (.inl (g.repCoord (cycShift hbpos q.2 1)), true), (.inr off, false)⟩,
       ⟨true, (.inl (g.repCoord (cycShift hbpos q.1 1)), false), (.inr (off + 1), false)⟩]
    exact ⟨hgen naPairs.length fn (fun _ => rfl) j hj 0 (by omega),
           hgen naPairs.length fn (fun _ => rfl) j hj 1 (by omega),
           hgen naPairs.length fn (fun _ => rfl) j hj 2 (by omega)⟩
  have hwfC : wfWList gsC := by
    intro idx hidx; by_cases hlt : idx < cBase
    · rw [List.getElem_append_left hlt]; exact hwfH idx hlt
    · rw [List.getElem_append_right (by omega)]
      let q := (idx - cBase) / 3; let t := (idx - cBase) % 3
      have hq : q < naPairs.length := by dsimp only [gsC] at hidx; rw [List.length_append, hc_len] at hidx; dsimp [q]; omega
      have htc : t = 0 ∨ t = 1 ∨ t = 2 := by dsimp [t]; omega
      have hsub : idx - cBase = 3 * q + t := by dsimp [q, t]; omega
      rcases htc with h | h | h
      · have hget : cGates[idx - cBase]'(by dsimp only [gsC] at hidx; rw [List.length_append] at hidx; omega) = cGates[3 * q + 0]'(by rw [hc_len]; omega) := by congr 1; omega
        rw [hget, (hc_get q hq).1]; exact ⟨trivial, trivial⟩
      · have hget : cGates[idx - cBase]'(by dsimp only [gsC] at hidx; rw [List.length_append] at hidx; omega) = cGates[3 * q + 1]'(by rw [hc_len]; omega) := by congr 1; omega
        rw [hget, (hc_get q hq).2.1]; simp only [WRef.wf]; exact ⟨trivial, by omega⟩
      · have hget : cGates[idx - cBase]'(by dsimp only [gsC] at hidx; rw [List.length_append] at hidx; omega) = cGates[3 * q + 2]'(by rw [hc_len]; omega) := by congr 1; omega
        rw [hget, (hc_get q hq).2.2]; simp only [WRef.wf]; exact ⟨trivial, by omega⟩
  -- Depth & eval of `S_i`, `H_i`, `C_j` inside `gsC`
  have hgsC_Z : gsC = gsZ ++ (fsGates ++ hGates ++ cGates) := by dsimp only [gsC, gsH, gsFS]; simp [List.append_assoc]
  have hstepC : ∀ (x : Word k n) (idx : Nat) (hidx : idx < gsC.length),
      evalWList (embed x) gsC idx =
        let gt := gsC[idx]'hidx
        if gt.isJoin then Mk.join (evalWRef (embed x) gsC gt.l) (evalWRef (embed x) gsC gt.r)
        else Mk.meet (evalWRef (embed x) gsC gt.l) (evalWRef (embed x) gsC gt.r) := fun x idx hidx => by
    have h1 := eval_compileDag_gate (embed x) gsC hwfC (.inl (g.repCoord ⟨0, hbpos⟩), false) trivial idx hidx
    rw [← h1, evalDagGate_eq (embed x) (compileDag gsC hwfC (.inl (g.repCoord ⟨0, hbpos⟩), false) trivial) ⟨idx, hidx⟩]
    have href : ∀ (r : WRef n) (hr : r.wf idx),
        evalDagRef (embed x) (compileDag gsC hwfC (.inl (g.repCoord ⟨0, hbpos⟩), false) trivial) (Nat.le_of_lt hidx) (r.toDagRef hr) = evalWRef (embed x) gsC r := by
      intro r hr; rcases r with ⟨v | m, f⟩
      · rfl
      · simp only [WRef.toDagRef, evalDagRef, evalWRef]
        rw [eval_compileDag_gate (embed x) gsC hwfC (.inl (g.repCoord ⟨0, hbpos⟩), false) trivial m (Nat.lt_trans hr hidx)]
    change (if (gsC[idx]'hidx).isJoin then
              Mk.join (evalDagRef (embed x) _ (Nat.le_of_lt hidx) ((gsC[idx]'hidx).l.toDagRef (hwfC idx hidx).1))
                      (evalDagRef (embed x) _ (Nat.le_of_lt hidx) ((gsC[idx]'hidx).r.toDagRef (hwfC idx hidx).2))
            else
              Mk.meet (evalDagRef (embed x) _ (Nat.le_of_lt hidx) ((gsC[idx]'hidx).l.toDagRef (hwfC idx hidx).1))
                      (evalDagRef (embed x) _ (Nat.le_of_lt hidx) ((gsC[idx]'hidx).r.toDagRef (hwfC idx hidx).2))) = _
    rw [href _ (hwfC idx hidx).1, href _ (hwfC idx hidx).2]
  have hS_ok : ∀ (i : Fin g.blocks),
      wGateDepth gsC (fBase + 4 * i.val + 3) ≤ max (max ((zRef i).2 + 3) ((zRef (cycShift hbpos i 1)).2 + 1)) 4 ∧
      (∀ x : Word k n, evalWList (embed x) gsC (fBase + 4 * i.val + 3) = bGe3SSem g x i) := fun i => by
    have hbd : ∀ t < 4, fBase + 4 * i.val + t < gsFS.length := fun t ht => by dsimp only [gsFS]; rw [List.length_append, hfs_len]; have := i.isLt; omega
    have hbdC : ∀ t < 4, fBase + 4 * i.val + t < gsC.length := fun t ht => by
      dsimp only [gsC, gsH]; rw [List.length_append, List.length_append]; have := hbd t ht; omega
    have hget : ∀ t (ht : t < 4), gsC[fBase + 4 * i.val + t]'(hbdC t ht) = fsGates[4 * i.val + t]'(by rw [hfs_len]; have := i.isLt; omega) := fun t ht => by
      have h1 : gsC[fBase + 4 * i.val + t]'(hbdC t ht) = gsFS[fBase + 4 * i.val + t]'(hbd t ht) := by
        have h' : gsC = gsFS ++ (hGates ++ cGates) := by dsimp only [gsC, gsH]; simp [List.append_assoc]
        have hl : (gsFS ++ (hGates ++ cGates))[fBase + 4 * i.val + t]'(by rw [← h']; exact hbdC t ht) = gsFS[fBase + 4 * i.val + t]'(hbd t ht) :=
          List.getElem_append_left (hbd t ht)
        simpa [h'] using hl
      rw [h1]; dsimp only [gsFS, fBase]; rw [List.getElem_append_right (show gsZ.length ≤ gsZ.length + 4 * i.val + t by omega)]
      congr 1; omega
    have hdz : ∀ r : Fin g.blocks, wRefDepth gsC (zRef r).1 ≤ (zRef r).2 := fun r => by
      rw [hgsC_Z, wRefDepth_append_left gsZ _ (hz_spec r).1]; exact (hz_spec r).2.2.1
    constructor
    · have d0 : wGateDepth gsC (fBase + 4 * i.val + 0) = 1 := by
        rw [wGateDepth_eq_step gsC hwfC _ (hbdC 0 (by omega)), hget 0 (by omega), (hfs_get i).1]; simp [wRefDepth]
      have d1 : wGateDepth gsC (fBase + 4 * i.val + 1) ≤ max ((zRef i).2 + 1) 2 := by
        rw [wGateDepth_eq_step gsC hwfC _ (hbdC 1 (by omega)), hget 1 (by omega), (hfs_get i).2.1]
        dsimp only; rw [wRefDepth_flip]
        change 1 + max (wRefDepth gsC (zRef i).1) (wGateDepth gsC (fBase + 4 * i.val)) ≤ _
        rw [Nat.add_zero] at d0; rw [d0]; have := hdz i; omega
      have d2 : wGateDepth gsC (fBase + 4 * i.val + 2) ≤ max ((zRef i).2 + 2) 3 := by
        rw [wGateDepth_eq_step gsC hwfC _ (hbdC 2 (by omega)), hget 2 (by omega), (hfs_get i).2.2.1]
        dsimp only
        change 1 + max (wRefDepth gsC (zRef i).1) (wGateDepth gsC (fBase + 4 * i.val + 1)) ≤ _
        have := hdz i; omega
      rw [wGateDepth_eq_step gsC hwfC _ (hbdC 3 (by omega)), hget 3 (by omega), (hfs_get i).2.2.2]
      dsimp only; rw [wRefDepth_flip]
      change 1 + max (wRefDepth gsC (zRef (cycShift hbpos i 1)).1) (wGateDepth gsC (fBase + 4 * i.val + 2)) ≤ _
      have := hdz (cycShift hbpos i 1); omega
    · intro x
      have e0 : evalWList (embed x) gsC (fBase + 4 * i.val + 0) =
          Mk.join (embed x (g.repCoord (cycShift hbpos i 1))) (embed x (g.repCoord (cycShift hbpos i 2))) := by
        rw [hstepC x _ (hbdC 0 (by omega)), hget 0 (by omega), (hfs_get i).1]; rfl
      have e1 : evalWList (embed x) gsC (fBase + 4 * i.val + 1) =
          Mk.meet (Mk.invP (blockVal g x i)) (Mk.join (embed x (g.repCoord (cycShift hbpos i 1))) (embed x (g.repCoord (cycShift hbpos i 2)))) := by
        rw [hstepC x _ (hbdC 1 (by omega)), hget 1 (by omega), (hfs_get i).2.1]
        dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide)), evalWRef_flip, hgsC_Z, evalWRef_append_left (embed x) gsZ _ (hz_spec i).1, (hz_spec i).2.2.2 x, ← hgsC_Z]
        simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]; rw [Nat.add_zero] at e0; rw [e0]
      have e2 : evalWList (embed x) gsC (fBase + 4 * i.val + 2) = bGe3FSem g x i := by
        rw [hstepC x _ (hbdC 2 (by omega)), hget 2 (by omega), (hfs_get i).2.2.1]
        dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hgsC_Z, evalWRef_append_left (embed x) gsZ _ (hz_spec i).1, (hz_spec i).2.2.2 x, ← hgsC_Z]
        simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, e1]; rfl
      rw [hstepC x _ (hbdC 3 (by omega)), hget 3 (by omega), (hfs_get i).2.2.2]
      dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide)), evalWRef_flip, hgsC_Z, evalWRef_append_left (embed x) gsZ _ (hz_spec (cycShift hbpos i 1)).1, (hz_spec (cycShift hbpos i 1)).2.2.2 x, ← hgsC_Z]
      simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, e2]; rfl
  let dH : Fin g.blocks → Nat := fun i =>
    max (max ((zRef (cycShift hbpos i (g.blocks - 1))).2 + 4) ((zRef i).2 + 4))
        (max ((zRef (cycShift hbpos i 1)).2 + 2) 5)
  have hH_ok : ∀ (i : Fin g.blocks),
      WRef.wf gsC.length ((.inr (hBase + i.val), false) : WRef n) ∧
      wRefDepth gsC (.inr (hBase + i.val), false) ≤ dH i ∧
      (∀ x : Word k n, evalWRef (embed x) gsC (.inr (hBase + i.val), false) = bGe3HSem g x i) := fun i => by
    have hbdH : hBase + i.val < gsH.length := by dsimp only [gsH]; rw [List.length_append, hh_len]; exact Nat.add_lt_add_left i.isLt hBase
    have hbdC : hBase + i.val < gsC.length := by dsimp only [gsC]; rw [List.length_append]; omega
    have hgetH : gsC[hBase + i.val]'hbdC =
        ⟨true, (.inr (fBase + 4 * (cycShift hbpos i (g.blocks - 1)).val + 3), true), (.inr (fBase + 4 * i.val + 3), false)⟩ := by
      rw [show gsC[hBase + i.val]'hbdC = gsH[hBase + i.val]'hbdH from List.getElem_append_left hbdH]
      dsimp only [gsH, hBase]; rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left, hGates, List.getElem_map, List.getElem_finRange]; rfl
    refine ⟨hbdC, ?_, fun x => ?_⟩
    · simp only [wRefDepth]; rw [wGateDepth_eq_step gsC hwfC _ hbdC, hgetH]; simp only [wRefDepth]
      have h1 := (hS_ok (cycShift hbpos i (g.blocks - 1))).1
      have h2 := (hS_ok i).1
      have hpred : cycShift hbpos (cycShift hbpos i (g.blocks - 1)) 1 = i := Fin.ext (by
        simp only [cycShift]; rw [Nat.mod_add_mod, show i.val + (g.blocks - 1) + 1 = i.val + g.blocks by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      rw [hpred] at h1
      dsimp only [dH]; omega
    · simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      rw [hstepC x _ hbdC, hgetH]; simp only [ite_true, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      rw [(hS_ok (cycShift hbpos i (g.blocks - 1))).2 x, (hS_ok i).2 x]; rfl
  have hC_ok : ∀ (j : Nat) (hj : j < naPairs.length),
      WRef.wf gsC.length ((.inr (cBase + 3 * j + 2), false) : WRef n) ∧
      wRefDepth gsC (.inr (cBase + 3 * j + 2), false) ≤ 3 ∧
      (∀ x : Word k n, evalWRef (embed x) gsC (.inr (cBase + 3 * j + 2), false) = bGe3CSem g x (naPairs[j]'hj)) := fun j hj => by
    have hbd : ∀ t < 3, cBase + 3 * j + t < gsC.length := fun t ht => by dsimp only [gsC]; rw [List.length_append, hc_len]; omega
    have hget : ∀ t (ht : t < 3), gsC[cBase + 3 * j + t]'(hbd t ht) = cGates[3 * j + t]'(by rw [hc_len]; omega) := fun t ht => by
      dsimp only [gsC, cBase]; rw [List.getElem_append_right (show gsH.length ≤ gsH.length + 3 * j + t by omega)]; congr 1; omega
    refine ⟨hbd 2 (by omega), ?_, fun x => ?_⟩
    · simp only [wRefDepth]
      have d0 : wGateDepth gsC (cBase + 3 * j + 0) = 1 := by
        rw [wGateDepth_eq_step gsC hwfC _ (hbd 0 (by omega)), hget 0 (by omega), (hc_get j hj).1]; simp [wRefDepth]
      have d1 : wGateDepth gsC (cBase + 3 * j + 1) = 2 := by
        rw [wGateDepth_eq_step gsC hwfC _ (hbd 1 (by omega)), hget 1 (by omega), (hc_get j hj).2.1]
        simp only [wRefDepth]; rw [Nat.add_zero] at d0; rw [d0]; rfl
      rw [wGateDepth_eq_step gsC hwfC _ (hbd 2 (by omega)), hget 2 (by omega), (hc_get j hj).2.2]
      simp only [wRefDepth, d1]; decide
    · have e0 : evalWList (embed x) gsC (cBase + 3 * j + 0) =
          Mk.join (embed x (g.repCoord (naPairs[j]'hj).1)) (embed x (g.repCoord (naPairs[j]'hj).2)) := by
        rw [hstepC x _ (hbd 0 (by omega)), hget 0 (by omega), (hc_get j hj).1]; rfl
      have e1 : evalWList (embed x) gsC (cBase + 3 * j + 1) =
          Mk.meet (Mk.invP (embed x (g.repCoord (cycShift hbpos (naPairs[j]'hj).2 1))))
            (Mk.join (embed x (g.repCoord (naPairs[j]'hj).1)) (embed x (g.repCoord (naPairs[j]'hj).2))) := by
        rw [hstepC x _ (hbd 1 (by omega)), hget 1 (by omega), (hc_get j hj).2.1]
        simp only [Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool, ite_true]
        rw [Nat.add_zero] at e0; rw [e0]
      simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      rw [hstepC x _ (hbd 2 (by omega)), hget 2 (by omega), (hc_get j hj).2.2]
      simp only [ite_true, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, e1]; rfl
  -- Step 5: Kraft-balanced meet `V` and final `G = V ∧ P V`
  let r0 : Fin g.blocks := ⟨0, hbpos⟩
  let hItemsTl : List (WRef n × Nat) :=
    ((List.finRange g.blocks).drop 1).map (fun i => ((.inr (hBase + i.val), false), dH i))
  let cItems : List (WRef n × Nat) :=
    (List.finRange naPairs.length).map (fun j => ((.inr (cBase + 3 * j.val + 2), false), 3))
  obtain ⟨⟨sufV, hsufV, hlenV⟩, hV_wf, hV_rwf, hV_dep, hV_ev⟩ := pushMeetWKraft_spec gsC ((.inr (hBase + 0), false), dH r0) (hItemsTl ++ cItems) hwfC
    ⟨(hH_ok r0).1, (hH_ok r0).2.1⟩
    (fun p hp => by
      rcases List.mem_append.mp hp with hm1 | hm2
      · rcases List.mem_map.mp hm1 with ⟨i, _, rfl⟩; exact ⟨(hH_ok i).1, (hH_ok i).2.1⟩
      · rcases List.mem_map.mp hm2 with ⟨j, _, rfl⟩; exact ⟨(hC_ok j.val j.isLt).1, (hC_ok j.val j.isLt).2.1⟩)
  let resV := pushMeetWKraft gsC ((.inr (hBase + 0), false), dH r0) (hItemsTl ++ cItems)
  let gtG : WGate n := ⟨false, resV.2, resV.2.flip⟩
  let gsFinal := resV.1 ++ [gtG]
  have hwfF : wfWList gsFinal := wfWList_snoc hV_wf hV_rwf (WRef.flip_wf hV_rwf)
  let outR : WRef n := (.inr resV.1.length, false)
  have houtR : outR.wf gsFinal.length := by simp [outR, WRef.wf, gsFinal]
  have hna2 := nonAdjPairs_length_mul_two g.blocks hb
  have hlen_final : gsFinal.length = exactUnrestrictedDagSize g := by
    have hsz : exactUnrestrictedDagSize g = 2 * g.blocks * g.blocks + n - g.blocks := by
      unfold exactUnrestrictedDagSize; simp [show g.blocks ≠ 1 by omega, show g.blocks ≠ 2 by omega, hh0]
    have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
    have hgsC_len : gsC.length = (g.mLen - g.blocks) + 4 * g.blocks + g.blocks + 3 * naPairs.length := by
      dsimp only [gsC, gsH, gsFS]; rw [List.length_append, List.length_append, List.length_append, hz_len, hfs_len, hh_len, hc_len]
    have hresV_len : resV.1.length = gsC.length + (g.blocks - 1) + naPairs.length := by
      have h1 : resV.1 = gsC ++ sufV := hsufV
      have hhl : hItemsTl.length = g.blocks - 1 := by simp [hItemsTl]
      have hcl : cItems.length = naPairs.length := by simp [cItems]
      rw [h1, List.length_append, hlenV, List.length_append (as := hItemsTl), hhl, hcl]; omega
    have h2b : 2 * g.blocks * g.blocks = 2 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
    have hmul : g.blocks * (g.blocks - 3) + 3 * g.blocks = g.blocks * g.blocks := by
      calc g.blocks * (g.blocks - 3) + 3 * g.blocks = g.blocks * (g.blocks - 3) + g.blocks * 3 := by rw [Nat.mul_comm 3]
        _ = g.blocks * ((g.blocks - 3) + 3) := (Nat.mul_add _ _ _).symm
        _ = g.blocks * g.blocks := by rw [Nat.sub_add_cancel hb]
    have hna2' : 2 * naPairs.length = g.blocks * (g.blocks - 3) := hna2
    rw [hsz]; dsimp only [gsFinal]; rw [List.length_append, List.length_singleton, hresV_len, hgsC_len]
    omega
  refine ⟨compileDag gsFinal hwfF outR houtR, ?_, hlen_final, ?_⟩
  · apply bGe3Sem_is_exact_guard g hb hh0
    intro x; rw [eval_compileDag]; simp only [outR, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
    rw [evalWList_snoc_last (embed x) resV.1 gtG hV_rwf (WRef.flip_wf hV_rwf)]
    have hVv : evalWRef (embed x) resV.1 resV.2 =
        meetList (evalWRef (embed x) gsC (.inr (hBase + 0), false)) ((hItemsTl ++ cItems).map (fun p => evalWRef (embed x) gsC p.1)) :=
      hV_ev k (embed x)
    simp only [gtG, Bool.false_eq_true, ite_false, evalWRef_flip, hVv]
    have hh0_ev : evalWRef (embed x) gsC (.inr (hBase + 0), false) = bGe3HSem g x r0 := (hH_ok r0).2.2 x
    have hHtl_ev : hItemsTl.map (fun p => evalWRef (embed x) gsC p.1) =
        ((List.finRange g.blocks).drop 1).map (bGe3HSem g x) := by
      dsimp only [hItemsTl]; rw [List.map_map]; apply List.map_congr_left; intro i _; exact (hH_ok i).2.2 x
    have hC_ev : cItems.map (fun p => evalWRef (embed x) gsC p.1) = naPairs.map (bGe3CSem g x) := by
      refine List.ext_getElem (by simp [cItems]) fun j h1 h2 => ?_
      simp only [cItems, List.getElem_map, List.getElem_finRange]
      have hj : j < naPairs.length := by simp at h2; exact h2
      exact (hC_ok j hj).2.2 x
    rw [hh0_ev, List.map_append, hHtl_ev, hC_ev]; rfl
  · -- Depth bound: `dagDepth ≤ ceilLog2 (S + 1) + 8`
    rw [dagDepth_compileDag]; simp only [outR, wRefDepth]
    rw [wGateDepth_snoc_last resV.1 gtG hV_rwf (WRef.flip_wf hV_rwf)]
    simp only [gtG, wRefDepth_flip, Nat.max_self]
    have hdV := hV_dep
    have hH_wt : 2 ^ dH r0 + sumNat (fun p : WRef n × Nat => 2 ^ p.2) hItemsTl ≤ 72 * g.mLen := by
      have hfr : List.finRange g.blocks = r0 :: (List.finRange g.blocks).drop 1 := by
        refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
        cases j with | zero => exact Fin.ext (by simp [r0]) | succ j' => exact Fin.ext (by simp)
      have hsum_dH : 2 ^ dH r0 + sumNat (fun p : WRef n × Nat => 2 ^ p.2) hItemsTl =
          sumNat (fun i : Fin g.blocks => 2 ^ dH i) (List.finRange g.blocks) := by
        rw [hfr]; dsimp only [hItemsTl, sumNat]; congr 1
        have hgen : ∀ l : List (Fin g.blocks), sumNat (fun p : WRef n × Nat => 2 ^ p.2) (l.map (fun i => ((.inr (hBase + i.val), false), dH i))) = sumNat (fun i => 2 ^ dH i) l := fun l => by
          induction l with | nil => rfl | cons _ tl ih => simp [sumNat, ih]
        exact hgen _
      rw [hsum_dH]
      have hpt : ∀ i ∈ List.finRange g.blocks,
          2 ^ dH i ≤ 32 * g.blockSize (cycShift hbpos i (g.blocks - 1)) + 32 * g.blockSize i + 8 * g.blockSize (cycShift hbpos i 1) := fun i _ => by
        dsimp only [dH]
        rw [(hz_spec (cycShift hbpos i (g.blocks - 1))).2.1, (hz_spec i).2.1, (hz_spec (cycShift hbpos i 1)).2.1]
        have h1 := pow_ceilLog2_lt_two_mul (g.blockSize_pos (cycShift hbpos i (g.blocks - 1)))
        have h2 := pow_ceilLog2_lt_two_mul (g.blockSize_pos i)
        have h3 := pow_ceilLog2_lt_two_mul (g.blockSize_pos (cycShift hbpos i 1))
        have hp1 := g.blockSize_pos (cycShift hbpos i (g.blocks - 1))
        have hpow_max : ∀ a b : Nat, 2 ^ max a b ≤ 2 ^ a ∨ 2 ^ max a b ≤ 2 ^ b := fun a b => by
          by_cases h : a ≤ b
          · right; rw [Nat.max_eq_right h]; exact Nat.le_refl _
          · left; rw [Nat.max_eq_left (by omega)]; exact Nat.le_refl _
        have h4 : 2 ^ 4 = 16 := rfl
        have h2' : 2 ^ 2 = 4 := rfl
        have h5 : 2 ^ 5 = 32 := rfl
        rcases hpow_max (max (ceilLog2 (g.blockSize (cycShift hbpos i (g.blocks - 1))) + 4) (ceilLog2 (g.blockSize i) + 4))
            (max (ceilLog2 (g.blockSize (cycShift hbpos i 1)) + 2) 5) with hl | hr
        · rcases hpow_max (ceilLog2 (g.blockSize (cycShift hbpos i (g.blocks - 1))) + 4) (ceilLog2 (g.blockSize i) + 4) with hll | hlr
          · have hle' := Nat.le_trans hl hll; rw [Nat.pow_add] at hle'; omega
          · have hle' := Nat.le_trans hl hlr; rw [Nat.pow_add] at hle'; omega
        · rcases hpow_max (ceilLog2 (g.blockSize (cycShift hbpos i 1)) + 2) 5 with hrl | hrr
          · have hle' := Nat.le_trans hr hrl; rw [Nat.pow_add] at hle'; omega
          · have hle' := Nat.le_trans hr hrr; omega
      have hle := sumNat_le _ _ (List.finRange g.blocks) hpt
      rw [sumNat_add, sumNat_add] at hle
      have hmul : ∀ (c : Nat) (f : Fin g.blocks → Nat), sumNat (fun i => c * f i) (List.finRange g.blocks) = c * sumNat f (List.finRange g.blocks) := fun c f => by
        have haux : ∀ l : List (Fin g.blocks), sumNat (fun i => c * f i) l = c * sumNat f l := fun l => by
          induction l with | nil => rfl | cons a tl ih => simp [sumNat, ih, Nat.mul_add]
        exact haux _
      rw [hmul 32 (fun i => g.blockSize (cycShift hbpos i (g.blocks - 1))),
          hmul 32 g.blockSize,
          hmul 8 (fun i => g.blockSize (cycShift hbpos i 1)),
          sumNat_cycShift hbpos g.blockSize (g.blocks - 1),
          sumNat_cycShift hbpos g.blockSize 1, g.sum_blockSize] at hle
      omega
    have hC_wt : sumNat (fun p : WRef n × Nat => 2 ^ p.2) cItems = 8 * naPairs.length := by
      dsimp only [cItems]
      have haux : ∀ l : List (Fin naPairs.length), sumNat (fun p : WRef n × Nat => 2 ^ p.2) (l.map (fun j => ((.inr (cBase + 3 * j.val + 2), false), 3))) = 8 * l.length := fun l => by
        induction l with | nil => rfl | cons _ tl ih => simp [sumNat, ih]; omega
      rw [haux, List.length_finRange]
    have hV_tot : 2 ^ dH r0 + sumNat (fun p => 2 ^ p.2) (hItemsTl ++ cItems) ≤ (gsFinal.length + 1) * 2 ^ 7 := by
      rw [sumNat_append, hC_wt]
      have hsz : gsFinal.length = 2 * g.blocks * g.blocks + n - g.blocks := by
        rw [hlen_final]; unfold exactUnrestrictedDagSize; simp [show g.blocks ≠ 1 by omega, show g.blocks ≠ 2 by omega, hh0]
      have hmn := g.hLen_add_mLen
      have h2b : 2 * g.blocks * g.blocks = 2 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
      have hmul : g.blocks * (g.blocks - 3) ≤ g.blocks * g.blocks := Nat.mul_le_mul_left _ (by omega)
      have hb_le_bb : 3 * g.blocks ≤ g.blocks * g.blocks := Nat.mul_le_mul_right _ hb
      have hna2' : 2 * naPairs.length = g.blocks * (g.blocks - 3) := hna2
      have : 2 ^ 7 = 128 := rfl
      omega
    have hlog := Nat.le_trans (ceilLog2_mono hV_tot) ceilLog2_mul_pow_le
    have hdV' : wRefDepth resV.1 resV.2 ≤ ceilLog2 (2 ^ dH r0 + sumNat (fun p => 2 ^ p.2) (hItemsTl ++ cItems)) := hdV
    change 1 + wRefDepth resV.1 resV.2 ≤ ceilLog2 (gsFinal.length + 1) + 8
    omega

/-- **Theorem H (Simultaneous Optimal Unrestricted Size and Logarithmic Binary Depth, R2-02 & R2-03)**:
    For every cell `g : Cell k n`:
    1. There exists an exact guard DAG `d : Dag n` achieving the exact minimum unrestricted size
       `d.size = exactUnrestrictedDagSize g`, automatic `IsTargetPruned (embed g.rep) d`, AND
       simultaneous regime-sharp logarithmic binary depth:
       - `dagDepth d ≤ ceilLog2 (d.size + 1) + 3` for `b = 1`,
       - `dagDepth d ≤ ceilLog2 (d.size + 1) + 5` for `b = 2` or `h ≥ 1`,
       - `dagDepth d ≤ ceilLog2 (d.size + 1) + 8` universally for all cells (`b ≥ 3, h = 0`).
    2. Conversely, EVERY size-optimal exact guard DAG `d : Dag n` (no pruning assumption needed!)
       and every target-pruned exact guard DAG satisfies `ceilLog2 (d.size + 1) ≤ dagDepth d`. -/
theorem theorem_H_optimal_size_log_depth {k n : Nat} (g : Cell k n) :
    (∃ d : Dag n, IsExactGuardDag g d ∧ IsTargetPruned (embed g.rep) d ∧
      d.size = exactUnrestrictedDagSize g ∧
      dagDepth d ≤ ceilLog2 (d.size + 1) + (if g.blocks = 1 then 3 else if g.blocks = 2 ∨ 1 ≤ g.hLen then 5 else 8) ∧
      dagDepth d ≤ ceilLog2 (d.size + 1) + 8) ∧
    (∀ d : Dag n, IsExactGuardDag g d → d.size = exactUnrestrictedDagSize g →
      ceilLog2 (d.size + 1) ≤ dagDepth d) ∧
    (∀ d : Dag n, IsExactGuardDag g d → IsTargetPruned (embed g.rep) d →
      ceilLog2 (d.size + 1) ≤ dagDepth d) := by
  refine ⟨?_, fun d hex hopt => theorem_H_optimal_depth_lower_unrestricted g d hex hopt,
    fun d hex hpr => ceilLog2_size_le_dagDepth g d hex hpr⟩
  by_cases hb1 : g.blocks = 1
  · obtain ⟨d, hd, hsz, hdep⟩ := theorem_H_b1 g hb1
    exact ⟨d, hd, isTargetPruned_of_optimal_unrestricted g d hd hsz, hsz,
      by simp only [hb1, ite_true]; exact hdep, by omega⟩
  · have hb2 : 2 ≤ g.blocks := by have := g.hblocks_pos; omega
    by_cases hb2eq : g.blocks = 2
    · obtain ⟨d, hd, hsz, hdep⟩ := theorem_H_mixed g hb2 (Or.inr hb2eq)
      exact ⟨d, hd, isTargetPruned_of_optimal_unrestricted g d hd hsz, hsz,
        by simp only [hb2eq, true_or, ite_true]; exact hdep, by omega⟩
    · by_cases hh0 : g.hLen = 0
      · obtain ⟨d, hd, hsz, hdep⟩ := theorem_H_b_ge3_h0 g (by omega) hh0
        exact ⟨d, hd, isTargetPruned_of_optimal_unrestricted g d hd hsz, hsz,
          by simp only [hb1, hb2eq, show ¬ (1 ≤ g.hLen) by omega, or_self, ite_false]; exact hdep, hdep⟩
      · obtain ⟨d, hd, hsz, hdep⟩ := theorem_H_mixed g hb2 (Or.inl (by omega))
        exact ⟨d, hd, isTargetPruned_of_optimal_unrestricted g d hd hsz, hsz,
          by simp only [hb1, hb2eq, show 1 ≤ g.hLen by omega, or_true, ite_false, ite_true]; exact hdep, by omega⟩

/-! ### 4. Simultaneous Optimal `leaf-P` Size and Logarithmic Binary Depth (`P1-14`, `≤ ceilLog2 (S + 1) + 14`) -/

private theorem wGateDepth_append_tail_of_refs {n : Nat} (gs tail : List (WGate n))
    (hwf : wfWList (gs ++ tail)) (D : Nat)
    (hrefs : ∀ (t : Nat) (ht : t < tail.length),
      (∀ m f, (tail[t]'ht).l = (.inr m, f) → m < gs.length → wGateDepth gs m ≤ D) ∧
      (∀ m f, (tail[t]'ht).r = (.inr m, f) → m < gs.length → wGateDepth gs m ≤ D)) :
    ∀ t < tail.length, wGateDepth (gs ++ tail) (gs.length + t) ≤ D + t + 1 := by
  intro t; induction t using Nat.strongRecOn with
  | ind t ih =>
      intro ht
      have hlt : gs.length + t < (gs ++ tail).length := by rw [List.length_append]; omega
      rw [wGateDepth_eq_step (gs ++ tail) hwf (gs.length + t) hlt]
      have hget : (gs ++ tail)[gs.length + t]'hlt = tail[t]'ht := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]; congr 1; omega
      have href_ok : ∀ (r : WRef n), r.wf (gs.length + t) →
          (∀ m f, r = (.inr m, f) → m < gs.length → wGateDepth gs m ≤ D) →
          wRefDepth (gs ++ tail) r ≤ D + t := by
        intro r hr hpre; rcases r with ⟨v | m, f⟩
        · exact Nat.zero_le _
        · dsimp only [WRef.wf] at hr
          by_cases hm : m < gs.length
          · simp only [wRefDepth]
            have h1 := wRefDepth_append_left gs tail (r := (.inr m, false)) hm
            simp only [wRefDepth] at h1; rw [h1]
            exact Nat.le_trans (hpre m f rfl hm) (Nat.le_add_right _ _)
          · have hsub : m - gs.length < t := by omega
            have hmeq : m = gs.length + (m - gs.length) := by omega
            simp only [wRefDepth]; rw [hmeq]
            have h1 := ih (m - gs.length) hsub (Nat.lt_trans hsub ht)
            omega
      have hL := href_ok ((gs ++ tail)[gs.length + t]'hlt).l (hwf (gs.length + t) hlt).1 (by rw [hget]; exact (hrefs t ht).1)
      have hR := href_ok ((gs ++ tail)[gs.length + t]'hlt).r (hwf (gs.length + t) hlt).2 (by rw [hget]; exact (hrefs t ht).2)
      have := Nat.max_le.mpr ⟨hL, hR⟩; omega

private theorem blockVal_eq_of_sameCell {k n : Nat} (g : Cell k n) (x : Word k n)
    (r : Fin g.blocks) (hsc : SameCell x g.rep) :
    blockVal g x r = embed x (g.repCoord r) := by
  have ⟨_, hcls, _, _⟩ := (sameCell_iff_normVal g x).mp hsc
  unfold blockVal
  cases hbl : g.blockList r with
  | nil => exact absurd hbl (g.blockList_ne_nil r)
  | cons j js =>
      apply meetList_eq_const (embed x (g.repCoord r))
      · exact hcls r j (by rw [hbl]; exact List.Mem.head _)
      · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact hcls r u (by rw [hbl]; exact List.Mem.tail _ hu)

private theorem blockVal_eq_neut_of_disjoint {k n : Nat} (g : Cell k n) (x : Word k n)
    (r : Fin g.blocks) (hdisj : g.disjointSupport x) :
    blockVal g x r = .neut := by
  unfold blockVal
  cases hbl : g.blockList r with
  | nil => exact absurd hbl (g.blockList_ne_nil r)
  | cons j js =>
      apply meetList_eq_const .neut
      · have hj : j ∈ g.blockList r := by rw [hbl]; exact List.Mem.head _
        exact (normVal_eq_neut_iff g x j).mpr (hdisj j (g.inBlock_inB_false (List.mem_filter.mp hj).2))
      · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        have hu' : u ∈ g.blockList r := by rw [hbl]; exact List.Mem.tail _ hu
        exact (normVal_eq_neut_iff g x u).mpr (hdisj u (g.inBlock_inB_false (List.mem_filter.mp hu').2))

private theorem sameCell_of_consistent_blocks {k n : Nat} (g : Cell k n) (x : Word k n)
    (hcls : ∀ r : Fin g.blocks, ∀ j ∈ g.blockList r, normVal g x j = embed x (g.repCoord r))
    (hdiff : ∀ r1 r2 : Fin g.blocks, r1 ≠ r2 → ∀ o1 s1 o2 s2,
      x (g.repCoord r1) = some (o1, s1) → x (g.repCoord r2) = some (o2, s2) → o1 ≠ o2)
    (hall_occ : ∀ r : Fin g.blocks, x (g.repCoord r) ≠ none)
    (hneut : ∀ v : Fin n, g.inB v = true → x v = none) :
    SameCell x g.rep := by
  apply (sameCell_iff_normVal g x).mpr
  refine ⟨hneut, hcls, fun r => ?_, fun r1 r2 hne o1 s1 o2 s2 h1 h2 => ?_⟩
  · cases hxr : x (g.repCoord r) with
    | none => exact absurd hxr (hall_occ r)
    | some ob => simp [embed, hxr, embedAtom, Mk.isNonFixed]
  · cases hx1 : x (g.repCoord r1) with
    | none => simp [embed, hx1, embedAtom] at h1
    | some ob1 =>
        cases hx2 : x (g.repCoord r2) with
        | none => simp [embed, hx2, embedAtom] at h2
        | some ob2 =>
            simp only [embed, hx1, hx2, embedAtom] at h1 h2
            injection h1 with ho1 hs1; injection h2 with ho2 hs2
            subst ho1; subst ho2
            exact hdiff r1 r2 hne ob1.1 ob1.2 ob2.1 ob2.2 hx1 hx2

private theorem sumNat_c1Perm_eq {k n : Nat} (g : Cell k n) (f : Fin g.blocks → Nat) :
    sumNat (fun i => f (c1Perm g i)) (List.finRange g.blocks) =
    sumNat f (List.finRange g.blocks) := by
  let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  by_cases hp : c1PivotBlock g = r0
  · apply sumNat_congr; intro i _
    unfold c1Perm; dsimp only
    by_cases h0 : i.val = 0
    · have hi : i = r0 := Fin.ext h0; simp only [h0, ite_true]; rw [hi, hp]
    · simp only [h0, ite_false]
      by_cases hip : i = c1PivotBlock g
      · exfalso; apply h0; rw [hip, hp]
      · simp only [hip, ite_false]
  · have hpt : ∀ i : Fin g.blocks,
        f (c1Perm g i) + (if i = r0 then f r0 else 0) + (if i = c1PivotBlock g then f (c1PivotBlock g) else 0) =
        f i + (if i = r0 then f (c1PivotBlock g) else 0) + (if i = c1PivotBlock g then f r0 else 0) := fun i => by
      unfold c1Perm; dsimp only
      by_cases h0 : i.val = 0
      · have hi : i = r0 := Fin.ext h0
        have hne : r0 ≠ c1PivotBlock g := fun h => hp h.symm
        rw [hi]; simp only [r0, hne, ite_true, ite_false]; omega
      · have hne0 : i ≠ r0 := fun h => h0 (congrArg Fin.val h)
        simp only [h0, hne0, ite_false]
        by_cases hip : i = c1PivotBlock g
        · rw [hip]; simp only [r0, ite_true]; omega
        · simp only [hip, ite_false]
    have hsum := sumNat_congr _ _ (List.finRange g.blocks) (fun i _ => hpt i)
    rw [sumNat_add, sumNat_add, sumNat_add, sumNat_add,
        sumNat_ite_eq_of_mem r0 _ _ (List.nodup_finRange _) (List.mem_finRange r0),
        sumNat_ite_eq_of_mem (c1PivotBlock g) _ _ (List.nodup_finRange _) (List.mem_finRange (c1PivotBlock g)),
        sumNat_ite_eq_of_mem r0 _ _ (List.nodup_finRange _) (List.mem_finRange r0),
        sumNat_ite_eq_of_mem (c1PivotBlock g) _ _ (List.nodup_finRange _) (List.mem_finRange (c1PivotBlock g))] at hsum
    omega

private theorem theorem_H_leafP_b1 {k n : Nat} (g : Cell k n) (hb1 : g.blocks = 1) :
    ∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size = exactLeafPDagSize g ∧
      dagDepth d ≤ ceilLog2 (d.size + 1) + 14 := by
  let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  have hr_all : ∀ r : Fin g.blocks, r = r0 := fun r => Fin.ext (by have := r.isLt; simp [r0]; omega)
  have hrm : g.mLen = g.blockSize r0 := g.b1_mLen_eq_blockSize hb1
  have hmn := g.hLen_add_mLen
  have hc0_pos : 1 ≤ g.blockSize r0 := g.blockSize_pos r0
  by_cases hh0 : g.hLen = 0
  · -- Subcase `h = 0`: balanced `Z_0`, balanced `NZ_0`, `G = Z_0 ∨ NZ_0` (`2n - 1` gates).
    have hsz_eq : exactLeafPDagSize g = 2 * n - 1 := by
      unfold exactLeafPDagSize exactLeafPB1Size; simp [hb1, hh0]
    obtain ⟨⟨sufZ, hsufZ, hlenZ⟩, hZ_wf, hZ_rwf, hZ_dep, hZ_ev⟩ := pushBlockConjKraft_spec g false r0 [] wfWList_nil
    have ⟨hZ_lp, hZ_rlp⟩ := (pushBlockConjKraft_lp_and_no_join g false r0 [] wfWList_nil).1 lpWList_nil
    let resZ := pushBlockConjKraft g false r0 []
    obtain ⟨⟨sufN, hsufN, hlenN⟩, hN_wf, hN_rwf, hN_dep, hN_ev⟩ := pushBlockConjKraft_spec g true r0 resZ.1 hZ_wf
    have ⟨hN_lp, hN_rlp⟩ := (pushBlockConjKraft_lp_and_no_join g true r0 resZ.1 hZ_wf).1 hZ_lp
    let resN := pushBlockConjKraft g true r0 resZ.1
    have hleZN : resZ.1.length ≤ resN.1.length := by rw [hsufN, List.length_append]; exact Nat.le_add_right _ _
    have hZ_wfN : resZ.2.wf resN.1.length := WRef.wf_mono hleZN hZ_rwf
    let gt : WGate n := ⟨true, resZ.2, resN.2⟩
    let gs' := resN.1 ++ [gt]
    have hwf' : wfWList gs' := wfWList_snoc hN_wf hZ_wfN hN_rwf
    have hlp' : lpWList gs' := lpWList_snoc hN_lp hZ_rlp hN_rlp
    let outR : WRef n := (.inr resN.1.length, false)
    have houtR : outR.wf gs'.length := by simp [outR, WRef.wf, gs']
    have hlen_gs' : gs'.length = 2 * n - 1 := by
      dsimp only [gs', resN, resZ]; rw [List.length_append, List.length_singleton, hsufN, List.length_append, hlenN, hsufZ, List.nil_append, hlenZ]; omega
    refine ⟨compileDag gs' hwf' outR houtR, ?_, compileDag_isLeafP gs' hwf' hlp' outR houtR rfl, by rw [hsz_eq]; exact hlen_gs', ?_⟩
    · have hev_g : ∀ x : Word k n, evalDag (embed x) (compileDag gs' hwf' outR houtR) =
          Mk.join (blockVal g x r0) (Mk.invP (blockVal g x r0)) := fun x => by
        rw [eval_compileDag]; simp only [outR, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
        rw [evalWList_snoc_last (embed x) resN.1 gt hZ_wfN hN_rwf]
        simp only [gt, ite_true]
        rw [hsufN, evalWRef_append_left (embed x) resZ.1 sufN hZ_rwf, ← hsufN, hZ_ev x, hN_ev x]; rfl
      apply isExactGuardDag_of_cases
      · intro x hsc; rw [hev_g]
        have ⟨_, hcls, hnf, _⟩ := (sameCell_iff_normVal g x).mp hsc
        have hbv : blockVal g x r0 = embed x (g.repCoord r0) := blockVal_eq_of_sameCell g x r0 hsc
        rw [hbv]; exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf r0))
          (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf r0))) (Mk.invP_ne_self_of_nonFixed _ (hnf r0)).symm
      · intro x hdis; rw [hev_g, blockVal_eq_neut_of_disjoint g x r0 hdis]; rfl
      · intro x hns hnd; rw [hev_g]
        rcases eval_blockVal_cases g x r0 with ⟨hcls, _⟩ | hbot
        · exfalso; apply hns; apply (sameCell_iff_normVal g x).mpr
          refine ⟨(fun v hv => by rw [g.inB_false_of_hLen_zero hh0 v] at hv; cases hv),
                  (fun r => by rw [hr_all r]; exact hcls), (fun r => ?_),
                  (fun r1 r2 hne => absurd ((hr_all r1).trans (hr_all r2).symm) hne)⟩
          rw [hr_all r]
          cases hxr : x (g.repCoord r0) with
          | some _ => simp [embed, hxr, embedAtom, Mk.isNonFixed]
          | none =>
              exfalso; apply hnd; intro j hj
              have hjb : g.inBlock r0 j = true := by
                cases hrj : g.rep j with
                | none => unfold Cell.inB at hj; rw [hrj] at hj; cases hj
                | some ob => have hlt := g.orbit_lt_blocks j ob.1 ob.2 hrj; simp [Cell.inBlock, hrj, r0]; omega
              have heq := hcls j (List.mem_filter.mpr ⟨List.mem_finRange j, hjb⟩)
              rw [embed, hxr, embedAtom] at heq; exact (normVal_eq_neut_iff g x j).mp heq
        · rw [hbot]; rfl
    · rw [dagDepth_compileDag]; simp only [outR, wRefDepth]
      rw [wGateDepth_snoc_last resN.1 gt hZ_wfN hN_rwf]
      have hdZ : wRefDepth resN.1 resZ.2 ≤ ceilLog2 (g.blockSize r0) := by
        rw [hsufN, wRefDepth_append_left resZ.1 sufN hZ_rwf]; exact hZ_dep
      have hmono := ceilLog2_mono (show g.blockSize r0 ≤ gs'.length + 1 by omega)
      have hN_dep' : wRefDepth resN.1 resN.2 ≤ ceilLog2 (g.blockSize r0) := hN_dep
      dsimp only [gt, compileDag]; have := Nat.max_le.mpr ⟨hdZ, hN_dep'⟩; omega
  · -- Subcases `h ≥ 1`:
    cases hnl : g.neutralList with
    | nil => exfalso; apply hh0; unfold Cell.hLen; rw [hnl]; rfl
    | cons v0 vs =>
        have hhh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
        have hnl_iff : ∀ v : Fin n, g.inB v = true ↔ v ∈ v0 :: vs := fun v => by
          rw [← hnl]; exact ⟨fun h => List.mem_filter.mpr ⟨List.mem_finRange v, h⟩, fun h => (List.mem_filter.mp h).2⟩
        obtain ⟨⟨sufE, hsufE, hlenE⟩, hE_wf, hE_rwf, hE_dep, hE_ev⟩ := pushNeutGuardKraft_spec ([] : List (WGate n)) v0 vs wfWList_nil
        have ⟨hE_lp, hE_rlp⟩ := (pushNeutGuardKraft_lp_and_no_join ([] : List (WGate n)) v0 vs wfWList_nil).1 lpWList_nil
        let resE := pushNeutGuardKraft ([] : List (WGate n)) v0 vs
        by_cases hc1 : g.mLen = 1
        · -- Subcase `h ≥ 1, c_0 = 1`: balanced `E`, `q = E ∨ u_0`, `r = pu_0 ∧ q`, `G = r ∨ E` (`n + 2` gates).
          have hsz_eq : exactLeafPDagSize g = n + 2 := by
            unfold exactLeafPDagSize exactLeafPB1Size; simp [hb1, hh0, hc1]
          let u0 : WRef n := (.inl (g.repCoord r0), false)
          let pu0 : WRef n := (.inl (g.repCoord r0), true)
          let k0 := resE.1.length
          let tail : List (WGate n) := [
            ⟨true, resE.2, u0⟩,
            ⟨false, pu0, (.inr k0, false)⟩,
            ⟨true, (.inr (k0 + 1), false), resE.2⟩
          ]
          let gs := resE.1 ++ tail
          have hwf : wfWList gs := by
            intro idx hidx
            by_cases hlt : idx < k0
            · simp only [gs, List.getElem_append_left hlt]; exact hE_wf idx hlt
            · have hoff : idx - k0 < 3 := by simp only [gs, tail, List.length_append, List.length_cons, List.length_nil] at hidx; omega
              rw [show gs[idx]'hidx = tail[idx - k0]'hoff from by dsimp only [gs]; rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]]
              have hge : k0 ≤ idx := Nat.le_of_not_lt hlt
              rcases (show idx - k0 = 0 ∨ idx - k0 = 1 ∨ idx - k0 = 2 by omega) with h | h | h <;> simp only [h, tail, List.getElem_cons_zero, List.getElem_cons_succ]
              · exact ⟨WRef.wf_mono hge hE_rwf, trivial⟩
              · exact ⟨trivial, by simp only [WRef.wf]; omega⟩
              · exact ⟨by simp only [WRef.wf]; omega, WRef.wf_mono hge hE_rwf⟩
          have hlp : lpWList gs := by
            intro idx hidx
            by_cases hlt : idx < k0
            · simp only [gs, List.getElem_append_left hlt]; exact hE_lp idx hlt
            · have hoff : idx - k0 < 3 := by simp only [gs, tail, List.length_append, List.length_cons, List.length_nil] at hidx; omega
              rw [show gs[idx]'hidx = tail[idx - k0]'hoff from by dsimp only [gs]; rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]]
              rcases (show idx - k0 = 0 ∨ idx - k0 = 1 ∨ idx - k0 = 2 by omega) with h | h | h <;> simp only [h, tail, List.getElem_cons_zero, List.getElem_cons_succ]
              · exact ⟨hE_rlp, trivial⟩
              · exact ⟨trivial, rfl⟩
              · exact ⟨rfl, hE_rlp⟩
          let outR : WRef n := (.inr (k0 + 2), false)
          have houtR : outR.wf gs.length := by simp [outR, WRef.wf, gs, tail, k0]
          have hlen_gs : gs.length = n + 2 := by
            dsimp only [gs, tail, k0, resE]; rw [List.length_append, hsufE, List.nil_append, hlenE]; simp; omega
          have honly : ∀ j ∈ g.blockList r0, j = g.repCoord r0 := by
            intro j hj; by_cases he : j = g.repCoord r0; exact he
            exfalso
            have hrep_in : g.repCoord r0 ∈ g.blockList r0 := List.mem_filter.mpr ⟨List.mem_finRange _, g.repCoord_inBlock r0⟩
            have hnd : (g.blockList r0).Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
            have h2 : 2 ≤ (g.blockList r0).length := by
              have hle := sumNat_le (fun u : Fin n => (if u = j then 1 else 0) + (if u = g.repCoord r0 then 1 else 0))
                (fun _ => 1) (g.blockList r0) (fun u _ => by by_cases h1 : u = j <;> by_cases h2 : u = g.repCoord r0 <;> simp_all)
              rw [sumNat_add, sumNat_ite_eq_of_mem j 1 _ hnd hj, sumNat_ite_eq_of_mem (g.repCoord r0) 1 _ hnd hrep_in,
                  sumNat_const, Nat.one_mul] at hle; omega
            change g.mLen = (g.blockList r0).length at hrm; omega
          refine ⟨compileDag gs hwf outR houtR, ?_, compileDag_isLeafP gs hwf hlp outR houtR rfl, by rw [hsz_eq]; exact hlen_gs, ?_⟩
          · have hev_g : ∀ x : Word k n, evalDag (embed x) (compileDag gs hwf outR houtR) =
                Mk.join (Mk.meet (Mk.invP (embed x (g.repCoord r0))) (Mk.join (neutVal x v0 vs) (embed x (g.repCoord r0))))
                  (neutVal x v0 vs) := fun x => by
              have hstep : ∀ t (ht : t < 3), evalWList (embed x) gs (k0 + t) =
                  let gt := tail[t]'ht
                  if gt.isJoin then Mk.join (evalWRef (embed x) gs gt.l) (evalWRef (embed x) gs gt.r)
                  else Mk.meet (evalWRef (embed x) gs gt.l) (evalWRef (embed x) gs gt.r) := fun t ht => by
                have hj : k0 + t < gs.length := by simp [gs, tail, k0]; omega
                have h1 := eval_compileDag_gate (embed x) gs hwf outR houtR (k0 + t) hj
                rw [← h1, evalDagGate_eq (embed x) (compileDag gs hwf outR houtR) ⟨k0 + t, hj⟩]
                have hget : gs[k0 + t]'hj = tail[t]'ht := by
                  dsimp only [gs]; rw [List.getElem_append_right (Nat.le_add_right _ _)]; congr 1; omega
                have href : ∀ (r : WRef n) (hr : r.wf (k0 + t)),
                    evalDagRef (embed x) (compileDag gs hwf outR houtR) (Nat.le_of_lt hj) (r.toDagRef hr) = evalWRef (embed x) gs r := by
                  intro r hr; rcases r with ⟨_ | m, f⟩; rfl
                  simp only [WRef.toDagRef, evalDagRef, evalWRef]
                  rw [eval_compileDag_gate (embed x) gs hwf outR houtR m (Nat.lt_trans hr hj)]
                change (if (gs[k0 + t]'hj).isJoin then
                  Mk.join (evalDagRef (embed x) _ (Nat.le_of_lt hj) ((gs[k0 + t]'hj).l.toDagRef (hwf (k0 + t) hj).1))
                          (evalDagRef (embed x) _ (Nat.le_of_lt hj) ((gs[k0 + t]'hj).r.toDagRef (hwf (k0 + t) hj).2))
                else
                  Mk.meet (evalDagRef (embed x) _ (Nat.le_of_lt hj) ((gs[k0 + t]'hj).l.toDagRef (hwf (k0 + t) hj).1))
                          (evalDagRef (embed x) _ (Nat.le_of_lt hj) ((gs[k0 + t]'hj).r.toDagRef (hwf (k0 + t) hj).2))) = _
                rw [href _ (hwf (k0 + t) hj).1, href _ (hwf (k0 + t) hj).2, hget]
              have hEv : evalWRef (embed x) gs resE.2 = neutVal x v0 vs := by
                rw [show gs = resE.1 ++ tail from rfl, evalWRef_append_left (embed x) resE.1 tail hE_rwf]; exact hE_ev k x
              have h0 := hstep 0 (by omega); have h1 := hstep 1 (by omega); have h2 := hstep 2 (by omega)
              rw [eval_compileDag]; simp only [outR, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
              simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ite_true, ite_false, Bool.false_eq_true, Nat.add_zero] at h0 h1 h2
              rw [hEv] at h0 h2
              simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, ite_true, u0, pu0] at h0 h1 h2
              rw [h2, h1, h0]
            apply isExactGuardDag_of_cases
            · intro x hsc; rw [hev_g]
              have ⟨hB, _, hnf, _⟩ := (sameCell_iff_normVal g x).mp hsc
              have he : neutVal x v0 vs = .neut := (eval_neutVal x v0 vs).1 (fun v hv => hB v ((hnl_iff v).mpr hv))
              have hne_e : Mk.neut ≠ embed x (g.repCoord r0) := by
                have h0 := hnf r0; cases h : embed x (g.repCoord r0) with
                | bot | top | neut => rw [h] at h0; cases h0
                | atom _ _ => exact fun hc => nomatch hc
              have hne_pe : Mk.invP (embed x (g.repCoord r0)) ≠ .neut := by
                have h0 := Mk.isNonFixed_invP (hnf r0); cases h : Mk.invP (embed x (g.repCoord r0)) with
                | bot | top | neut => rw [h] at h0; cases h0
                | atom _ _ => exact fun hc => nomatch hc
              rw [he, Mk.join_ne_atoms .neut _ trivial (Mk.isCarrierAtom_of_nonFixed (hnf r0)) hne_e, Mk.meet_top_right,
                  Mk.join_ne_atoms _ .neut (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf r0))) trivial hne_pe]
            · intro x hdisj; rw [hev_g]
              have hu : embed x (g.repCoord r0) = .neut := by simp [embed, hdisj _ (g.repCoord_inB_false r0), embedAtom]
              rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
              · rw [(eval_neutVal x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (hall w hw)), hu]; rfl
              · rw [(eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩, hu]; rfl
            · intro x hns hnd; rw [hev_g]
              have hxr_nf : Mk.isNonFixed (embed x (g.repCoord r0)) := by
                cases hxr : x (g.repCoord r0) with
                | some _ => simp [embed, hxr, embedAtom, Mk.isNonFixed]
                | none =>
                    exfalso; apply hnd; intro j hj
                    have hjb : g.inBlock r0 j = true := by
                      cases hrj : g.rep j with
                      | none => unfold Cell.inB at hj; rw [hrj] at hj; cases hj
                      | some ob => have hlt := g.orbit_lt_blocks j ob.1 ob.2 hrj; simp [Cell.inBlock, hrj, r0]; omega
                    rw [honly j (List.mem_filter.mpr ⟨List.mem_finRange j, hjb⟩), hxr]
              have he_bot : neutVal x v0 vs = .bot := by
                rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
                · exfalso; apply hns; apply (sameCell_iff_normVal g x).mpr
                  refine ⟨fun v hv => Option.isNone_iff_eq_none.mp (hall v ((hnl_iff v).mp hv)),
                          fun r j hj => by rw [hr_all r] at hj ⊢; rw [honly j hj, normVal_repCoord],
                          fun r => by rw [hr_all r]; exact hxr_nf,
                          fun r1 r2 hne => absurd ((hr_all r1).trans (hr_all r2).symm) hne⟩
                · exact (eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩
              rw [he_bot, Mk.join_bot_left,
                  Mk.meet_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hxr_nf))
                    (Mk.isCarrierAtom_of_nonFixed hxr_nf) (Mk.invP_ne_self_of_nonFixed _ hxr_nf),
                  Mk.join_self]
          · rw [dagDepth_compileDag]; simp only [outR, wRefDepth]
            have htail_dep := wGateDepth_append_tail_of_refs resE.1 tail hwf (ceilLog2 (vs.length + 2))
              (fun t ht => by
                rcases (show t = 0 ∨ t = 1 ∨ t = 2 by simp [tail] at ht; omega) with rfl | rfl | rfl <;>
                simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ]
                · exact ⟨(fun m f heq _ => by have h1 : wRefDepth resE.1 resE.2 = wGateDepth resE.1 m := (by rw [heq]; rfl); rw [← h1]; exact hE_dep),
                         (fun _ _ h => by dsimp only [u0] at h; cases h)⟩
                · exact ⟨(fun _ _ h => by dsimp only [pu0] at h; cases h),
                         (fun m _ h hm => by injection h with h1 _; injection h1 with h2; subst h2; exact absurd hm (Nat.lt_irrefl _))⟩
                · exact ⟨(fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega),
                         (fun m f heq _ => by have h1 : wRefDepth resE.1 resE.2 = wGateDepth resE.1 m := (by rw [heq]; rfl); rw [← h1]; exact hE_dep)⟩) 2 (by simp [tail])
            have hmono := ceilLog2_mono (show vs.length + 2 ≤ gs.length + 1 by omega)
            change wGateDepth (resE.1 ++ tail) (resE.1.length + 2) ≤ ceilLog2 (gs.length + 1) + 14
            omega
        · -- Subcase `h ≥ 1, c_0 ≥ 2`: balanced `Z_0`, `NZ_0`, `E` + 5-gate leaf-P core (`n + c_0 + 3` gates).
          have hsz_eq : exactLeafPDagSize g = n + g.mLen + 3 := by
            unfold exactLeafPDagSize exactLeafPB1Size; simp [hb1, hh0, hc1]
          obtain ⟨⟨sufZ, hsufZ, hlenZ⟩, hZ_wf, hZ_rwf, hZ_dep, hZ_ev⟩ := pushBlockConjKraft_spec g false r0 [] wfWList_nil
          have ⟨hZ_lp, hZ_rlp⟩ := (pushBlockConjKraft_lp_and_no_join g false r0 [] wfWList_nil).1 lpWList_nil
          let resZ := pushBlockConjKraft g false r0 []
          obtain ⟨⟨sufN, hsufN, hlenN⟩, hN_wf, hN_rwf, hN_dep, hN_ev⟩ := pushBlockConjKraft_spec g true r0 resZ.1 hZ_wf
          have ⟨hN_lp, hN_rlp⟩ := (pushBlockConjKraft_lp_and_no_join g true r0 resZ.1 hZ_wf).1 hZ_lp
          let resN := pushBlockConjKraft g true r0 resZ.1
          obtain ⟨⟨sufE', hsufE', hlenE'⟩, hE'_wf, hE'_rwf, hE'_dep, hE'_ev⟩ := pushNeutGuardKraft_spec resN.1 v0 vs hN_wf
          have ⟨hE'_lp, hE'_rlp⟩ := (pushNeutGuardKraft_lp_and_no_join resN.1 v0 vs hN_wf).1 hN_lp
          let resE' := pushNeutGuardKraft resN.1 v0 vs
          have hleZN : resZ.1.length ≤ resN.1.length := by rw [hsufN, List.length_append]; exact Nat.le_add_right _ _
          have hleNE : resN.1.length ≤ resE'.1.length := by rw [hsufE', List.length_append]; exact Nat.le_add_right _ _
          have hZ_wfE : resZ.2.wf resE'.1.length := WRef.wf_mono (Nat.le_trans hleZN hleNE) hZ_rwf
          have hN_wfE : resN.2.wf resE'.1.length := WRef.wf_mono hleNE hN_rwf
          let k0 := resE'.1.length
          let u0 : WRef n := (.inl (g.repCoord r0), false)
          let pu0 : WRef n := (.inl (g.repCoord r0), true)
          let tail : List (WGate n) := [
            ⟨true, resE'.2, u0⟩,
            ⟨true, resE'.2, pu0⟩,
            ⟨false, resZ.2, (.inr (k0 + 1), false)⟩,
            ⟨false, resN.2, (.inr (k0 + 0), false)⟩,
            ⟨true, (.inr (k0 + 2), false), (.inr (k0 + 3), false)⟩
          ]
          let gs := resE'.1 ++ tail
          have hwf : wfWList gs := by
            intro idx hidx
            by_cases hlt : idx < k0
            · simp only [gs, List.getElem_append_left hlt]; exact hE'_wf idx hlt
            · have hoff : idx - k0 < 5 := by simp only [gs, tail, List.length_append, List.length_cons, List.length_nil] at hidx; omega
              rw [show gs[idx]'hidx = tail[idx - k0]'hoff from by dsimp only [gs]; rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]]
              have hge : k0 ≤ idx := Nat.le_of_not_lt hlt
              rcases (show idx - k0 = 0 ∨ idx - k0 = 1 ∨ idx - k0 = 2 ∨ idx - k0 = 3 ∨ idx - k0 = 4 by omega) with h | h | h | h | h <;>
                simp only [h, tail, List.getElem_cons_zero, List.getElem_cons_succ]
              · exact ⟨WRef.wf_mono hge hE'_rwf, trivial⟩
              · exact ⟨WRef.wf_mono hge hE'_rwf, trivial⟩
              · exact ⟨WRef.wf_mono hge hZ_wfE, by simp only [WRef.wf]; omega⟩
              · exact ⟨WRef.wf_mono hge hN_wfE, by simp only [WRef.wf]; omega⟩
              · exact ⟨by simp only [WRef.wf]; omega, by simp only [WRef.wf]; omega⟩
          have hlp : lpWList gs := by
            intro idx hidx
            by_cases hlt : idx < k0
            · simp only [gs, List.getElem_append_left hlt]; exact hE'_lp idx hlt
            · have hoff : idx - k0 < 5 := by simp only [gs, tail, List.length_append, List.length_cons, List.length_nil] at hidx; omega
              rw [show gs[idx]'hidx = tail[idx - k0]'hoff from by dsimp only [gs]; rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]]
              rcases (show idx - k0 = 0 ∨ idx - k0 = 1 ∨ idx - k0 = 2 ∨ idx - k0 = 3 ∨ idx - k0 = 4 by omega) with h | h | h | h | h <;>
                simp only [h, tail, List.getElem_cons_zero, List.getElem_cons_succ]
              · exact ⟨hE'_rlp, trivial⟩
              · exact ⟨hE'_rlp, trivial⟩
              · exact ⟨hZ_rlp, rfl⟩
              · exact ⟨hN_rlp, rfl⟩
              · exact ⟨rfl, rfl⟩
          let outR : WRef n := (.inr (k0 + 4), false)
          have houtR : outR.wf gs.length := by simp [outR, WRef.wf, gs, tail, k0]
          have hlen_gs : gs.length = n + g.mLen + 3 := by
            dsimp only [gs, tail, k0, resE', resN, resZ]
            rw [List.length_append, hsufE', List.length_append, hlenE', hsufN, List.length_append, hlenN, hsufZ, List.nil_append, hlenZ]
            simp; omega
          refine ⟨compileDag gs hwf outR houtR, ?_, compileDag_isLeafP gs hwf hlp outR houtR rfl, by rw [hsz_eq]; exact hlen_gs, ?_⟩
          · have hev_g : ∀ x : Word k n, evalDag (embed x) (compileDag gs hwf outR houtR) =
                Mk.join (Mk.meet (blockVal g x r0) (Mk.join (neutVal x v0 vs) (Mk.invP (embed x (g.repCoord r0)))))
                  (Mk.meet (Mk.invP (blockVal g x r0)) (Mk.join (neutVal x v0 vs) (embed x (g.repCoord r0)))) := fun x => by
              have hEv : evalWRef (embed x) gs resE'.2 = neutVal x v0 vs := by
                rw [show gs = resE'.1 ++ tail from rfl, evalWRef_append_left (embed x) resE'.1 tail hE'_rwf]; exact hE'_ev k x
              have hNv : evalWRef (embed x) gs resN.2 = Mk.invP (blockVal g x r0) := by
                rw [show gs = resE'.1 ++ tail from rfl, evalWRef_append_left (embed x) resE'.1 tail hN_wfE,
                    hsufE', evalWRef_append_left (embed x) resN.1 sufE' hN_rwf, hN_ev x]; rfl
              have hZv : evalWRef (embed x) gs resZ.2 = blockVal g x r0 := by
                rw [show gs = resE'.1 ++ tail from rfl, evalWRef_append_left (embed x) resE'.1 tail hZ_wfE,
                    hsufE', evalWRef_append_left (embed x) resN.1 sufE' (WRef.wf_mono hleZN hZ_rwf),
                    hsufN, evalWRef_append_left (embed x) resZ.1 sufN hZ_rwf, hZ_ev x]; rfl
              have hstep : ∀ t (ht : t < 5), evalWList (embed x) gs (k0 + t) =
                  let gt := tail[t]'ht
                  if gt.isJoin then Mk.join (evalWRef (embed x) gs gt.l) (evalWRef (embed x) gs gt.r)
                  else Mk.meet (evalWRef (embed x) gs gt.l) (evalWRef (embed x) gs gt.r) := fun t ht => by
                have hj : k0 + t < gs.length := by simp [gs, tail, k0]; omega
                have h1 := eval_compileDag_gate (embed x) gs hwf outR houtR (k0 + t) hj
                rw [← h1, evalDagGate_eq (embed x) (compileDag gs hwf outR houtR) ⟨k0 + t, hj⟩]
                have hget : gs[k0 + t]'hj = tail[t]'ht := by
                  dsimp only [gs]; rw [List.getElem_append_right (Nat.le_add_right _ _)]; congr 1; omega
                have href : ∀ (r : WRef n) (hr : r.wf (k0 + t)),
                    evalDagRef (embed x) (compileDag gs hwf outR houtR) (Nat.le_of_lt hj) (r.toDagRef hr) = evalWRef (embed x) gs r := by
                  intro r hr; rcases r with ⟨_ | m, f⟩; rfl
                  simp only [WRef.toDagRef, evalDagRef, evalWRef]
                  rw [eval_compileDag_gate (embed x) gs hwf outR houtR m (Nat.lt_trans hr hj)]
                change (if (gs[k0 + t]'hj).isJoin then
                  Mk.join (evalDagRef (embed x) _ (Nat.le_of_lt hj) ((gs[k0 + t]'hj).l.toDagRef (hwf (k0 + t) hj).1))
                          (evalDagRef (embed x) _ (Nat.le_of_lt hj) ((gs[k0 + t]'hj).r.toDagRef (hwf (k0 + t) hj).2))
                else
                  Mk.meet (evalDagRef (embed x) _ (Nat.le_of_lt hj) ((gs[k0 + t]'hj).l.toDagRef (hwf (k0 + t) hj).1))
                          (evalDagRef (embed x) _ (Nat.le_of_lt hj) ((gs[k0 + t]'hj).r.toDagRef (hwf (k0 + t) hj).2))) = _
                rw [href _ (hwf (k0 + t) hj).1, href _ (hwf (k0 + t) hj).2, hget]
              have h0 := hstep 0 (by omega); have h1 := hstep 1 (by omega); have h2 := hstep 2 (by omega)
              have h3 := hstep 3 (by omega); have h4 := hstep 4 (by omega)
              rw [eval_compileDag]; simp only [outR, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
              simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ite_true, ite_false, Bool.false_eq_true, Nat.add_zero] at h0 h1 h2 h3 h4
              rw [hEv] at h0 h1; rw [hZv] at h2; rw [hNv] at h3
              simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, ite_true, u0, pu0] at h0 h1 h2 h3 h4
              rw [h4, h3, h2, h1, h0]
            apply isExactGuardDag_of_cases
            · intro x hsc; rw [hev_g]
              have ⟨hB, _, hnf, _⟩ := (sameCell_iff_normVal g x).mp hsc
              have hbv := blockVal_eq_of_sameCell g x r0 hsc
              have he : neutVal x v0 vs = .neut := (eval_neutVal x v0 vs).1 (fun v hv => hB v ((hnl_iff v).mpr hv))
              have hne_e : Mk.neut ≠ embed x (g.repCoord r0) := by
                have h0 := hnf r0; cases h : embed x (g.repCoord r0) with
                | bot | top | neut => rw [h] at h0; cases h0
                | atom _ _ => exact fun hc => nomatch hc
              have hne_pe : Mk.neut ≠ Mk.invP (embed x (g.repCoord r0)) := by
                have h0 := Mk.isNonFixed_invP (hnf r0); cases h : Mk.invP (embed x (g.repCoord r0)) with
                | bot | top | neut => rw [h] at h0; cases h0
                | atom _ _ => exact fun hc => nomatch hc
              rw [hbv, he, Mk.join_ne_atoms .neut _ trivial (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf r0))) hne_pe,
                  Mk.join_ne_atoms .neut _ trivial (Mk.isCarrierAtom_of_nonFixed (hnf r0)) hne_e,
                  Mk.meet_top_right, Mk.meet_top_right]
              exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf r0))
                (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf r0))) (Mk.invP_ne_self_of_nonFixed _ (hnf r0)).symm
            · intro x hdisj; rw [hev_g, blockVal_eq_neut_of_disjoint g x r0 hdisj]
              have hu : embed x (g.repCoord r0) = .neut := by simp [embed, hdisj _ (g.repCoord_inB_false r0), embedAtom]
              rw [hu]; simp only [Mk.invP]
              rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
              · rw [(eval_neutVal x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (hall w hw))]; rfl
              · rw [(eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩]; rfl
            · intro x hns hnd; rw [hev_g]
              rcases eval_blockVal_cases g x r0 with ⟨hcls, hbv⟩ | hbot
              · have hxr_nf : Mk.isNonFixed (embed x (g.repCoord r0)) := by
                  cases hxr : x (g.repCoord r0) with
                  | some _ => simp [embed, hxr, embedAtom, Mk.isNonFixed]
                  | none =>
                      exfalso; apply hnd; intro j hj
                      have hjb : g.inBlock r0 j = true := by
                        cases hrj : g.rep j with
                        | none => unfold Cell.inB at hj; rw [hrj] at hj; cases hj
                        | some ob => have hlt := g.orbit_lt_blocks j ob.1 ob.2 hrj; simp [Cell.inBlock, hrj, r0]; omega
                      have heq := hcls j (List.mem_filter.mpr ⟨List.mem_finRange j, hjb⟩)
                      rw [embed, hxr, embedAtom] at heq; exact (normVal_eq_neut_iff g x j).mp heq
                have he_bot : neutVal x v0 vs = .bot := by
                  rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
                  · exfalso; apply hns; apply (sameCell_iff_normVal g x).mpr
                    refine ⟨fun v hv => Option.isNone_iff_eq_none.mp (hall v ((hnl_iff v).mp hv)),
                            fun r => by rw [hr_all r]; exact hcls, fun r => by rw [hr_all r]; exact hxr_nf,
                            fun r1 r2 hne => absurd ((hr_all r1).trans (hr_all r2).symm) hne⟩
                  · exact (eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩
                rw [hbv, he_bot, Mk.join_bot_left, Mk.join_bot_left,
                    Mk.meet_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed hxr_nf)
                      (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hxr_nf)) (Mk.invP_ne_self_of_nonFixed _ hxr_nf).symm,
                    Mk.meet_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hxr_nf))
                      (Mk.isCarrierAtom_of_nonFixed hxr_nf) (Mk.invP_ne_self_of_nonFixed _ hxr_nf),
                    Mk.join_self]
              · rw [hbot]; simp [Mk.invP, Mk.meet_bot_left, Mk.join_self]
          · rw [dagDepth_compileDag]; simp only [outR, wRefDepth]
            let D := ceilLog2 (gs.length + 1)
            have hE_le : wRefDepth resE'.1 resE'.2 ≤ D :=
              Nat.le_trans hE'_dep (ceilLog2_mono (by omega))
            have hN_le : wRefDepth resE'.1 resN.2 ≤ D := by
              rw [hsufE', wRefDepth_append_left resN.1 sufE' hN_rwf]
              exact Nat.le_trans hN_dep (ceilLog2_mono (by omega))
            have hZ_le : wRefDepth resE'.1 resZ.2 ≤ D := by
              rw [hsufE', wRefDepth_append_left resN.1 sufE' (WRef.wf_mono hleZN hZ_rwf),
                  hsufN, wRefDepth_append_left resZ.1 sufN hZ_rwf]
              exact Nat.le_trans hZ_dep (ceilLog2_mono (by omega))
            have htail_dep := wGateDepth_append_tail_of_refs resE'.1 tail hwf D
              (fun t ht => by
                rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by simp [tail] at ht; omega) with rfl | rfl | rfl | rfl | rfl <;>
                simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ]
                · exact ⟨(fun m f heq _ => by have h1 : wRefDepth resE'.1 resE'.2 = wGateDepth resE'.1 m := (by rw [heq]; rfl); rw [← h1]; exact hE_le),
                         (fun _ _ h => by dsimp only [u0] at h; cases h)⟩
                · exact ⟨(fun m f heq _ => by have h1 : wRefDepth resE'.1 resE'.2 = wGateDepth resE'.1 m := (by rw [heq]; rfl); rw [← h1]; exact hE_le),
                         (fun _ _ h => by dsimp only [pu0] at h; cases h)⟩
                · exact ⟨(fun m f heq _ => by have h1 : wRefDepth resE'.1 resZ.2 = wGateDepth resE'.1 m := (by rw [heq]; rfl); rw [← h1]; exact hZ_le),
                         (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega)⟩
                · exact ⟨(fun m f heq _ => by have h1 : wRefDepth resE'.1 resN.2 = wGateDepth resE'.1 m := (by rw [heq]; rfl); rw [← h1]; exact hN_le),
                         (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega)⟩
                · exact ⟨(fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega),
                         (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega)⟩) 4 (by simp [tail])
            change wGateDepth (resE'.1 ++ tail) (resE'.1.length + 4) ≤ D + 14
            omega

private theorem theorem_H_leafP_b2_h0 {k n : Nat} (g : Cell k n) (hb2 : g.blocks = 2) (hh0 : g.hLen = 0) :
    ∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size = exactLeafPDagSize g ∧
      dagDepth d ≤ ceilLog2 (d.size + 1) + 14 := by
  have heq_sz : exactLeafPDagSize g = exactLeafPB2H0Size g := by
    unfold exactLeafPDagSize exactLeafPB2H0Size; simp [hb2, hh0]
  rw [heq_sz]
  by_cases hm2 : g.mLen = 2
  · obtain ⟨d, hd, hlp, hsz⟩ := theorem_J_upper_b2_h0 g hb2 hh0
    have h13 : d.size = 13 := by rw [hsz]; unfold exactLeafPB2H0Size; simp [hm2]
    refine ⟨d, hd, hlp, hsz, ?_⟩
    have hle := dagDepth_le_size d
    omega
  · -- `m ≥ 3`: balanced J1 preprocessing + 13-gate J1 core (`depth ≤ ceilLog2 (2m + 9) + 13 ≤ +14`).
    let r0 : Fin g.blocks := ⟨0, by omega⟩
    let r1 : Fin g.blocks := ⟨1, by omega⟩
    have hne01 : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
    have hfr : List.finRange g.blocks = [r0, r1] := by
      refine List.ext_getElem (by simp [hb2]) fun j h1 h2 => ?_
      cases j with
      | zero => exact Fin.ext (by simp [r0])
      | succ j' =>
          have hj' : j' = 0 := by simp at h2; omega
          subst hj'; exact Fin.ext (by simp [r1])
    have hm_eq : g.mLen = g.blockSize r0 + g.blockSize r1 := by rw [← g.sum_blockSize, hfr]; simp [sumNat]
    have hbx0 := g.blockSize_pos r0; have hbx1 := g.blockSize_pos r1
    let rX : Fin g.blocks := if 2 ≤ g.blockSize r0 then r0 else r1
    let rY : Fin g.blocks := if 2 ≤ g.blockSize r0 then r1 else r0
    have hXY_ne : rX ≠ rY := by by_cases h : 2 ≤ g.blockSize r0 <;> simp [rX, rY, h, hne01, hne01.symm]
    have hXY_all : ∀ r : Fin g.blocks, r = rX ∨ r = rY := fun r => by
      have h01 : r = r0 ∨ r = r1 := by have := r.isLt; by_cases h : r.val = 0; exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext (by dsimp [r1]; omega))
      by_cases h : 2 ≤ g.blockSize r0 <;> simp only [rX, rY, h, ite_true, ite_false]
      · exact h01
      · rcases h01 with h1 | h2; exact Or.inr h1; exact Or.inl h2
    have hge2X : 2 ≤ g.blockSize rX := by
      dsimp only [rX]; by_cases h : 2 ≤ g.blockSize r0; simp [h]; simp only [h, ite_false]; omega
    have hm_XY : g.mLen = g.blockSize rX + g.blockSize rY := by
      by_cases h : 2 ≤ g.blockSize r0 <;> simp only [rX, rY, h, ite_true, ite_false] <;> omega
    cases hblX : g.blockList rX with
    | nil => exact absurd hblX (g.blockList_ne_nil rX)
    | cons vA tlX =>
        cases tlX with
        | nil => exfalso; unfold Cell.blockSize at hge2X; rw [hblX] at hge2X; simp at hge2X
        | cons vB restX =>
            have hcX_eq : g.blockSize rX = restX.length + 2 := by unfold Cell.blockSize; rw [hblX]; simp
            let refL : WRef n := (.inl vA, g.coordSign vA)
            let pR := pushMeetWKraft ([] : List (WGate n)) ((.inl vB, g.coordSign vB), 0) (restX.map (fun v => ((.inl v, g.coordSign v), 0)))
            obtain ⟨⟨sufR, hsufR, hlenR⟩, hR_wf, hR_rwf, hR_dep, hR_ev⟩ := pushMeetWKraft_spec ([] : List (WGate n))
              ((.inl vB, g.coordSign vB), 0) (restX.map (fun v => ((.inl v, g.coordSign v), 0))) wfWList_nil
              ⟨trivial, Nat.le_refl 0⟩ (fun p hp => by rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact ⟨trivial, Nat.le_refl 0⟩)
            have ⟨hR_lp, hR_rlp⟩ := (pushMeetWKraft_lp_and_no_join ([] : List (WGate n)) ((.inl vB, g.coordSign vB), 0)
              (restX.map (fun v => ((.inl v, g.coordSign v), 0))) wfWList_nil ⟨trivial, Nat.le_refl 0⟩
              (fun p hp => by rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact ⟨trivial, Nat.le_refl 0⟩)).1
              lpWList_nil trivial (fun p hp => by rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; trivial)
            obtain ⟨⟨sufN, hsufN, hlenN⟩, hN_wf, hN_rwf, hN_dep, hN_ev⟩ := pushBlockConjKraft_spec g true rX pR.1 hR_wf
            have ⟨hN_lp, hN_rlp⟩ := (pushBlockConjKraft_lp_and_no_join g true rX pR.1 hR_wf).1 hR_lp
            let pN := pushBlockConjKraft g true rX pR.1
            obtain ⟨⟨sufY, hsufY, hlenY⟩, hY_wf, hY_rwf, hY_dep, hY_ev⟩ := pushBlockConjKraft_spec g false rY pN.1 hN_wf
            have ⟨hY_lp, hY_rlp⟩ := (pushBlockConjKraft_lp_and_no_join g false rY pN.1 hN_wf).1 hN_lp
            let pY := pushBlockConjKraft g false rY pN.1
            obtain ⟨⟨sufPY, hsufPY, hlenPY⟩, hPY_wf, hPY_rwf, hPY_dep, hPY_ev⟩ := pushBlockConjKraft_spec g true rY pY.1 hY_wf
            have ⟨hPY_lp, hPY_rlp⟩ := (pushBlockConjKraft_lp_and_no_join g true rY pY.1 hY_wf).1 hY_lp
            let pPY := pushBlockConjKraft g true rY pY.1
            have hleRN : pR.1.length ≤ pN.1.length := by rw [hsufN, List.length_append]; exact Nat.le_add_right _ _
            have hleNY : pN.1.length ≤ pY.1.length := by rw [hsufY, List.length_append]; exact Nat.le_add_right _ _
            have hleYP : pY.1.length ≤ pPY.1.length := by rw [hsufPY, List.length_append]; exact Nat.le_add_right _ _
            have hR_wfP : pR.2.wf pPY.1.length := WRef.wf_mono (Nat.le_trans hleRN (Nat.le_trans hleNY hleYP)) hR_rwf
            have hN_wfP : pN.2.wf pPY.1.length := WRef.wf_mono (Nat.le_trans hleNY hleYP) hN_rwf
            have hY_wfP : pY.2.wf pPY.1.length := WRef.wf_mono hleYP hY_rwf
            let k0 := pPY.1.length
            let uX : WRef n := (.inl (g.repCoord rX), false)
            let puX : WRef n := (.inl (g.repCoord rX), true)
            let uY : WRef n := (.inl (g.repCoord rY), false)
            let puY : WRef n := (.inl (g.repCoord rY), true)
            let tail : List (WGate n) := [
              ⟨true, refL, pN.2⟩,
              ⟨false, pPY.2, (.inr (k0 + 0), false)⟩,
              ⟨true, pY.2, (.inr (k0 + 1), false)⟩,
              ⟨false, pN.2, (.inr (k0 + 2), false)⟩,
              ⟨true, pR.2, (.inr (k0 + 3), false)⟩,
              ⟨true, pY.2, (.inr (k0 + 3), false)⟩,
              ⟨true, refL, (.inr (k0 + 1), false)⟩,
              ⟨true, uX, uY⟩,
              ⟨true, puX, puY⟩,
              ⟨false, (.inr (k0 + 4), false), (.inr (k0 + 5), false)⟩,
              ⟨false, (.inr (k0 + 9), false), (.inr (k0 + 6), false)⟩,
              ⟨false, (.inr (k0 + 10), false), (.inr (k0 + 7), false)⟩,
              ⟨false, (.inr (k0 + 11), false), (.inr (k0 + 8), false)⟩
            ]
            let gs := pPY.1 ++ tail
            have hwf : wfWList gs := by
              intro idx hidx
              by_cases hlt : idx < k0
              · simp only [gs, List.getElem_append_left hlt]; exact hPY_wf idx hlt
              · have hoff : idx - k0 < 13 := by simp only [gs, tail, List.length_append, List.length_cons, List.length_nil] at hidx; omega
                rw [show gs[idx]'hidx = tail[idx - k0]'hoff from by dsimp only [gs]; rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]]
                have hge : k0 ≤ idx := Nat.le_of_not_lt hlt
                generalize h : idx - k0 = off at hoff ⊢
                match off with
                | 0 => exact ⟨trivial, WRef.wf_mono hge hN_wfP⟩
                | 1 => exact ⟨WRef.wf_mono hge hPY_rwf, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
                | 2 => exact ⟨WRef.wf_mono hge hY_wfP, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
                | 3 => exact ⟨WRef.wf_mono hge hN_wfP, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
                | 4 => exact ⟨WRef.wf_mono hge hR_wfP, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
                | 5 => exact ⟨WRef.wf_mono hge hY_wfP, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
                | 6 => exact ⟨trivial, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
                | 7 => exact ⟨trivial, trivial⟩
                | 8 => exact ⟨trivial, trivial⟩
                | 9 => exact ⟨by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
                | 10 => exact ⟨by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
                | 11 => exact ⟨by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
                | 12 => exact ⟨by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
                | _ + 13 => exfalso; omega
            have hlp : lpWList gs := by
              intro idx hidx
              by_cases hlt : idx < k0
              · simp only [gs, List.getElem_append_left hlt]; exact hPY_lp idx hlt
              · have hoff : idx - k0 < 13 := by simp only [gs, tail, List.length_append, List.length_cons, List.length_nil] at hidx; omega
                rw [show gs[idx]'hidx = tail[idx - k0]'hoff from by dsimp only [gs]; rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]]
                revert hoff; generalize idx - k0 = off; intro hoff
                match off with
                | 0 => exact ⟨trivial, hN_rlp⟩
                | 1 => exact ⟨hPY_rlp, rfl⟩
                | 2 => exact ⟨hY_rlp, rfl⟩
                | 3 => exact ⟨hN_rlp, rfl⟩
                | 4 => exact ⟨hR_rlp, rfl⟩
                | 5 => exact ⟨hY_rlp, rfl⟩
                | 6 => exact ⟨trivial, rfl⟩
                | 7 => exact ⟨trivial, trivial⟩
                | 8 => exact ⟨trivial, trivial⟩
                | 9 | 10 | 11 | 12 => exact ⟨rfl, rfl⟩
                | _ + 13 => exfalso; omega
            let outR : WRef n := (.inr (k0 + 12), false)
            have houtR : outR.wf gs.length := by simp [outR, WRef.wf, gs, tail, k0]
            have hlen_gs : gs.length = exactLeafPB2H0Size g := by
              unfold exactLeafPB2H0Size; simp only [hm2, ite_false]
              dsimp only [gs, tail, k0, pPY, pY, pN, pR]
              rw [List.length_append, hsufPY, List.length_append, hlenPY, hsufY, List.length_append, hlenY,
                  hsufN, List.length_append, hlenN, hsufR, List.nil_append, hlenR, List.length_map]
              have := g.blockSize_pos rY; simp; omega
            have hR_val : ∀ x : Word k n, evalWRef (embed x) pR.1 pR.2 = meetList (normVal g x vB) (restX.map (normVal g x)) := fun x => by
              dsimp only [pR]; rw [hR_ev k (embed x), List.map_map]; rfl
            have hLR_meet : ∀ x : Word k n, Mk.meet (normVal g x vA) (evalWRef (embed x) pR.1 pR.2) = blockVal g x rX := fun x => by
              rw [hR_val x]; unfold blockVal; rw [hblX]; simp only [List.map_cons, meetList]
              have hassoc : ∀ (a b : Mk k) (ls : List (Mk k)), Mk.meet a (meetList b ls) = meetList (Mk.meet a b) ls := fun a b ls => by
                induction ls generalizing a b with | nil => rfl | cons c cs ih => simp only [meetList, ih, Mk.meet_assoc]
              exact hassoc (normVal g x vA) (normVal g x vB) (restX.map (normVal g x))
            have hLR_cons : ∀ x : Word k n, (∀ j ∈ g.blockList rX, normVal g x j = embed x (g.repCoord rX)) →
                normVal g x vA = embed x (g.repCoord rX) ∧ evalWRef (embed x) pR.1 pR.2 = embed x (g.repCoord rX) := fun x hcls => by
              refine ⟨hcls vA (by rw [hblX]; exact List.Mem.head _), ?_⟩
              rw [hR_val x]
              exact meetList_eq_const (embed x (g.repCoord rX)) (normVal g x vB) (restX.map (normVal g x))
                (hcls vB (by rw [hblX]; exact List.Mem.tail _ (List.Mem.head _)))
                (fun v hv => by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact hcls u (by rw [hblX]; exact List.Mem.tail _ (List.Mem.tail _ hu)))
            refine ⟨compileDag gs hwf outR houtR, ?_, compileDag_isLeafP gs hwf hlp outR houtR rfl, hlen_gs, ?_⟩
            · have hev : ∀ x : Word k n,
                  let vL := normVal g x vA
                  let vR := evalWRef (embed x) pR.1 pR.2
                  let vN := Mk.invP (blockVal g x rX)
                  let vY := blockVal g x rY
                  let vPY := Mk.invP vY
                  let vU := Mk.join vL vN
                  let vQ := Mk.meet vPY vU
                  let vV := Mk.join vY vQ
                  let vS := Mk.meet vN vV
                  let vA' := Mk.join vR vS
                  let vB' := Mk.join vY vS
                  let vC' := Mk.join vL vQ
                  let vJ1 := Mk.join (embed x (g.repCoord rX)) (embed x (g.repCoord rY))
                  let vJ2 := Mk.join (Mk.invP (embed x (g.repCoord rX))) (Mk.invP (embed x (g.repCoord rY)))
                  evalDag (embed x) (compileDag gs hwf outR houtR) =
                    Mk.meet (Mk.meet (Mk.meet (Mk.meet vA' vB') vC') vJ1) vJ2 := fun x => by
                have hR_ev' : evalWRef (embed x) gs pR.2 = evalWRef (embed x) pR.1 pR.2 := by
                  rw [show gs = pPY.1 ++ tail from rfl, evalWRef_append_left (embed x) pPY.1 tail hR_wfP,
                      hsufPY, evalWRef_append_left (embed x) pY.1 sufPY (WRef.wf_mono (Nat.le_trans hleRN hleNY) hR_rwf),
                      hsufY, evalWRef_append_left (embed x) pN.1 sufY (WRef.wf_mono hleRN hR_rwf),
                      hsufN, evalWRef_append_left (embed x) pR.1 sufN hR_rwf]
                have hN_ev' : evalWRef (embed x) gs pN.2 = Mk.invP (blockVal g x rX) := by
                  rw [show gs = pPY.1 ++ tail from rfl, evalWRef_append_left (embed x) pPY.1 tail hN_wfP,
                      hsufPY, evalWRef_append_left (embed x) pY.1 sufPY (WRef.wf_mono hleNY hN_rwf),
                      hsufY, evalWRef_append_left (embed x) pN.1 sufY hN_rwf, hN_ev x]; rfl
                have hY_ev' : evalWRef (embed x) gs pY.2 = blockVal g x rY := by
                  rw [show gs = pPY.1 ++ tail from rfl, evalWRef_append_left (embed x) pPY.1 tail hY_wfP,
                      hsufPY, evalWRef_append_left (embed x) pY.1 sufPY hY_rwf, hY_ev x]; rfl
                have hPY_ev' : evalWRef (embed x) gs pPY.2 = Mk.invP (blockVal g x rY) := by
                  rw [show gs = pPY.1 ++ tail from rfl, evalWRef_append_left (embed x) pPY.1 tail hPY_rwf, hPY_ev x]; rfl
                have hstep : ∀ t (ht : t < 13), evalWList (embed x) gs (k0 + t) =
                    let gt := tail[t]'ht
                    if gt.isJoin then Mk.join (evalWRef (embed x) gs gt.l) (evalWRef (embed x) gs gt.r)
                    else Mk.meet (evalWRef (embed x) gs gt.l) (evalWRef (embed x) gs gt.r) := fun t ht => by
                  have hj : k0 + t < gs.length := by simp [gs, tail, k0]; omega
                  have h1 := eval_compileDag_gate (embed x) gs hwf outR houtR (k0 + t) hj
                  rw [← h1, evalDagGate_eq (embed x) (compileDag gs hwf outR houtR) ⟨k0 + t, hj⟩]
                  have hget : gs[k0 + t]'hj = tail[t]'ht := by
                    dsimp only [gs]; rw [List.getElem_append_right (Nat.le_add_right _ _)]; congr 1; omega
                  have href : ∀ (r : WRef n) (hr : r.wf (k0 + t)),
                      evalDagRef (embed x) (compileDag gs hwf outR houtR) (Nat.le_of_lt hj) (r.toDagRef hr) = evalWRef (embed x) gs r := by
                    intro r hr; rcases r with ⟨_ | m, f⟩; rfl
                    simp only [WRef.toDagRef, evalDagRef, evalWRef]
                    rw [eval_compileDag_gate (embed x) gs hwf outR houtR m (Nat.lt_trans hr hj)]
                  change (if (gs[k0 + t]'hj).isJoin then
                    Mk.join (evalDagRef (embed x) _ (Nat.le_of_lt hj) ((gs[k0 + t]'hj).l.toDagRef (hwf (k0 + t) hj).1))
                            (evalDagRef (embed x) _ (Nat.le_of_lt hj) ((gs[k0 + t]'hj).r.toDagRef (hwf (k0 + t) hj).2))
                  else
                    Mk.meet (evalDagRef (embed x) _ (Nat.le_of_lt hj) ((gs[k0 + t]'hj).l.toDagRef (hwf (k0 + t) hj).1))
                            (evalDagRef (embed x) _ (Nat.le_of_lt hj) ((gs[k0 + t]'hj).r.toDagRef (hwf (k0 + t) hj).2))) = _
                  rw [href _ (hwf (k0 + t) hj).1, href _ (hwf (k0 + t) hj).2, hget]
                have h0 := hstep 0 (by omega); have h1 := hstep 1 (by omega); have h2 := hstep 2 (by omega)
                have h3 := hstep 3 (by omega); have h4 := hstep 4 (by omega); have h5 := hstep 5 (by omega)
                have h6 := hstep 6 (by omega); have h7 := hstep 7 (by omega); have h8 := hstep 8 (by omega)
                have h9 := hstep 9 (by omega); have h10 := hstep 10 (by omega); have h11 := hstep 11 (by omega)
                have h12 := hstep 12 (by omega)
                rw [eval_compileDag]; simp only [outR, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
                simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ite_true, ite_false,
                  Bool.false_eq_true, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
                rw [hN_ev'] at h0 h3; rw [hPY_ev'] at h1; rw [hY_ev'] at h2 h5; rw [hR_ev'] at h4
                simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, ite_true, uX, puX, uY, puY] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
                rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; rfl
              apply isExactGuardDag_of_cases
              · intro x hsc; rw [hev x]
                have ⟨_, hcls, hnf, hdiff⟩ := (sameCell_iff_normVal g x).mp hsc
                have ⟨hL_eq, hR_eq⟩ := hLR_cons x (fun j hj => hcls rX j hj)
                rw [hL_eq, hR_eq, blockVal_eq_of_sameCell g x rX hsc, blockVal_eq_of_sameCell g x rY hsc]
                cases hx : x (g.repCoord rX) with
                | none => have := hnf rX; simp [embed, hx, embedAtom, Mk.isNonFixed] at this
                | some obx =>
                    cases hy : x (g.repCoord rY) with
                    | none => have := hnf rY; simp [embed, hy, embedAtom, Mk.isNonFixed] at this
                    | some oby =>
                        rcases obx with ⟨ox, sx⟩; rcases oby with ⟨oy, sy⟩
                        have hne_o : ox ≠ oy := hdiff rX rY hXY_ne ox sx oy sy (by simp [embed, hx, embedAtom]) (by simp [embed, hy, embedAtom])
                        simp only [embed, hx, hy, embedAtom, Mk.invP]
                        have hxx : Mk.atom ox sx ≠ .atom ox (!sx) := by intro h; injection h with _ hs; cases sx <;> cases hs
                        have hyy : Mk.atom oy sy ≠ .atom oy (!sy) := by intro h; injection h with _ hs; cases sy <;> cases hs
                        have hxy1 : Mk.atom ox sx ≠ .atom oy sy := by intro h; injection h with ho _; exact hne_o ho
                        have hxy2 : Mk.atom ox (!sx) ≠ .atom oy (!sy) := by intro h; injection h with ho _; exact hne_o ho
                        have hxy3 : Mk.atom oy sy ≠ .atom ox (!sx) := by intro h; injection h with ho _; exact hne_o.symm ho
                        have hxy4 : Mk.atom ox sx ≠ .atom oy (!sy) := by intro h; injection h with ho _; exact hne_o ho
                        rw [Mk.join_ne_atoms (.atom ox sx) (.atom ox (!sx)) trivial trivial hxx, Mk.meet_top_right,
                            Mk.join_ne_atoms (.atom oy sy) (.atom oy (!sy)) trivial trivial hyy, Mk.meet_top_right,
                            Mk.join_ne_atoms (.atom ox sx) (.atom ox (!sx)) trivial trivial hxx,
                            Mk.join_ne_atoms (.atom oy sy) (.atom ox (!sx)) trivial trivial hxy3,
                            Mk.join_ne_atoms (.atom ox sx) (.atom oy (!sy)) trivial trivial hxy4,
                            Mk.join_ne_atoms (.atom ox sx) (.atom oy sy) trivial trivial hxy1,
                            Mk.join_ne_atoms (.atom ox (!sx)) (.atom oy (!sy)) trivial trivial hxy2]
                        simp [Mk.meet_self]
              · intro x hdis; rw [hev x]
                have ⟨hL_eq, hR_eq⟩ := hLR_cons x (fun j hj => by
                  have hnb := g.inBlock_inB_false (List.mem_filter.mp hj).2
                  have hxn := hdis j hnb; have hxr := hdis (g.repCoord rX) (g.repCoord_inB_false rX)
                  simp [normVal, embed, hxn, hxr, embedAtom, Mk.invPBool_neut])
                rw [hL_eq, hR_eq, blockVal_eq_neut_of_disjoint g x rX hdis, blockVal_eq_neut_of_disjoint g x rY hdis]
                simp only [embed, hdis (g.repCoord rX) (g.repCoord_inB_false rX), hdis (g.repCoord rY) (g.repCoord_inB_false rY),
                    embedAtom, Mk.invP, Mk.join_self, Mk.meet_self]
              · intro x hns hnd; rw [hev x]
                rcases classify_word_blocks g x hnd with ⟨r_bad, hbot⟩ | ⟨hall_ok, hcases⟩
                · rcases hXY_all r_bad with rfl | rfl
                  · rw [hbot]; simp only [Mk.invP, Mk.meet_bot_left, Mk.join_bot_right]
                    have habs : ∀ a b : Mk k, Mk.join a (Mk.meet b a) = a := fun a b => by
                      cases a with
                      | bot => cases b <;> rfl
                      | top => cases b <;> rfl
                      | neut => cases b <;> rfl
                      | atom o1 s1 =>
                          cases b with
                          | bot => rfl
                          | top => exact Mk.join_self _
                          | neut => rfl
                          | atom o2 s2 =>
                              by_cases h : (Mk.atom o2 s2 : Mk k) = .atom o1 s1
                              · rw [h, Mk.meet_self, Mk.join_self]
                              · rw [Mk.meet_ne_atoms (.atom o2 s2) (.atom o1 s1) trivial trivial h, Mk.join_bot_right]
                    rw [habs]
                    have hLR : Mk.meet (normVal g x vA) (evalWRef (embed x) pR.1 pR.2) = .bot := (hLR_meet x).trans hbot
                    calc Mk.meet (Mk.meet (Mk.meet (Mk.meet (evalWRef (embed x) pR.1 pR.2) (blockVal g x rY))
                            (normVal g x vA)) _) _
                        = Mk.meet (Mk.meet (Mk.meet (Mk.meet (normVal g x vA) (evalWRef (embed x) pR.1 pR.2))
                            (blockVal g x rY)) _) _ := by
                          congr 2; rw [Mk.meet_assoc, Mk.meet_comm (blockVal g x rY), ← Mk.meet_assoc,
                              Mk.meet_comm (evalWRef (embed x) pR.1 pR.2) (normVal g x vA)]
                      _ = .bot := by rw [hLR, Mk.meet_bot_left, Mk.meet_bot_left, Mk.meet_bot_left]
                  · rw [hbot]; simp only [Mk.invP, Mk.meet_bot_left, Mk.join_bot_right, Mk.meet_bot_right]
                · have ⟨hL_eq, hR_eq⟩ := hLR_cons x (hall_ok rX).1
                  rw [hL_eq, hR_eq, (hall_ok rX).2, (hall_ok rY).2]
                  rcases hcases with
                    ⟨r1', r2', hne', o, s1, s2, h1, h2⟩ | ⟨hdiff, ⟨r_occ, hocc⟩, ⟨r_mis, hmis⟩ | hall_occ⟩
                  · have hxy_o : ∃ (o' : Fin k) (sx sy : Bool),
                        x (g.repCoord rX) = some (o', sx) ∧ x (g.repCoord rY) = some (o', sy) := by
                      rcases hXY_all r1' with rfl | rfl <;> rcases hXY_all r2' with rfl | rfl
                      · exact absurd rfl hne'
                      · exact ⟨o, s1, s2, h1, h2⟩
                      · exact ⟨o, s2, s1, h2, h1⟩
                      · exact absurd rfl hne'
                    obtain ⟨o', sx, sy, hx, hy⟩ := hxy_o
                    simp only [embed, hx, hy, embedAtom, Mk.invP]
                    by_cases hs : sx = sy
                    · subst hs; rw [Mk.join_self, Mk.join_self]
                      have hne : Mk.atom o' sx ≠ .atom o' (!sx) := by intro h; injection h with _ hs'; cases sx <;> cases hs'
                      rw [Mk.meet_assoc, Mk.meet_ne_atoms (.atom o' sx) (.atom o' (!sx)) trivial trivial hne, Mk.meet_bot_right]
                    · have hsy : sy = !sx := by cases sx <;> cases sy <;> first | rfl | exact absurd rfl hs
                      subst hsy; simp only [Bool.not_not]
                      have hne : Mk.atom o' sx ≠ .atom o' (!sx) := by intro h; injection h with _ hs'; cases sx <;> cases hs'
                      simp only [Mk.join_ne_atoms (.atom o' sx) (.atom o' (!sx)) trivial trivial hne,
                          Mk.join_ne_atoms (.atom o' (!sx)) (.atom o' sx) trivial trivial hne.symm,
                          Mk.meet_top_right, Mk.meet_top_left, Mk.join_self,
                          Mk.meet_ne_atoms (.atom o' (!sx)) (.atom o' sx) trivial trivial hne.symm]
                  · have hmiss : (x (g.repCoord rX) = none ∧ x (g.repCoord rY) ≠ none) ∨
                                 (x (g.repCoord rX) ≠ none ∧ x (g.repCoord rY) = none) := by
                      rcases hXY_all r_mis with rfl | rfl
                      · rcases hXY_all r_occ with rfl | rfl; exact absurd hmis hocc; exact Or.inl ⟨hmis, hocc⟩
                      · rcases hXY_all r_occ with rfl | rfl; exact Or.inr ⟨hocc, hmis⟩; exact absurd hmis hocc
                    rcases hmiss with ⟨hx, hy⟩ | ⟨hx, hy⟩
                    · cases hyv : x (g.repCoord rY) with
                      | none => exact absurd hyv hy
                      | some ob =>
                          simp only [embed, hx, hyv, embedAtom, Mk.invP]
                          rw [Mk.join_self, Mk.meet_ne_atoms (.atom ob.1 (!ob.2)) .neut trivial trivial (fun h => nomatch h),
                              Mk.join_bot_right, Mk.meet_ne_atoms .neut (.atom ob.1 ob.2) trivial trivial (fun h => nomatch h),
                              Mk.join_bot_right, Mk.join_bot_right,
                              Mk.meet_ne_atoms .neut (.atom ob.1 ob.2) trivial trivial (fun h => nomatch h),
                              Mk.meet_bot_left, Mk.meet_bot_left, Mk.meet_bot_left]
                    · cases hxv : x (g.repCoord rX) with
                      | none => exact absurd hxv hx
                      | some ob =>
                          simp only [embed, hxv, hy, embedAtom, Mk.invP]
                          have hne : Mk.atom ob.1 ob.2 ≠ .atom ob.1 (!ob.2) := by intro h; injection h with _ hs; revert hs; cases ob.2 <;> decide
                          rw [Mk.join_ne_atoms (.atom ob.1 ob.2) (.atom ob.1 (!ob.2)) trivial trivial hne, Mk.meet_top_right, Mk.join_self,
                              Mk.meet_ne_atoms (.atom ob.1 (!ob.2)) .neut trivial trivial (fun h => nomatch h),
                              Mk.join_bot_right, Mk.join_bot_right,
                              Mk.meet_ne_atoms (.atom ob.1 ob.2) .neut trivial trivial (fun h => nomatch h),
                              Mk.meet_bot_left, Mk.meet_bot_left, Mk.meet_bot_left]
                  · exfalso; apply hns
                    exact sameCell_of_consistent_blocks g x (fun r => (hall_ok r).1) hdiff hall_occ
                      (fun v hv => by rw [g.inB_false_of_hLen_zero hh0 v] at hv; cases hv)
            · rw [dagDepth_compileDag]; simp only [outR, wRefDepth]
              let D := ceilLog2 (gs.length + 1)
              have hPY_le : wRefDepth pPY.1 pPY.2 ≤ D := Nat.le_trans hPY_dep (ceilLog2_mono (by rw [hlen_gs]; unfold exactLeafPB2H0Size; simp only [hm2, ite_false]; omega))
              have hY_le : wRefDepth pPY.1 pY.2 ≤ D := by
                rw [hsufPY, wRefDepth_append_left pY.1 sufPY hY_rwf]
                exact Nat.le_trans hY_dep (ceilLog2_mono (by rw [hlen_gs]; unfold exactLeafPB2H0Size; simp only [hm2, ite_false]; omega))
              have hN_le : wRefDepth pPY.1 pN.2 ≤ D := by
                rw [hsufPY, wRefDepth_append_left pY.1 sufPY (WRef.wf_mono hleNY hN_rwf),
                    hsufY, wRefDepth_append_left pN.1 sufY hN_rwf]
                exact Nat.le_trans hN_dep (ceilLog2_mono (by rw [hlen_gs]; unfold exactLeafPB2H0Size; simp only [hm2, ite_false]; omega))
              have hR_le : wRefDepth pPY.1 pR.2 ≤ D := by
                rw [hsufPY, wRefDepth_append_left pY.1 sufPY (WRef.wf_mono (Nat.le_trans hleRN hleNY) hR_rwf),
                    hsufY, wRefDepth_append_left pN.1 sufY (WRef.wf_mono hleRN hR_rwf),
                    hsufN, wRefDepth_append_left pR.1 sufN hR_rwf]
                have hsumR : sumNat (fun p : WRef n × Nat => 2 ^ p.2) (restX.map (fun v => ((.inl v, g.coordSign v), 0))) = restX.length := by
                  have haux : ∀ l : List (Fin n), sumNat (fun p : WRef n × Nat => 2 ^ p.2) (l.map (fun v => ((.inl v, g.coordSign v), 0))) = l.length := fun l => by
                    induction l with | nil => rfl | cons _ tl ih => simp [sumNat, ih]; omega
                  exact haux _
                rw [Nat.pow_zero, hsumR] at hR_dep
                exact Nat.le_trans hR_dep (ceilLog2_mono (by rw [hlen_gs]; unfold exactLeafPB2H0Size; simp only [hm2, ite_false]; omega))
              have htail_dep := wGateDepth_append_tail_of_refs pPY.1 tail hwf D
                (fun t ht => by
                  match t with
                  | 0 => simp only [tail, List.getElem_cons_zero]; exact ⟨(fun _ _ h => by dsimp only [refL] at h; cases h), (fun m f heq _ => by have h1 : wRefDepth pPY.1 pN.2 = wGateDepth pPY.1 m := (by rw [heq]; rfl); rw [← h1]; exact hN_le)⟩
                  | 1 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m f heq _ => by have h1 : wRefDepth pPY.1 pPY.2 = wGateDepth pPY.1 m := (by rw [heq]; rfl); rw [← h1]; exact hPY_le), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega)⟩
                  | 2 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m f heq _ => by have h1 : wRefDepth pPY.1 pY.2 = wGateDepth pPY.1 m := (by rw [heq]; rfl); rw [← h1]; exact hY_le), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega)⟩
                  | 3 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m f heq _ => by have h1 : wRefDepth pPY.1 pN.2 = wGateDepth pPY.1 m := (by rw [heq]; rfl); rw [← h1]; exact hN_le), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega)⟩
                  | 4 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m f heq _ => by have h1 : wRefDepth pPY.1 pR.2 = wGateDepth pPY.1 m := (by rw [heq]; rfl); rw [← h1]; exact hR_le), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega)⟩
                  | 5 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m f heq _ => by have h1 : wRefDepth pPY.1 pY.2 = wGateDepth pPY.1 m := (by rw [heq]; rfl); rw [← h1]; exact hY_le), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega)⟩
                  | 6 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun _ _ h => by dsimp only [refL] at h; cases h), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega)⟩
                  | 7 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun _ _ h => by dsimp only [uX] at h; cases h), (fun _ _ h => by dsimp only [uY] at h; cases h)⟩
                  | 8 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun _ _ h => by dsimp only [puX] at h; cases h), (fun _ _ h => by dsimp only [puY] at h; cases h)⟩
                  | 9 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega)⟩
                  | 10 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega)⟩
                  | 11 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega)⟩
                  | 12 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [k0] at h2; omega)⟩
                  | _ + 13 => exfalso; simp [tail] at ht; omega) 12 (by simp [tail])
              change wGateDepth (pPY.1 ++ tail) (pPY.1.length + 12) ≤ D + 14
              omega

private theorem theorem_H_leafP_b2_mixed {k n : Nat} (g : Cell k n) (hb2 : g.blocks = 2) (hh1 : 1 ≤ g.hLen) :
    ∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size = exactLeafPDagSize g ∧
      dagDepth d ≤ ceilLog2 (d.size + 1) + 14 := by
  have heq_sz : exactLeafPDagSize g = 2 * g.mLen + g.hLen + 7 := by
    unfold exactLeafPDagSize; simp only [hb2, show (2 : Nat) ≠ 1 by omega, show g.hLen ≠ 0 by omega, ite_true, ite_false]
  rw [heq_sz]
  let r0 : Fin g.blocks := ⟨0, by omega⟩
  let r1 : Fin g.blocks := ⟨1, by omega⟩
  have hne01 : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
  have hr_all : ∀ r : Fin g.blocks, r = r0 ∨ r = r1 := fun r => by
    by_cases h0 : r.val = 0; exact Or.inl (Fin.ext h0); exact Or.inr (Fin.ext (by have := r.isLt; dsimp [r1]; omega))
  have hfr : List.finRange g.blocks = [r0, r1] := by
    refine List.ext_getElem (by simp [hb2]) fun j h1 h2 => ?_
    cases j with
    | zero => exact Fin.ext (by simp [r0])
    | succ j' =>
        have hj' : j' = 0 := by simp at h2; omega
        subst hj'; exact Fin.ext (by simp [r1])
  have hm_eq : g.mLen = g.blockSize r0 + g.blockSize r1 := by rw [← g.sum_blockSize, hfr]; simp [sumNat]
  have hc0_pos := g.blockSize_pos r0; have hc1_pos := g.blockSize_pos r1
  cases hnl : g.neutralList with
  | nil => exfalso; change g.neutralList.length ≥ 1 at hh1; rw [hnl] at hh1; cases hh1
  | cons v0 vs =>
      have hhh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
      have hnl_iff : ∀ v : Fin n, g.inB v = true ↔ v ∈ v0 :: vs := fun v => by
        rw [← hnl]; exact ⟨fun h => List.mem_filter.mpr ⟨List.mem_finRange v, h⟩, fun h => (List.mem_filter.mp h).2⟩
      obtain ⟨⟨sZ0, hsZ0, hlZ0⟩, hwfZ0, hrZ0, hdZ0, hevZ0⟩ := pushBlockConjKraft_spec g false r0 [] wfWList_nil
      have ⟨hlpZ0, hrlpZ0⟩ := (pushBlockConjKraft_lp_and_no_join g false r0 [] wfWList_nil).1 lpWList_nil
      let pZ0 := pushBlockConjKraft g false r0 []
      obtain ⟨⟨sN0, hsN0, hlN0⟩, hwfN0, hrN0, hdN0, hevN0⟩ := pushBlockConjKraft_spec g true r0 pZ0.1 hwfZ0
      have ⟨hlpN0, hrlpN0⟩ := (pushBlockConjKraft_lp_and_no_join g true r0 pZ0.1 hwfZ0).1 hlpZ0
      let pN0 := pushBlockConjKraft g true r0 pZ0.1
      obtain ⟨⟨sZ1, hsZ1, hlZ1⟩, hwfZ1, hrZ1, hdZ1, hevZ1⟩ := pushBlockConjKraft_spec g false r1 pN0.1 hwfN0
      have ⟨hlpZ1, hrlpZ1⟩ := (pushBlockConjKraft_lp_and_no_join g false r1 pN0.1 hwfN0).1 hlpN0
      let pZ1 := pushBlockConjKraft g false r1 pN0.1
      obtain ⟨⟨sN1, hsN1, hlN1⟩, hwfN1, hrN1, hdN1, hevN1⟩ := pushBlockConjKraft_spec g true r1 pZ1.1 hwfZ1
      have ⟨hlpN1, hrlpN1⟩ := (pushBlockConjKraft_lp_and_no_join g true r1 pZ1.1 hwfZ1).1 hlpZ1
      let pN1 := pushBlockConjKraft g true r1 pZ1.1
      obtain ⟨⟨sE, hsE, hlE⟩, hwfE, hrE, hdE, hevE⟩ := pushNeutGuardKraft_spec pN1.1 v0 vs hwfN1
      have ⟨hlpE, hrlpE⟩ := (pushNeutGuardKraft_lp_and_no_join pN1.1 v0 vs hwfN1).1 hlpN1
      let pE := pushNeutGuardKraft pN1.1 v0 vs
      have hle0 : pZ0.1.length ≤ pN0.1.length := by rw [hsN0, List.length_append]; exact Nat.le_add_right _ _
      have hle1 : pN0.1.length ≤ pZ1.1.length := by rw [hsZ1, List.length_append]; exact Nat.le_add_right _ _
      have hle2 : pZ1.1.length ≤ pN1.1.length := by rw [hsN1, List.length_append]; exact Nat.le_add_right _ _
      have hle3 : pN1.1.length ≤ pE.1.length := by rw [hsE, List.length_append]; exact Nat.le_add_right _ _
      have hz0wE : pZ0.2.wf pE.1.length := WRef.wf_mono (Nat.le_trans hle0 (Nat.le_trans hle1 (Nat.le_trans hle2 hle3))) hrZ0
      have hn0wE : pN0.2.wf pE.1.length := WRef.wf_mono (Nat.le_trans hle1 (Nat.le_trans hle2 hle3)) hrN0
      have hz1wE : pZ1.2.wf pE.1.length := WRef.wf_mono (Nat.le_trans hle2 hle3) hrZ1
      have hn1wE : pN1.2.wf pE.1.length := WRef.wf_mono hle3 hrN1
      let b0 := pE.1.length
      let u0 : WRef n := (.inl (g.repCoord r0), false)
      let u1 : WRef n := (.inl (g.repCoord r1), false)
      let pu1 : WRef n := (.inl (g.repCoord r1), true)
      let tail : List (WGate n) := [
        ⟨true, u0, u1⟩,
        ⟨true, u0, pu1⟩,
        ⟨false, (.inr b0, false), (.inr (b0 + 1), false)⟩,
        ⟨false, pN0.2, (.inr (b0 + 2), false)⟩,
        ⟨true, pE.2, (.inr (b0 + 3), false)⟩,
        ⟨false, pN1.2, (.inr (b0 + 4), false)⟩,
        ⟨true, pZ1.2, (.inr (b0 + 5), false)⟩,
        ⟨false, (.inr (b0 + 4), false), (.inr (b0 + 6), false)⟩,
        ⟨false, pZ0.2, (.inr (b0 + 7), false)⟩,
        ⟨false, pN0.2, (.inr (b0 + 7), false)⟩,
        ⟨true, (.inr (b0 + 8), false), (.inr (b0 + 9), false)⟩
      ]
      let gs := pE.1 ++ tail
      have hwf : wfWList gs := by
        intro idx hidx
        by_cases hlt : idx < b0
        · simp only [gs, List.getElem_append_left hlt]; exact hwfE idx hlt
        · have hoff : idx - b0 < 11 := by simp only [gs, tail, List.length_append, List.length_cons, List.length_nil] at hidx; omega
          rw [show gs[idx]'hidx = tail[idx - b0]'hoff from by dsimp only [gs]; rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]]
          have hge : b0 ≤ idx := Nat.le_of_not_lt hlt
          generalize h : idx - b0 = off at hoff ⊢
          match off with
          | 0 => exact ⟨trivial, trivial⟩
          | 1 => exact ⟨trivial, trivial⟩
          | 2 => exact ⟨by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
          | 3 => exact ⟨WRef.wf_mono hge hn0wE, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
          | 4 => exact ⟨WRef.wf_mono hge hrE, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
          | 5 => exact ⟨WRef.wf_mono hge hn1wE, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
          | 6 => exact ⟨WRef.wf_mono hge hz1wE, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
          | 7 => exact ⟨by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
          | 8 => exact ⟨WRef.wf_mono hge hz0wE, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
          | 9 => exact ⟨WRef.wf_mono hge hn0wE, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
          | 10 => exact ⟨by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega, by dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, WRef.wf]; omega⟩
          | _ + 11 => exfalso; omega
      have hlp : lpWList gs := by
        intro idx hidx
        by_cases hlt : idx < b0
        · simp only [gs, List.getElem_append_left hlt]; exact hlpE idx hlt
        · have hoff : idx - b0 < 11 := by simp only [gs, tail, List.length_append, List.length_cons, List.length_nil] at hidx; omega
          rw [show gs[idx]'hidx = tail[idx - b0]'hoff from by dsimp only [gs]; rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]]
          revert hoff; generalize idx - b0 = off; intro hoff
          match off with
          | 0 | 1 => exact ⟨trivial, trivial⟩
          | 2 | 7 | 10 => exact ⟨rfl, rfl⟩
          | 3 | 9 => exact ⟨hrlpN0, rfl⟩
          | 4 => exact ⟨hrlpE, rfl⟩
          | 5 => exact ⟨hrlpN1, rfl⟩
          | 6 => exact ⟨hrlpZ1, rfl⟩
          | 8 => exact ⟨hrlpZ0, rfl⟩
          | _ + 11 => exfalso; omega
      let outR : WRef n := (.inr (b0 + 10), false)
      have houtR : outR.wf gs.length := by simp [outR, WRef.wf, gs, tail, b0]
      have hlen_gs : gs.length = 2 * g.mLen + g.hLen + 7 := by
        dsimp only [gs, tail, b0, pE, pN1, pZ1, pN0, pZ0]
        rw [List.length_append, hsE, List.length_append, hlE, hsN1, List.length_append, hlN1,
            hsZ1, List.length_append, hlZ1, hsN0, List.length_append, hlN0, hsZ0, List.nil_append, hlZ0]
        simp; omega
      refine ⟨compileDag gs hwf outR houtR, ?_, compileDag_isLeafP gs hwf hlp outR houtR rfl, hlen_gs, ?_⟩
      · have hev_out : ∀ x : Word k n,
            let vZ0 := blockVal g x r0
            let vN0 := Mk.invP vZ0
            let vZ1 := blockVal g x r1
            let vN1 := Mk.invP vZ1
            let vE := neutVal x v0 vs
            let g0 := Mk.join (embed x (g.repCoord r0)) (embed x (g.repCoord r1))
            let g1 := Mk.join (embed x (g.repCoord r0)) (Mk.invP (embed x (g.repCoord r1)))
            let g2 := Mk.meet g0 g1
            let g3 := Mk.meet vN0 g2
            let g4 := Mk.join vE g3
            let g5 := Mk.meet vN1 g4
            let g6 := Mk.join vZ1 g5
            let g7 := Mk.meet g4 g6
            evalDag (embed x) (compileDag gs hwf outR houtR) =
              Mk.join (Mk.meet vZ0 g7) (Mk.meet vN0 g7) := fun x => by
          have hE' : evalWRef (embed x) gs pE.2 = neutVal x v0 vs := by
            rw [show gs = pE.1 ++ tail from rfl, evalWRef_append_left (embed x) pE.1 tail hrE]; exact hevE k x
          have hN1' : evalWRef (embed x) gs pN1.2 = Mk.invP (blockVal g x r1) := by
            rw [show gs = pE.1 ++ tail from rfl, evalWRef_append_left (embed x) pE.1 tail hn1wE,
                hsE, evalWRef_append_left (embed x) pN1.1 sE hrN1, hevN1 x]; rfl
          have hZ1' : evalWRef (embed x) gs pZ1.2 = blockVal g x r1 := by
            rw [show gs = pE.1 ++ tail from rfl, evalWRef_append_left (embed x) pE.1 tail hz1wE,
                hsE, evalWRef_append_left (embed x) pN1.1 sE (WRef.wf_mono hle2 hrZ1),
                hsN1, evalWRef_append_left (embed x) pZ1.1 sN1 hrZ1, hevZ1 x]; rfl
          have hN0' : evalWRef (embed x) gs pN0.2 = Mk.invP (blockVal g x r0) := by
            rw [show gs = pE.1 ++ tail from rfl, evalWRef_append_left (embed x) pE.1 tail hn0wE,
                hsE, evalWRef_append_left (embed x) pN1.1 sE (WRef.wf_mono (Nat.le_trans hle1 hle2) hrN0),
                hsN1, evalWRef_append_left (embed x) pZ1.1 sN1 (WRef.wf_mono hle1 hrN0),
                hsZ1, evalWRef_append_left (embed x) pN0.1 sZ1 hrN0, hevN0 x]; rfl
          have hZ0' : evalWRef (embed x) gs pZ0.2 = blockVal g x r0 := by
            rw [show gs = pE.1 ++ tail from rfl, evalWRef_append_left (embed x) pE.1 tail hz0wE,
                hsE, evalWRef_append_left (embed x) pN1.1 sE (WRef.wf_mono (Nat.le_trans hle0 (Nat.le_trans hle1 hle2)) hrZ0),
                hsN1, evalWRef_append_left (embed x) pZ1.1 sN1 (WRef.wf_mono (Nat.le_trans hle0 hle1) hrZ0),
                hsZ1, evalWRef_append_left (embed x) pN0.1 sZ1 (WRef.wf_mono hle0 hrZ0),
                hsN0, evalWRef_append_left (embed x) pZ0.1 sN0 hrZ0, hevZ0 x]; rfl
          have hstep : ∀ t (ht : t < 11), evalWList (embed x) gs (b0 + t) =
              let gt := tail[t]'ht
              if gt.isJoin then Mk.join (evalWRef (embed x) gs gt.l) (evalWRef (embed x) gs gt.r)
              else Mk.meet (evalWRef (embed x) gs gt.l) (evalWRef (embed x) gs gt.r) := fun t ht => by
            have hj : b0 + t < gs.length := by simp [gs, tail, b0]; omega
            have h1 := eval_compileDag_gate (embed x) gs hwf outR houtR (b0 + t) hj
            rw [← h1, evalDagGate_eq (embed x) (compileDag gs hwf outR houtR) ⟨b0 + t, hj⟩]
            have hget : gs[b0 + t]'hj = tail[t]'ht := by
              dsimp only [gs]; rw [List.getElem_append_right (Nat.le_add_right _ _)]; congr 1; omega
            have href : ∀ (r : WRef n) (hr : r.wf (b0 + t)),
                evalDagRef (embed x) (compileDag gs hwf outR houtR) (Nat.le_of_lt hj) (r.toDagRef hr) = evalWRef (embed x) gs r := by
              intro r hr; rcases r with ⟨_ | m, f⟩; rfl
              simp only [WRef.toDagRef, evalDagRef, evalWRef]
              rw [eval_compileDag_gate (embed x) gs hwf outR houtR m (Nat.lt_trans hr hj)]
            change (if (gs[b0 + t]'hj).isJoin then
              Mk.join (evalDagRef (embed x) _ (Nat.le_of_lt hj) ((gs[b0 + t]'hj).l.toDagRef (hwf (b0 + t) hj).1))
                      (evalDagRef (embed x) _ (Nat.le_of_lt hj) ((gs[b0 + t]'hj).r.toDagRef (hwf (b0 + t) hj).2))
            else
              Mk.meet (evalDagRef (embed x) _ (Nat.le_of_lt hj) ((gs[b0 + t]'hj).l.toDagRef (hwf (b0 + t) hj).1))
                      (evalDagRef (embed x) _ (Nat.le_of_lt hj) ((gs[b0 + t]'hj).r.toDagRef (hwf (b0 + t) hj).2))) = _
            rw [href _ (hwf (b0 + t) hj).1, href _ (hwf (b0 + t) hj).2, hget]
          have h0 := hstep 0 (by omega); have h1 := hstep 1 (by omega); have h2 := hstep 2 (by omega)
          have h3 := hstep 3 (by omega); have h4 := hstep 4 (by omega); have h5 := hstep 5 (by omega)
          have h6 := hstep 6 (by omega); have h7 := hstep 7 (by omega); have h8 := hstep 8 (by omega)
          have h9 := hstep 9 (by omega); have h10 := hstep 10 (by omega)
          rw [eval_compileDag]; simp only [outR, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
          simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ite_true, ite_false,
            Bool.false_eq_true, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
          rw [hN0'] at h3 h9; rw [hE'] at h4; rw [hN1'] at h5; rw [hZ1'] at h6; rw [hZ0'] at h8
          simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, ite_true, u0, u1, pu1] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
          rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
        apply isExactGuardDag_of_cases
        · intro x hsc; rw [hev_out x]
          have ⟨hB, _, hnf, hdiff⟩ := (sameCell_iff_normVal g x).mp hsc
          have hbv0 := blockVal_eq_of_sameCell g x r0 hsc
          have hbv1 := blockVal_eq_of_sameCell g x r1 hsc
          have hE : neutVal x v0 vs = .neut := (eval_neutVal x v0 vs).1 (fun v hv => hB v ((hnl_iff v).mpr hv))
          cases hx0 : x (g.repCoord r0) with
          | none => have := hnf r0; simp [embed, hx0, embedAtom, Mk.isNonFixed] at this
          | some ob0 =>
              cases hx1 : x (g.repCoord r1) with
              | none => have := hnf r1; simp [embed, hx1, embedAtom, Mk.isNonFixed] at this
              | some ob1 =>
                  have hne_o : ob0.1 ≠ ob1.1 := hdiff r0 r1 hne01 ob0.1 ob0.2 ob1.1 ob1.2
                    (by simp [embed, hx0, embedAtom]) (by simp [embed, hx1, embedAtom])
                  have h00 : Mk.atom ob0.1 ob0.2 ≠ .atom ob0.1 (!ob0.2) := by intro h; injection h with _ hs; revert hs; cases ob0.2 <;> decide
                  have h11 : Mk.atom ob1.1 ob1.2 ≠ .atom ob1.1 (!ob1.2) := by intro h; injection h with _ hs; revert hs; cases ob1.2 <;> decide
                  have h01a : Mk.atom ob0.1 ob0.2 ≠ .atom ob1.1 ob1.2 := by intro h; injection h with ho _; exact hne_o ho
                  have h01b : Mk.atom ob0.1 ob0.2 ≠ .atom ob1.1 (!ob1.2) := by intro h; injection h with ho _; exact hne_o ho
                  simp only [hbv0, hbv1, hE, embed, hx0, hx1, embedAtom, Mk.invP]
                  rw [Mk.join_ne_atoms (.atom ob0.1 ob0.2) (.atom ob1.1 ob1.2) trivial trivial h01a,
                      Mk.join_ne_atoms (.atom ob0.1 ob0.2) (.atom ob1.1 (!ob1.2)) trivial trivial h01b,
                      Mk.meet_self, Mk.meet_top_right,
                      Mk.join_ne_atoms .neut (.atom ob0.1 (!ob0.2)) trivial trivial (fun h => nomatch h),
                      Mk.meet_top_right, Mk.join_ne_atoms (.atom ob1.1 ob1.2) (.atom ob1.1 (!ob1.2)) trivial trivial h11,
                      Mk.meet_self, Mk.meet_top_right, Mk.meet_top_right,
                      Mk.join_ne_atoms (.atom ob0.1 ob0.2) (.atom ob0.1 (!ob0.2)) trivial trivial h00]
        · intro x hdisj; rw [hev_out x, blockVal_eq_neut_of_disjoint g x r0 hdisj, blockVal_eq_neut_of_disjoint g x r1 hdisj]
          have hu0 : embed x (g.repCoord r0) = .neut := by simp [embed, hdisj _ (g.repCoord_inB_false r0), embedAtom]
          have hu1 : embed x (g.repCoord r1) = .neut := by simp [embed, hdisj _ (g.repCoord_inB_false r1), embedAtom]
          have hE : neutVal x v0 vs = .neut ∨ neutVal x v0 vs = .bot := by
            rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
            · exact Or.inl ((eval_neutVal x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (hall w hw)))
            · exact Or.inr ((eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩)
          simp only [hu0, hu1, Mk.invP]
          rcases hE with h | h <;> simp [h, Mk.join_self, Mk.meet_self, Mk.join_bot_left]
        · intro x hns hnd; rw [hev_out x]
          rcases classify_word_blocks g x hnd with ⟨r, hbot⟩ | ⟨hall_ok, hcases⟩
          · rcases hr_all r with rfl | rfl
            · simp [hbot, Mk.invP, Mk.meet_bot_left, Mk.join_self]
            · simp [hbot, Mk.invP, Mk.meet_bot_left, Mk.join_self, Mk.meet_bot_right]
          · have hbv0 : blockVal g x r0 = embed x (g.repCoord r0) := (hall_ok r0).2
            have hbv1 : blockVal g x r1 = embed x (g.repCoord r1) := (hall_ok r1).2
            have hE_cases : neutVal x v0 vs = .neut ∨ neutVal x v0 vs = .bot := by
              rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
              · exact Or.inl ((eval_neutVal x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (hall w hw)))
              · exact Or.inr ((eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩)
            simp only [hbv0, hbv1]
            rcases hcases with ⟨ra, rb, hne_ab, o', s0, s1, ha, hb'⟩ | ⟨hdiff, ⟨r_occ, hocc⟩, ⟨r_mis, hmis⟩ | hall_occ⟩
            · have h01_eq : ∃ s0' s1', x (g.repCoord r0) = some (o', s0') ∧ x (g.repCoord r1) = some (o', s1') := by
                rcases hr_all ra with rfl | rfl <;> rcases hr_all rb with rfl | rfl
                · exact absurd rfl hne_ab
                · exact ⟨s0, s1, ha, hb'⟩
                · exact ⟨s1, s0, hb', ha⟩
                · exact absurd rfl hne_ab
              obtain ⟨s0', s1', hx0, hx1⟩ := h01_eq
              simp only [embed, hx0, hx1, embedAtom, Mk.invP]
              have h00 : Mk.atom o' s0' ≠ .atom o' (!s0') := by intro h; injection h with _ hs; revert hs; cases s0' <;> decide
              have hC : Mk.meet (Mk.join (Mk.atom o' s0') (Mk.atom o' s1')) (Mk.join (Mk.atom o' s0') (Mk.atom o' (!s1'))) = .atom o' s0' := by
                by_cases hs : s0' = s1'
                · subst hs; rw [Mk.join_self, Mk.join_ne_atoms (.atom o' s0') (.atom o' (!s0')) trivial trivial h00, Mk.meet_top_right]
                · have hs1 : s1' = !s0' := by cases s0' <;> cases s1' <;> first | rfl | exact absurd rfl hs
                  subst hs1; simp only [Bool.not_not]
                  rw [Mk.join_ne_atoms (.atom o' s0') (.atom o' (!s0')) trivial trivial h00, Mk.join_self, Mk.meet_top_left]
              rw [hC, Mk.meet_ne_atoms (.atom o' (!s0')) (.atom o' s0') trivial trivial h00.symm, Mk.join_bot_right]
              rcases hE_cases with h | h <;> rw [h]
              · rw [Mk.meet_ne_atoms (.atom o' (!s1')) .neut trivial trivial (fun h' => nomatch h'), Mk.join_bot_right,
                    Mk.meet_ne_atoms .neut (.atom o' s1') trivial trivial (fun h' => nomatch h'),
                    Mk.meet_bot_right, Mk.meet_bot_right, Mk.join_self]
              · simp [Mk.meet_bot_left, Mk.meet_bot_right, Mk.join_self]
            · have hmiss : (x (g.repCoord r0) = none ∧ x (g.repCoord r1) ≠ none) ∨
                           (x (g.repCoord r0) ≠ none ∧ x (g.repCoord r1) = none) := by
                rcases hr_all r_mis with rfl | rfl
                · rcases hr_all r_occ with rfl | rfl; exact absurd hmis hocc; exact Or.inl ⟨hmis, hocc⟩
                · rcases hr_all r_occ with rfl | rfl; exact Or.inr ⟨hocc, hmis⟩; exact absurd hmis hocc
              rcases hmiss with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
              · cases h1v : x (g.repCoord r1) with
                | none => exact absurd h1v hx1
                | some ob =>
                    rcases ob with ⟨o, s⟩
                    simp only [embed, hx0, h1v, embedAtom, Mk.invP]
                    rw [Mk.join_ne_atoms .neut (.atom o s) trivial trivial (fun h => nomatch h),
                        Mk.join_ne_atoms .neut (.atom o (!s)) trivial trivial (fun h => nomatch h),
                        Mk.meet_self, Mk.meet_top_right]
                    rcases hE_cases with h | h <;> rw [h]
                    · simp only [Mk.join_self, Mk.meet_ne_atoms (.atom o (!s)) .neut trivial trivial (fun h' => nomatch h'),
                          Mk.join_bot_right, Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun h' => nomatch h'),
                          Mk.meet_bot_right]
                    · simp only [Mk.join_bot_left, Mk.meet_ne_atoms (.atom o (!s)) .neut trivial trivial (fun h' => nomatch h'),
                          Mk.join_bot_right, Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun h' => nomatch h'),
                          Mk.meet_bot_right, Mk.join_self]
              · cases h0v : x (g.repCoord r0) with
                | none => exact absurd h0v hx0
                | some ob =>
                    rcases ob with ⟨o, s⟩
                    simp only [embed, h0v, hx1, embedAtom, Mk.invP]
                    rw [Mk.join_ne_atoms (.atom o s) .neut trivial trivial (fun h => nomatch h),
                        Mk.meet_self, Mk.meet_top_right]
                    rcases hE_cases with h | h <;> rw [h]
                    · rw [Mk.join_ne_atoms .neut (.atom o (!s)) trivial trivial (fun h' => nomatch h'),
                          Mk.meet_top_right, Mk.join_self, Mk.meet_top_left,
                          Mk.meet_ne_atoms (.atom o s) .neut trivial trivial (fun h' => nomatch h'),
                          Mk.meet_ne_atoms (.atom o (!s)) .neut trivial trivial (fun h' => nomatch h'), Mk.join_self]
                    · rw [Mk.join_bot_left,
                          Mk.meet_ne_atoms .neut (.atom o (!s)) trivial trivial (fun h' => nomatch h'),
                          Mk.join_bot_right,
                          Mk.meet_ne_atoms (.atom o (!s)) .neut trivial trivial (fun h' => nomatch h'),
                          Mk.meet_bot_right, Mk.meet_bot_right, Mk.join_self]
            · cases h0v : x (g.repCoord r0) with
              | none => exact absurd h0v (hall_occ r0)
              | some ob0 =>
                  cases h1v : x (g.repCoord r1) with
                  | none => exact absurd h1v (hall_occ r1)
                  | some ob1 =>
                      have hE_bot : neutVal x v0 vs = .bot := by
                        rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
                        · exfalso; apply hns
                          exact sameCell_of_consistent_blocks g x (fun r => (hall_ok r).1) hdiff hall_occ
                            (fun v hv => Option.isNone_iff_eq_none.mp (hall v ((hnl_iff v).mp hv)))
                        · exact (eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩
                      have hne_o : ob0.1 ≠ ob1.1 := hdiff r0 r1 hne01 ob0.1 ob0.2 ob1.1 ob1.2 h0v h1v
                      have h00 : Mk.atom ob0.1 ob0.2 ≠ .atom ob0.1 (!ob0.2) := by intro h; injection h with _ hs; revert hs; cases ob0.2 <;> decide
                      have h01a : Mk.atom ob0.1 ob0.2 ≠ .atom ob1.1 ob1.2 := by intro h; injection h with ho _; exact hne_o ho
                      have h01b : Mk.atom ob0.1 ob0.2 ≠ .atom ob1.1 (!ob1.2) := by intro h; injection h with ho _; exact hne_o ho
                      have h10a : Mk.atom ob1.1 (!ob1.2) ≠ .atom ob0.1 (!ob0.2) := by intro h; injection h with ho _; exact hne_o.symm ho
                      have h01c : Mk.atom ob0.1 (!ob0.2) ≠ .atom ob1.1 ob1.2 := by intro h; injection h with ho _; exact hne_o ho
                      simp only [embed, h0v, h1v, embedAtom, Mk.invP, hE_bot]
                      rw [Mk.join_ne_atoms (.atom ob0.1 ob0.2) (.atom ob1.1 ob1.2) trivial trivial h01a,
                          Mk.join_ne_atoms (.atom ob0.1 ob0.2) (.atom ob1.1 (!ob1.2)) trivial trivial h01b,
                          Mk.meet_self, Mk.meet_top_right, Mk.join_bot_left,
                          Mk.meet_ne_atoms (.atom ob1.1 (!ob1.2)) (.atom ob0.1 (!ob0.2)) trivial trivial h10a,
                          Mk.join_bot_right,
                          Mk.meet_ne_atoms (.atom ob0.1 (!ob0.2)) (.atom ob1.1 ob1.2) trivial trivial h01c,
                          Mk.meet_bot_right, Mk.meet_bot_right, Mk.join_self]
      · rw [dagDepth_compileDag]; simp only [outR, wRefDepth]
        let D := ceilLog2 (gs.length + 1)
        have hE_le : wRefDepth pE.1 pE.2 ≤ D := Nat.le_trans hdE (ceilLog2_mono (by omega))
        have hN1_le : wRefDepth pE.1 pN1.2 ≤ D := by
          rw [hsE, wRefDepth_append_left pN1.1 sE hrN1]; exact Nat.le_trans hdN1 (ceilLog2_mono (by omega))
        have hZ1_le : wRefDepth pE.1 pZ1.2 ≤ D := by
          rw [hsE, wRefDepth_append_left pN1.1 sE (WRef.wf_mono hle2 hrZ1),
              hsN1, wRefDepth_append_left pZ1.1 sN1 hrZ1]; exact Nat.le_trans hdZ1 (ceilLog2_mono (by omega))
        have hN0_le : wRefDepth pE.1 pN0.2 ≤ D := by
          rw [hsE, wRefDepth_append_left pN1.1 sE (WRef.wf_mono (Nat.le_trans hle1 hle2) hrN0),
              hsN1, wRefDepth_append_left pZ1.1 sN1 (WRef.wf_mono hle1 hrN0),
              hsZ1, wRefDepth_append_left pN0.1 sZ1 hrN0]; exact Nat.le_trans hdN0 (ceilLog2_mono (by omega))
        have hZ0_le : wRefDepth pE.1 pZ0.2 ≤ D := by
          rw [hsE, wRefDepth_append_left pN1.1 sE (WRef.wf_mono (Nat.le_trans hle0 (Nat.le_trans hle1 hle2)) hrZ0),
              hsN1, wRefDepth_append_left pZ1.1 sN1 (WRef.wf_mono (Nat.le_trans hle0 hle1) hrZ0),
              hsZ1, wRefDepth_append_left pN0.1 sZ1 (WRef.wf_mono hle0 hrZ0),
              hsN0, wRefDepth_append_left pZ0.1 sN0 hrZ0]; exact Nat.le_trans hdZ0 (ceilLog2_mono (by omega))
        have htail_dep := wGateDepth_append_tail_of_refs pE.1 tail hwf D
          (fun t ht => by
            match t with
            | 0 => simp only [tail, List.getElem_cons_zero]; exact ⟨(fun _ _ h => by dsimp only [u0] at h; cases h), (fun _ _ h => by dsimp only [u1] at h; cases h)⟩
            | 1 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun _ _ h => by dsimp only [u0] at h; cases h), (fun _ _ h => by dsimp only [pu1] at h; cases h)⟩
            | 2 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [b0] at h2; omega), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [b0] at h2; omega)⟩
            | 3 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m f heq _ => by have h1 : wRefDepth pE.1 pN0.2 = wGateDepth pE.1 m := (by rw [heq]; rfl); rw [← h1]; exact hN0_le), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [b0] at h2; omega)⟩
            | 4 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m f heq _ => by have h1 : wRefDepth pE.1 pE.2 = wGateDepth pE.1 m := (by rw [heq]; rfl); rw [← h1]; exact hE_le), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [b0] at h2; omega)⟩
            | 5 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m f heq _ => by have h1 : wRefDepth pE.1 pN1.2 = wGateDepth pE.1 m := (by rw [heq]; rfl); rw [← h1]; exact hN1_le), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [b0] at h2; omega)⟩
            | 6 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m f heq _ => by have h1 : wRefDepth pE.1 pZ1.2 = wGateDepth pE.1 m := (by rw [heq]; rfl); rw [← h1]; exact hZ1_le), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [b0] at h2; omega)⟩
            | 7 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [b0] at h2; omega), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [b0] at h2; omega)⟩
            | 8 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m f heq _ => by have h1 : wRefDepth pE.1 pZ0.2 = wGateDepth pE.1 m := (by rw [heq]; rfl); rw [← h1]; exact hZ0_le), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [b0] at h2; omega)⟩
            | 9 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m f heq _ => by have h1 : wRefDepth pE.1 pN0.2 = wGateDepth pE.1 m := (by rw [heq]; rfl); rw [← h1]; exact hN0_le), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [b0] at h2; omega)⟩
            | 10 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨(fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [b0] at h2; omega), (fun m _ h hm => by injection h with h1 _; injection h1 with h2; dsimp only [b0] at h2; omega)⟩
            | _ + 11 => exfalso; simp [tail] at ht; omega) 10 (by simp [tail])
        change wGateDepth (pE.1 ++ tail) (pE.1.length + 10) ≤ D + 14
        omega

/-! #### Regime D: Parallelized Construction C1 (`b ≥ 3`, ALL `h ≥ 0`) — `P1-14` Breakthrough -/

private def pushBlockConjLoopKraftSign {k n : Nat} (g : Cell k n) (neg : Bool) :
    List (Fin g.blocks) → List (WGate n) → List (WGate n) × List (WRef n)
  | [], gs => (gs, [])
  | r :: rs, gs =>
      let res1 := pushBlockConjKraft g neg r gs
      let res2 := pushBlockConjLoopKraftSign g neg rs res1.1
      (res2.1, res1.2 :: res2.2)

private theorem pushBlockConjLoopKraftSign_spec {k n : Nat} (g : Cell k n) (neg : Bool) :
    ∀ (rs : List (Fin g.blocks)) (gs : List (WGate n)), wfWList gs →
      let res := pushBlockConjLoopKraftSign g neg rs gs
      (∃ suf, res.1 = gs ++ suf ∧ suf.length = sumNat (fun r => g.blockSize r - 1) rs) ∧
      wfWList res.1 ∧
      (lpWList gs → lpWList res.1 ∧ ∀ wr ∈ res.2, wr.lp) ∧
      (∀ (j : Nat) (hj : j < res.1.length), gs.length ≤ j → (res.1[j]'hj).isJoin = false) ∧
      res.2.length = rs.length ∧
      (∀ (j : Nat) (hj1 : j < rs.length) (hj2 : j < res.2.length),
        (res.2[j]'hj2).wf res.1.length ∧
        wRefDepth res.1 (res.2[j]'hj2) ≤ ceilLog2 (g.blockSize (rs[j]'hj1)) ∧
        (∀ x : Word k n, evalWRef (embed x) res.1 (res.2[j]'hj2) = Mk.invPBool neg (blockVal g x (rs[j]'hj1))))
  | [], gs, hwf =>
      ⟨⟨[], by simp [pushBlockConjLoopKraftSign], rfl⟩, hwf,
       fun hlp => ⟨hlp, fun _ h => by cases h⟩,
       fun _ hj hge => absurd hge (Nat.not_le_of_lt hj), rfl,
       fun _ h _ => absurd h (Nat.not_lt_zero _)⟩
  | r :: rs, gs, hwf => by
      dsimp only [pushBlockConjLoopKraftSign]
      obtain ⟨⟨suf1, hsuf1, hlen1⟩, h1_wf, h1_rwf, h1_dep, h1_ev⟩ := pushBlockConjKraft_spec g neg r gs hwf
      have h1_lnj := pushBlockConjKraft_lp_and_no_join g neg r gs hwf
      let res1 := pushBlockConjKraft g neg r gs
      obtain ⟨⟨suf2, hsuf2, hlen2⟩, h2_wf, h2_lp, h2_nj, h2_len, h2_get⟩ := pushBlockConjLoopKraftSign_spec g neg rs res1.1 h1_wf
      let res2 := pushBlockConjLoopKraftSign g neg rs res1.1
      have hle2 : res1.1.length ≤ res2.1.length := by rw [hsuf2, List.length_append]; exact Nat.le_add_right _ _
      refine ⟨⟨suf1 ++ suf2, by rw [hsuf2, hsuf1, List.append_assoc], by simp [sumNat, hlen1, hlen2]⟩,
        h2_wf,
        (fun hlp => by
          have ⟨h1l, h1rl⟩ := h1_lnj.1 hlp
          have ⟨h2l, h2rl⟩ := h2_lp h1l
          refine ⟨h2l, fun wr hwr => ?_⟩
          cases hwr with | head => exact h1rl | tail _ hm => exact h2rl wr hm),
        (fun j hj hge => by
          by_cases hlt : j < res1.1.length
          · rw [list_getElem_of_append hsuf2 hj hlt]; exact h1_lnj.2 j hlt hge
          · exact h2_nj j hj (Nat.le_of_not_lt hlt)),
        congrArg Nat.succ h2_len,
        fun j hj1 hj2 => ?_⟩
      cases j with
      | zero =>
          simp only [List.getElem_cons_zero]
          refine ⟨WRef.wf_mono hle2 h1_rwf,
            by rw [hsuf2, wRefDepth_append_left res1.1 suf2 h1_rwf]; exact h1_dep,
            fun x => by rw [hsuf2, evalWRef_append_left (embed x) res1.1 suf2 h1_rwf]; exact h1_ev x⟩
      | succ j' =>
          simp only [List.getElem_cons_succ]
          exact h2_get j' (Nat.lt_of_succ_lt_succ hj1) (Nat.lt_of_succ_lt_succ hj2)

private def pc1IdxNZ (b : Nat) : List (Fin b) :=
  (List.finRange b).filter (fun i => decide (1 ≤ i.val))

private def pc1IdxGe2 (b : Nat) : List (Fin b) :=
  (List.finRange b).filter (fun i => decide (2 ≤ i.val))

private def pc1R0 {k n : Nat} (g : Cell k n) : Fin g.blocks :=
  c1Perm g ⟨0, g.hblocks_pos⟩

private def pc1D0 {k n : Nat} (g : Cell k n) : Nat :=
  ceilLog2 (exactLeafPDagSize g + 1)

private def pc1PZ {k n : Nat} (g : Cell k n) : List (WGate n) × List (WRef n) :=
  pushBlockConjLoopKraftSign g false ((pc1IdxNZ g.blocks).map (c1Perm g)) []

private def pc1PN {k n : Nat} (g : Cell k n) : List (WGate n) × List (WRef n) :=
  pushBlockConjLoopKraftSign g true ((pc1IdxNZ g.blocks).map (c1Perm g)) (pc1PZ g).1

private def pc1PN0 {k n : Nat} (g : Cell k n) : List (WGate n) × WRef n :=
  pushBlockConjKraft g true (pc1R0 g) (pc1PN g).1

private def pc1PLR {k n : Nat} (g : Cell k n) : List (WGate n) × WRef n × WRef n :=
  if g.hLen = 0 ∧ g.blocks < g.mLen then
    match g.blockList (pc1R0 g) with
    | vA :: vB :: rest =>
        let lRef : WRef n := (.inl vA, g.coordSign vA)
        let pR := pushMeetWKraft (pc1PN0 g).1 ((.inl vB, g.coordSign vB), 0)
          (rest.map (fun j => ((.inl j, g.coordSign j), 0)))
        (pR.1, lRef, pR.2)
    | _ => ((pc1PN0 g).1, (.inl (g.repCoord (pc1R0 g)), false), (.inl (g.repCoord (pc1R0 g)), false))
  else if g.hLen = 0 then
    let pZ0 := pushBlockConjKraft g false (pc1R0 g) (pc1PN0 g).1
    (pZ0.1, pZ0.2, pZ0.2)
  else
    let pZ0 := pushBlockConjKraft g false (pc1R0 g) (pc1PN0 g).1
    match g.neutralList with
    | v0 :: vs =>
        let pE := pushNeutGuardKraft pZ0.1 v0 vs
        (pE.1, pE.2, pZ0.2)
    | [] => (pZ0.1, pZ0.2, pZ0.2)

private def pc1Gs0 {k n : Nat} (g : Cell k n) : List (WGate n) := (pc1PLR g).1
private def pc1LRef {k n : Nat} (g : Cell k n) : WRef n := (pc1PLR g).2.1
private def pc1RRef {k n : Nat} (g : Cell k n) : WRef n := (pc1PLR g).2.2
private def pc1N0Ref {k n : Nat} (g : Cell k n) : WRef n := (pc1PN0 g).2
private def pc1ZRef {k n : Nat} (g : Cell k n) (i : Fin g.blocks) : WRef n :=
  (pc1PZ g).2.getD (i.val - 1) (.inl (g.repCoord (pc1R0 g)), false)
private def pc1NRef {k n : Nat} (g : Cell k n) (i : Fin g.blocks) : WRef n :=
  (pc1PN g).2.getD (i.val - 1) (.inl (g.repCoord (pc1R0 g)), true)
private def pc1U0Ref {k n : Nat} (g : Cell k n) : WRef n := (.inl (g.repCoord (pc1R0 g)), false)
private def pc1PU0Ref {k n : Nat} (g : Cell k n) : WRef n := (.inl (g.repCoord (pc1R0 g)), true)
private def pc1URef {k n : Nat} (g : Cell k n) (i : Fin g.blocks) : WRef n := (.inl (g.repCoord (c1Perm g i)), false)
private def pc1PURef {k n : Nat} (g : Cell k n) (i : Fin g.blocks) : WRef n := (.inl (g.repCoord (c1Perm g i)), true)
private def pc1B0 {k n : Nat} (g : Cell k n) : Nat := (pc1Gs0 g).length

private def pc1Core1 {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) :=
  let b0 := pc1B0 g
  let ps : Fin g.blocks := ⟨g.blocks - 1, by omega⟩
  let p1 : Fin g.blocks := ⟨1, by omega⟩
  [ ⟨true,  pc1U0Ref g, pc1ZRef g ps⟩,
    ⟨true,  pc1U0Ref g, pc1NRef g ps⟩,
    ⟨false, pc1N0Ref g, (.inr (b0 + 0), false)⟩,
    ⟨false, (.inr (b0 + 2), false), (.inr (b0 + 1), false)⟩,
    ⟨true,  pc1LRef g,  (.inr (b0 + 3), false)⟩,
    ⟨false, pc1NRef g p1, (.inr (b0 + 4), false)⟩,
    ⟨true,  pc1ZRef g p1, (.inr (b0 + 5), false)⟩ ]

private def pc1QRef {k n : Nat} (g : Cell k n) : WRef n := (.inr (pc1B0 g + 3), false)
private def pc1V1Ref {k n : Nat} (g : Cell k n) : WRef n := (.inr (pc1B0 g + 5), false)
private def pc1F1Ref {k n : Nat} (g : Cell k n) : WRef n := (.inr (pc1B0 g + 6), false)

private def pc1Gs1 {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) :=
  pc1Gs0 g ++ pc1Core1 g hb

private def pc1BV {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : Nat := (pc1Gs1 g hb).length

private def pc1BuildV {k n : Nat} (g : Cell k n) (i : Fin g.blocks) (off : Nat) : List (WGate n) :=
  let prev : Fin g.blocks := ⟨i.val - 1, by omega⟩
  if i.val = 2 then
    [ ⟨true,  pc1N0Ref g, pc1ZRef g prev⟩,
      ⟨true,  pc1N0Ref g, pc1V1Ref g⟩,
      ⟨false, pc1NRef g i, (.inr (off + 0), false)⟩,
      ⟨false, (.inr (off + 2), false), (.inr (off + 1), false)⟩,
      ⟨true,  pc1ZRef g i, (.inr (off + 3), false)⟩ ]
  else
    [ ⟨true,  pc1PU0Ref g, pc1URef g prev⟩,
      ⟨true,  pc1PU0Ref g, pc1PURef g prev⟩,
      ⟨false, pc1NRef g i, (.inr (off + 0), false)⟩,
      ⟨false, (.inr (off + 2), false), (.inr (off + 1), false)⟩,
      ⟨true,  pc1ZRef g i, (.inr (off + 3), false)⟩ ]

private def pc1VLoop {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) × List (WRef n × Nat) :=
  (pc1IdxGe2 g.blocks).foldl (fun acc i =>
    let off := pc1BV g hb + acc.1.length
    let dB := if i.val = 2 then pc1D0 g + 8 else ceilLog2 (g.blockSize (c1Perm g i)) + 4
    (acc.1 ++ pc1BuildV g i off, acc.2 ++ [((.inr (off + 4), false), dB)])) ([], [])

private def pc1V2Ref {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : WRef n :=
  (.inr (pc1BV g hb + 3), false)

private def pc1Gs2 {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) :=
  pc1Gs1 g hb ++ (pc1VLoop g hb).1

private def pc1BP {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : Nat := (pc1Gs2 g hb).length

private def pc1PairLoop {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) × List (WRef n × Nat) :=
  (c1Pairs g.blocks).foldl (fun acc p =>
    let off := pc1BP g hb + acc.1.length
    let gPos : WGate n := ⟨true, pc1PURef g p.2, pc1URef g p.1⟩
    let gNeg : WGate n :=
      if p.1.val = 1 ∧ p.2.val = 2 then ⟨true, pc1V2Ref g hb, pc1V1Ref g⟩
      else ⟨true, pc1PURef g p.2, pc1PURef g p.1⟩
    let dNeg : Nat := if p.1.val = 1 ∧ p.2.val = 2 then pc1D0 g + 8 else 1
    (acc.1 ++ [gPos, gNeg], acc.2 ++ [((.inr off, false), 1), ((.inr (off + 1), false), dNeg)])) ([], [])

private def pc1Gs3 {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) :=
  pc1Gs2 g hb ++ (pc1PairLoop g hb).1

private def pc1PM {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) × WRef n :=
  pushMeetWKraft (pc1Gs3 g hb) (pc1F1Ref g, pc1D0 g + 6) ((pc1VLoop g hb).2 ++ (pc1PairLoop g hb).2)

private def pc1MRef {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : WRef n := (pc1PM g hb).2
private def pc1BG {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : Nat := (pc1PM g hb).1.length

private def pc1CoreG {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) :=
  let bG := pc1BG g hb
  [ ⟨false, pc1RRef g, pc1MRef g hb⟩,
    ⟨false, pc1QRef g, pc1MRef g hb⟩,
    ⟨true,  (.inr (bG + 0), false), (.inr (bG + 1), false)⟩ ]

private def pc1Gs {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) :=
  (pc1PM g hb).1 ++ pc1CoreG g hb

private def pc1OutRef {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : WRef n :=
  (.inr (pc1BG g hb + 2), false)

/-- Parallelized Construction C1 (`b ≥ 3`, ALL `h ≥ 0`): exact optimal `leaf-P` gate count
    `exactLeafPDagSize g`, all `b(b-1)` cross buckets of size `1`, and binary depth
    `≤ ceilLog2 (exactLeafPDagSize g + 1) + 13 ≤ ceilLog2 (exactLeafPDagSize g + 1) + 14`. -/
def buildParallelLeafPC1Gates {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) :
    List (WGate n) × WRef n :=
  (pc1Gs g hb, pc1OutRef g hb)

private theorem pc1_filter_ge1_getElem (b : Nat) (i : Fin b) (hi : 1 ≤ i.val) :
    (pc1IdxNZ b).length = b - 1 ∧ ∀ h : i.val - 1 < (pc1IdxNZ b).length, (pc1IdxNZ b)[i.val - 1]'h = i := by
  have haux : ∀ m, pc1IdxNZ m = (List.finRange (m - 1)).map (fun j : Fin (m - 1) => (⟨j.val + 1, by omega⟩ : Fin m)) := by
    intro m; cases m with
    | zero => rfl
    | succ m' =>
        unfold pc1IdxNZ; rw [List.finRange_succ, List.filter_cons]
        have h0 : decide (1 ≤ (0 : Fin (m' + 1)).val) = false := by simp
        rw [h0]
        have hmap : ∀ (l : List (Fin m')),
            (l.map Fin.succ).filter (fun j : Fin (m' + 1) => decide (1 ≤ j.val)) =
            l.map (fun j : Fin m' => (⟨j.val + 1, by omega⟩ : Fin (m' + 1))) := fun l => by
          induction l with
          | nil => rfl
          | cons a tl ih =>
              simp only [List.map_cons, List.filter_cons, Fin.val_succ, show decide (1 ≤ a.val + 1) = true by simp, ih]; rfl
        exact hmap (List.finRange m')
  rw [haux b]
  refine ⟨by simp, fun h => ?_⟩
  simp only [List.getElem_map, List.getElem_finRange]
  exact Fin.ext (by simp; omega)

private theorem pc1_filter_ge2_eq (b : Nat) :
    pc1IdxGe2 b = (List.finRange (b - 2)).map (fun j : Fin (b - 2) => (⟨j.val + 2, by omega⟩ : Fin b)) := by
  unfold pc1IdxGe2
  cases b with
  | zero => rfl
  | succ b1 =>
      cases b1 with
      | zero => rfl
      | succ b2 =>
          rw [List.finRange_succ, List.filter_cons]
          have h0 : decide (2 ≤ (0 : Fin (b2 + 2)).val) = false := by simp
          rw [h0, List.finRange_succ, List.map_cons, List.filter_cons]
          have h1 : decide (2 ≤ (Fin.succ (0 : Fin (b2 + 1))).val) = false := by simp
          rw [h1, List.map_map]
          have hmap : ∀ (l : List (Fin b2)),
              (l.map (Fin.succ ∘ Fin.succ)).filter (fun j : Fin (b2 + 2) => decide (2 ≤ j.val)) =
              l.map (fun j : Fin b2 => (⟨j.val + 2, by omega⟩ : Fin (b2 + 2))) := fun l => by
            induction l with
            | nil => rfl
            | cons a tl ih =>
                simp only [List.map_cons, Function.comp, List.filter_cons, Fin.val_succ,
                  show decide (2 ≤ a.val + 1 + 1) = true by simp, ih]; rfl
          exact hmap (List.finRange b2)

private theorem pc1_foldl_buildV_spec {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (ls : List (Fin g.blocks)) :
    ∀ (accG : List (WGate n)) (accR : List (WRef n × Nat)),
      let res := ls.foldl (fun acc i =>
        let off := pc1BV g hb + acc.1.length
        let dB := if i.val = 2 then pc1D0 g + 8 else ceilLog2 (g.blockSize (c1Perm g i)) + 4
        (acc.1 ++ pc1BuildV g i off, acc.2 ++ [((.inr (off + 4), false), dB)])) (accG, accR)
      res.1.length = accG.length + 5 * ls.length ∧
      res.2 = accR ++ (List.finRange ls.length).map (fun j =>
        let i := ls[j.val]'j.isLt
        let dB := if i.val = 2 then pc1D0 g + 8 else ceilLog2 (g.blockSize (c1Perm g i)) + 4
        ((.inr (pc1BV g hb + accG.length + 5 * j.val + 4), false), dB)) ∧
      (∀ (idx : Nat), idx < accG.length → res.1[idx]? = accG[idx]?) ∧
      (∀ (j : Nat) (hj : j < ls.length) (t : Nat) (ht : t < 5),
        let off := pc1BV g hb + accG.length + 5 * j
        res.1[accG.length + 5 * j + t]? = some ((pc1BuildV g (ls[j]'hj) off)[t]'(by unfold pc1BuildV; split <;> simp <;> omega))) := by
  induction ls with
  | nil =>
      intro accG accR
      refine ⟨by simp, by simp, fun _ _ => rfl, fun _ hj => by cases hj⟩
  | cons a tl ih =>
      intro accG accR
      let off0 := pc1BV g hb + accG.length
      let dB0 := if a.val = 2 then pc1D0 g + 8 else ceilLog2 (g.blockSize (c1Perm g a)) + 4
      let accG' := accG ++ pc1BuildV g a off0
      let accR' := accR ++ [((.inr (off0 + 4), false), dB0)]
      have hlen_bv : (pc1BuildV g a off0).length = 5 := by unfold pc1BuildV; split <;> rfl
      have hlenG' : accG'.length = accG.length + 5 := by rw [List.length_append, hlen_bv]
      have hih := ih accG' accR'
      dsimp only [List.foldl_cons]
      refine ⟨by rw [hih.1, hlenG']; simp; omega, ?_, ?_, ?_⟩
      · rw [hih.2.1]; dsimp only [accR', off0, dB0]; rw [List.append_assoc]; congr 1
        refine List.ext_getElem (by simp) fun j h1 h2 => ?_
        cases j with
        | zero => simp [Nat.mul_zero, Nat.add_zero]
        | succ j' =>
            simp only [List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_map, List.getElem_finRange, Fin.val_cast]
            have hEq : pc1BV g hb + accG'.length + 5 * j' + 4 = pc1BV g hb + accG.length + 5 * (j' + 1) + 4 := by rw [hlenG']; omega
            rw [hEq]
      · intro idx hlt
        rw [hih.2.2.1 idx (by rw [hlenG']; omega)]
        simp only [accG', List.getElem?_append_left hlt]
      · intro j hj t ht
        cases j with
        | zero =>
            rw [hih.2.2.1 (accG.length + 5 * 0 + t) (by rw [hlenG']; omega)]
            have hge : accG.length ≤ accG.length + 5 * 0 + t := by omega
            simp only [accG', List.getElem?_append_right hge, show accG.length + 5 * 0 + t - accG.length = t by omega,
              List.getElem?_eq_getElem (show t < (pc1BuildV g a off0).length by rw [hlen_bv]; omega)]
            congr 2
        | succ j' =>
            have h1 := hih.2.2.2 j' (Nat.lt_of_succ_lt_succ hj) t ht
            have heq1 : accG'.length + 5 * j' + t = accG.length + 5 * (j' + 1) + t := by rw [hlenG']; omega
            have heq2 : pc1BV g hb + accG'.length + 5 * j' = pc1BV g hb + accG.length + 5 * (j' + 1) := by rw [hlenG']; omega
            rw [heq1, heq2] at h1
            exact h1

private theorem pc1_foldl_pairLoop_spec {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (ls : List (Fin g.blocks × Fin g.blocks)) :
    ∀ (accG : List (WGate n)) (accR : List (WRef n × Nat)),
      let gPos (p : Fin g.blocks × Fin g.blocks) : WGate n := ⟨true, pc1PURef g p.2, pc1URef g p.1⟩
      let gNeg (p : Fin g.blocks × Fin g.blocks) : WGate n :=
        if p.1.val = 1 ∧ p.2.val = 2 then ⟨true, pc1V2Ref g hb, pc1V1Ref g⟩
        else ⟨true, pc1PURef g p.2, pc1PURef g p.1⟩
      let dNeg (p : Fin g.blocks × Fin g.blocks) : Nat :=
        if p.1.val = 1 ∧ p.2.val = 2 then pc1D0 g + 8 else 1
      let res := ls.foldl (fun acc p =>
        let off := pc1BP g hb + acc.1.length
        (acc.1 ++ [gPos p, gNeg p], acc.2 ++ [((.inr off, false), 1), ((.inr (off + 1), false), dNeg p)])) (accG, accR)
      res.1.length = accG.length + 2 * ls.length ∧
      res.2 = accR ++ (List.finRange ls.length).flatMap (fun j =>
        [((.inr (pc1BP g hb + accG.length + 2 * j.val), false), 1),
         ((.inr (pc1BP g hb + accG.length + 2 * j.val + 1), false), dNeg (ls[j.val]'j.isLt))]) ∧
      (∀ (idx : Nat), idx < accG.length → res.1[idx]? = accG[idx]?) ∧
      (∀ (j : Nat) (hj : j < ls.length),
        res.1[accG.length + 2 * j]? = some (gPos (ls[j]'hj)) ∧
        res.1[accG.length + 2 * j + 1]? = some (gNeg (ls[j]'hj))) := by
  induction ls with
  | nil =>
      intro accG accR
      refine ⟨by simp, by simp, fun _ _ => rfl, fun _ hj => by cases hj⟩
  | cons p tl ih =>
      intro accG accR
      let gPos (q : Fin g.blocks × Fin g.blocks) : WGate n := ⟨true, pc1PURef g q.2, pc1URef g q.1⟩
      let gNeg (q : Fin g.blocks × Fin g.blocks) : WGate n :=
        if q.1.val = 1 ∧ q.2.val = 2 then ⟨true, pc1V2Ref g hb, pc1V1Ref g⟩
        else ⟨true, pc1PURef g q.2, pc1PURef g q.1⟩
      let dNeg (q : Fin g.blocks × Fin g.blocks) : Nat :=
        if q.1.val = 1 ∧ q.2.val = 2 then pc1D0 g + 8 else 1
      let off0 := pc1BP g hb + accG.length
      let accG' := accG ++ [gPos p, gNeg p]
      let accR' := accR ++ [((.inr off0, false), 1), ((.inr (off0 + 1), false), dNeg p)]
      have hlenG' : accG'.length = accG.length + 2 := by simp [accG']
      have hih := ih accG' accR'
      dsimp only [List.foldl_cons]
      refine ⟨by rw [hih.1, hlenG']; simp; omega, ?_, ?_, ?_⟩
      · rw [hih.2.1]; dsimp only [accR', off0]; rw [List.append_assoc]; congr 1
        have hstep : ((List.finRange (p :: tl).length).flatMap (fun j =>
            [(((.inr (pc1BP g hb + accG.length + 2 * j.val), false) : WRef n), 1),
             (((.inr (pc1BP g hb + accG.length + 2 * j.val + 1), false) : WRef n), dNeg ((p :: tl)[j.val]'j.isLt))])) =
            [(((.inr (pc1BP g hb + accG.length), false) : WRef n), 1),
             (((.inr (pc1BP g hb + accG.length + 1), false) : WRef n), dNeg p)] ++
            ((List.finRange tl.length).flatMap (fun j =>
              [(((.inr (pc1BP g hb + accG.length + 2 * (j.val + 1)), false) : WRef n), 1),
               (((.inr (pc1BP g hb + accG.length + 2 * (j.val + 1) + 1), false) : WRef n), dNeg (tl[j.val]'j.isLt))])) := by
          have hcons : ∀ {α : Type} (l : List α) (f : Fin (l.length + 1) → List (WRef n × Nat)),
              (List.finRange (l.length + 1)).flatMap f =
                f ⟨0, Nat.zero_lt_succ _⟩ ++ (List.finRange l.length).flatMap (fun j => f j.succ) := fun l f => by
            rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]; rfl
          simpa only [List.length_cons, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ] using hcons tl (fun j =>
            [(((.inr (pc1BP g hb + accG.length + 2 * j.val), false) : WRef n), 1),
             (((.inr (pc1BP g hb + accG.length + 2 * j.val + 1), false) : WRef n), dNeg ((p :: tl)[j.val]'j.isLt))])
        rw [hstep]; congr 1
        have hfm : ∀ (l : List (Fin tl.length)),
            l.flatMap (fun j => [(((.inr (pc1BP g hb + accG'.length + 2 * j.val), false), 1) : WRef n × Nat),
                                 ((.inr (pc1BP g hb + accG'.length + 2 * j.val + 1), false), dNeg (tl[j.val]'j.isLt))]) =
            l.flatMap (fun j => [(((.inr (pc1BP g hb + accG.length + 2 * (j.val + 1)), false), 1) : WRef n × Nat),
                                 ((.inr (pc1BP g hb + accG.length + 2 * (j.val + 1) + 1), false), dNeg (tl[j.val]'j.isLt))]) := fun l => by
          induction l with
          | nil => rfl
          | cons x xs ih' =>
              simp only [List.flatMap_cons, ih']
              have h1 : pc1BP g hb + accG'.length + 2 * x.val = pc1BP g hb + accG.length + 2 * (x.val + 1) := by rw [hlenG']; omega
              rw [h1]
        exact hfm (List.finRange tl.length)
      · intro idx hlt
        rw [hih.2.2.1 idx (by rw [hlenG']; omega)]
        simp only [accG', List.getElem?_append_left hlt]
      · intro j hj; cases j with
        | zero =>
            constructor
            · rw [hih.2.2.1 (accG.length + 2 * 0) (by rw [hlenG']; omega)]
              simp only [accG', List.getElem?_append_right (show accG.length ≤ accG.length + 2 * 0 by omega),
                show accG.length + 2 * 0 - accG.length = 0 by omega]; rfl
            · rw [hih.2.2.1 (accG.length + 2 * 0 + 1) (by rw [hlenG']; omega)]
              simp only [accG', List.getElem?_append_right (show accG.length ≤ accG.length + 2 * 0 + 1 by omega),
                show accG.length + 2 * 0 + 1 - accG.length = 1 by omega]; rfl
        | succ j' =>
            have h1 := hih.2.2.2 j' (Nat.lt_of_succ_lt_succ hj)
            have heq1 : accG'.length + 2 * j' = accG.length + 2 * (j' + 1) := by rw [hlenG']; omega
            rw [heq1] at h1; exact h1

private structure PC1PreSpec {k n : Nat} (g : Cell k n) : Prop where
  hidxNZ_len : (pc1IdxNZ g.blocks).length = g.blocks - 1
  hidxGe2_len : (pc1IdxGe2 g.blocks).length = g.blocks - 2
  hidxGe2_get : ∀ (j : Nat) (hj : j < (pc1IdxGe2 g.blocks).length),
    (pc1IdxGe2 g.blocks)[j]'hj = ⟨j + 2, by omega⟩
  hgs0_len : pc1B0 g = 2 * (g.mLen - g.blocks) + g.hLen - (if g.hLen = 0 ∧ g.blocks < g.mLen then 1 else 0)
  hwf0 : wfWList (pc1Gs0 g)
  hlp0 : lpWList (pc1Gs0 g)
  hgs0_no_join : ∀ (j : Nat) (hj : j < pc1B0 g), ((pc1Gs0 g)[j]'hj).isJoin = false
  hzRef_wf : ∀ i : Fin g.blocks, 1 ≤ i.val → (pc1ZRef g i).wf (pc1B0 g) ∧ (pc1ZRef g i).lp
  hnRef_wf : ∀ i : Fin g.blocks, 1 ≤ i.val → (pc1NRef g i).wf (pc1B0 g) ∧ (pc1NRef g i).lp
  hn0_wf : (pc1N0Ref g).wf (pc1B0 g) ∧ (pc1N0Ref g).lp
  hl_wf : (pc1LRef g).wf (pc1B0 g) ∧ (pc1LRef g).lp
  hr_wf : (pc1RRef g).wf (pc1B0 g) ∧ (pc1RRef g).lp
  hzRef_dep : ∀ i : Fin g.blocks, 1 ≤ i.val → wRefDepth (pc1Gs0 g) (pc1ZRef g i) ≤ ceilLog2 (g.blockSize (c1Perm g i))
  hnRef_dep : ∀ i : Fin g.blocks, 1 ≤ i.val → wRefDepth (pc1Gs0 g) (pc1NRef g i) ≤ ceilLog2 (g.blockSize (c1Perm g i))
  hn0_dep : wRefDepth (pc1Gs0 g) (pc1N0Ref g) ≤ pc1D0 g
  hl_dep : wRefDepth (pc1Gs0 g) (pc1LRef g) ≤ pc1D0 g
  hr_dep : wRefDepth (pc1Gs0 g) (pc1RRef g) ≤ pc1D0 g
  hzRef_eval : ∀ (x : Word k n) (i : Fin g.blocks), 1 ≤ i.val →
    evalWRef (embed x) (pc1Gs0 g) (pc1ZRef g i) = blockVal g x (c1Perm g i)
  hnRef_eval : ∀ (x : Word k n) (i : Fin g.blocks), 1 ≤ i.val →
    evalWRef (embed x) (pc1Gs0 g) (pc1NRef g i) = Mk.invP (blockVal g x (c1Perm g i))
  hn0_eval : ∀ x : Word k n, evalWRef (embed x) (pc1Gs0 g) (pc1N0Ref g) = Mk.invP (blockVal g x (pc1R0 g))
  hevLR : ∀ x : Word k n,
    evalWRef (embed x) (pc1Gs0 g) (pc1LRef g) = c1ValL g x ∧
    evalWRef (embed x) (pc1Gs0 g) (pc1RRef g) = c1ValR g x

private theorem pc1_pre_spec {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : PC1PreSpec g := by
  have hS_ge_m : g.mLen ≤ exactLeafPDagSize g + 1 ∧ g.hLen + 1 ≤ exactLeafPDagSize g + 1 := by
    have hmb := g.blocks_le_mLen
    have hbb : 9 ≤ g.blocks * g.blocks := Nat.mul_le_mul hb hb
    have h2bb : 2 * g.blocks * g.blocks = 2 * (g.blocks * g.blocks) := Nat.mul_assoc 2 g.blocks g.blocks
    have hge_b : 2 * g.blocks ≤ 2 * (g.blocks * g.blocks) := by
      have : g.blocks ≤ g.blocks * g.blocks := Nat.le_mul_of_pos_left g.blocks (by omega)
      omega
    unfold exactLeafPDagSize
    simp only [show g.blocks ≠ 1 by omega, show g.blocks ≠ 2 by omega, ite_false]
    by_cases hh : g.hLen = 0
    · simp only [hh, ite_true]
      by_cases hbm : g.blocks < g.mLen <;> simp only [hbm, ite_true, ite_false] <;> exact ⟨by omega, by omega⟩
    · simp only [hh, ite_false]; exact ⟨by omega, by omega⟩
  have hcl_blk_le : ∀ r : Fin g.blocks, ceilLog2 (g.blockSize r) ≤ pc1D0 g := fun r => by
    unfold pc1D0
    have h1 := single_le_sumNat g.blockSize (List.finRange g.blocks) (List.mem_finRange r)
    rw [g.sum_blockSize] at h1
    exact ceilLog2_mono (by omega)
  have hidxNZ_len : (pc1IdxNZ g.blocks).length = g.blocks - 1 :=
    (pc1_filter_ge1_getElem g.blocks ⟨1, by omega⟩ (by simp)).1
  have hidxGe2_len : (pc1IdxGe2 g.blocks).length = g.blocks - 2 := by
    rw [pc1_filter_ge2_eq]; simp
  have hidxGe2_get : ∀ (j : Nat) (hj : j < (pc1IdxGe2 g.blocks).length),
      (pc1IdxGe2 g.blocks)[j]'hj = ⟨j + 2, by omega⟩ := fun j hj => by
    have hget : ∀ (l1 l2 : List (Fin g.blocks)) (h : l1 = l2) (hj : j < l1.length),
        l1[j]'hj = l2[j]'(h ▸ hj) := fun _ _ h _ => by subst h; rfl
    rw [hget _ _ (pc1_filter_ge2_eq g.blocks) hj]; simp
  have hsum_nz : sumNat (fun r => g.blockSize r - 1) ((pc1IdxNZ g.blocks).map (c1Perm g)) +
      (g.blockSize (pc1R0 g) - 1) = g.mLen - g.blocks := by
    have hperm_fr : ∀ (l : List (Fin g.blocks)),
        sumNat (fun r => g.blockSize r - 1) (l.map (c1Perm g)) =
        sumNat (fun i => g.blockSize (c1Perm g i) - 1) l := fun l => by
      induction l with | nil => rfl | cons a tl ih => simp [sumNat, ih]
    rw [hperm_fr]
    have hfr_split : sumNat (fun i => g.blockSize (c1Perm g i) - 1) (List.finRange g.blocks) =
        (g.blockSize (pc1R0 g) - 1) + sumNat (fun i => g.blockSize (c1Perm g i) - 1) (pc1IdxNZ g.blocks) := by
      have hsucc : List.finRange g.blocks = ⟨0, g.hblocks_pos⟩ :: pc1IdxNZ g.blocks := by
        have hlen1 : (⟨0, g.hblocks_pos⟩ :: pc1IdxNZ g.blocks).length = g.blocks := by simp [hidxNZ_len]; omega
        refine List.ext_getElem (by simp [hlen1]) fun j h1 h2 => ?_
        cases j with
        | zero => simp
        | succ j' =>
            simp only [List.getElem_finRange, List.getElem_cons_succ]
            have hlt' : j' + 1 < g.blocks := by simp at h1; exact h1
            have hget := (pc1_filter_ge1_getElem g.blocks ⟨j' + 1, hlt'⟩ (by simp)).2 (by rw [hidxNZ_len]; omega)
            simpa using hget.symm
      conv => lhs; rw [hsucc]
      rfl
    have hbij : sumNat (fun i => g.blockSize (c1Perm g i) - 1) (List.finRange g.blocks) =
        sumNat (fun r => g.blockSize r - 1) (List.finRange g.blocks) :=
      sumNat_c1Perm_eq g (fun r => g.blockSize r - 1)
    have hsum_all : sumNat (fun r => g.blockSize r - 1) (List.finRange g.blocks) = g.mLen - g.blocks := by
      have hsp : sumNat g.blockSize (List.finRange g.blocks) =
          sumNat (fun _ => 1) (List.finRange g.blocks) + sumNat (fun r => g.blockSize r - 1) (List.finRange g.blocks) := by
        rw [← sumNat_add]; apply sumNat_congr; intro r _; have := g.blockSize_pos r; omega
      rw [sumNat_const, List.length_finRange, Nat.one_mul, g.sum_blockSize] at hsp
      have := g.blocks_le_mLen; omega
    omega
  -- Chain `pc1PZ`, `pc1PN`, `pc1PN0`, `pc1PLR`!
  obtain ⟨⟨sufZ, hsufZ, hlenZ⟩, hZ_wf, hZ_lp_fn, hZ_nj, hZ_len, hZ_get⟩ :=
    pushBlockConjLoopKraftSign_spec g false ((pc1IdxNZ g.blocks).map (c1Perm g)) [] wfWList_nil
  change (pc1PZ g).1 = [] ++ sufZ at hsufZ
  change wfWList (pc1PZ g).1 at hZ_wf
  have ⟨hZ_lp, hZ_rlp⟩ := hZ_lp_fn lpWList_nil
  change lpWList (pc1PZ g).1 at hZ_lp
  change ∀ r ∈ (pc1PZ g).2, r.lp at hZ_rlp
  change ∀ (j : Nat) (hj : j < (pc1PZ g).1.length), ([] : List (WGate n)).length ≤ j → ((pc1PZ g).1[j]'hj).isJoin = false at hZ_nj
  change (pc1PZ g).2.length = _ at hZ_len
  obtain ⟨⟨sufN, hsufN, hlenN⟩, hN_wf, hN_lp_fn, hN_nj, hN_len, hN_get⟩ :=
    pushBlockConjLoopKraftSign_spec g true ((pc1IdxNZ g.blocks).map (c1Perm g)) (pc1PZ g).1 hZ_wf
  change (pc1PN g).1 = (pc1PZ g).1 ++ sufN at hsufN
  change wfWList (pc1PN g).1 at hN_wf
  have ⟨hN_lp, hN_rlp⟩ := hN_lp_fn hZ_lp
  change lpWList (pc1PN g).1 at hN_lp
  change ∀ r ∈ (pc1PN g).2, r.lp at hN_rlp
  change ∀ (j : Nat) (hj : j < (pc1PN g).1.length), (pc1PZ g).1.length ≤ j → ((pc1PN g).1[j]'hj).isJoin = false at hN_nj
  change (pc1PN g).2.length = _ at hN_len
  obtain ⟨⟨sufN0, hsufN0, hlenN0⟩, hN0_wf, hN0_rwf, hN0_dep, hN0_ev⟩ :=
    pushBlockConjKraft_spec g true (pc1R0 g) (pc1PN g).1 hN_wf
  change (pc1PN0 g).1 = (pc1PN g).1 ++ sufN0 at hsufN0
  change wfWList (pc1PN0 g).1 at hN0_wf
  change (pc1PN0 g).2.wf (pc1PN0 g).1.length at hN0_rwf
  change wRefDepth (pc1PN0 g).1 (pc1PN0 g).2 ≤ _ at hN0_dep
  have hN0_lnj := pushBlockConjKraft_lp_and_no_join g true (pc1R0 g) (pc1PN g).1 hN_wf
  have ⟨hN0_lp, hN0_rlp⟩ := hN0_lnj.1 hN_lp
  change lpWList (pc1PN0 g).1 at hN0_lp
  change (pc1PN0 g).2.lp at hN0_rlp
  have hN0_nj : ∀ (j : Nat) (hj : j < (pc1PN0 g).1.length), (pc1PN g).1.length ≤ j → ((pc1PN0 g).1[j]'hj).isJoin = false := hN0_lnj.2
  have hleZN : (pc1PZ g).1.length ≤ (pc1PN g).1.length := by rw [hsufN, List.length_append]; exact Nat.le_add_right _ _
  have hleNN0 : (pc1PN g).1.length ≤ (pc1PN0 g).1.length := by rw [hsufN0, List.length_append]; exact Nat.le_add_right _ _
  have hPN0_len : (pc1PN0 g).1.length =
      2 * sumNat (fun r => g.blockSize r - 1) ((pc1IdxNZ g.blocks).map (c1Perm g)) + (g.blockSize (pc1R0 g) - 1) := by
    rw [hsufN0, List.length_append, hlenN0, hsufN, List.length_append, hlenN, hsufZ, List.length_append, hlenZ, List.length_nil]; omega
  have hPN0_nj : ∀ (j : Nat) (hj : j < (pc1PN0 g).1.length), ((pc1PN0 g).1[j]'hj).isJoin = false := fun j hj => by
    by_cases h1 : j < (pc1PZ g).1.length
    · have hltN : j < (pc1PN g).1.length := Nat.lt_of_lt_of_le h1 hleZN
      rw [list_getElem_of_append hsufN0 hj hltN, list_getElem_of_append hsufN hltN h1]
      exact hZ_nj j h1 (Nat.zero_le j)
    · by_cases h2 : j < (pc1PN g).1.length
      · rw [list_getElem_of_append hsufN0 hj h2]; exact hN_nj j h2 (Nat.le_of_not_lt h1)
      · exact hN0_nj j hj (Nat.le_of_not_lt h2)
  -- Now prove the `pc1PLR` properties uniformly across the 3 branches!
  have hPLR_props :
      (∃ sufLR, pc1Gs0 g = (pc1PN0 g).1 ++ sufLR ∧
        sufLR.length = (g.blockSize (pc1R0 g) - 1) + g.hLen - (if g.hLen = 0 ∧ g.blocks < g.mLen then 1 else 0)) ∧
      wfWList (pc1Gs0 g) ∧ lpWList (pc1Gs0 g) ∧
      (∀ (j : Nat) (hj : j < (pc1Gs0 g).length), (pc1PN0 g).1.length ≤ j → ((pc1Gs0 g)[j]'hj).isJoin = false) ∧
      (pc1LRef g).wf (pc1B0 g) ∧ (pc1LRef g).lp ∧
      (pc1RRef g).wf (pc1B0 g) ∧ (pc1RRef g).lp ∧
      wRefDepth (pc1Gs0 g) (pc1LRef g) ≤ pc1D0 g ∧
      wRefDepth (pc1Gs0 g) (pc1RRef g) ≤ pc1D0 g ∧
      (∀ x : Word k n, evalWRef (embed x) (pc1Gs0 g) (pc1LRef g) = c1ValL g x ∧
                       evalWRef (embed x) (pc1Gs0 g) (pc1RRef g) = c1ValR g x) := by
    by_cases hsp : g.hLen = 0 ∧ g.blocks < g.mLen
    · have h2 : 2 ≤ g.blockSize (pc1R0 g) := by
        unfold pc1R0; rw [c1Perm_zero]; exact c1PivotBlock_size_ge2 g hsp.1 hsp.2
      cases hbl : g.blockList (pc1R0 g) with
      | nil => unfold Cell.blockSize at h2; rw [hbl] at h2; simp at h2
      | cons vA tl =>
          cases tl with
          | nil => unfold Cell.blockSize at h2; rw [hbl] at h2; simp at h2
          | cons vB rest =>
              have hlen_bl : g.blockSize (pc1R0 g) = rest.length + 2 := by
                unfold Cell.blockSize; rw [hbl]; simp
              have hrest_ok : ∀ p ∈ rest.map (fun j => ((.inl j, g.coordSign j), 0)),
                  WRef.wf (pc1PN0 g).1.length p.1 ∧ wRefDepth (pc1PN0 g).1 p.1 ≤ p.2 := fun p hp => by
                rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact ⟨trivial, Nat.le_refl 0⟩
              obtain ⟨⟨sufR, hsufR, hlenR⟩, hR_wf, hR_rwf, hR_dep, hR_ev⟩ :=
                pushMeetWKraft_spec (pc1PN0 g).1 ((.inl vB, g.coordSign vB), 0)
                  (rest.map (fun j => ((.inl j, g.coordSign j), 0))) hN0_wf ⟨trivial, Nat.le_refl 0⟩ hrest_ok
              have hR_lnj := pushMeetWKraft_lp_and_no_join (pc1PN0 g).1 ((.inl vB, g.coordSign vB), 0)
                (rest.map (fun j => ((.inl j, g.coordSign j), 0))) hN0_wf ⟨trivial, Nat.le_refl 0⟩ hrest_ok
              have ⟨hR_lp, hR_rlp⟩ := hR_lnj.1 hN0_lp trivial (fun p hp => by rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; trivial)
              have hPLR_eq : pc1PLR g = ((pushMeetWKraft (pc1PN0 g).1 ((.inl vB, g.coordSign vB), 0)
                  (rest.map (fun j => ((.inl j, g.coordSign j), 0)))).1, (.inl vA, g.coordSign vA),
                  (pushMeetWKraft (pc1PN0 g).1 ((.inl vB, g.coordSign vB), 0)
                  (rest.map (fun j => ((.inl j, g.coordSign j), 0)))).2) := by
                unfold pc1PLR; rw [ite_eq_left_of_eq_true _ _ (eq_true hsp), hbl]
              have hsum_r : sumNat (fun p : WRef n × Nat => 2 ^ p.2) (rest.map (fun j => ((.inl j, g.coordSign j), 0))) = rest.length := by
                have haux : ∀ l : List (Fin n), sumNat (fun p : WRef n × Nat => 2 ^ p.2) (l.map (fun j => ((.inl j, g.coordSign j), 0))) = l.length := fun l => by
                  induction l with | nil => rfl | cons _ tl ih => simp [sumNat, ih]; omega
                exact haux rest
              have hdepR_le : wRefDepth (pc1Gs0 g) (pc1RRef g) ≤ pc1D0 g := by
                simp only [pc1Gs0, pc1RRef, hPLR_eq]
                rw [hsum_r, Nat.pow_zero] at hR_dep
                exact Nat.le_trans hR_dep (Nat.le_trans (ceilLog2_mono (by omega : 1 + rest.length ≤ g.blockSize (pc1R0 g))) (hcl_blk_le (pc1R0 g)))
              refine ⟨⟨sufR, by simp only [pc1Gs0, hPLR_eq]; exact hsufR,
                  by rw [hlenR, List.length_map, hlen_bl, hsp.1]; simp [hsp]⟩,
                by simp only [pc1Gs0, hPLR_eq]; exact hR_wf,
                by simp only [pc1Gs0, hPLR_eq]; exact hR_lp,
                (fun j hj hge => by simp only [pc1Gs0, hPLR_eq] at hj ⊢; exact hR_lnj.2 j hj hge),
                by simp only [pc1LRef, hPLR_eq]; trivial,
                by simp only [pc1LRef, hPLR_eq]; trivial,
                by simp only [pc1RRef, pc1B0, pc1Gs0, hPLR_eq]; exact hR_rwf,
                by simp only [pc1RRef, hPLR_eq]; exact hR_rlp,
                by simp only [pc1LRef, hPLR_eq, wRefDepth]; exact Nat.zero_le _,
                hdepR_le, fun x => ?_⟩
              have hbl_piv : g.blockList (c1PivotBlock g) = vA :: vB :: rest := by
                rw [← c1Perm_zero g]; exact hbl
              constructor
              · simp only [pc1Gs0, pc1LRef, hPLR_eq]; unfold c1ValL; simp only [hsp, ite_true, hbl_piv]; rfl
              · simp only [pc1Gs0, pc1RRef, hPLR_eq]; rw [hR_ev k (embed x), List.map_map]
                unfold c1ValR; simp only [hsp, hbl_piv]; rfl
    · by_cases hh0 : g.hLen = 0
      · obtain ⟨⟨sufZ0, hsufZ0, hlenZ0⟩, hZ0_wf, hZ0_rwf, hZ0_dep, hZ0_ev⟩ :=
          pushBlockConjKraft_spec g false (pc1R0 g) (pc1PN0 g).1 hN0_wf
        have hZ0_lnj := pushBlockConjKraft_lp_and_no_join g false (pc1R0 g) (pc1PN0 g).1 hN0_wf
        have ⟨hZ0_lp, hZ0_rlp⟩ := hZ0_lnj.1 hN0_lp
        have hPLR_eq : pc1PLR g = ((pushBlockConjKraft g false (pc1R0 g) (pc1PN0 g).1).1,
            (pushBlockConjKraft g false (pc1R0 g) (pc1PN0 g).1).2,
            (pushBlockConjKraft g false (pc1R0 g) (pc1PN0 g).1).2) := by
          unfold pc1PLR
          rw [ite_eq_right_of_eq_false _ _ (eq_false hsp), ite_eq_left_of_eq_true _ _ (eq_true hh0)]
        refine ⟨⟨sufZ0, by simp only [pc1Gs0, hPLR_eq]; exact hsufZ0,
            by rw [hlenZ0, ite_eq_right_of_eq_false _ _ (eq_false hsp), hh0]; omega⟩,
          by simp only [pc1Gs0, hPLR_eq]; exact hZ0_wf,
          by simp only [pc1Gs0, hPLR_eq]; exact hZ0_lp,
          (fun j hj hge => by simp only [pc1Gs0, hPLR_eq] at hj ⊢; exact hZ0_lnj.2 j hj hge),
          by simp only [pc1LRef, pc1B0, pc1Gs0, hPLR_eq]; exact hZ0_rwf,
          by simp only [pc1LRef, hPLR_eq]; exact hZ0_rlp,
          by simp only [pc1RRef, pc1B0, pc1Gs0, hPLR_eq]; exact hZ0_rwf,
          by simp only [pc1RRef, hPLR_eq]; exact hZ0_rlp,
          by simp only [pc1Gs0, pc1LRef, hPLR_eq]; exact Nat.le_trans hZ0_dep (hcl_blk_le (pc1R0 g)),
          by simp only [pc1Gs0, pc1RRef, hPLR_eq]; exact Nat.le_trans hZ0_dep (hcl_blk_le (pc1R0 g)),
          fun x => ?_⟩
        have hev : evalWRef (embed x) (pushBlockConjKraft g false (pc1R0 g) (pc1PN0 g).1).1
            (pushBlockConjKraft g false (pc1R0 g) (pc1PN0 g).1).2 = blockVal g x (c1PivotBlock g) := by
          rw [hZ0_ev x]; unfold pc1R0; rw [c1Perm_zero]; rfl
        simp only [pc1Gs0, pc1LRef, pc1RRef, hPLR_eq, hev]
        exact ⟨by unfold c1ValL; rw [ite_eq_right_of_eq_false _ _ (eq_false hsp), ite_eq_left_of_eq_true _ _ (eq_true hh0)],
               by unfold c1ValR; rw [ite_eq_right_of_eq_false _ _ (eq_false hsp)]⟩
      · have hne_nl : g.neutralList ≠ [] := fun h => hh0 (by unfold Cell.hLen; rw [h]; rfl)
        obtain ⟨⟨sufZ0, hsufZ0, hlenZ0⟩, hZ0_wf, hZ0_rwf, hZ0_dep, hZ0_ev⟩ :=
          pushBlockConjKraft_spec g false (pc1R0 g) (pc1PN0 g).1 hN0_wf
        have hZ0_lnj := pushBlockConjKraft_lp_and_no_join g false (pc1R0 g) (pc1PN0 g).1 hN0_wf
        have ⟨hZ0_lp, hZ0_rlp⟩ := hZ0_lnj.1 hN0_lp
        let pZ0 := pushBlockConjKraft g false (pc1R0 g) (pc1PN0 g).1
        cases hnl : g.neutralList with
        | nil => exact absurd hnl hne_nl
        | cons v0 vs =>
            have hh_eq : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
            obtain ⟨⟨sufE, hsufE, hlenE⟩, hE_wf, hE_rwf, hE_dep, hE_ev⟩ := pushNeutGuardKraft_spec pZ0.1 v0 vs hZ0_wf
            have hE_lnj := pushNeutGuardKraft_lp_and_no_join pZ0.1 v0 vs hZ0_wf
            have ⟨hE_lp, hE_rlp⟩ := hE_lnj.1 hZ0_lp
            let pE := pushNeutGuardKraft pZ0.1 v0 vs
            have hle_ZE : pZ0.1.length ≤ pE.1.length := by rw [hsufE, List.length_append]; exact Nat.le_add_right _ _
            have hPLR_eq : pc1PLR g = (pE.1, pE.2, pZ0.2) := by
              unfold pc1PLR
              rw [ite_eq_right_of_eq_false _ _ (eq_false hsp), ite_eq_right_of_eq_false _ _ (eq_false hh0), hnl]
            refine ⟨⟨sufZ0 ++ sufE, by simp only [pc1Gs0, hPLR_eq]; rw [hsufE, hsufZ0, List.append_assoc],
                by rw [List.length_append, hlenZ0, hlenE, ite_eq_right_of_eq_false _ _ (eq_false hsp), hh_eq]; omega⟩,
              by simp only [pc1Gs0, hPLR_eq]; exact hE_wf,
              by simp only [pc1Gs0, hPLR_eq]; exact hE_lp,
              (fun j hj hge => by
                simp only [pc1Gs0, hPLR_eq] at hj ⊢
                by_cases hlt : j < pZ0.1.length
                · rw [list_getElem_of_append hsufE hj hlt]; exact hZ0_lnj.2 j hlt hge
                · exact hE_lnj.2 j hj (Nat.le_of_not_lt hlt)),
              by simp only [pc1LRef, pc1B0, pc1Gs0, hPLR_eq]; exact hE_rwf,
              by simp only [pc1LRef, hPLR_eq]; exact hE_rlp,
              by simp only [pc1RRef, pc1B0, pc1Gs0, hPLR_eq]; exact WRef.wf_mono hle_ZE hZ0_rwf,
              by simp only [pc1RRef, hPLR_eq]; exact hZ0_rlp,
              by simp only [pc1Gs0, pc1LRef, hPLR_eq]; exact Nat.le_trans hE_dep (ceilLog2_mono (by omega)),
              by simp only [pc1Gs0, pc1RRef, hPLR_eq]; rw [hsufE, wRefDepth_append_left pZ0.1 sufE hZ0_rwf]; exact Nat.le_trans hZ0_dep (hcl_blk_le (pc1R0 g)),
              fun x => ?_⟩
            simp only [pc1Gs0, pc1LRef, pc1RRef, hPLR_eq]
            constructor
            · rw [hE_ev k x]; unfold c1ValL
              rw [ite_eq_right_of_eq_false _ _ (eq_false hsp), ite_eq_right_of_eq_false _ _ (eq_false hh0), hnl]
            · rw [hsufE, evalWRef_append_left (embed x) pZ0.1 sufE hZ0_rwf, hZ0_ev x]
              unfold c1ValR pc1R0; rw [ite_eq_right_of_eq_false _ _ (eq_false hsp), c1Perm_zero]; rfl
  obtain ⟨⟨sufLR, hsufLR, hlenLR⟩, hwf0, hlp0, hLR_nj, hlwf, hllp, hrwf, hrlp, hldep, hrdep, hevLR⟩ := hPLR_props
  have hle_N0_0 : (pc1PN0 g).1.length ≤ pc1B0 g := by unfold pc1B0; rw [hsufLR, List.length_append]; exact Nat.le_add_right _ _
  have hgs0_len : pc1B0 g = 2 * (g.mLen - g.blocks) + g.hLen - (if g.hLen = 0 ∧ g.blocks < g.mLen then 1 else 0) := by
    unfold pc1B0; rw [hsufLR, List.length_append, hPN0_len, hlenLR]
    have := g.blockSize_pos (pc1R0 g)
    by_cases hsp : g.hLen = 0 ∧ g.blocks < g.mLen
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsp)]
      have h2 : 2 ≤ g.blockSize (pc1R0 g) := by unfold pc1R0; rw [c1Perm_zero]; exact c1PivotBlock_size_ge2 g hsp.1 hsp.2
      have := hsp.1; have := hsp.2; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsp)]; omega
  have hgs0_from_Z : ∃ suf, pc1Gs0 g = (pc1PZ g).1 ++ suf :=
    ⟨sufN ++ sufN0 ++ sufLR, by rw [hsufLR, hsufN0, hsufN]; simp [List.append_assoc]⟩
  have hgs0_from_N : ∃ suf, pc1Gs0 g = (pc1PN g).1 ++ suf :=
    ⟨sufN0 ++ sufLR, by rw [hsufLR, hsufN0, List.append_assoc]⟩
  obtain ⟨sufFromZ, hsufFromZ⟩ := hgs0_from_Z
  obtain ⟨sufFromN, hsufFromN⟩ := hgs0_from_N
  have hz_prop : ∀ i : Fin g.blocks, 1 ≤ i.val →
      (pc1ZRef g i).wf (pc1B0 g) ∧ (pc1ZRef g i).lp ∧
      wRefDepth (pc1Gs0 g) (pc1ZRef g i) ≤ ceilLog2 (g.blockSize (c1Perm g i)) ∧
      ∀ x : Word k n, evalWRef (embed x) (pc1Gs0 g) (pc1ZRef g i) = blockVal g x (c1Perm g i) := fun i hi => by
    have hlt1 : i.val - 1 < ((pc1IdxNZ g.blocks).map (c1Perm g)).length := by
      rw [List.length_map, hidxNZ_len]; have := i.isLt; omega
    have hlt2 : i.val - 1 < (pc1PZ g).2.length := by rw [hZ_len]; exact hlt1
    have hget_ref : pc1ZRef g i = (pc1PZ g).2[i.val - 1]'hlt2 := list_getD_eq_getElem _ _ _ hlt2
    have hget_r : ((pc1IdxNZ g.blocks).map (c1Perm g))[i.val - 1]'hlt1 = c1Perm g i := by
      rw [List.getElem_map, (pc1_filter_ge1_getElem g.blocks i hi).2 (by rw [hidxNZ_len]; have := i.isLt; omega)]
    obtain ⟨hwf_z, hdep_z, hev_z⟩ := hZ_get (i.val - 1) hlt1 hlt2
    change ((pc1PZ g).2[i.val - 1]'hlt2).wf (pc1PZ g).1.length at hwf_z
    rw [hget_r] at hdep_z hev_z
    rw [hget_ref]
    refine ⟨WRef.wf_mono (Nat.le_trans hleZN (Nat.le_trans hleNN0 hle_N0_0)) hwf_z,
      hZ_rlp _ (List.getElem_mem hlt2),
      by rw [hsufFromZ, wRefDepth_append_left (pc1PZ g).1 sufFromZ hwf_z]; exact hdep_z,
      fun x => by rw [hsufFromZ, evalWRef_append_left (embed x) (pc1PZ g).1 sufFromZ hwf_z]; exact hev_z x⟩
  have hn_prop : ∀ i : Fin g.blocks, 1 ≤ i.val →
      (pc1NRef g i).wf (pc1B0 g) ∧ (pc1NRef g i).lp ∧
      wRefDepth (pc1Gs0 g) (pc1NRef g i) ≤ ceilLog2 (g.blockSize (c1Perm g i)) ∧
      ∀ x : Word k n, evalWRef (embed x) (pc1Gs0 g) (pc1NRef g i) = Mk.invP (blockVal g x (c1Perm g i)) := fun i hi => by
    have hlt1 : i.val - 1 < ((pc1IdxNZ g.blocks).map (c1Perm g)).length := by
      rw [List.length_map, hidxNZ_len]; have := i.isLt; omega
    have hlt2 : i.val - 1 < (pc1PN g).2.length := by rw [hN_len]; exact hlt1
    have hget_ref : pc1NRef g i = (pc1PN g).2[i.val - 1]'hlt2 := list_getD_eq_getElem _ _ _ hlt2
    have hget_r : ((pc1IdxNZ g.blocks).map (c1Perm g))[i.val - 1]'hlt1 = c1Perm g i := by
      rw [List.getElem_map, (pc1_filter_ge1_getElem g.blocks i hi).2 (by rw [hidxNZ_len]; have := i.isLt; omega)]
    obtain ⟨hwf_n, hdep_n, hev_n⟩ := hN_get (i.val - 1) hlt1 hlt2
    change ((pc1PN g).2[i.val - 1]'hlt2).wf (pc1PN g).1.length at hwf_n
    rw [hget_r] at hdep_n hev_n
    rw [hget_ref]
    refine ⟨WRef.wf_mono (Nat.le_trans hleNN0 hle_N0_0) hwf_n,
      hN_rlp _ (List.getElem_mem hlt2),
      by rw [hsufFromN, wRefDepth_append_left (pc1PN g).1 sufFromN hwf_n]; exact hdep_n,
      fun x => by rw [hsufFromN, evalWRef_append_left (embed x) (pc1PN g).1 sufFromN hwf_n]; exact hev_n x⟩
  exact {
    hidxNZ_len := hidxNZ_len
    hidxGe2_len := hidxGe2_len
    hidxGe2_get := hidxGe2_get
    hgs0_len := hgs0_len
    hwf0 := hwf0
    hlp0 := hlp0
    hgs0_no_join := fun j hj => by
      by_cases hlt : j < (pc1PN0 g).1.length
      · rw [list_getElem_of_append hsufLR hj hlt]; exact hPN0_nj j hlt
      · exact hLR_nj j hj (Nat.le_of_not_lt hlt)
    hzRef_wf := fun i hi => ⟨(hz_prop i hi).1, (hz_prop i hi).2.1⟩
    hnRef_wf := fun i hi => ⟨(hn_prop i hi).1, (hn_prop i hi).2.1⟩
    hn0_wf := ⟨WRef.wf_mono hle_N0_0 hN0_rwf, hN0_rlp⟩
    hl_wf := ⟨hlwf, hllp⟩
    hr_wf := ⟨hrwf, hrlp⟩
    hzRef_dep := fun i hi => (hz_prop i hi).2.2.1
    hnRef_dep := fun i hi => (hn_prop i hi).2.2.1
    hn0_dep := by unfold pc1N0Ref; rw [hsufLR, wRefDepth_append_left (pc1PN0 g).1 sufLR hN0_rwf]; exact Nat.le_trans hN0_dep (hcl_blk_le (pc1R0 g))
    hl_dep := hldep
    hr_dep := hrdep
    hzRef_eval := fun x i hi => (hz_prop i hi).2.2.2 x
    hnRef_eval := fun x i hi => (hn_prop i hi).2.2.2 x
    hn0_eval := fun x => by unfold pc1N0Ref; rw [hsufLR, evalWRef_append_left (embed x) (pc1PN0 g).1 sufLR hN0_rwf]; exact hN0_ev x
    hevLR := hevLR
  }

private structure PC1WfSpec {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : Prop where
  hbV_eq : pc1BV g hb = pc1B0 g + 7
  hbP_eq : pc1BP g hb = pc1BV g hb + 5 * (g.blocks - 2)
  hgs3_len : (pc1Gs3 g hb).length = pc1BP g hb + (g.blocks - 1) * (g.blocks - 2)
  hbG_eq : pc1BG g hb = (pc1Gs3 g hb).length + (g.blocks - 2) + (g.blocks - 1) * (g.blocks - 2)
  hgs_len : (pc1Gs g hb).length = exactLeafPDagSize g
  hwf3 : wfWList (pc1Gs3 g hb)
  hwf : wfWList (pc1Gs g hb)
  hlp : lpWList (pc1Gs g hb)
  hout : (pc1OutRef g hb).wf (pc1Gs g hb).length
  hout_lp : (pc1OutRef g hb).lp
  hgs_from_0 : ∃ suf, pc1Gs g hb = pc1Gs0 g ++ suf
  hgs_from_3 : ∃ suf, pc1Gs g hb = pc1Gs3 g hb ++ suf
  hsufM : ∃ sufM, (pc1PM g hb).1 = pc1Gs3 g hb ++ sufM ∧ sufM.length = ((pc1VLoop g hb).2 ++ (pc1PairLoop g hb).2).length
  hM_nj : ∀ (j : Nat) (hj : j < (pc1Gs g hb).length), (pc1Gs3 g hb).length ≤ j → j < pc1BG g hb → ((pc1Gs g hb)[j]'hj).isJoin = false
  hM_eval : ∀ x : Word k n, evalWRef (embed x) (pc1Gs g hb) (pc1MRef g hb) =
    meetList (evalWRef (embed x) (pc1Gs3 g hb) (pc1F1Ref g))
      (((pc1VLoop g hb).2 ++ (pc1PairLoop g hb).2).map (fun p => evalWRef (embed x) (pc1Gs3 g hb) p.1))
  hvLoopR_eq : (pc1VLoop g hb).2 = (List.finRange (pc1IdxGe2 g.blocks).length).map (fun j =>
    let i := (pc1IdxGe2 g.blocks)[j.val]'j.isLt
    let dB := if i.val = 2 then pc1D0 g + 8 else ceilLog2 (g.blockSize (c1Perm g i)) + 4
    ((.inr (pc1BV g hb + 5 * j.val + 4), false), dB))
  hpLoopR_eq : (pc1PairLoop g hb).2 = (List.finRange (c1Pairs g.blocks).length).flatMap (fun j =>
    let p := (c1Pairs g.blocks)[j.val]'j.isLt
    let dNeg := if p.1.val = 1 ∧ p.2.val = 2 then pc1D0 g + 8 else 1
    [((.inr (pc1BP g hb + 2 * j.val), false), 1), ((.inr (pc1BP g hb + 2 * j.val + 1), false), dNeg)])
  hget_c1 : ∀ (t : Nat) (ht : t < 7) (hbd : pc1B0 g + t < (pc1Gs g hb).length),
    (pc1Gs g hb)[pc1B0 g + t]'hbd = (pc1Core1 g hb)[t]'(by simp [pc1Core1]; omega)
  hget_v : ∀ (q : Nat) (hq : q < (pc1IdxGe2 g.blocks).length) (t : Nat) (ht : t < 5)
      (hbd : pc1BV g hb + 5 * q + t < (pc1Gs g hb).length),
    (pc1Gs g hb)[pc1BV g hb + 5 * q + t]'hbd =
      (pc1BuildV g ((pc1IdxGe2 g.blocks)[q]'hq) (pc1BV g hb + 5 * q))[t]'(by unfold pc1BuildV; split <;> simp <;> omega)
  hget_p : ∀ (q : Nat) (hq : q < (c1Pairs g.blocks).length)
      (hbd0 : pc1BP g hb + 2 * q < (pc1Gs g hb).length)
      (hbd1 : pc1BP g hb + 2 * q + 1 < (pc1Gs g hb).length),
    (pc1Gs g hb)[pc1BP g hb + 2 * q]'hbd0 =
      ⟨true, pc1PURef g ((c1Pairs g.blocks)[q]'hq).2, pc1URef g ((c1Pairs g.blocks)[q]'hq).1⟩ ∧
    (pc1Gs g hb)[pc1BP g hb + 2 * q + 1]'hbd1 =
      (if ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2
       then ⟨true, pc1V2Ref g hb, pc1V1Ref g⟩
       else ⟨true, pc1PURef g ((c1Pairs g.blocks)[q]'hq).2, pc1PURef g ((c1Pairs g.blocks)[q]'hq).1⟩)
  hget_cG : ∀ (t : Nat) (ht : t < 3) (hbd : pc1BG g hb + t < (pc1Gs g hb).length),
    (pc1Gs g hb)[pc1BG g hb + t]'hbd = (pc1CoreG g hb)[t]'(by simp [pc1CoreG]; omega)
  hdep_out : wRefDepth (pc1Gs g hb) (pc1OutRef g hb) ≤ pc1D0 g + 13

private theorem pc1_wf_spec {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (pre : PC1PreSpec g) :
    PC1WfSpec g hb := by
  let p1 : Fin g.blocks := ⟨1, by omega⟩
  let ps : Fin g.blocks := ⟨g.blocks - 1, by omega⟩
  have hS_ge : g.mLen ≤ exactLeafPDagSize g + 1 ∧ 2 * g.mLen ≤ exactLeafPDagSize g ∧
      2 * (g.blocks - 1) * (g.blocks - 2) ≤ exactLeafPDagSize g + 1 := by
    have hmb := g.blocks_le_mLen
    have hbb : 9 ≤ g.blocks * g.blocks := Nat.mul_le_mul hb hb
    have h2bb : 2 * g.blocks * g.blocks = 2 * (g.blocks * g.blocks) := Nat.mul_assoc 2 g.blocks g.blocks
    have hbb_ge : (g.blocks - 1) * (g.blocks - 2) ≤ g.blocks * g.blocks := Nat.mul_le_mul (by omega) (by omega)
    have h2pair : 2 * (g.blocks - 1) * (g.blocks - 2) = 2 * ((g.blocks - 1) * (g.blocks - 2)) :=
      Nat.mul_assoc 2 (g.blocks - 1) (g.blocks - 2)
    have hge_b : 2 * g.blocks ≤ 2 * (g.blocks * g.blocks) := by
      have : g.blocks ≤ g.blocks * g.blocks := Nat.le_mul_of_pos_left g.blocks (by omega)
      omega
    unfold exactLeafPDagSize
    simp only [show g.blocks ≠ 1 by omega, show g.blocks ≠ 2 by omega, ite_false]
    by_cases hh : g.hLen = 0
    · simp only [hh, ite_true]
      by_cases hbm : g.blocks < g.mLen <;> simp only [hbm, ite_true, ite_false] <;> exact ⟨by omega, by omega, by omega⟩
    · simp only [hh, ite_false]; exact ⟨by omega, by omega, by omega⟩
  have hcl_blk_le : ∀ r : Fin g.blocks, ceilLog2 (g.blockSize r) ≤ pc1D0 g := fun r => by
    unfold pc1D0
    have h1 := single_le_sumNat g.blockSize (List.finRange g.blocks) (List.mem_finRange r)
    rw [g.sum_blockSize] at h1
    exact ceilLog2_mono (by omega)
  have hbV_eq : pc1BV g hb = pc1B0 g + 7 := by unfold pc1BV pc1Gs1 pc1Core1; rw [List.length_append]; simp; rfl
  have hwf1 : wfWList (pc1Gs1 g hb) ∧ lpWList (pc1Gs1 g hb) := by
    constructor
    · intro idx hidx
      by_cases hlt : idx < pc1B0 g
      · simp only [pc1Gs1, List.getElem_append_left hlt]; exact pre.hwf0 idx hlt
      · have hoff : idx - pc1B0 g < 7 := by
          unfold pc1Gs1 pc1Core1 at hidx; rw [List.length_append] at hidx; simp at hidx; unfold pc1B0 at hlt ⊢; omega
        rw [show (pc1Gs1 g hb)[idx]'hidx = (pc1Core1 g hb)[idx - pc1B0 g]'hoff from by
          unfold pc1Gs1; exact List.getElem_append_right (Nat.le_of_not_lt hlt)]
        have hge : pc1B0 g ≤ idx := Nat.le_of_not_lt hlt
        rcases (show idx - pc1B0 g = 0 ∨ idx - pc1B0 g = 1 ∨ idx - pc1B0 g = 2 ∨ idx - pc1B0 g = 3 ∨
          idx - pc1B0 g = 4 ∨ idx - pc1B0 g = 5 ∨ idx - pc1B0 g = 6 by omega) with h | h | h | h | h | h | h <;>
          simp only [h, pc1Core1, List.getElem_cons_zero, List.getElem_cons_succ]
        · exact ⟨trivial, WRef.wf_mono hge (pre.hzRef_wf ps (by dsimp [ps]; omega)).1⟩
        · exact ⟨trivial, WRef.wf_mono hge (pre.hnRef_wf ps (by dsimp [ps]; omega)).1⟩
        · exact ⟨WRef.wf_mono hge pre.hn0_wf.1, by simp [WRef.wf]; omega⟩
        · exact ⟨by simp [WRef.wf]; omega, by simp [WRef.wf]; omega⟩
        · exact ⟨WRef.wf_mono hge pre.hl_wf.1, by simp [WRef.wf]; omega⟩
        · exact ⟨WRef.wf_mono hge (pre.hnRef_wf p1 (by simp [p1])).1, by simp [WRef.wf]; omega⟩
        · exact ⟨WRef.wf_mono hge (pre.hzRef_wf p1 (by simp [p1])).1, by simp [WRef.wf]; omega⟩
    · intro idx hidx
      by_cases hlt : idx < pc1B0 g
      · simp only [pc1Gs1, List.getElem_append_left hlt]; exact pre.hlp0 idx hlt
      · have hoff : idx - pc1B0 g < 7 := by
          unfold pc1Gs1 pc1Core1 at hidx; rw [List.length_append] at hidx; simp at hidx; unfold pc1B0 at hlt ⊢; omega
        rw [show (pc1Gs1 g hb)[idx]'hidx = (pc1Core1 g hb)[idx - pc1B0 g]'hoff from by
          unfold pc1Gs1; exact List.getElem_append_right (Nat.le_of_not_lt hlt)]
        rcases (show idx - pc1B0 g = 0 ∨ idx - pc1B0 g = 1 ∨ idx - pc1B0 g = 2 ∨ idx - pc1B0 g = 3 ∨
          idx - pc1B0 g = 4 ∨ idx - pc1B0 g = 5 ∨ idx - pc1B0 g = 6 by omega) with h | h | h | h | h | h | h <;>
          simp only [h, pc1Core1, List.getElem_cons_zero, List.getElem_cons_succ]
        · exact ⟨trivial, (pre.hzRef_wf ps (by dsimp [ps]; omega)).2⟩
        · exact ⟨trivial, (pre.hnRef_wf ps (by dsimp [ps]; omega)).2⟩
        · exact ⟨pre.hn0_wf.2, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨pre.hl_wf.2, rfl⟩
        · exact ⟨(pre.hnRef_wf p1 (by simp [p1])).2, rfl⟩
        · exact ⟨(pre.hzRef_wf p1 (by simp [p1])).2, rfl⟩
  have hv_spec := pc1_foldl_buildV_spec g hb (pc1IdxGe2 g.blocks) [] []
  have hvLoop_len : (pc1VLoop g hb).1.length = 5 * (g.blocks - 2) := by
    change (pc1VLoop g hb).1.length = _; have h1 := hv_spec.1; rw [List.length_nil, Nat.zero_add, pre.hidxGe2_len] at h1; exact h1
  have hvLoopR_eq : (pc1VLoop g hb).2 = (List.finRange (pc1IdxGe2 g.blocks).length).map (fun j =>
      let i := (pc1IdxGe2 g.blocks)[j.val]'j.isLt
      let dB := if i.val = 2 then pc1D0 g + 8 else ceilLog2 (g.blockSize (c1Perm g i)) + 4
      ((.inr (pc1BV g hb + 5 * j.val + 4), false), dB)) := by
    have h2 := hv_spec.2.1; simp only [List.nil_append, List.length_nil, Nat.add_zero] at h2; exact h2
  have hbP_eq : pc1BP g hb = pc1BV g hb + 5 * (g.blocks - 2) := by
    unfold pc1BP pc1Gs2; rw [List.length_append, hvLoop_len]; rfl
  have hget_v2 : ∀ (q : Nat) (hq : q < (pc1IdxGe2 g.blocks).length) (t : Nat) (ht : t < 5)
      (hbd : pc1BV g hb + 5 * q + t < (pc1Gs2 g hb).length),
      (pc1Gs2 g hb)[pc1BV g hb + 5 * q + t]'hbd =
        (pc1BuildV g ((pc1IdxGe2 g.blocks)[q]'hq) (pc1BV g hb + 5 * q))[t]'(by unfold pc1BuildV; split <;> simp <;> omega) := fun q hq t ht hbd => by
    unfold pc1Gs2 at hbd ⊢
    rw [List.getElem_append_right (show (pc1Gs1 g hb).length ≤ pc1BV g hb + 5 * q + t by unfold pc1BV; omega)]
    have hidx_eq : pc1BV g hb + 5 * q + t - (pc1Gs1 g hb).length = 5 * q + t := by unfold pc1BV; omega
    have hlt_v : 5 * q + t < (pc1VLoop g hb).1.length := by rw [hvLoop_len, ← pre.hidxGe2_len]; omega
    have hq_opt := hv_spec.2.2.2 q hq t ht
    simp only [List.length_nil, Nat.zero_add, Nat.add_zero] at hq_opt
    have hget_opt : (pc1VLoop g hb).1[5 * q + t]? = some ((pc1VLoop g hb).1[5 * q + t]'hlt_v) := List.getElem?_eq_getElem hlt_v
    have heq_s := hget_opt.symm.trans hq_opt
    have hsub : (pc1VLoop g hb).1[pc1BV g hb + 5 * q + t - (pc1Gs1 g hb).length]'(by omega) = (pc1VLoop g hb).1[5 * q + t]'hlt_v := by congr 1
    rw [hsub]; exact Option.some.inj heq_s
  have hwf2 : wfWList (pc1Gs2 g hb) ∧ lpWList (pc1Gs2 g hb) := by
    constructor
    · intro idx hidx
      by_cases hlt : idx < pc1BV g hb
      · simp only [pc1Gs2, List.getElem_append_left hlt]; exact hwf1.1 idx hlt
      · let q := (idx - pc1BV g hb) / 5
        let t := (idx - pc1BV g hb) % 5
        have hq : q < (pc1IdxGe2 g.blocks).length := by rw [pre.hidxGe2_len]; change idx < pc1BP g hb at hidx; rw [hbP_eq] at hidx; dsimp [q]; omega
        have ht : t < 5 := Nat.mod_lt _ (by omega)
        have hidx_eq : idx = pc1BV g hb + 5 * q + t := by dsimp [q, t]; omega
        have hget : (pc1Gs2 g hb)[idx]'hidx = (pc1BuildV g ((pc1IdxGe2 g.blocks)[q]'hq) (pc1BV g hb + 5 * q))[t]'(by unfold pc1BuildV; split <;> simp <;> omega) := by
          have h1 : (pc1Gs2 g hb)[idx]'hidx = (pc1Gs2 g hb)[pc1BV g hb + 5 * q + t]'(by omega) := by congr 1
          rw [h1]; exact hget_v2 q hq t ht _
        rw [hget]
        have hi_val := congrArg Fin.val (pre.hidxGe2_get q hq); dsimp only at hi_val
        have hge0 : pc1B0 g ≤ idx := by omega
        have hprev1 : 1 ≤ (⟨((pc1IdxGe2 g.blocks)[q]'hq).val - 1, by omega⟩ : Fin g.blocks).val := by dsimp only; omega
        unfold pc1BuildV
        by_cases h2 : ((pc1IdxGe2 g.blocks)[q]'hq).val = 2
        · simp only [h2, ite_true]
          have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
          rcases htc with h | h | h | h | h <;> simp only [h, List.getElem_cons_zero, List.getElem_cons_succ]
          · exact ⟨WRef.wf_mono hge0 pre.hn0_wf.1, WRef.wf_mono hge0 (pre.hzRef_wf _ (by dsimp only; omega)).1⟩
          · exact ⟨WRef.wf_mono hge0 pre.hn0_wf.1, by simp [pc1V1Ref, WRef.wf]; omega⟩
          · exact ⟨WRef.wf_mono hge0 (pre.hnRef_wf _ (by omega)).1, by simp [WRef.wf]; omega⟩
          · exact ⟨by simp [WRef.wf]; omega, by simp [WRef.wf]; omega⟩
          · exact ⟨WRef.wf_mono hge0 (pre.hzRef_wf _ (by omega)).1, by simp [WRef.wf]; omega⟩
        · simp only [h2, ite_false]
          have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
          rcases htc with h | h | h | h | h <;> simp only [h, List.getElem_cons_zero, List.getElem_cons_succ]
          · exact ⟨trivial, trivial⟩
          · exact ⟨trivial, trivial⟩
          · exact ⟨WRef.wf_mono hge0 (pre.hnRef_wf _ (by omega)).1, by simp [WRef.wf]; omega⟩
          · exact ⟨by simp [WRef.wf]; omega, by simp [WRef.wf]; omega⟩
          · exact ⟨WRef.wf_mono hge0 (pre.hzRef_wf _ (by omega)).1, by simp [WRef.wf]; omega⟩
    · intro idx hidx
      by_cases hlt : idx < pc1BV g hb
      · simp only [pc1Gs2, List.getElem_append_left hlt]; exact hwf1.2 idx hlt
      · let q := (idx - pc1BV g hb) / 5
        let t := (idx - pc1BV g hb) % 5
        have hq : q < (pc1IdxGe2 g.blocks).length := by rw [pre.hidxGe2_len]; change idx < pc1BP g hb at hidx; rw [hbP_eq] at hidx; dsimp [q]; omega
        have ht : t < 5 := Nat.mod_lt _ (by omega)
        have hidx_eq : idx = pc1BV g hb + 5 * q + t := by dsimp [q, t]; omega
        have hget : (pc1Gs2 g hb)[idx]'hidx = (pc1BuildV g ((pc1IdxGe2 g.blocks)[q]'hq) (pc1BV g hb + 5 * q))[t]'(by unfold pc1BuildV; split <;> simp <;> omega) := by
          have h1 : (pc1Gs2 g hb)[idx]'hidx = (pc1Gs2 g hb)[pc1BV g hb + 5 * q + t]'(by omega) := by congr 1
          rw [h1]; exact hget_v2 q hq t ht _
        rw [hget]
        have hi_val := congrArg Fin.val (pre.hidxGe2_get q hq); dsimp only at hi_val
        have hprev1 : 1 ≤ (⟨((pc1IdxGe2 g.blocks)[q]'hq).val - 1, by omega⟩ : Fin g.blocks).val := by dsimp only; omega
        unfold pc1BuildV
        by_cases h2 : ((pc1IdxGe2 g.blocks)[q]'hq).val = 2
        · simp only [h2, ite_true]
          have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
          rcases htc with h | h | h | h | h <;> simp only [h, List.getElem_cons_zero, List.getElem_cons_succ]
          · exact ⟨pre.hn0_wf.2, (pre.hzRef_wf _ (by dsimp only; omega)).2⟩
          · exact ⟨pre.hn0_wf.2, rfl⟩
          · exact ⟨(pre.hnRef_wf _ (by omega)).2, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨(pre.hzRef_wf _ (by omega)).2, rfl⟩
        · simp only [h2, ite_false]
          have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
          rcases htc with h | h | h | h | h <;> simp only [h, List.getElem_cons_zero, List.getElem_cons_succ]
          · exact ⟨trivial, trivial⟩
          · exact ⟨trivial, trivial⟩
          · exact ⟨(pre.hnRef_wf _ (by omega)).2, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨(pre.hzRef_wf _ (by omega)).2, rfl⟩
  have hp_spec := pc1_foldl_pairLoop_spec g hb (c1Pairs g.blocks) [] []
  have h2c := c1Pairs_length_twice g.blocks (by omega)
  have hpLoop_len : (pc1PairLoop g hb).1.length = (g.blocks - 1) * (g.blocks - 2) := by
    have h1 := hp_spec.1; rw [List.length_nil, Nat.zero_add] at h1; change (pc1PairLoop g hb).1.length = _ at h1; omega
  have hpLoopR_eq : (pc1PairLoop g hb).2 = (List.finRange (c1Pairs g.blocks).length).flatMap (fun j =>
      let p := (c1Pairs g.blocks)[j.val]'j.isLt
      let dNeg := if p.1.val = 1 ∧ p.2.val = 2 then pc1D0 g + 8 else 1
      [((.inr (pc1BP g hb + 2 * j.val), false), 1), ((.inr (pc1BP g hb + 2 * j.val + 1), false), dNeg)]) := by
    have h2 := hp_spec.2.1; simp only [List.nil_append, List.length_nil, Nat.add_zero] at h2; exact h2
  have hgs3_len : (pc1Gs3 g hb).length = pc1BP g hb + (g.blocks - 1) * (g.blocks - 2) := by
    unfold pc1Gs3; rw [List.length_append, hpLoop_len]; rfl
  have hget_p3 : ∀ (q : Nat) (hq : q < (c1Pairs g.blocks).length)
      (hbd0 : pc1BP g hb + 2 * q < (pc1Gs3 g hb).length)
      (hbd1 : pc1BP g hb + 2 * q + 1 < (pc1Gs3 g hb).length),
      (pc1Gs3 g hb)[pc1BP g hb + 2 * q]'hbd0 =
        ⟨true, pc1PURef g ((c1Pairs g.blocks)[q]'hq).2, pc1URef g ((c1Pairs g.blocks)[q]'hq).1⟩ ∧
      (pc1Gs3 g hb)[pc1BP g hb + 2 * q + 1]'hbd1 =
        (if ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2
         then ⟨true, pc1V2Ref g hb, pc1V1Ref g⟩
         else ⟨true, pc1PURef g ((c1Pairs g.blocks)[q]'hq).2, pc1PURef g ((c1Pairs g.blocks)[q]'hq).1⟩) := fun q hq hbd0 hbd1 => by
    have hopt := hp_spec.2.2.2 q hq; simp only [List.length_nil, Nat.zero_add] at hopt
    have hlt0 : 2 * q < (pc1PairLoop g hb).1.length := by rw [hpLoop_len]; omega
    have hlt1 : 2 * q + 1 < (pc1PairLoop g hb).1.length := by rw [hpLoop_len]; omega
    constructor
    · unfold pc1Gs3 at hbd0 ⊢; rw [List.getElem_append_right (show (pc1Gs2 g hb).length ≤ pc1BP g hb + 2 * q by unfold pc1BP; omega)]
      have hsub : (pc1PairLoop g hb).1[pc1BP g hb + 2 * q - (pc1Gs2 g hb).length]'(by unfold pc1BP; omega) = (pc1PairLoop g hb).1[2 * q]'hlt0 := by
        congr 1; unfold pc1BP; omega
      rw [hsub]; exact Option.some.inj ((List.getElem?_eq_getElem hlt0).symm.trans hopt.1)
    · unfold pc1Gs3 at hbd1 ⊢; rw [List.getElem_append_right (show (pc1Gs2 g hb).length ≤ pc1BP g hb + 2 * q + 1 by unfold pc1BP; omega)]
      have hsub : (pc1PairLoop g hb).1[pc1BP g hb + 2 * q + 1 - (pc1Gs2 g hb).length]'(by unfold pc1BP; omega) = (pc1PairLoop g hb).1[2 * q + 1]'hlt1 := by
        congr 1; unfold pc1BP; omega
      rw [hsub]; exact Option.some.inj ((List.getElem?_eq_getElem hlt1).symm.trans hopt.2)
  have hwf3 : wfWList (pc1Gs3 g hb) ∧ lpWList (pc1Gs3 g hb) := by
    constructor
    · intro idx hidx
      by_cases hlt : idx < pc1BP g hb
      · simp only [pc1Gs3, List.getElem_append_left hlt]; exact hwf2.1 idx hlt
      · let q := (idx - pc1BP g hb) / 2
        have hq : q < (c1Pairs g.blocks).length := by dsimp [q]; omega
        have hbd0 : pc1BP g hb + 2 * q < (pc1Gs3 g hb).length := by omega
        have hbd1 : pc1BP g hb + 2 * q + 1 < (pc1Gs3 g hb).length := by omega
        by_cases hev : (idx - pc1BP g hb) % 2 = 0
        · have hidx_eq : idx = pc1BP g hb + 2 * q := by dsimp [q]; omega
          have h1 : (pc1Gs3 g hb)[idx]'hidx = (pc1Gs3 g hb)[pc1BP g hb + 2 * q]'hbd0 := by congr 1
          rw [h1, (hget_p3 q hq hbd0 hbd1).1]; exact ⟨trivial, trivial⟩
        · have hidx_eq : idx = pc1BP g hb + 2 * q + 1 := by dsimp [q]; omega
          have h1 : (pc1Gs3 g hb)[idx]'hidx = (pc1Gs3 g hb)[pc1BP g hb + 2 * q + 1]'hbd1 := by congr 1
          rw [h1, (hget_p3 q hq hbd0 hbd1).2]
          split
          · exact ⟨by simp [pc1V2Ref, WRef.wf]; omega, by simp [pc1V1Ref, WRef.wf]; omega⟩
          · exact ⟨trivial, trivial⟩
    · intro idx hidx
      by_cases hlt : idx < pc1BP g hb
      · simp only [pc1Gs3, List.getElem_append_left hlt]; exact hwf2.2 idx hlt
      · let q := (idx - pc1BP g hb) / 2
        have hq : q < (c1Pairs g.blocks).length := by dsimp [q]; omega
        have hbd0 : pc1BP g hb + 2 * q < (pc1Gs3 g hb).length := by omega
        have hbd1 : pc1BP g hb + 2 * q + 1 < (pc1Gs3 g hb).length := by omega
        by_cases hev : (idx - pc1BP g hb) % 2 = 0
        · have hidx_eq : idx = pc1BP g hb + 2 * q := by dsimp [q]; omega
          have h1 : (pc1Gs3 g hb)[idx]'hidx = (pc1Gs3 g hb)[pc1BP g hb + 2 * q]'hbd0 := by congr 1
          rw [h1, (hget_p3 q hq hbd0 hbd1).1]; exact ⟨trivial, trivial⟩
        · have hidx_eq : idx = pc1BP g hb + 2 * q + 1 := by dsimp [q]; omega
          have h1 : (pc1Gs3 g hb)[idx]'hidx = (pc1Gs3 g hb)[pc1BP g hb + 2 * q + 1]'hbd1 := by congr 1
          rw [h1, (hget_p3 q hq hbd0 hbd1).2]
          split
          · exact ⟨rfl, rfl⟩
          · exact ⟨trivial, trivial⟩
  -- Depth bounds inside `pc1Gs3` for Core 1, V-loop, and Pair-loop!
  have hgs3_from_0 : pc1Gs3 g hb = pc1Gs0 g ++ (pc1Core1 g hb ++ (pc1VLoop g hb).1 ++ (pc1PairLoop g hb).1) := by
    unfold pc1Gs3 pc1Gs2 pc1Gs1; simp [List.append_assoc]
  have hgs3_from_1 : pc1Gs3 g hb = pc1Gs1 g hb ++ ((pc1VLoop g hb).1 ++ (pc1PairLoop g hb).1) := by
    unfold pc1Gs3 pc1Gs2; simp [List.append_assoc]
  have hgs3_from_2 : pc1Gs3 g hb = pc1Gs2 g hb ++ (pc1PairLoop g hb).1 := rfl
  have hdep_z3 : ∀ i : Fin g.blocks, 1 ≤ i.val → wRefDepth (pc1Gs3 g hb) (pc1ZRef g i) ≤ ceilLog2 (g.blockSize (c1Perm g i)) := fun i hi => by
    rw [hgs3_from_0, wRefDepth_append_left (pc1Gs0 g) _ (pre.hzRef_wf i hi).1]; exact pre.hzRef_dep i hi
  have hdep_n3 : ∀ i : Fin g.blocks, 1 ≤ i.val → wRefDepth (pc1Gs3 g hb) (pc1NRef g i) ≤ ceilLog2 (g.blockSize (c1Perm g i)) := fun i hi => by
    rw [hgs3_from_0, wRefDepth_append_left (pc1Gs0 g) _ (pre.hnRef_wf i hi).1]; exact pre.hnRef_dep i hi
  have hdep_n03 : wRefDepth (pc1Gs3 g hb) (pc1N0Ref g) ≤ pc1D0 g := by
    rw [hgs3_from_0, wRefDepth_append_left (pc1Gs0 g) _ pre.hn0_wf.1]; exact pre.hn0_dep
  have hdep_l3 : wRefDepth (pc1Gs3 g hb) (pc1LRef g) ≤ pc1D0 g := by
    rw [hgs3_from_0, wRefDepth_append_left (pc1Gs0 g) _ pre.hl_wf.1]; exact pre.hl_dep
  have hdep_r3 : wRefDepth (pc1Gs3 g hb) (pc1RRef g) ≤ pc1D0 g := by
    rw [hgs3_from_0, wRefDepth_append_left (pc1Gs0 g) _ pre.hr_wf.1]; exact pre.hr_dep
  have hget_c1_3 : ∀ (t : Nat) (ht : t < 7) (hbd : pc1B0 g + t < (pc1Gs3 g hb).length),
      (pc1Gs3 g hb)[pc1B0 g + t]'hbd = (pc1Core1 g hb)[t]'(by simp [pc1Core1]; omega) := fun t ht hbd => by
    have hlt1 : pc1B0 g + t < (pc1Gs1 g hb).length := by change _ < pc1BV g hb; omega
    rw [list_getElem_of_append hgs3_from_1 hbd hlt1]
    unfold pc1Gs1 at hlt1 ⊢; rw [List.getElem_append_right (show (pc1Gs0 g).length ≤ pc1B0 g + t by unfold pc1B0; omega)]
    congr 1; unfold pc1B0; omega
  have hdep_c1 :
      wGateDepth (pc1Gs3 g hb) (pc1B0 g + 3) ≤ pc1D0 g + 3 ∧
      wGateDepth (pc1Gs3 g hb) (pc1B0 g + 5) ≤ pc1D0 g + 5 ∧
      wGateDepth (pc1Gs3 g hb) (pc1B0 g + 6) ≤ pc1D0 g + 6 := by
    have hbd : ∀ t < 7, pc1B0 g + t < (pc1Gs3 g hb).length := fun t ht => by omega
    have d0 : wGateDepth (pc1Gs3 g hb) (pc1B0 g + 0) ≤ pc1D0 g + 1 := by
      rw [wGateDepth_eq_step _ hwf3.1 _ (hbd 0 (by omega)), hget_c1_3 0 (by omega) _]
      dsimp only [pc1Core1, List.getElem_cons_zero]
      have h1 := Nat.le_trans (hdep_z3 ps (by dsimp [ps]; omega)) (hcl_blk_le _)
      change 1 + max 0 (wRefDepth (pc1Gs3 g hb) (pc1ZRef g ps)) ≤ _; omega
    have d1 : wGateDepth (pc1Gs3 g hb) (pc1B0 g + 1) ≤ pc1D0 g + 1 := by
      rw [wGateDepth_eq_step _ hwf3.1 _ (hbd 1 (by omega)), hget_c1_3 1 (by omega) _]
      dsimp only [pc1Core1, List.getElem_cons_succ, List.getElem_cons_zero]
      have h1 := Nat.le_trans (hdep_n3 ps (by dsimp [ps]; omega)) (hcl_blk_le _)
      change 1 + max 0 (wRefDepth (pc1Gs3 g hb) (pc1NRef g ps)) ≤ _; omega
    have d2 : wGateDepth (pc1Gs3 g hb) (pc1B0 g + 2) ≤ pc1D0 g + 2 := by
      rw [wGateDepth_eq_step _ hwf3.1 _ (hbd 2 (by omega)), hget_c1_3 2 (by omega) _]
      dsimp only [pc1Core1, List.getElem_cons_succ, List.getElem_cons_zero]
      change 1 + max (wRefDepth (pc1Gs3 g hb) (pc1N0Ref g)) (wGateDepth (pc1Gs3 g hb) (pc1B0 g + 0)) ≤ _; omega
    have d3 : wGateDepth (pc1Gs3 g hb) (pc1B0 g + 3) ≤ pc1D0 g + 3 := by
      rw [wGateDepth_eq_step _ hwf3.1 _ (hbd 3 (by omega)), hget_c1_3 3 (by omega) _]
      simp only [pc1Core1, List.getElem_cons_succ, List.getElem_cons_zero, wRefDepth]; omega
    have d4 : wGateDepth (pc1Gs3 g hb) (pc1B0 g + 4) ≤ pc1D0 g + 4 := by
      rw [wGateDepth_eq_step _ hwf3.1 _ (hbd 4 (by omega)), hget_c1_3 4 (by omega) _]
      dsimp only [pc1Core1, List.getElem_cons_succ, List.getElem_cons_zero]
      change 1 + max (wRefDepth (pc1Gs3 g hb) (pc1LRef g)) (wGateDepth (pc1Gs3 g hb) (pc1B0 g + 3)) ≤ _; omega
    have d5 : wGateDepth (pc1Gs3 g hb) (pc1B0 g + 5) ≤ pc1D0 g + 5 := by
      rw [wGateDepth_eq_step _ hwf3.1 _ (hbd 5 (by omega)), hget_c1_3 5 (by omega) _]
      dsimp only [pc1Core1, List.getElem_cons_succ, List.getElem_cons_zero]
      have h1 := Nat.le_trans (hdep_n3 p1 (by simp [p1])) (hcl_blk_le _)
      change 1 + max (wRefDepth (pc1Gs3 g hb) (pc1NRef g p1)) (wGateDepth (pc1Gs3 g hb) (pc1B0 g + 4)) ≤ _; omega
    have d6 : wGateDepth (pc1Gs3 g hb) (pc1B0 g + 6) ≤ pc1D0 g + 6 := by
      rw [wGateDepth_eq_step _ hwf3.1 _ (hbd 6 (by omega)), hget_c1_3 6 (by omega) _]
      dsimp only [pc1Core1, List.getElem_cons_succ, List.getElem_cons_zero]
      have h1 := Nat.le_trans (hdep_z3 p1 (by simp [p1])) (hcl_blk_le _)
      change 1 + max (wRefDepth (pc1Gs3 g hb) (pc1ZRef g p1)) (wGateDepth (pc1Gs3 g hb) (pc1B0 g + 5)) ≤ _; omega
    exact ⟨d3, d5, d6⟩
  have hget_v3 : ∀ (q : Nat) (hq : q < (pc1IdxGe2 g.blocks).length) (t : Nat) (ht : t < 5)
      (hbd : pc1BV g hb + 5 * q + t < (pc1Gs3 g hb).length),
      (pc1Gs3 g hb)[pc1BV g hb + 5 * q + t]'hbd =
        (pc1BuildV g ((pc1IdxGe2 g.blocks)[q]'hq) (pc1BV g hb + 5 * q))[t]'(by unfold pc1BuildV; split <;> simp <;> omega) := fun q hq t ht hbd => by
    have hlt2 : pc1BV g hb + 5 * q + t < (pc1Gs2 g hb).length := by change _ < pc1BP g hb; rw [pre.hidxGe2_len] at hq; omega
    rw [list_getElem_of_append hgs3_from_2 hbd hlt2]; exact hget_v2 q hq t ht hlt2
  have hdep_v : ∀ (q : Nat) (hq : q < (pc1IdxGe2 g.blocks).length),
      let i := (pc1IdxGe2 g.blocks)[q]'hq
      wGateDepth (pc1Gs3 g hb) (pc1BV g hb + 5 * q + 3) ≤
        (if i.val = 2 then pc1D0 g + 7 else ceilLog2 (g.blockSize (c1Perm g i)) + 3) ∧
      wGateDepth (pc1Gs3 g hb) (pc1BV g hb + 5 * q + 4) ≤
        (if i.val = 2 then pc1D0 g + 8 else ceilLog2 (g.blockSize (c1Perm g i)) + 4) := fun q hq => by
    have hi_val := congrArg Fin.val (pre.hidxGe2_get q hq); dsimp only at hi_val
    have hbd : ∀ t < 5, pc1BV g hb + 5 * q + t < (pc1Gs3 g hb).length := fun t ht => by rw [pre.hidxGe2_len] at hq; omega
    have hprev1 : 1 ≤ (⟨((pc1IdxGe2 g.blocks)[q]'hq).val - 1, by omega⟩ : Fin g.blocks).val := by dsimp only; omega
    by_cases h2 : ((pc1IdxGe2 g.blocks)[q]'hq).val = 2
    · simp only [h2, ite_true]
      have d0 : wGateDepth (pc1Gs3 g hb) (pc1BV g hb + 5 * q + 0) ≤ pc1D0 g + 1 := by
        rw [wGateDepth_eq_step _ hwf3.1 _ (hbd 0 (by omega)), hget_v3 q hq 0 (by omega) _]
        simp only [pc1BuildV, h2, ite_true, List.getElem_cons_zero]
        have hz := Nat.le_trans (hdep_z3 ⟨2 - 1, by omega⟩ (by dsimp only; omega)) (hcl_blk_le _)
        change 1 + max (wRefDepth (pc1Gs3 g hb) (pc1N0Ref g)) (wRefDepth (pc1Gs3 g hb) (pc1ZRef g ⟨2 - 1, by omega⟩)) ≤ _; omega
      have d1 : wGateDepth (pc1Gs3 g hb) (pc1BV g hb + 5 * q + 1) ≤ pc1D0 g + 6 := by
        rw [wGateDepth_eq_step _ hwf3.1 _ (hbd 1 (by omega)), hget_v3 q hq 1 (by omega) _]
        simp only [pc1BuildV, h2, ite_true, List.getElem_cons_succ, List.getElem_cons_zero]
        have := hdep_c1.2.1
        change 1 + max (wRefDepth (pc1Gs3 g hb) (pc1N0Ref g)) (wGateDepth (pc1Gs3 g hb) (pc1B0 g + 5)) ≤ _; omega
      have d2 : wGateDepth (pc1Gs3 g hb) (pc1BV g hb + 5 * q + 2) ≤ pc1D0 g + 2 := by
        rw [wGateDepth_eq_step _ hwf3.1 _ (hbd 2 (by omega)), hget_v3 q hq 2 (by omega) _]
        simp only [pc1BuildV, h2, ite_true, List.getElem_cons_succ, List.getElem_cons_zero]
        have hn := Nat.le_trans (hdep_n3 ((pc1IdxGe2 g.blocks)[q]'hq) (by omega)) (hcl_blk_le _)
        change 1 + max (wRefDepth (pc1Gs3 g hb) (pc1NRef g ((pc1IdxGe2 g.blocks)[q]'hq))) (wGateDepth (pc1Gs3 g hb) (pc1BV g hb + 5 * q + 0)) ≤ _; omega
      have d3 : wGateDepth (pc1Gs3 g hb) (pc1BV g hb + 5 * q + 3) ≤ pc1D0 g + 7 := by
        rw [wGateDepth_eq_step _ hwf3.1 _ (hbd 3 (by omega)), hget_v3 q hq 3 (by omega) _]
        simp only [pc1BuildV, h2, ite_true, List.getElem_cons_succ, List.getElem_cons_zero, wRefDepth]; omega
      have d4 : wGateDepth (pc1Gs3 g hb) (pc1BV g hb + 5 * q + 4) ≤ pc1D0 g + 8 := by
        rw [wGateDepth_eq_step _ hwf3.1 _ (hbd 4 (by omega)), hget_v3 q hq 4 (by omega) _]
        simp only [pc1BuildV, h2, ite_true, List.getElem_cons_succ, List.getElem_cons_zero]
        have hz := Nat.le_trans (hdep_z3 ((pc1IdxGe2 g.blocks)[q]'hq) (by omega)) (hcl_blk_le _)
        change 1 + max (wRefDepth (pc1Gs3 g hb) (pc1ZRef g ((pc1IdxGe2 g.blocks)[q]'hq))) (wGateDepth (pc1Gs3 g hb) (pc1BV g hb + 5 * q + 3)) ≤ _; omega
      exact ⟨d3, d4⟩
    · simp only [h2, ite_false]
      have d0 : wGateDepth (pc1Gs3 g hb) (pc1BV g hb + 5 * q + 0) ≤ 1 := by
        rw [wGateDepth_eq_step _ hwf3.1 _ (hbd 0 (by omega)), hget_v3 q hq 0 (by omega) _]
        simp only [pc1BuildV, h2, ite_false, List.getElem_cons_zero, pc1PU0Ref, pc1URef, wRefDepth]; omega
      have d1 : wGateDepth (pc1Gs3 g hb) (pc1BV g hb + 5 * q + 1) ≤ 1 := by
        rw [wGateDepth_eq_step _ hwf3.1 _ (hbd 1 (by omega)), hget_v3 q hq 1 (by omega) _]
        simp only [pc1BuildV, h2, ite_false, List.getElem_cons_succ, List.getElem_cons_zero, pc1PU0Ref, pc1PURef, wRefDepth]; omega
      have d2 : wGateDepth (pc1Gs3 g hb) (pc1BV g hb + 5 * q + 2) ≤ ceilLog2 (g.blockSize (c1Perm g ((pc1IdxGe2 g.blocks)[q]'hq))) + 2 := by
        rw [wGateDepth_eq_step _ hwf3.1 _ (hbd 2 (by omega)), hget_v3 q hq 2 (by omega) _]
        simp only [pc1BuildV, h2, ite_false, List.getElem_cons_succ, List.getElem_cons_zero]
        have hn := hdep_n3 ((pc1IdxGe2 g.blocks)[q]'hq) (by omega)
        change 1 + max (wRefDepth (pc1Gs3 g hb) (pc1NRef g ((pc1IdxGe2 g.blocks)[q]'hq))) (wGateDepth (pc1Gs3 g hb) (pc1BV g hb + 5 * q + 0)) ≤ _; omega
      have d3 : wGateDepth (pc1Gs3 g hb) (pc1BV g hb + 5 * q + 3) ≤ ceilLog2 (g.blockSize (c1Perm g ((pc1IdxGe2 g.blocks)[q]'hq))) + 3 := by
        rw [wGateDepth_eq_step _ hwf3.1 _ (hbd 3 (by omega)), hget_v3 q hq 3 (by omega) _]
        simp only [pc1BuildV, h2, ite_false, List.getElem_cons_succ, List.getElem_cons_zero, wRefDepth]; omega
      have d4 : wGateDepth (pc1Gs3 g hb) (pc1BV g hb + 5 * q + 4) ≤ ceilLog2 (g.blockSize (c1Perm g ((pc1IdxGe2 g.blocks)[q]'hq))) + 4 := by
        rw [wGateDepth_eq_step _ hwf3.1 _ (hbd 4 (by omega)), hget_v3 q hq 4 (by omega) _]
        simp only [pc1BuildV, h2, ite_false, List.getElem_cons_succ, List.getElem_cons_zero]
        have hz := hdep_z3 ((pc1IdxGe2 g.blocks)[q]'hq) (by omega)
        change 1 + max (wRefDepth (pc1Gs3 g hb) (pc1ZRef g ((pc1IdxGe2 g.blocks)[q]'hq))) (wGateDepth (pc1Gs3 g hb) (pc1BV g hb + 5 * q + 3)) ≤ _; omega
      exact ⟨d3, d4⟩
  have hdep_v2 : wGateDepth (pc1Gs3 g hb) (pc1BV g hb + 3) ≤ pc1D0 g + 7 := by
    have hq0 : 0 < (pc1IdxGe2 g.blocks).length := by rw [pre.hidxGe2_len]; omega
    have h0 := (hdep_v 0 hq0).1
    have hv0 : ((pc1IdxGe2 g.blocks)[0]'hq0).val = 2 := congrArg Fin.val (pre.hidxGe2_get 0 hq0)
    simpa only [hv0, ite_true, Nat.mul_zero, Nat.add_zero] using h0
  have hM_refs_ok : ∀ p ∈ (pc1VLoop g hb).2 ++ (pc1PairLoop g hb).2,
      p.1.wf (pc1Gs3 g hb).length ∧ wRefDepth (pc1Gs3 g hb) p.1 ≤ p.2 ∧ p.1.lp := by
    intro p hp
    rcases List.mem_append.mp hp with hm1 | hm2
    · rw [hvLoopR_eq] at hm1
      rcases List.mem_map.mp hm1 with ⟨j, _, rfl⟩
      refine ⟨by simp [WRef.wf]; have hj := j.isLt; have hlen := pre.hidxGe2_len; omega, ?_, rfl⟩
      simp only [wRefDepth]; exact (hdep_v j.val j.isLt).2
    · rw [hpLoopR_eq] at hm2
      rcases List.mem_flatMap.mp hm2 with ⟨j, _, hm⟩
      have hbd0 : pc1BP g hb + 2 * j.val < (pc1Gs3 g hb).length := by have := j.isLt; omega
      have hbd1 : pc1BP g hb + 2 * j.val + 1 < (pc1Gs3 g hb).length := by have := j.isLt; omega
      cases hm with
      | head =>
          refine ⟨by simp [WRef.wf]; exact hbd0, ?_, rfl⟩
          simp only [wRefDepth]; rw [wGateDepth_eq_step _ hwf3.1 _ hbd0, (hget_p3 j.val j.isLt hbd0 hbd1).1]
          simp only [pc1PURef, pc1URef, wRefDepth]; omega
      | tail _ hm' =>
          cases hm' with
          | head =>
              refine ⟨by simp [WRef.wf]; exact hbd1, ?_, rfl⟩
              simp only [wRefDepth]; rw [wGateDepth_eq_step _ hwf3.1 _ hbd1, (hget_p3 j.val j.isLt hbd0 hbd1).2]
              by_cases h12 : ((c1Pairs g.blocks)[j.val]'j.isLt).1.val = 1 ∧ ((c1Pairs g.blocks)[j.val]'j.isLt).2.val = 2
              · simp only [h12, and_self, ite_true, pc1V2Ref, pc1V1Ref, wRefDepth]
                have := hdep_c1.2.1; omega
              · simp only [h12, ite_false, pc1PURef, wRefDepth]; omega
          | tail _ hnil => cases hnil
  have hF1_ok : (pc1F1Ref g).wf (pc1Gs3 g hb).length ∧ wRefDepth (pc1Gs3 g hb) (pc1F1Ref g) ≤ pc1D0 g + 6 :=
    ⟨by simp [pc1F1Ref, WRef.wf]; omega, by simp only [pc1F1Ref, wRefDepth]; exact hdep_c1.2.2⟩
  obtain ⟨⟨sufM, hsufM, hlenM⟩, hM_wf, hM_rwf, hM_dep, hM_ev⟩ :=
    pushMeetWKraft_spec (pc1Gs3 g hb) (pc1F1Ref g, pc1D0 g + 6) ((pc1VLoop g hb).2 ++ (pc1PairLoop g hb).2)
      hwf3.1 hF1_ok (fun p hp => ⟨(hM_refs_ok p hp).1, (hM_refs_ok p hp).2.1⟩)
  change (pc1PM g hb).1 = pc1Gs3 g hb ++ sufM at hsufM
  change wfWList (pc1PM g hb).1 at hM_wf
  change (pc1MRef g hb).wf (pc1PM g hb).1.length at hM_rwf
  change wRefDepth (pc1PM g hb).1 (pc1MRef g hb) ≤ _ at hM_dep
  have hM_lnj := pushMeetWKraft_lp_and_no_join (pc1Gs3 g hb) (pc1F1Ref g, pc1D0 g + 6)
    ((pc1VLoop g hb).2 ++ (pc1PairLoop g hb).2) hwf3.1 hF1_ok (fun p hp => ⟨(hM_refs_ok p hp).1, (hM_refs_ok p hp).2.1⟩)
  have ⟨hM_lp, hM_rlp⟩ := hM_lnj.1 hwf3.2 rfl (fun p hp => (hM_refs_ok p hp).2.2)
  change lpWList (pc1PM g hb).1 at hM_lp
  change (pc1MRef g hb).lp at hM_rlp
  have hM_nj_loc : ∀ (j : Nat) (hj : j < (pc1PM g hb).1.length), (pc1Gs3 g hb).length ≤ j → ((pc1PM g hb).1[j]'hj).isJoin = false := hM_lnj.2
  -- Bound the Kraft weight of `M` to get `wRefDepth (pc1PM g hb).1 (pc1MRef g hb) ≤ pc1D0 g + 11`!
  have hV_wt : sumNat (fun p : WRef n × Nat => 2 ^ p.2) (pc1VLoop g hb).2 ≤ 2 ^ (pc1D0 g + 8) + 32 * g.mLen := by
    rw [hvLoopR_eq]
    have hmap_sum : sumNat (fun p : WRef n × Nat => 2 ^ p.2)
        ((List.finRange (pc1IdxGe2 g.blocks).length).map (fun j =>
          let i := (pc1IdxGe2 g.blocks)[j.val]'j.isLt
          let dB := if i.val = 2 then pc1D0 g + 8 else ceilLog2 (g.blockSize (c1Perm g i)) + 4
          ((.inr (pc1BV g hb + 5 * j.val + 4), false), dB))) =
        sumNat (fun i : Fin g.blocks => if i.val = 2 then 2 ^ (pc1D0 g + 8) else 2 ^ (ceilLog2 (g.blockSize (c1Perm g i)) + 4))
          (pc1IdxGe2 g.blocks) := by
      have hgen : ∀ (l : List (Fin g.blocks)) (f : Fin g.blocks → Nat),
          sumNat (fun j : Fin l.length => f (l[j.val]'j.isLt)) (List.finRange l.length) = sumNat f l := fun l f => by
        induction l with
        | nil => rfl
        | cons a tl ih =>
            simp only [List.length_cons, List.finRange_succ, sumNat, Fin.val_zero, List.getElem_cons_zero]
            have hsm : ∀ (u : List (Fin tl.length)),
                sumNat (fun j : Fin (tl.length + 1) => f ((a :: tl)[j.val]'j.isLt)) (u.map Fin.succ) =
                sumNat (fun j : Fin tl.length => f (tl[j.val]'j.isLt)) u := fun u => by
              induction u with | nil => rfl | cons x xs ihu => simp [sumNat, ihu]
            rw [hsm, ih]
      have hmap_fn : ∀ {α β : Type} (l : List α) (h : α → β) (w : β → Nat),
          sumNat w (l.map h) = sumNat (fun a => w (h a)) l := fun l h w => by
        induction l with | nil => rfl | cons a tl ih => simp [sumNat, ih]
      rw [hmap_fn]
      have hcongr : sumNat (fun j : Fin (pc1IdxGe2 g.blocks).length =>
          2 ^ (if ((pc1IdxGe2 g.blocks)[j.val]'j.isLt).val = 2 then pc1D0 g + 8 else ceilLog2 (g.blockSize (c1Perm g ((pc1IdxGe2 g.blocks)[j.val]'j.isLt))) + 4))
          (List.finRange (pc1IdxGe2 g.blocks).length) =
        sumNat (fun j : Fin (pc1IdxGe2 g.blocks).length =>
          if ((pc1IdxGe2 g.blocks)[j.val]'j.isLt).val = 2 then 2 ^ (pc1D0 g + 8) else 2 ^ (ceilLog2 (g.blockSize (c1Perm g ((pc1IdxGe2 g.blocks)[j.val]'j.isLt))) + 4))
          (List.finRange (pc1IdxGe2 g.blocks).length) := by
        apply sumNat_congr; intro j _; split <;> rfl
      rw [hcongr]
      exact hgen (pc1IdxGe2 g.blocks) (fun i => if i.val = 2 then 2 ^ (pc1D0 g + 8) else 2 ^ (ceilLog2 (g.blockSize (c1Perm g i)) + 4))
    rw [hmap_sum]
    have hsplit_le : sumNat (fun i : Fin g.blocks => if i.val = 2 then 2 ^ (pc1D0 g + 8) else 2 ^ (ceilLog2 (g.blockSize (c1Perm g i)) + 4)) (pc1IdxGe2 g.blocks) ≤
        sumNat (fun i : Fin g.blocks => (if i.val = 2 then 2 ^ (pc1D0 g + 8) else 0) + 32 * g.blockSize (c1Perm g i)) (pc1IdxGe2 g.blocks) := by
      apply sumNat_le; intro i _
      by_cases h2 : i.val = 2
      · simp only [h2, ite_true]; omega
      · simp only [h2, ite_false, Nat.zero_add]
        have hlt := pow_ceilLog2_lt_two_mul (g.blockSize_pos (c1Perm g i))
        have h16 : 2 ^ 4 = 16 := rfl
        rw [Nat.pow_add, h16]; omega
    rw [sumNat_add] at hsplit_le
    have hpart1 : sumNat (fun i : Fin g.blocks => if i.val = 2 then 2 ^ (pc1D0 g + 8) else 0) (pc1IdxGe2 g.blocks) ≤ 2 ^ (pc1D0 g + 8) := by
      have hge2_eq := pc1_filter_ge2_eq g.blocks
      have hnd : (pc1IdxGe2 g.blocks).Nodup := (List.nodup_finRange g.blocks).filter _
      have hmem2 : (⟨2, by omega⟩ : Fin g.blocks) ∈ pc1IdxGe2 g.blocks :=
        List.mem_filter.mpr ⟨List.mem_finRange _, by simp⟩
      have hcongr : sumNat (fun i : Fin g.blocks => if i.val = 2 then 2 ^ (pc1D0 g + 8) else 0) (pc1IdxGe2 g.blocks) =
          sumNat (fun i : Fin g.blocks => if i = ⟨2, by omega⟩ then 2 ^ (pc1D0 g + 8) else 0) (pc1IdxGe2 g.blocks) := by
        apply sumNat_congr; intro i _
        by_cases h2 : i.val = 2
        · have heq : i = ⟨2, by omega⟩ := Fin.ext h2; simp [heq]
        · have hne : i ≠ ⟨2, by omega⟩ := fun h => h2 (congrArg Fin.val h); simp [h2, hne]
      rw [hcongr, sumNat_ite_eq_of_mem ⟨2, by omega⟩ _ _ hnd hmem2]
      exact Nat.le_refl _
    have hpart2 : sumNat (fun i : Fin g.blocks => 32 * g.blockSize (c1Perm g i)) (pc1IdxGe2 g.blocks) ≤ 32 * g.mLen := by
      have hmul : ∀ (l : List (Fin g.blocks)), sumNat (fun i => 32 * g.blockSize (c1Perm g i)) l =
          32 * sumNat (fun i => g.blockSize (c1Perm g i)) l := fun l => by
        induction l with | nil => rfl | cons a tl ih => simp [sumNat, ih, Nat.mul_add]
      rw [hmul]
      have hsub_le : sumNat (fun i => g.blockSize (c1Perm g i)) (pc1IdxGe2 g.blocks) ≤
          sumNat (fun i => g.blockSize (c1Perm g i)) (List.finRange g.blocks) := by
        unfold pc1IdxGe2
        have hgen : ∀ (l : List (Fin g.blocks)) (p : Fin g.blocks → Bool) (f : Fin g.blocks → Nat),
            sumNat f (l.filter p) ≤ sumNat f l := fun l p f => by
          induction l with
          | nil => exact Nat.le_refl 0
          | cons a tl ih => simp only [List.filter_cons]; cases p a <;> simp [sumNat] <;> omega
        exact hgen _ _ _
      have hbij := sumNat_c1Perm_eq g g.blockSize
      rw [hbij, g.sum_blockSize] at hsub_le
      exact Nat.mul_le_mul_left 32 hsub_le
    omega
  have hP_wt : sumNat (fun p : WRef n × Nat => 2 ^ p.2) (pc1PairLoop g hb).2 ≤
      2 ^ (pc1D0 g + 8) + 2 * (g.blocks - 1) * (g.blocks - 2) := by
    rw [hpLoopR_eq]
    have hfm_sum : ∀ (l : List (Fin (c1Pairs g.blocks).length)),
        sumNat (fun p : WRef n × Nat => 2 ^ p.2) (l.flatMap (fun j =>
          let p := (c1Pairs g.blocks)[j.val]'j.isLt
          let dNeg := if p.1.val = 1 ∧ p.2.val = 2 then pc1D0 g + 8 else 1
          [((.inr (pc1BP g hb + 2 * j.val), false), 1), ((.inr (pc1BP g hb + 2 * j.val + 1), false), dNeg)])) =
        sumNat (fun j : Fin (c1Pairs g.blocks).length =>
          let p := (c1Pairs g.blocks)[j.val]'j.isLt
          2 + (if p.1.val = 1 ∧ p.2.val = 2 then 2 ^ (pc1D0 g + 8) else 2)) l := fun l => by
      induction l with
      | nil => rfl
      | cons j tl ih =>
          simp only [List.flatMap_cons, sumNat_append, ih, sumNat]
          split <;> omega
    rw [hfm_sum]
    have hgen : ∀ (l : List (Fin g.blocks × Fin g.blocks)) (f : Fin g.blocks × Fin g.blocks → Nat),
        sumNat (fun j : Fin l.length => f (l[j.val]'j.isLt)) (List.finRange l.length) = sumNat f l := fun l f => by
      induction l with
      | nil => rfl
      | cons a tl ih =>
          simp only [List.length_cons, List.finRange_succ, sumNat, Fin.val_zero, List.getElem_cons_zero]
          have hsm : ∀ (u : List (Fin tl.length)),
              sumNat (fun j : Fin (tl.length + 1) => f ((a :: tl)[j.val]'j.isLt)) (u.map Fin.succ) =
              sumNat (fun j : Fin tl.length => f (tl[j.val]'j.isLt)) u := fun u => by
            induction u with | nil => rfl | cons x xs ihu => simp [sumNat, ihu]
          rw [hsm, ih]
    rw [hgen (c1Pairs g.blocks) (fun p => 2 + if p.1.val = 1 ∧ p.2.val = 2 then 2 ^ (pc1D0 g + 8) else 2)]
    have hle_sp : sumNat (fun p : Fin g.blocks × Fin g.blocks => 2 + if p.1.val = 1 ∧ p.2.val = 2 then 2 ^ (pc1D0 g + 8) else 2) (c1Pairs g.blocks) ≤
        sumNat (fun p : Fin g.blocks × Fin g.blocks => (if p = (⟨1, by omega⟩, ⟨2, by omega⟩) then 2 ^ (pc1D0 g + 8) else 0) + 4) (c1Pairs g.blocks) := by
      apply sumNat_le; intro p _
      by_cases h12 : p.1.val = 1 ∧ p.2.val = 2
      · have heq : p = (⟨1, by omega⟩, ⟨2, by omega⟩) := Prod.ext (Fin.ext h12.1) (Fin.ext h12.2)
        simp only [and_self, heq, ite_true]; omega
      · have hne : p ≠ (⟨1, by omega⟩, ⟨2, by omega⟩) := fun h => h12 ⟨congrArg (fun q => q.1.val) h, congrArg (fun q => q.2.val) h⟩
        simp only [h12, hne, ite_false]; omega
    conv at hle_sp =>
      rhs
      rw [sumNat_add, sumNat_const, sumNat_ite_eq_of_mem (⟨1, by omega⟩, ⟨2, by omega⟩) _ _ (c1Pairs_nodup g.blocks)
          ((mem_c1Pairs_iff ⟨1, by omega⟩ ⟨2, by omega⟩).mpr ⟨by simp, by simp⟩)]
    have h4len : (c1Pairs g.blocks).length * 4 = 2 * (g.blocks - 1) * (g.blocks - 2) := by
      rw [Nat.mul_assoc]; omega
    omega
  have hM_dep_le : wRefDepth (pc1PM g hb).1 (pc1MRef g hb) ≤ pc1D0 g + 11 := by
    have hwt_sum : 2 ^ (pc1D0 g + 6) + sumNat (fun p : WRef n × Nat => 2 ^ p.2) ((pc1VLoop g hb).2 ++ (pc1PairLoop g hb).2) ≤
        (exactLeafPDagSize g + 1) * 2 ^ 11 := by
      rw [sumNat_append]
      have hpow0 : 2 ^ pc1D0 g < 2 * (exactLeafPDagSize g + 1) := pow_ceilLog2_lt_two_mul (by omega)
      have h6 : 2 ^ (pc1D0 g + 6) = 2 ^ pc1D0 g * 64 := by rw [Nat.pow_add]
      have h8 : 2 ^ (pc1D0 g + 8) = 2 ^ pc1D0 g * 256 := by rw [Nat.pow_add]
      have h11 : (exactLeafPDagSize g + 1) * 2 ^ 11 = (exactLeafPDagSize g + 1) * 2048 := rfl
      omega
    exact Nat.le_trans hM_dep (Nat.le_trans (ceilLog2_mono hwt_sum) ceilLog2_mul_pow_le)
  have hvLoopR_len : (pc1VLoop g hb).2.length = g.blocks - 2 := by rw [hvLoopR_eq]; simp [pre.hidxGe2_len]
  have hpLoopR_len : (pc1PairLoop g hb).2.length = (g.blocks - 1) * (g.blocks - 2) := by
    rw [hpLoopR_eq]
    have hfm_len : ∀ (l : List (Fin (c1Pairs g.blocks).length)),
        (l.flatMap (fun j =>
          let p := (c1Pairs g.blocks)[j.val]'j.isLt
          let dNeg := if p.1.val = 1 ∧ p.2.val = 2 then pc1D0 g + 8 else 1
          [(((.inr (pc1BP g hb + 2 * j.val), false) : WRef n), 1), (((.inr (pc1BP g hb + 2 * j.val + 1), false) : WRef n), dNeg)])).length = 2 * l.length := fun l => by
      induction l with | nil => rfl | cons _ tl ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
    rw [hfm_len, List.length_finRange]; omega
  have hbG_eq : pc1BG g hb = (pc1Gs3 g hb).length + (g.blocks - 2) + (g.blocks - 1) * (g.blocks - 2) := by
    unfold pc1BG; rw [hsufM, List.length_append, hlenM, List.length_append, hvLoopR_len, hpLoopR_len]; omega
  have hgs_len : (pc1Gs g hb).length = exactLeafPDagSize g := by
    unfold pc1Gs pc1CoreG; rw [List.length_append]; simp only [List.length_cons, List.length_nil]
    change pc1BG g hb + 3 = exactLeafPDagSize g
    rw [hbG_eq, hgs3_len, hbP_eq, hbV_eq, pre.hgs0_len]
    have hmb := g.blocks_le_mLen
    have hbb : (g.blocks - 1) * (g.blocks - 2) = g.blocks * g.blocks - 3 * g.blocks + 2 := by
      have h1 : (g.blocks - 1) * (g.blocks - 2) + (g.blocks - 1) * 2 = (g.blocks - 1) * g.blocks := by
        rw [← Nat.mul_add]; congr 1; omega
      have h2 : (g.blocks - 1) * g.blocks + g.blocks = g.blocks * g.blocks := by
        have := Nat.succ_mul (g.blocks - 1) g.blocks
        have hsub : (g.blocks - 1).succ = g.blocks := by omega
        rw [hsub] at this; exact this.symm
      have h3 : 3 * g.blocks ≤ g.blocks * g.blocks := Nat.mul_le_mul_right g.blocks hb
      omega
    have h2bb : 2 * g.blocks * g.blocks = 2 * (g.blocks * g.blocks) := Nat.mul_assoc 2 g.blocks g.blocks
    have h3b : 3 * g.blocks ≤ g.blocks * g.blocks := Nat.mul_le_mul_right g.blocks hb
    unfold exactLeafPDagSize
    simp only [show g.blocks ≠ 1 by omega, show g.blocks ≠ 2 by omega, ite_false]
    by_cases hh : g.hLen = 0
    · simp only [hh, true_and, ite_true]
      by_cases hbm : g.blocks < g.mLen <;> simp only [hbm, ite_true, ite_false] <;> omega
    · simp only [hh, ite_false, false_and, ite_false]; omega
  have hle0G : pc1B0 g ≤ pc1BG g hb := by omega
  have hwf : wfWList (pc1Gs g hb) ∧ lpWList (pc1Gs g hb) := by
    constructor
    · intro idx hidx
      by_cases hlt : idx < pc1BG g hb
      · simp only [pc1Gs, List.getElem_append_left hlt]; exact hM_wf idx hlt
      · have hoff : idx - pc1BG g hb < 3 := by
          unfold pc1Gs pc1CoreG at hidx; rw [List.length_append] at hidx; simp at hidx; unfold pc1BG at hlt ⊢; omega
        rw [show (pc1Gs g hb)[idx]'hidx = (pc1CoreG g hb)[idx - pc1BG g hb]'hoff from by
          unfold pc1Gs; exact List.getElem_append_right (Nat.le_of_not_lt hlt)]
        have hge : pc1BG g hb ≤ idx := Nat.le_of_not_lt hlt
        rcases (show idx - pc1BG g hb = 0 ∨ idx - pc1BG g hb = 1 ∨ idx - pc1BG g hb = 2 by omega) with h | h | h <;>
          simp only [h, pc1CoreG, List.getElem_cons_zero, List.getElem_cons_succ]
        · exact ⟨WRef.wf_mono (Nat.le_trans hle0G hge) pre.hr_wf.1, WRef.wf_mono hge hM_rwf⟩
        · exact ⟨by simp [pc1QRef, WRef.wf]; omega, WRef.wf_mono hge hM_rwf⟩
        · exact ⟨by simp [WRef.wf]; omega, by simp [WRef.wf]; omega⟩
    · intro idx hidx
      by_cases hlt : idx < pc1BG g hb
      · simp only [pc1Gs, List.getElem_append_left hlt]; exact hM_lp idx hlt
      · have hoff : idx - pc1BG g hb < 3 := by
          unfold pc1Gs pc1CoreG at hidx; rw [List.length_append] at hidx; simp at hidx; unfold pc1BG at hlt ⊢; omega
        rw [show (pc1Gs g hb)[idx]'hidx = (pc1CoreG g hb)[idx - pc1BG g hb]'hoff from by
          unfold pc1Gs; exact List.getElem_append_right (Nat.le_of_not_lt hlt)]
        rcases (show idx - pc1BG g hb = 0 ∨ idx - pc1BG g hb = 1 ∨ idx - pc1BG g hb = 2 by omega) with h | h | h <;>
          simp only [h, pc1CoreG, List.getElem_cons_zero, List.getElem_cons_succ]
        · exact ⟨pre.hr_wf.2, hM_rlp⟩
        · exact ⟨rfl, hM_rlp⟩
        · exact ⟨rfl, rfl⟩
  have hgs_from_3 : pc1Gs g hb = pc1Gs3 g hb ++ (sufM ++ pc1CoreG g hb) := by
    unfold pc1Gs; rw [hsufM, List.append_assoc]
  have hgs_from_0 : pc1Gs g hb = pc1Gs0 g ++ ((pc1Core1 g hb ++ (pc1VLoop g hb).1 ++ (pc1PairLoop g hb).1) ++ (sufM ++ pc1CoreG g hb)) := by
    rw [hgs_from_3, hgs3_from_0, List.append_assoc]
  have hget_cG : ∀ (t : Nat) (ht : t < 3) (hbd : pc1BG g hb + t < (pc1Gs g hb).length),
      (pc1Gs g hb)[pc1BG g hb + t]'hbd = (pc1CoreG g hb)[t]'(by simp [pc1CoreG]; omega) := fun t ht hbd => by
    unfold pc1Gs at hbd ⊢; rw [List.getElem_append_right (show (pc1PM g hb).1.length ≤ pc1BG g hb + t by unfold pc1BG; omega)]
    congr 1; unfold pc1BG; omega
  have hdep_out : wRefDepth (pc1Gs g hb) (pc1OutRef g hb) ≤ pc1D0 g + 13 := by
    have hlenG : (pc1Gs g hb).length = pc1BG g hb + 3 := by unfold pc1Gs pc1CoreG pc1BG; rw [List.length_append]; simp
    have hR_depG : wRefDepth (pc1Gs g hb) (pc1RRef g) ≤ pc1D0 g := by
      rw [hgs_from_3, wRefDepth_append_left (pc1Gs3 g hb) _ (WRef.wf_mono (by omega : pc1B0 g ≤ (pc1Gs3 g hb).length) pre.hr_wf.1)]
      exact hdep_r3
    have hQ_depG : wRefDepth (pc1Gs g hb) (pc1QRef g) ≤ pc1D0 g + 3 := by
      rw [hgs_from_3, wRefDepth_append_left (pc1Gs3 g hb) _ (by simp [pc1QRef, WRef.wf]; omega)]
      simp only [pc1QRef, wRefDepth]; exact hdep_c1.1
    have hM_depG : wRefDepth (pc1Gs g hb) (pc1MRef g hb) ≤ pc1D0 g + 11 := by
      unfold pc1Gs; rw [wRefDepth_append_left (pc1PM g hb).1 (pc1CoreG g hb) hM_rwf]; exact hM_dep_le
    have d0 : wGateDepth (pc1Gs g hb) (pc1BG g hb + 0) ≤ pc1D0 g + 12 := by
      rw [wGateDepth_eq_step _ hwf.1 _ (by omega), hget_cG 0 (by omega) _]
      dsimp only [pc1CoreG, List.getElem_cons_zero]
      change 1 + max (wRefDepth (pc1Gs g hb) (pc1RRef g)) (wRefDepth (pc1Gs g hb) (pc1MRef g hb)) ≤ _; omega
    have d1 : wGateDepth (pc1Gs g hb) (pc1BG g hb + 1) ≤ pc1D0 g + 12 := by
      rw [wGateDepth_eq_step _ hwf.1 _ (by omega), hget_cG 1 (by omega) _]
      dsimp only [pc1CoreG, List.getElem_cons_succ, List.getElem_cons_zero]
      change 1 + max (wRefDepth (pc1Gs g hb) (pc1QRef g)) (wRefDepth (pc1Gs g hb) (pc1MRef g hb)) ≤ _; omega
    simp only [pc1OutRef, wRefDepth]
    rw [wGateDepth_eq_step _ hwf.1 _ (by omega), hget_cG 2 (by omega) _]
    simp only [pc1CoreG, List.getElem_cons_succ, List.getElem_cons_zero, wRefDepth]; omega
  exact {
    hbV_eq := hbV_eq
    hbP_eq := hbP_eq
    hgs3_len := hgs3_len
    hbG_eq := hbG_eq
    hgs_len := hgs_len
    hwf3 := hwf3.1
    hwf := hwf.1
    hlp := hwf.2
    hout := by simp [pc1OutRef, WRef.wf]; unfold pc1Gs pc1CoreG pc1BG; rw [List.length_append]; simp
    hout_lp := rfl
    hgs_from_0 := ⟨_, hgs_from_0⟩
    hgs_from_3 := ⟨_, hgs_from_3⟩
    hsufM := ⟨sufM, hsufM, hlenM⟩
    hM_nj := fun j hj hge hlt => by
      have hget : (pc1Gs g hb)[j]'hj = (pc1PM g hb).1[j]'hlt := List.getElem_append_left hlt
      rw [hget]; exact hM_nj_loc j hlt hge
    hM_eval := fun x => by
      unfold pc1Gs
      rw [evalWRef_append_left (embed x) (pc1PM g hb).1 (pc1CoreG g hb) hM_rwf]
      exact hM_ev k (embed x)
    hvLoopR_eq := hvLoopR_eq
    hpLoopR_eq := hpLoopR_eq
    hget_c1 := fun t ht hbd => by
      have hlt3 : pc1B0 g + t < (pc1Gs3 g hb).length := by omega
      rw [list_getElem_of_append hgs_from_3 hbd hlt3]; exact hget_c1_3 t ht hlt3
    hget_v := fun q hq t ht hbd => by
      have hlt3 : pc1BV g hb + 5 * q + t < (pc1Gs3 g hb).length := by rw [pre.hidxGe2_len] at hq; omega
      rw [list_getElem_of_append hgs_from_3 hbd hlt3]; exact hget_v3 q hq t ht hlt3
    hget_p := fun q hq hbd0 hbd1 => by
      have hlt0 : pc1BP g hb + 2 * q < (pc1Gs3 g hb).length := by omega
      have hlt1 : pc1BP g hb + 2 * q + 1 < (pc1Gs3 g hb).length := by omega
      rw [list_getElem_of_append hgs_from_3 hbd0 hlt0, list_getElem_of_append hgs_from_3 hbd1 hlt1]
      exact hget_p3 q hq hlt0 hlt1
    hget_cG := hget_cG
    hdep_out := hdep_out
  }

/-- **Regime D (`b ≥ 3`, ALL `h ≥ 0`, `P1-14` Breakthrough)**:
    Parallelized Construction C1 (`buildParallelLeafPC1Gates`) achieves simultaneous exact optimal
    `leaf-P` size `exactLeafPDagSize g`, target-prunedness, every cross bucket of size `1`,
    and binary depth `≤ ceilLog2 (d.size + 1) + 14`! -/
theorem theorem_H_leafP_b_ge3 {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) :
    ∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ IsTargetPruned (embed g.rep) d ∧
      d.size = exactLeafPDagSize g ∧ dagDepth d ≤ ceilLog2 (d.size + 1) + 14 ∧
      (∀ r1 r2 : Fin g.blocks, r1.val < r2.val → ∀ flip : Bool, crossDag (p := 0) g d r1 r2 flip = 1) := by
  have pre := pc1_pre_spec g hb
  have wf := pc1_wf_spec g hb pre
  let res := buildParallelLeafPC1Gates g hb
  have hwf : wfWList res.1 := wf.hwf
  have hout : res.2.wf res.1.length := wf.hout
  let d : Dag n := compileDag res.1 hwf res.2 hout
  have hd_eq : d = compileDag (pc1Gs g hb) wf.hwf (pc1OutRef g hb) wf.hout := rfl
  let p0 : Fin g.blocks := ⟨0, by omega⟩
  let p1 : Fin g.blocks := ⟨1, by omega⟩
  let p2 : Fin g.blocks := ⟨2, by omega⟩
  let ps : Fin g.blocks := ⟨g.blocks - 1, by omega⟩
  obtain ⟨suf0, hsuf0⟩ := wf.hgs_from_0
  obtain ⟨suf3, hsuf3⟩ := wf.hgs_from_3
  have hG_len : (pc1Gs g hb).length = pc1BG g hb + 3 := by unfold pc1Gs pc1CoreG pc1BG; rw [List.length_append]; simp
  have hstep_gs : ∀ (x : Word k n) (idx : Nat) (hidx : idx < (pc1Gs g hb).length),
      evalWList (embed x) (pc1Gs g hb) idx =
        if ((pc1Gs g hb)[idx]'hidx).isJoin then
          Mk.join (evalWRef (embed x) (pc1Gs g hb) ((pc1Gs g hb)[idx]'hidx).l)
                  (evalWRef (embed x) (pc1Gs g hb) ((pc1Gs g hb)[idx]'hidx).r)
        else
          Mk.meet (evalWRef (embed x) (pc1Gs g hb) ((pc1Gs g hb)[idx]'hidx).l)
                  (evalWRef (embed x) (pc1Gs g hb) ((pc1Gs g hb)[idx]'hidx).r) := fun x idx hidx => by
    have h1 := eval_compileDag_gate (embed x) (pc1Gs g hb) wf.hwf (pc1OutRef g hb) wf.hout idx hidx
    rw [← h1, evalDagGate_eq (embed x) (compileDag (pc1Gs g hb) wf.hwf (pc1OutRef g hb) wf.hout) ⟨idx, hidx⟩]
    have href : ∀ (r : WRef n) (hr : r.wf idx),
        evalDagRef (embed x) (compileDag (pc1Gs g hb) wf.hwf (pc1OutRef g hb) wf.hout) (Nat.le_of_lt hidx) (r.toDagRef hr) =
        evalWRef (embed x) (pc1Gs g hb) r := by
      intro r hr; rcases r with ⟨_ | m, f⟩; rfl
      simp only [WRef.toDagRef, evalDagRef, evalWRef]
      rw [eval_compileDag_gate (embed x) (pc1Gs g hb) wf.hwf (pc1OutRef g hb) wf.hout m (Nat.lt_trans hr hidx)]
    change (if ((pc1Gs g hb)[idx]'hidx).isJoin then
      Mk.join (evalDagRef (embed x) _ (Nat.le_of_lt hidx) (((pc1Gs g hb)[idx]'hidx).l.toDagRef (wf.hwf idx hidx).1))
              (evalDagRef (embed x) _ (Nat.le_of_lt hidx) (((pc1Gs g hb)[idx]'hidx).r.toDagRef (wf.hwf idx hidx).2))
    else
      Mk.meet (evalDagRef (embed x) _ (Nat.le_of_lt hidx) (((pc1Gs g hb)[idx]'hidx).l.toDagRef (wf.hwf idx hidx).1))
              (evalDagRef (embed x) _ (Nat.le_of_lt hidx) (((pc1Gs g hb)[idx]'hidx).r.toDagRef (wf.hwf idx hidx).2))) = _
    rw [href _ (wf.hwf idx hidx).1, href _ (wf.hwf idx hidx).2]
  have hev_z : ∀ (x : Word k n) (i : Fin g.blocks), 1 ≤ i.val →
      evalWRef (embed x) (pc1Gs g hb) (pc1ZRef g i) = blockVal g x (c1Perm g i) := fun x i hi => by
    rw [hsuf0, evalWRef_append_left _ (pc1Gs0 g) suf0 (pre.hzRef_wf i hi).1, pre.hzRef_eval x i hi]
  have hev_n : ∀ (x : Word k n) (i : Fin g.blocks), 1 ≤ i.val →
      evalWRef (embed x) (pc1Gs g hb) (pc1NRef g i) = Mk.invP (blockVal g x (c1Perm g i)) := fun x i hi => by
    rw [hsuf0, evalWRef_append_left _ (pc1Gs0 g) suf0 (pre.hnRef_wf i hi).1, pre.hnRef_eval x i hi]
  have hev_n0 : ∀ x : Word k n, evalWRef (embed x) (pc1Gs g hb) (pc1N0Ref g) = Mk.invP (blockVal g x (pc1R0 g)) := fun x => by
    rw [hsuf0, evalWRef_append_left _ (pc1Gs0 g) suf0 pre.hn0_wf.1, pre.hn0_eval x]
  have hev_L : ∀ x : Word k n, evalWRef (embed x) (pc1Gs g hb) (pc1LRef g) = c1ValL g x := fun x => by
    rw [hsuf0, evalWRef_append_left _ (pc1Gs0 g) suf0 pre.hl_wf.1, (pre.hevLR x).1]
  have hev_R : ∀ x : Word k n, evalWRef (embed x) (pc1Gs g hb) (pc1RRef g) = c1ValR g x := fun x => by
    rw [hsuf0, evalWRef_append_left _ (pc1Gs0 g) suf0 pre.hr_wf.1, (pre.hevLR x).2]
  have hev_c1 : ∀ x : Word k n,
      evalWList (embed x) (pc1Gs g hb) (pc1B0 g + 3) = c1QSem g hb x ∧
      evalWList (embed x) (pc1Gs g hb) (pc1B0 g + 4) = c1USem g hb x ∧
      evalWList (embed x) (pc1Gs g hb) (pc1B0 g + 5) = c1V1Sem g hb x ∧
      evalWList (embed x) (pc1Gs g hb) (pc1B0 g + 6) = c1FSem g hb x p1 := fun x => by
    have hbd : ∀ t < 7, pc1B0 g + t < (pc1Gs g hb).length := fun t ht => by
      have := wf.hbV_eq; have := wf.hbP_eq; have := wf.hgs3_len; have := wf.hbG_eq; omega
    have g0 : evalWList (embed x) (pc1Gs g hb) (pc1B0 g + 0) = Mk.join (embed x (g.repCoord (pc1R0 g))) (blockVal g x (c1Perm g ps)) := by
      rw [hstep_gs x _ (hbd 0 (by omega)), wf.hget_c1 0 (by omega) _]
      simp only [pc1Core1, List.getElem_cons_zero, ite_true]; rw [hev_z x ps (by dsimp [ps]; omega)]; rfl
    have g1 : evalWList (embed x) (pc1Gs g hb) (pc1B0 g + 1) = Mk.join (embed x (g.repCoord (pc1R0 g))) (Mk.invP (blockVal g x (c1Perm g ps))) := by
      rw [hstep_gs x _ (hbd 1 (by omega)), wf.hget_c1 1 (by omega) _]
      simp only [pc1Core1, List.getElem_cons_succ, List.getElem_cons_zero, ite_true]; rw [hev_n x ps (by dsimp [ps]; omega)]; rfl
    have g2 : evalWList (embed x) (pc1Gs g hb) (pc1B0 g + 2) = Mk.meet (Mk.invP (blockVal g x (pc1R0 g))) (Mk.join (embed x (g.repCoord (pc1R0 g))) (blockVal g x (c1Perm g ps))) := by
      rw [hstep_gs x _ (hbd 2 (by omega)), wf.hget_c1 2 (by omega) _]
      simp only [pc1Core1, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
      rw [hev_n0 x]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, g0]
    have g3 : evalWList (embed x) (pc1Gs g hb) (pc1B0 g + 3) = c1QSem g hb x := by
      rw [hstep_gs x _ (hbd 3 (by omega)), wf.hget_c1 3 (by omega) _]
      simp only [pc1Core1, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool, g2, g1]; rfl
    have g4 : evalWList (embed x) (pc1Gs g hb) (pc1B0 g + 4) = c1USem g hb x := by
      rw [hstep_gs x _ (hbd 4 (by omega)), wf.hget_c1 4 (by omega) _]
      simp only [pc1Core1, List.getElem_cons_succ, List.getElem_cons_zero, ite_true]
      rw [hev_L x]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, g3]; rfl
    have g5 : evalWList (embed x) (pc1Gs g hb) (pc1B0 g + 5) = c1V1Sem g hb x := by
      rw [hstep_gs x _ (hbd 5 (by omega)), wf.hget_c1 5 (by omega) _]
      simp only [pc1Core1, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
      rw [hev_n x p1 (by simp [p1])]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, g4]; rfl
    have g6 : evalWList (embed x) (pc1Gs g hb) (pc1B0 g + 6) = c1FSem g hb x p1 := by
      rw [hstep_gs x _ (hbd 6 (by omega)), wf.hget_c1 6 (by omega) _]
      simp only [pc1Core1, List.getElem_cons_succ, List.getElem_cons_zero, ite_true]
      rw [hev_z x p1 (by simp [p1])]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, g5]
      unfold c1FSem c1VSem; simp [p1]
    exact ⟨g3, g4, g5, g6⟩
  have hev_v_q0 : ∀ x : Word k n,
      evalWList (embed x) (pc1Gs g hb) (pc1BV g hb + 3) = c1VSem g hb x p2 ∧
      evalWList (embed x) (pc1Gs g hb) (pc1BV g hb + 4) = c1FSem g hb x p2 := fun x => by
    have hq0 : 0 < (pc1IdxGe2 g.blocks).length := by rw [pre.hidxGe2_len]; omega
    have hi0 : (pc1IdxGe2 g.blocks)[0]'hq0 = p2 := pre.hidxGe2_get 0 hq0
    have hbd : ∀ t < 5, pc1BV g hb + 5 * 0 + t < (pc1Gs g hb).length := fun t ht => by
      have := wf.hbP_eq; have := wf.hgs3_len; have := wf.hbG_eq; omega
    have g0 : evalWList (embed x) (pc1Gs g hb) (pc1BV g hb + 0) = Mk.join (Mk.invP (blockVal g x (pc1R0 g))) (blockVal g x (c1Perm g p1)) := by
      rw [show pc1BV g hb + 0 = pc1BV g hb + 5 * 0 + 0 by omega, hstep_gs x _ (hbd 0 (by omega)), wf.hget_v 0 hq0 0 (by omega) _]
      simp only [hi0, pc1BuildV, p2, ite_true, List.getElem_cons_zero]; rw [hev_n0 x, hev_z x p1 (by simp [p1])]
    have g1 : evalWList (embed x) (pc1Gs g hb) (pc1BV g hb + 1) = Mk.join (Mk.invP (blockVal g x (pc1R0 g))) (c1V1Sem g hb x) := by
      rw [show pc1BV g hb + 1 = pc1BV g hb + 5 * 0 + 1 by omega, hstep_gs x _ (hbd 1 (by omega)), wf.hget_v 0 hq0 1 (by omega) _]
      simp only [hi0, pc1BuildV, p2, ite_true, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hev_n0 x]; simp only [pc1V1Ref, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (hev_c1 x).2.2.1]
    have g2 : evalWList (embed x) (pc1Gs g hb) (pc1BV g hb + 2) = Mk.meet (Mk.invP (blockVal g x (c1Perm g p2))) (evalWList (embed x) (pc1Gs g hb) (pc1BV g hb + 0)) := by
      rw [show pc1BV g hb + 2 = pc1BV g hb + 5 * 0 + 2 by omega, hstep_gs x _ (hbd 2 (by omega)), wf.hget_v 0 hq0 2 (by omega) _]
      simp only [hi0, pc1BuildV, p2, ite_true, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
      rw [hev_n x p2 (by simp [p2])]; rfl
    have g3 : evalWList (embed x) (pc1Gs g hb) (pc1BV g hb + 3) = c1VSem g hb x p2 := by
      rw [show pc1BV g hb + 3 = pc1BV g hb + 5 * 0 + 3 by omega, hstep_gs x _ (hbd 3 (by omega)), wf.hget_v 0 hq0 3 (by omega) _]
      simp only [Nat.add_zero] at g0
      simp only [hi0, pc1BuildV, p2, ite_true, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool, Nat.mul_zero, Nat.add_zero, g2, g0, g1]
      unfold c1VSem; simp only [show (2 : Nat) ≠ 1 by omega, show (2 : Nat) ≤ 2 by omega, ite_false, dite_true, ite_true]; rfl
    have g4 : evalWList (embed x) (pc1Gs g hb) (pc1BV g hb + 4) = c1FSem g hb x p2 := by
      rw [show pc1BV g hb + 4 = pc1BV g hb + 5 * 0 + 4 by omega, hstep_gs x _ (hbd 4 (by omega)), wf.hget_v 0 hq0 4 (by omega) _]
      simp only [hi0, pc1BuildV, p2, ite_true, List.getElem_cons_succ, List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero]
      rw [hev_z x p2 (by simp [p2])]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, g3]; rfl
    exact ⟨g3, g4⟩
  have hev_v_bot : ∀ (x : Word k n) (q : Nat) (hq : q < (pc1IdxGe2 g.blocks).length),
      blockVal g x (c1Perm g ((pc1IdxGe2 g.blocks)[q]'hq)) = .bot →
      evalWList (embed x) (pc1Gs g hb) (pc1BV g hb + 5 * q + 4) = .bot := fun x q hq hbot => by
    have hi_val := congrArg Fin.val (pre.hidxGe2_get q hq); dsimp only at hi_val
    have hbd : ∀ t < 5, pc1BV g hb + 5 * q + t < (pc1Gs g hb).length := fun t ht => by
      have := wf.hbP_eq; have := wf.hgs3_len; have := wf.hbG_eq; rw [pre.hidxGe2_len] at hq; omega
    have g2 : evalWList (embed x) (pc1Gs g hb) (pc1BV g hb + 5 * q + 2) = .bot := by
      rw [hstep_gs x _ (hbd 2 (by omega)), wf.hget_v q hq 2 (by omega) _]
      unfold pc1BuildV; split <;> (simp only [List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]; rw [hev_n x _ (by omega), hbot, Mk.invP, Mk.meet_bot_left])
    have g3 : evalWList (embed x) (pc1Gs g hb) (pc1BV g hb + 5 * q + 3) = .bot := by
      rw [hstep_gs x _ (hbd 3 (by omega)), wf.hget_v q hq 3 (by omega) _]
      unfold pc1BuildV; split <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool, g2, Mk.meet_bot_left]
    rw [hstep_gs x _ (hbd 4 (by omega)), wf.hget_v q hq 4 (by omega) _]
    unfold pc1BuildV; split <;> (simp only [List.getElem_cons_succ, List.getElem_cons_zero, ite_true]; rw [hev_z x _ (by omega), hbot]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, g3, Mk.join_self])
  have hev_cons : ∀ (x : Word k n), (∀ r : Fin g.blocks, blockVal g x r = embed x (g.repCoord r)) →
      evalDag (embed x) (compileDag (pc1Gs g hb) wf.hwf (pc1OutRef g hb) wf.hout) = c1GSem g hb x := fun x hbv => by
    have hev_v_c : ∀ (q : Nat) (hq : q < (pc1IdxGe2 g.blocks).length),
        evalWList (embed x) (pc1Gs g hb) (pc1BV g hb + 5 * q + 4) = c1FSem g hb x ((pc1IdxGe2 g.blocks)[q]'hq) := fun q hq => by
      have hi_val := congrArg Fin.val (pre.hidxGe2_get q hq); dsimp only at hi_val
      have hbd : ∀ t < 5, pc1BV g hb + 5 * q + t < (pc1Gs g hb).length := fun t ht => by
        have := wf.hbP_eq; have := wf.hgs3_len; have := wf.hbG_eq; rw [pre.hidxGe2_len] at hq; omega
      by_cases h2 : ((pc1IdxGe2 g.blocks)[q]'hq).val = 2
      · have hq_z : q = 0 := by omega
        subst hq_z; rw [Nat.mul_zero, Nat.add_zero, (hev_v_q0 x).2]
        congr 2; exact Fin.ext (by simp [p2, hi_val])
      · have hi2 : 2 ≤ ((pc1IdxGe2 g.blocks)[q]'hq).val := by omega
        let prev : Fin g.blocks := ⟨((pc1IdxGe2 g.blocks)[q]'hq).val - 1, by omega⟩
        have g0 : evalWList (embed x) (pc1Gs g hb) (pc1BV g hb + 5 * q + 0) =
            Mk.join (Mk.invP (blockVal g x (pc1R0 g))) (blockVal g x (c1Perm g prev)) := by
          rw [hstep_gs x _ (hbd 0 (by omega)), wf.hget_v q hq 0 (by omega) _]
          simp only [pc1BuildV, h2, ite_false, List.getElem_cons_zero, ite_true, pc1PU0Ref, pc1URef, evalWRef, Mk.invPBool, Bool.false_eq_true, hbv]; rfl
        have g1 : evalWList (embed x) (pc1Gs g hb) (pc1BV g hb + 5 * q + 1) =
            Mk.join (Mk.invP (blockVal g x (pc1R0 g))) (Mk.invP (blockVal g x (c1Perm g prev))) := by
          rw [hstep_gs x _ (hbd 1 (by omega)), wf.hget_v q hq 1 (by omega) _]
          simp only [pc1BuildV, h2, ite_false, List.getElem_cons_succ, List.getElem_cons_zero, ite_true, pc1PU0Ref, pc1PURef, evalWRef, Mk.invPBool, hbv]; rfl
        have g2 : evalWList (embed x) (pc1Gs g hb) (pc1BV g hb + 5 * q + 2) =
            Mk.meet (Mk.invP (blockVal g x (c1Perm g ((pc1IdxGe2 g.blocks)[q]'hq)))) (evalWList (embed x) (pc1Gs g hb) (pc1BV g hb + 5 * q + 0)) := by
          rw [hstep_gs x _ (hbd 2 (by omega)), wf.hget_v q hq 2 (by omega) _]
          simp only [pc1BuildV, h2, ite_false, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true]
          rw [hev_n x _ (by omega)]; rfl
        have g3 : evalWList (embed x) (pc1Gs g hb) (pc1BV g hb + 5 * q + 3) = c1VSem g hb x ((pc1IdxGe2 g.blocks)[q]'hq) := by
          rw [hstep_gs x _ (hbd 3 (by omega)), wf.hget_v q hq 3 (by omega) _]
          simp only [pc1BuildV, h2, ite_false, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, evalWRef, Mk.invPBool, g2, g0, g1]
          unfold c1VSem; simp only [show ((pc1IdxGe2 g.blocks)[q]'hq).val ≠ 1 by omega, hi2, h2, ite_false, dite_true]; rfl
        rw [hstep_gs x _ (hbd 4 (by omega)), wf.hget_v q hq 4 (by omega) _]
        simp only [pc1BuildV, h2, ite_false, List.getElem_cons_succ, List.getElem_cons_zero, ite_true]
        rw [hev_z x _ (by omega)]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, g3]; rfl
    have hev_p_c : ∀ (q : Nat) (hq : q < (c1Pairs g.blocks).length),
        evalWList (embed x) (pc1Gs g hb) (pc1BP g hb + 2 * q) = c1PairPosSem g x ((c1Pairs g.blocks)[q]'hq) ∧
        evalWList (embed x) (pc1Gs g hb) (pc1BP g hb + 2 * q + 1) = c1PairNegSem g hb x ((c1Pairs g.blocks)[q]'hq) := fun q hq => by
      have h2c := c1Pairs_length_twice g.blocks (by omega)
      have hbd0 : pc1BP g hb + 2 * q < (pc1Gs g hb).length := by have := wf.hgs3_len; have := wf.hbG_eq; omega
      have hbd1 : pc1BP g hb + 2 * q + 1 < (pc1Gs g hb).length := by have := wf.hgs3_len; have := wf.hbG_eq; omega
      have ⟨hg0, hg1⟩ := wf.hget_p q hq hbd0 hbd1
      constructor
      · rw [hstep_gs x _ hbd0, hg0]; unfold c1PairPosSem
        simp only [ite_true, pc1PURef, pc1URef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hbv]
      · rw [hstep_gs x _ hbd1, hg1]; unfold c1PairNegSem
        by_cases h12 : ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2
        · simp only [h12, and_self, ite_true, pc1V2Ref, pc1V1Ref, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (hev_c1 x).2.2.1, (hev_v_q0 x).1]
          congr 2; exact Fin.ext (by simp [p2, h12.2])
        · simp only [h12, ite_false, ite_true, pc1PURef, evalWRef, Mk.invPBool, hbv]
    have hev_M_c : evalWRef (embed x) (pc1Gs g hb) (pc1MRef g hb) = c1MSem g hb x := by
      rw [wf.hM_eval x]
      have hf1 : evalWRef (embed x) (pc1Gs3 g hb) (pc1F1Ref g) = c1FSem g hb x p1 := by
        have h1 := evalWRef_append_left (embed x) (pc1Gs3 g hb) suf3 (r := pc1F1Ref g)
          (by simp [pc1F1Ref, WRef.wf]; have := wf.hbV_eq; have := wf.hbP_eq; have := wf.hgs3_len; omega)
        rw [← hsuf3] at h1; rw [← h1]; exact (hev_c1 x).2.2.2
      have hmapV : (pc1VLoop g hb).2.map (fun p => evalWRef (embed x) (pc1Gs3 g hb) p.1) =
          (pc1IdxGe2 g.blocks).map (c1FSem g hb x) := by
        rw [wf.hvLoopR_eq, List.map_map]
        refine List.ext_getElem (by simp) fun j h1 h2 => ?_
        simp only [List.getElem_map, List.getElem_finRange, Function.comp]
        have hlt : j < (pc1IdxGe2 g.blocks).length := by simp at h2; exact h2
        have h1' := evalWRef_append_left (embed x) (pc1Gs3 g hb) suf3 (r := (.inr (pc1BV g hb + 5 * j + 4), false))
          (by simp [WRef.wf]; have := wf.hbP_eq; have := wf.hgs3_len; rw [pre.hidxGe2_len] at hlt; omega)
        rw [← hsuf3] at h1'
        change evalWRef (embed x) (pc1Gs3 g hb) (.inr (pc1BV g hb + 5 * j + 4), false) = _
        rw [← h1']; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]; exact hev_v_c j hlt
      have hmapP : (pc1PairLoop g hb).2.map (fun p => evalWRef (embed x) (pc1Gs3 g hb) p.1) =
          (c1Pairs g.blocks).flatMap (fun p => [c1PairPosSem g x p, c1PairNegSem g hb x p]) := by
        rw [wf.hpLoopR_eq, List.map_flatMap]
        have h2c := c1Pairs_length_twice g.blocks (by omega)
        have haux : ∀ (ls : List (Fin (c1Pairs g.blocks).length)),
            ls.flatMap (fun j => [evalWRef (embed x) (pc1Gs3 g hb) (.inr (pc1BP g hb + 2 * j.val), false),
                                  evalWRef (embed x) (pc1Gs3 g hb) (.inr (pc1BP g hb + 2 * j.val + 1), false)]) =
            ls.flatMap (fun j => [c1PairPosSem g x ((c1Pairs g.blocks)[j.val]'j.isLt),
                                  c1PairNegSem g hb x ((c1Pairs g.blocks)[j.val]'j.isLt)]) := fun ls => by
          induction ls with
          | nil => rfl
          | cons j tl ih =>
              simp only [List.flatMap_cons, ih]
              have h0 := evalWRef_append_left (embed x) (pc1Gs3 g hb) suf3 (r := (.inr (pc1BP g hb + 2 * j.val), false))
                (by simp [WRef.wf]; have := wf.hgs3_len; have := j.isLt; omega)
              have h1 := evalWRef_append_left (embed x) (pc1Gs3 g hb) suf3 (r := (.inr (pc1BP g hb + 2 * j.val + 1), false))
                (by simp [WRef.wf]; have := wf.hgs3_len; have := j.isLt; omega)
              rw [← hsuf3] at h0 h1; rw [← h0, ← h1]
              simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
              rw [(hev_p_c j.val j.isLt).1, (hev_p_c j.val j.isLt).2]
        have hgen : ∀ (l : List (Fin g.blocks × Fin g.blocks)) (f : Fin g.blocks × Fin g.blocks → List (Mk k)),
            (List.finRange l.length).flatMap (fun j => f (l[j.val]'j.isLt)) = l.flatMap f := fun l f => by
          induction l with
          | nil => rfl
          | cons a tl ih =>
              simp only [List.length_cons, List.finRange_succ, List.flatMap_cons, List.flatMap_map, Fin.val_zero, List.getElem_cons_zero]
              exact congrArg (f a ++ ·) ih
        change (List.finRange (c1Pairs g.blocks).length).flatMap
          (fun j => [evalWRef (embed x) (pc1Gs3 g hb) (.inr (pc1BP g hb + 2 * j.val), false),
                     evalWRef (embed x) (pc1Gs3 g hb) (.inr (pc1BP g hb + 2 * j.val + 1), false)]) = _
        rw [haux, hgen (c1Pairs g.blocks) (fun p => [c1PairPosSem g x p, c1PairNegSem g hb x p])]
      unfold c1MSem; rw [hf1, List.map_append, hmapV, hmapP]; rfl
    rw [eval_compileDag (embed x) (pc1Gs g hb) wf.hwf (pc1OutRef g hb) wf.hout]
    dsimp only [pc1OutRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
    have g0 : evalWList (embed x) (pc1Gs g hb) (pc1BG g hb + 0) = Mk.meet (c1ValR g x) (c1MSem g hb x) := by
      rw [hstep_gs x _ (by omega), wf.hget_cG 0 (by omega) _]
      simp only [pc1CoreG, List.getElem_cons_zero, Bool.false_eq_true, ite_false]; rw [hev_R x, hev_M_c]
    have g1 : evalWList (embed x) (pc1Gs g hb) (pc1BG g hb + 1) = Mk.meet (c1QSem g hb x) (c1MSem g hb x) := by
      rw [hstep_gs x _ (by omega), wf.hget_cG 1 (by omega) _]
      simp only [pc1CoreG, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
      rw [hev_M_c]; simp only [pc1QRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (hev_c1 x).1]
    rw [hstep_gs x _ (by omega), wf.hget_cG 2 (by omega) _]
    simp only [pc1CoreG, List.getElem_cons_succ, List.getElem_cons_zero, ite_true, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, g0, g1]; rfl
  have hexact : IsExactGuardDag g d := by
    rw [hd_eq]; apply isExactGuardDag_of_cases
    · intro x hsc
      rw [hev_cons x (fun r => blockVal_eq_of_sameCell g x r hsc), c1GSem_exact g hb x]
      have hm : cellOfWord x = some g := (word_matches_unique_cell x g).mpr hsc
      simp [hm]
    · intro x hdisj
      rw [hev_cons x (fun r => by rw [blockVal_eq_neut_of_disjoint g x r hdisj]; simp [embed, hdisj _ (g.repCoord_inB_false r), embedAtom]),
          c1GSem_exact g hb x]
      have hne : cellOfWord x ≠ some g := fun hm => by
        have hsc := (word_matches_unique_cell x g).mp hm
        have hnf := ((sameCell_iff_normVal g x).mp hsc).2.2.1 ⟨0, g.hblocks_pos⟩
        simp [embed, hdisj _ (g.repCoord_inB_false ⟨0, g.hblocks_pos⟩), embedAtom, Mk.isNonFixed] at hnf
      simp [hne, hdisj]
    · intro x hns hnd
      rcases classify_word_blocks g x hnd with ⟨r_bad, hbot⟩ | ⟨hall_ok, _⟩
      · have hev_out_G : evalDag (embed x) (compileDag (pc1Gs g hb) wf.hwf (pc1OutRef g hb) wf.hout) =
            Mk.join (Mk.meet (c1ValR g x) (evalWRef (embed x) (pc1Gs g hb) (pc1MRef g hb)))
                    (Mk.meet (c1QSem g hb x) (evalWRef (embed x) (pc1Gs g hb) (pc1MRef g hb))) := by
          rw [eval_compileDag (embed x) (pc1Gs g hb) wf.hwf (pc1OutRef g hb) wf.hout]
          dsimp only [pc1OutRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
          have g0 : evalWList (embed x) (pc1Gs g hb) (pc1BG g hb + 0) =
              Mk.meet (c1ValR g x) (evalWRef (embed x) (pc1Gs g hb) (pc1MRef g hb)) := by
            rw [hstep_gs x _ (by omega), wf.hget_cG 0 (by omega) _]
            simp only [pc1CoreG, List.getElem_cons_zero, Bool.false_eq_true, ite_false]; rw [hev_R x]
          have g1 : evalWList (embed x) (pc1Gs g hb) (pc1BG g hb + 1) =
              Mk.meet (c1QSem g hb x) (evalWRef (embed x) (pc1Gs g hb) (pc1MRef g hb)) := by
            rw [hstep_gs x _ (by omega), wf.hget_cG 1 (by omega) _]
            simp only [pc1CoreG, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
            simp only [pc1QRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (hev_c1 x).1]
          rw [hstep_gs x _ (by omega), wf.hget_cG 2 (by omega) _]
          simp only [pc1CoreG, List.getElem_cons_succ, List.getElem_cons_zero, ite_true, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, g0, g1]
        rw [hev_out_G]
        let i_bad := c1Perm g r_bad
        have hbi : blockVal g x (c1Perm g i_bad) = .bot := by dsimp [i_bad]; rw [c1Perm_invol]; exact hbot
        by_cases hi0 : i_bad.val = 0
        · have hr0 : r_bad = c1PivotBlock g := by
            have := congrArg (c1Perm g) (Fin.ext hi0 : i_bad = p0)
            dsimp [i_bad] at this; rw [c1Perm_invol, c1Perm_zero] at this; exact this
          subst hr0
          have hQ_bot : c1QSem g hb x = .bot := by
            unfold c1QSem; dsimp only; rw [c1Perm_zero, hbot, Mk.invP, Mk.meet_bot_left, Mk.meet_bot_left]
          by_cases hsp : g.hLen = 0 ∧ g.blocks < g.mLen
          · have hLR : Mk.meet (c1ValL g x) (c1ValR g x) = .bot := (c1_split_meet_eq g x hsp.1 hsp.2).trans hbot
            have hU_eq : c1USem g hb x = c1ValL g x := by unfold c1USem; rw [hQ_bot, Mk.join_bot_right]
            have hV1_le : Mk.le (c1V1Sem g hb x) (c1ValL g x) := by unfold c1V1Sem; rw [hU_eq]; exact Mk.meet_le_right _ _
            have hV2_le : Mk.le (c1VSem g hb x p2) (c1V1Sem g hb x) := by
              unfold c1VSem; simp only [p2, show (2 : Nat) ≠ 1 by omega, show (2 : Nat) ≤ 2 by omega, ite_false, dite_true, ite_true]
              rw [c1Perm_zero, hbot, Mk.invP, Mk.join_bot_left]; exact Mk.meet_le_right _ _
            have hM_le_L : Mk.le (evalWRef (embed x) (pc1Gs g hb) (pc1MRef g hb)) (c1ValL g x) := by
              obtain ⟨q12, hq12, hget12⟩ := List.mem_iff_getElem.mp ((mem_c1Pairs_iff p1 p2).mpr ⟨by simp [p1], by simp [p1, p2]⟩)
              have h2c := c1Pairs_length_twice g.blocks (by omega)
              have hbd0 : pc1BP g hb + 2 * q12 < (pc1Gs g hb).length := by have := wf.hgs3_len; have := wf.hbG_eq; omega
              have hbd1 : pc1BP g hb + 2 * q12 + 1 < (pc1Gs g hb).length := by have := wf.hgs3_len; have := wf.hbG_eq; omega
              have hmem_p : ((.inr (pc1BP g hb + 2 * q12 + 1), false), pc1D0 g + 8) ∈ (pc1VLoop g hb).2 ++ (pc1PairLoop g hb).2 := by
                apply List.mem_append_right; rw [wf.hpLoopR_eq]
                apply List.mem_flatMap.mpr; refine ⟨⟨q12, hq12⟩, List.mem_finRange _, ?_⟩
                simp only [hget12, p1, p2, and_self, ite_true]; exact List.Mem.tail _ (List.Mem.head _)
              have hle_m := (meetList_le_elem (evalWRef (embed x) (pc1Gs3 g hb) (pc1F1Ref g))
                (((pc1VLoop g hb).2 ++ (pc1PairLoop g hb).2).map (fun p => evalWRef (embed x) (pc1Gs3 g hb) p.1))).2 _
                (List.mem_map.mpr ⟨_, hmem_p, rfl⟩)
              rw [← wf.hM_eval x] at hle_m
              have h1 := evalWRef_append_left (embed x) (pc1Gs3 g hb) suf3 (r := (.inr (pc1BP g hb + 2 * q12 + 1), false))
                (by simp [WRef.wf]; have := wf.hgs3_len; omega)
              rw [← hsuf3] at h1
              have hval12 : evalWRef (embed x) (pc1Gs3 g hb) (.inr (pc1BP g hb + 2 * q12 + 1), false) =
                  Mk.join (c1VSem g hb x p2) (c1V1Sem g hb x) := by
                rw [← h1]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
                rw [hstep_gs x _ hbd1, (wf.hget_p q12 hq12 hbd0 hbd1).2]
                simp only [hget12, p1, p2, and_self, ite_true, pc1V2Ref, pc1V1Ref, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (hev_v_q0 x).1, (hev_c1 x).2.2.1]
              rw [hval12] at hle_m
              exact Mk.le_trans hle_m (by have := Mk.le_join (Mk.le_trans hV2_le hV1_le) hV1_le; rwa [Mk.join_self] at this)
            have hRM_bot : Mk.meet (c1ValR g x) (evalWRef (embed x) (pc1Gs g hb) (pc1MRef g hb)) = .bot := by
              have hle := Mk.le_meet (Mk.le_refl (c1ValR g x)) hM_le_L
              rw [Mk.meet_comm (c1ValR g x) (c1ValL g x), hLR] at hle; exact Mk.le_bot_iff.mp hle
            rw [hRM_bot, hQ_bot, Mk.meet_bot_left, Mk.join_self]
          · have hR_bot : c1ValR g x = .bot := by unfold c1ValR; simp [hsp, hbot]
            rw [hR_bot, hQ_bot, Mk.meet_bot_left, Mk.join_self]
        · have hM_bot : evalWRef (embed x) (pc1Gs g hb) (pc1MRef g hb) = .bot := by
            rw [wf.hM_eval x]
            by_cases hi1 : i_bad.val = 1
            · have hi_eq : i_bad = p1 := Fin.ext hi1
              have hF1_bot : c1FSem g hb x p1 = .bot := by
                unfold c1FSem c1VSem c1V1Sem; simp only [show p1.val = 1 from rfl, ite_true]
                change Mk.join (blockVal g x (c1Perm g p1)) (Mk.meet (Mk.invP (blockVal g x (c1Perm g p1))) (c1USem g hb x)) = .bot
                rw [← hi_eq, hbi]; simp only [Mk.invP, Mk.meet_bot_left, Mk.join_self]
              have h1 := evalWRef_append_left (embed x) (pc1Gs3 g hb) suf3 (r := pc1F1Ref g)
                (by simp [pc1F1Ref, WRef.wf]; have := wf.hbV_eq; have := wf.hbP_eq; have := wf.hgs3_len; omega)
              rw [← hsuf3] at h1
              have hf1_eq : evalWRef (embed x) (pc1Gs3 g hb) (pc1F1Ref g) = .bot := by
                rw [← h1]; simp only [pc1F1Ref, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (hev_c1 x).2.2.2, hF1_bot]
              exact Mk.le_bot_iff.mp (by rw [← hf1_eq]; exact (meetList_le_elem _ _).1)
            · have hq : i_bad.val - 2 < (pc1IdxGe2 g.blocks).length := by rw [pre.hidxGe2_len]; have := i_bad.isLt; omega
              have hget_i : (pc1IdxGe2 g.blocks)[i_bad.val - 2]'hq = i_bad :=
                Fin.ext (by have := congrArg Fin.val (pre.hidxGe2_get (i_bad.val - 2) hq); dsimp only at this; omega)
              have hF_bot := hev_v_bot x (i_bad.val - 2) hq (by rw [hget_i]; exact hbi)
              let dB := if i_bad.val = 2 then pc1D0 g + 8 else ceilLog2 (g.blockSize (c1Perm g i_bad)) + 4
              have hmem_v : ((.inr (pc1BV g hb + 5 * (i_bad.val - 2) + 4), false), dB) ∈ (pc1VLoop g hb).2 ++ (pc1PairLoop g hb).2 := by
                apply List.mem_append_left; rw [wf.hvLoopR_eq]
                apply List.mem_map.mpr; refine ⟨⟨i_bad.val - 2, hq⟩, List.mem_finRange _, ?_⟩
                simp only [hget_i, dB]
              have hle_m := (meetList_le_elem (evalWRef (embed x) (pc1Gs3 g hb) (pc1F1Ref g))
                (((pc1VLoop g hb).2 ++ (pc1PairLoop g hb).2).map (fun p => evalWRef (embed x) (pc1Gs3 g hb) p.1))).2 _
                (List.mem_map.mpr ⟨_, hmem_v, rfl⟩)
              have h1 := evalWRef_append_left (embed x) (pc1Gs3 g hb) suf3 (r := (.inr (pc1BV g hb + 5 * (i_bad.val - 2) + 4), false))
                (by simp [WRef.wf]; have := wf.hbP_eq; have := wf.hgs3_len; rw [pre.hidxGe2_len] at hq; omega)
              rw [← hsuf3] at h1
              have hval_eq : evalWRef (embed x) (pc1Gs3 g hb) (.inr (pc1BV g hb + 5 * (i_bad.val - 2) + 4), false) = .bot := by
                rw [← h1]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hF_bot]
              rw [hval_eq] at hle_m; exact Mk.le_bot_iff.mp hle_m
          rw [hM_bot, Mk.meet_bot_right, Mk.meet_bot_right, Mk.join_self]
      · rw [hev_cons x (fun r => (hall_ok r).2), c1GSem_exact g hb x]
        have hne : cellOfWord x ≠ some g := fun hm => hns ((word_matches_unique_cell x g).mp hm)
        simp [hne, hnd]
  have hlp_d : d.IsLeafP := compileDag_isLeafP res.1 hwf wf.hlp res.2 hout wf.hout_lp
  have hsz_d : d.size = exactLeafPDagSize g := wf.hgs_len
  have hpr_d : IsTargetPruned (embed g.rep) d := isTargetPruned_of_optimal_leafP g d hexact hlp_d hsz_d
  have hdep_d : dagDepth d ≤ ceilLog2 (d.size + 1) + 14 := by
    rw [hsz_d, hd_eq, dagDepth_compileDag]; have := wf.hdep_out; unfold pc1D0 at this; omega
  -- Cross-bucket audit: every `(r1 < r2, flip)` has `crossDag (p := 0) g d r1 r2 flip = 1`!
  have hcross_d : ∀ r1 r2 : Fin g.blocks, r1.val < r2.val → ∀ flip : Bool, crossDag (p := 0) g d r1 r2 flip = 1 := by
    intro r1 r2 hlt12 flip
    rw [hd_eq, crossDag_compileDag_eq g (pc1Gs g hb) wf.hwf (pc1OutRef g hb) wf.hout r1 r2 flip]
    have hsc_rep : SameCell g.rep g.rep := (word_matches_unique_cell g.rep g).mp (cellOfRepresentative g)
    have hrep_u : ∀ r : Fin g.blocks, embed g.rep (g.repCoord r) = .atom (g.blockOrbit r) false := fun r => by
      simp [embed, g.repCoord_val r, embedAtom, Cell.blockOrbit]
    have hrep_bv : ∀ r : Fin g.blocks, blockVal g g.rep r = .atom (g.blockOrbit r) false := fun r => by
      rw [blockVal_eq_of_sameCell g g.rep r hsc_rep, hrep_u r]
    have hrep_R : c1ValR g g.rep = .atom (g.blockOrbit (pc1R0 g)) false := by
      have ⟨_, hcls, _, _⟩ := (sameCell_iff_normVal g g.rep).mp hsc_rep
      unfold c1ValR; by_cases hsp : g.hLen = 0 ∧ g.blocks < g.mLen
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hsp)]
        have h2 := c1PivotBlock_size_ge2 g hsp.1 hsp.2
        cases hbl : g.blockList (c1PivotBlock g) with
        | nil => unfold Cell.blockSize at h2; rw [hbl] at h2; simp at h2
        | cons vA tl =>
            cases tl with
            | nil => unfold Cell.blockSize at h2; rw [hbl] at h2; simp at h2
            | cons vB rest =>
                dsimp only
                rw [meetList_eq_const (embed g.rep (g.repCoord (c1PivotBlock g))) _ _
                  (hcls _ vB (by rw [hbl]; exact List.Mem.tail _ (List.Mem.head _)))
                  (fun v hv => by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact hcls _ u (by rw [hbl]; exact List.Mem.tail _ (List.Mem.tail _ hu)))]
                unfold pc1R0; rw [c1Perm_zero]; exact hrep_u _
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hsp), hrep_bv]; unfold pc1R0; rw [c1Perm_zero]
    have hrep_L : c1ValL g g.rep = if g.hLen = 0 then .atom (g.blockOrbit (pc1R0 g)) false else .neut := by
      have ⟨hB, hcls, _, _⟩ := (sameCell_iff_normVal g g.rep).mp hsc_rep
      by_cases hh : g.hLen = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hh)]
        unfold c1ValL
        by_cases hbm : g.blocks < g.mLen
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hh, hbm⟩)]
          cases hbl : g.blockList (c1PivotBlock g) with
          | nil => exact absurd hbl (g.blockList_ne_nil _)
          | cons vA _ => dsimp only; rw [hcls _ vA (by rw [hbl]; exact List.Mem.head _)]; unfold pc1R0; rw [c1Perm_zero]; exact hrep_u _
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hbm h.2)), ite_eq_left_of_eq_true _ _ (eq_true hh), hrep_bv]
          unfold pc1R0; rw [c1Perm_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hh)]
        unfold c1ValL
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hh h.1)), ite_eq_right_of_eq_false _ _ (eq_false hh)]
        have hne : g.neutralList ≠ [] := fun h => hh (by unfold Cell.hLen; rw [h]; rfl)
        cases hnl : g.neutralList with
        | nil => exact absurd hnl hne
        | cons v0 vs =>
            exact (eval_neutVal g.rep v0 vs).1 (fun v hv => hB v (by
              have hm : v ∈ g.neutralList := by rw [hnl]; exact hv
              unfold Cell.neutralList at hm; exact (List.mem_filter.mp hm).2))
    have hatom_ne : ∀ (i j : Fin g.blocks) (s1 s2 : Bool), i ≠ j →
        (Mk.atom (g.blockOrbit (c1Perm g i)) s1 : Mk k) ≠ .atom (g.blockOrbit (c1Perm g j)) s2 := fun i j _ _ hne h => by
      injection h with ho _; exact hne (c1Perm_inj g (Fin.ext (by have := congrArg Fin.val ho; dsimp [Cell.blockOrbit] at this; exact this)))
    have hflip_ne : ∀ r : Fin g.blocks, (Mk.atom (g.blockOrbit r) false : Mk k) ≠ .atom (g.blockOrbit r) true := fun _ h => by
      injection h with _ hs; cases hs
    have hrep_Q : c1QSem g hb g.rep = .atom (g.blockOrbit (pc1R0 g)) true := by
      unfold c1QSem; dsimp only; rw [hrep_u, hrep_bv, hrep_bv]; simp only [Mk.invP, Bool.not_false]
      have h0s : p0 ≠ ps := fun h => by have := congrArg Fin.val h; dsimp [p0, ps] at this; omega
      have hj1 : Mk.join (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g ps)) false) = (.top : Mk k) :=
        Mk.join_ne_atoms _ _ trivial trivial (hatom_ne p0 ps false false h0s)
      have hj2 : Mk.join (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g ps)) true) = (.top : Mk k) :=
        Mk.join_ne_atoms _ _ trivial trivial (hatom_ne p0 ps false true h0s)
      change Mk.meet (Mk.meet (.atom (g.blockOrbit (c1Perm g p0)) true) (Mk.join (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g ps)) false)))
        (Mk.join (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g ps)) true)) = _
      rw [hj1, hj2, Mk.meet_top_right, Mk.meet_top_right]; rfl
    have hrep_V1 : c1V1Sem g hb g.rep = .atom (g.blockOrbit (c1Perm g p1)) true := by
      unfold c1V1Sem c1USem; rw [hrep_bv, hrep_L, hrep_Q]
      have hU : Mk.join (if g.hLen = 0 then (.atom (g.blockOrbit (pc1R0 g)) false : Mk k) else .neut) (.atom (g.blockOrbit (pc1R0 g)) true) = .top := by
        by_cases hh : g.hLen = 0
        · simp only [hh, ite_true]; exact Mk.join_ne_atoms _ _ trivial trivial (hflip_ne (pc1R0 g))
        · simp only [hh, ite_false]; exact Mk.join_ne_atoms .neut _ trivial trivial (fun h => nomatch h)
      rw [hU, Mk.meet_top_right]; rfl
    have hrep_V2 : c1VSem g hb g.rep p2 = .atom (g.blockOrbit (c1Perm g p2)) true := by
      unfold c1VSem; simp only [p2, show (2 : Nat) ≠ 1 by omega, show (2 : Nat) ≤ 2 by omega, ite_false, dite_true, ite_true]
      rw [hrep_bv, hrep_bv, hrep_bv, hrep_V1]; simp only [Mk.invP, Bool.not_false]
      have h01 : p0 ≠ p1 := fun h => by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
      have hj1 : Mk.join (.atom (g.blockOrbit (c1Perm g p0)) true) (.atom (g.blockOrbit (c1Perm g p1)) false) = (.top : Mk k) :=
        Mk.join_ne_atoms _ _ trivial trivial (hatom_ne p0 p1 true false h01)
      have hj2 : Mk.join (.atom (g.blockOrbit (c1Perm g p0)) true) (.atom (g.blockOrbit (c1Perm g p1)) true) = (.top : Mk k) :=
        Mk.join_ne_atoms _ _ trivial trivial (hatom_ne p0 p1 true true h01)
      change Mk.meet (Mk.meet (.atom (g.blockOrbit (c1Perm g p2)) true) (Mk.join (.atom (g.blockOrbit (c1Perm g p0)) true) (.atom (g.blockOrbit (c1Perm g p1)) false)))
        (Mk.join (.atom (g.blockOrbit (c1Perm g p0)) true) (.atom (g.blockOrbit (c1Perm g p1)) true)) = _
      rw [hj1, hj2, Mk.meet_top_right, Mk.meet_top_right]
    let x1 := c1Perm g r1
    let x2 := c1Perm g r2
    have hne12 : x1 ≠ x2 := fun h => by have := c1Perm_inj g h; have := congrArg Fin.val this; omega
    let a := if x1.val < x2.val then x1 else x2
    let c := if x1.val < x2.val then x2 else x1
    have hac_lt : a.val < c.val := by
      dsimp [a, c]; have : x1.val ≠ x2.val := fun h => hne12 (Fin.ext h)
      by_cases h : x1.val < x2.val <;> simp [h] <;> omega
    have hperm_pair : (c1Perm g a = r1 ∧ c1Perm g c = r2) ∨ (c1Perm g a = r2 ∧ c1Perm g c = r1) := by
      dsimp [a, c]; by_cases h : x1.val < x2.val
      · simp only [h, ite_true, x1, x2, c1Perm_invol]; exact Or.inl ⟨trivial, trivial⟩
      · simp only [h, ite_false, x1, x2, c1Perm_invol]; exact Or.inr ⟨trivial, trivial⟩
    have hisCr_eq : ∀ (u1 u2 : Fin g.blocks) (s1 s2 : Bool),
        isDCrossPair r1.val r2.val flip (.atom (g.blockOrbit (c1Perm g u1)) s1) (.atom (g.blockOrbit (c1Perm g u2)) s2) =
        decide (((u1 = a ∧ u2 = c) ∨ (u1 = c ∧ u2 = a)) ∧ xor s1 s2 = flip) := fun u1 u2 s1 s2 => by
      dsimp only [isDCrossPair, Cell.blockOrbit]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
      constructor
      · intro ⟨h1, h2⟩; refine ⟨?_, h2⟩
        rcases h1 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hperm_pair with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · exact Or.inl ⟨c1Perm_inj g ((Fin.ext ha1).trans hp1.symm), c1Perm_inj g ((Fin.ext ha2).trans hp2.symm)⟩
        · exact Or.inr ⟨c1Perm_inj g ((Fin.ext ha1).trans hp2.symm), c1Perm_inj g ((Fin.ext ha2).trans hp1.symm)⟩
        · exact Or.inr ⟨c1Perm_inj g ((Fin.ext ha1).trans hp2.symm), c1Perm_inj g ((Fin.ext ha2).trans hp1.symm)⟩
        · exact Or.inl ⟨c1Perm_inj g ((Fin.ext ha1).trans hp1.symm), c1Perm_inj g ((Fin.ext ha2).trans hp2.symm)⟩
      · intro ⟨h1, h2⟩; refine ⟨?_, h2⟩
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hperm_pair with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · exact Or.inl ⟨congrArg Fin.val hp1, congrArg Fin.val hp2⟩
        · exact Or.inr ⟨congrArg Fin.val hp1, congrArg Fin.val hp2⟩
        · exact Or.inr ⟨congrArg Fin.val hp2, congrArg Fin.val hp1⟩
        · exact Or.inl ⟨congrArg Fin.val hp2, congrArg Fin.val hp1⟩
    have hle1 : pc1B0 g ≤ pc1BV g hb := by have := wf.hbV_eq; omega
    have hle2 : pc1BV g hb ≤ pc1BP g hb := by have := wf.hbP_eq; omega
    have hle3 : pc1BP g hb ≤ (pc1Gs3 g hb).length := by have := wf.hgs3_len; omega
    have hle4 : (pc1Gs3 g hb).length ≤ (pc1Gs g hb).length := by rw [hsuf3, List.length_append]; omega
    rw [countCrossWRange_split g (pc1Gs g hb) r1 r2 flip (Nat.zero_le (pc1Gs3 g hb).length) hle4,
        countCrossWRange_split g (pc1Gs g hb) r1 r2 flip (Nat.zero_le (pc1BP g hb)) hle3,
        countCrossWRange_split g (pc1Gs g hb) r1 r2 flip (Nat.zero_le (pc1BV g hb)) hle2,
        countCrossWRange_split g (pc1Gs g hb) r1 r2 flip (Nat.zero_le (pc1B0 g)) hle1]
    have hseg1 : countCrossWRange g (pc1Gs g hb) r1 r2 flip 0 (pc1B0 g) = 0 :=
      countCrossWRange_zero_of_no_joins g (pc1Gs g hb) r1 r2 flip 0 (pc1B0 g) (fun j hj _ hlt => by
        rw [list_getElem_of_append hsuf0 hj hlt]; exact pre.hgs0_no_join j hlt)
    have hseg5 : countCrossWRange g (pc1Gs g hb) r1 r2 flip (pc1Gs3 g hb).length (pc1Gs g hb).length = 0 := by
      have hleM : (pc1Gs3 g hb).length ≤ pc1BG g hb := by have := wf.hbG_eq; omega
      rw [countCrossWRange_split g (pc1Gs g hb) r1 r2 flip hleM (by omega)]
      have hM0 : countCrossWRange g (pc1Gs g hb) r1 r2 flip (pc1Gs3 g hb).length (pc1BG g hb) = 0 :=
        countCrossWRange_zero_of_no_joins g (pc1Gs g hb) r1 r2 flip (pc1Gs3 g hb).length (pc1BG g hb) (fun j hj hge hlt => wf.hM_nj j hj hge hlt)
      rw [hM0, Nat.zero_add, hG_len,
          countCrossWRange_split g (pc1Gs g hb) r1 r2 flip (show pc1BG g hb ≤ pc1BG g hb + 1 by omega) (show pc1BG g hb + 1 ≤ pc1BG g hb + 3 by omega),
          countCrossWRange_split g (pc1Gs g hb) r1 r2 flip (show pc1BG g hb + 1 ≤ pc1BG g hb + 2 by omega) (show pc1BG g hb + 2 ≤ pc1BG g hb + 3 by omega),
          countCrossWRange_single g (pc1Gs g hb) r1 r2 flip (pc1BG g hb) (by omega),
          countCrossWRange_single g (pc1Gs g hb) r1 r2 flip (pc1BG g hb + 1) (by omega),
          countCrossWRange_single g (pc1Gs g hb) r1 r2 flip (pc1BG g hb + 2) (by omega)]
      have h0 : (pc1Gs g hb)[pc1BG g hb]'(by omega) = (pc1CoreG g hb)[0]'(by simp [pc1CoreG]) := wf.hget_cG 0 (by omega) (by omega)
      rw [h0, wf.hget_cG 1 (by omega) (by omega), wf.hget_cG 2 (by omega) (by omega)]
      simp only [pc1CoreG, List.getElem_cons_zero, List.getElem_cons_succ, Bool.false_and, Bool.true_and]
      have hM_rep : evalWRef (embed g.rep) (pc1Gs g hb) (pc1MRef g hb) = .top := by
        have htop : evalDag (embed g.rep) (compileDag (pc1Gs g hb) wf.hwf (pc1OutRef g hb) wf.hout) = .top := by
          rw [← hd_eq, hexact g.rep, cellOfRepresentative g]; simp
        rw [eval_compileDag (embed g.rep) (pc1Gs g hb) wf.hwf (pc1OutRef g hb) wf.hout] at htop
        simp only [pc1OutRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false] at htop
        rw [hstep_gs g.rep _ (by omega), wf.hget_cG 2 (by omega) _] at htop
        simp only [pc1CoreG, List.getElem_cons_succ, List.getElem_cons_zero, ite_true, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false] at htop
        rw [hstep_gs g.rep _ (by omega), wf.hget_cG 0 (by omega) _, hstep_gs g.rep _ (by omega), wf.hget_cG 1 (by omega) _] at htop
        simp only [pc1CoreG, List.getElem_cons_zero, List.getElem_cons_succ, Bool.false_eq_true, ite_false] at htop
        have hQ_rep : evalWRef (embed g.rep) (pc1Gs g hb) (pc1QRef g) = .atom (g.blockOrbit (pc1R0 g)) true := by
          simp only [pc1QRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (hev_c1 g.rep).1, hrep_Q]
        rw [hev_R g.rep, hrep_R, hQ_rep] at htop
        cases hm : evalWRef (embed g.rep) (pc1Gs g hb) (pc1MRef g hb) with
        | top => rfl
        | bot => rw [hm, Mk.meet_bot_right, Mk.meet_bot_right, Mk.join_self] at htop; cases htop
        | neut =>
            rw [hm, Mk.meet_ne_atoms (.atom (g.blockOrbit (pc1R0 g)) false) .neut trivial trivial (fun h => nomatch h),
                Mk.meet_ne_atoms (.atom (g.blockOrbit (pc1R0 g)) true) .neut trivial trivial (fun h => nomatch h), Mk.join_self] at htop; cases htop
        | atom o s =>
            rw [hm] at htop
            have h1 : Mk.meet (.atom (g.blockOrbit (pc1R0 g)) false) (.atom o s) = .atom (g.blockOrbit (pc1R0 g)) false ∨
                      Mk.meet (.atom (g.blockOrbit (pc1R0 g)) false) (.atom o s) = .bot := by
              by_cases he : (Mk.atom (g.blockOrbit (pc1R0 g)) false : Mk k) = .atom o s
              · left; rw [← he, Mk.meet_self]
              · right; exact Mk.meet_ne_atoms _ _ trivial trivial he
            have h2 : Mk.meet (.atom (g.blockOrbit (pc1R0 g)) true) (.atom o s) = .atom (g.blockOrbit (pc1R0 g)) true ∨
                      Mk.meet (.atom (g.blockOrbit (pc1R0 g)) true) (.atom o s) = .bot := by
              by_cases he : (Mk.atom (g.blockOrbit (pc1R0 g)) true : Mk k) = .atom o s
              · left; rw [← he, Mk.meet_self]
              · right; exact Mk.meet_ne_atoms _ _ trivial trivial he
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exfalso
              have hs1 : s = false := by
                by_cases he : (Mk.atom (g.blockOrbit (pc1R0 g)) false : Mk k) = .atom o s
                · injection he with _ hs; exact hs.symm
                · rw [Mk.meet_ne_atoms (.atom (g.blockOrbit (pc1R0 g)) false) (.atom o s) trivial trivial he] at h1; cases h1
              have hs2 : s = true := by
                by_cases he : (Mk.atom (g.blockOrbit (pc1R0 g)) true : Mk k) = .atom o s
                · injection he with _ hs; exact hs.symm
                · rw [Mk.meet_ne_atoms (.atom (g.blockOrbit (pc1R0 g)) true) (.atom o s) trivial trivial he] at h2; cases h2
              rw [hs1] at hs2; cases hs2
            · rw [h1, h2, Mk.join_bot_right] at htop; cases htop
            · rw [h1, h2, Mk.join_bot_left] at htop; cases htop
            · rw [h1, h2, Mk.join_self] at htop; cases htop
      have hg0 : evalWRef (embed g.rep) (pc1Gs g hb) (.inr (pc1BG g hb + 0), false) = .atom (g.blockOrbit (c1Perm g p0)) false := by
        simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
        rw [hstep_gs g.rep _ (by omega), wf.hget_cG 0 (by omega) _]
        simp only [pc1CoreG, List.getElem_cons_zero, Bool.false_eq_true, ite_false]; rw [hev_R g.rep, hrep_R, hM_rep, Mk.meet_top_right]; rfl
      have hg1 : evalWRef (embed g.rep) (pc1Gs g hb) (.inr (pc1BG g hb + 1), false) = .atom (g.blockOrbit (c1Perm g p0)) true := by
        simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
        rw [hstep_gs g.rep _ (by omega), wf.hget_cG 1 (by omega) _]
        simp only [pc1CoreG, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
        rw [hM_rep]; simp only [pc1QRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (hev_c1 g.rep).1, hrep_Q, Mk.meet_top_right]; rfl
      rw [hg0, hg1, hisCr_eq p0 p0 false true]
      have hnot : ¬ ((p0 = a ∧ p0 = c) ∨ (p0 = c ∧ p0 = a)) := fun h => by rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> (have := congrArg Fin.val (h1'.symm.trans h2'); omega)
      simp [hnot]
    have hseg2 : countCrossWRange g (pc1Gs g hb) r1 r2 flip (pc1B0 g) (pc1BV g hb) = if a = p0 ∧ c = ps then 1 else 0 := by
      rw [wf.hbV_eq]
      have hsp : ∀ (m : Nat), countCrossWRange g (pc1Gs g hb) r1 r2 flip (pc1B0 g) (pc1B0 g + (m + 1)) =
          countCrossWRange g (pc1Gs g hb) r1 r2 flip (pc1B0 g) (pc1B0 g + m) + countCrossWRange g (pc1Gs g hb) r1 r2 flip (pc1B0 g + m) (pc1B0 g + (m + 1)) := fun m =>
        countCrossWRange_split g (pc1Gs g hb) r1 r2 flip (by omega) (by omega)
      rw [hsp 6, hsp 5, hsp 4, hsp 3, hsp 2, hsp 1, hsp 0]
      have hzero : countCrossWRange g (pc1Gs g hb) r1 r2 flip (pc1B0 g) (pc1B0 g + 0) = 0 := by unfold countCrossWRange; simp
      have hbd : ∀ t < 7, pc1B0 g + t < (pc1Gs g hb).length := fun t ht => by have := wf.hbV_eq; omega
      rw [hzero, Nat.zero_add,
          countCrossWRange_single g (pc1Gs g hb) r1 r2 flip (pc1B0 g + 0) (hbd 0 (by omega)),
          countCrossWRange_single g (pc1Gs g hb) r1 r2 flip (pc1B0 g + 1) (hbd 1 (by omega)),
          countCrossWRange_single g (pc1Gs g hb) r1 r2 flip (pc1B0 g + 2) (hbd 2 (by omega)),
          countCrossWRange_single g (pc1Gs g hb) r1 r2 flip (pc1B0 g + 3) (hbd 3 (by omega)),
          countCrossWRange_single g (pc1Gs g hb) r1 r2 flip (pc1B0 g + 4) (hbd 4 (by omega)),
          countCrossWRange_single g (pc1Gs g hb) r1 r2 flip (pc1B0 g + 5) (hbd 5 (by omega)),
          countCrossWRange_single g (pc1Gs g hb) r1 r2 flip (pc1B0 g + 6) (hbd 6 (by omega)),
          wf.hget_c1 0 (by omega) _, wf.hget_c1 1 (by omega) _, wf.hget_c1 2 (by omega) _, wf.hget_c1 3 (by omega) _,
          wf.hget_c1 4 (by omega) _, wf.hget_c1 5 (by omega) _, wf.hget_c1 6 (by omega) _]
      simp only [pc1Core1, List.getElem_cons_zero, List.getElem_cons_succ, Bool.false_and, Bool.true_and, Nat.add_zero]
      have h4_0 : isDCrossPair r1.val r2.val flip (evalWRef (embed g.rep) (pc1Gs g hb) (pc1LRef g)) (evalWRef (embed g.rep) (pc1Gs g hb) (.inr (pc1B0 g + 3), false)) = false := by
        rw [hev_L g.rep, hrep_L]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (hev_c1 g.rep).1, hrep_Q]
        by_cases hh : g.hLen = 0
        · simp only [hh, ite_true]
          change isDCrossPair r1.val r2.val flip (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g p0)) true) = false
          rw [hisCr_eq p0 p0 false true]
          have : ¬ ((p0 = a ∧ p0 = c) ∨ (p0 = c ∧ p0 = a)) := fun h => by rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> (have := congrArg Fin.val (h1'.symm.trans h2'); omega)
          simp [this]
        · simp [hh, isDCrossPair]
      have h6_0 : isDCrossPair r1.val r2.val flip (evalWRef (embed g.rep) (pc1Gs g hb) (pc1ZRef g p1)) (evalWRef (embed g.rep) (pc1Gs g hb) (.inr (pc1B0 g + 5), false)) = false := by
        rw [hev_z g.rep p1 (by simp [p1]), hrep_bv]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (hev_c1 g.rep).2.2.1, hrep_V1]
        rw [hisCr_eq p1 p1 false true]
        have : ¬ ((p1 = a ∧ p1 = c) ∨ (p1 = c ∧ p1 = a)) := fun h => by rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> (have := congrArg Fin.val (h1'.symm.trans h2'); omega)
        simp [this]
      rw [h4_0, h6_0]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      have ht0 : isDCrossPair r1.val r2.val flip (evalWRef (embed g.rep) (pc1Gs g hb) (pc1U0Ref g)) (evalWRef (embed g.rep) (pc1Gs g hb) (pc1ZRef g ps)) =
          decide (a = p0 ∧ c = ps ∧ flip = false) := by
        rw [hev_z g.rep ps (by dsimp [ps]; omega), hrep_bv]
        simp only [pc1U0Ref, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hrep_u]
        change isDCrossPair r1.val r2.val flip (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g ps)) false) = _
        rw [hisCr_eq p0 ps false false]
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
        constructor
        · intro ⟨h1, h2⟩; rcases h1 with ⟨h1a, h1c⟩ | ⟨h1a, h1c⟩
          · exact ⟨h1a.symm, h1c.symm, by cases flip <;> simp_all⟩
          · exfalso; have h1' := congrArg Fin.val h1a; have h2' := congrArg Fin.val h1c; dsimp only [p0, ps] at h1' h2'; omega
        · intro ⟨ha', hc', hf⟩; rw [ha', hc', hf]; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
      have ht1 : isDCrossPair r1.val r2.val flip (evalWRef (embed g.rep) (pc1Gs g hb) (pc1U0Ref g)) (evalWRef (embed g.rep) (pc1Gs g hb) (pc1NRef g ps)) =
          decide (a = p0 ∧ c = ps ∧ flip = true) := by
        rw [hev_n g.rep ps (by dsimp [ps]; omega), hrep_bv]
        simp only [pc1U0Ref, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, Mk.invP, Bool.not_false, hrep_u]
        change isDCrossPair r1.val r2.val flip (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g ps)) true) = _
        rw [hisCr_eq p0 ps false true]
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
        constructor
        · intro ⟨h1, h2⟩; rcases h1 with ⟨h1a, h1c⟩ | ⟨h1a, h1c⟩
          · exact ⟨h1a.symm, h1c.symm, by cases flip <;> simp_all⟩
          · exfalso; have h1' := congrArg Fin.val h1a; have h2' := congrArg Fin.val h1c; dsimp only [p0, ps] at h1' h2'; omega
        · intro ⟨ha', hc', hf⟩; rw [ha', hc', hf]; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
      rw [ht0, ht1]; by_cases h0s : a = p0 ∧ c = ps <;> cases flip <;> simp [h0s]
    have hseg3 : countCrossWRange g (pc1Gs g hb) r1 r2 flip (pc1BV g hb) (pc1BP g hb) = if a = p0 ∧ 1 ≤ c.val ∧ c.val < g.blocks - 1 then 1 else 0 := by
      have hstep5 : ∀ (q : Nat) (hq : q < (pc1IdxGe2 g.blocks).length),
          countCrossWRange g (pc1Gs g hb) r1 r2 flip (pc1BV g hb + 5 * q) (pc1BV g hb + 5 * (q + 1)) =
            if a = p0 ∧ c.val = q + 1 then 1 else 0 := fun q hq => by
        have hbd : ∀ t < 5, pc1BV g hb + 5 * q + t < (pc1Gs g hb).length := fun t ht => by
          have := wf.hbP_eq; rw [pre.hidxGe2_len] at hq; omega
        have hsp : ∀ t, countCrossWRange g (pc1Gs g hb) r1 r2 flip (pc1BV g hb + 5 * q) (pc1BV g hb + 5 * q + (t + 1)) =
            countCrossWRange g (pc1Gs g hb) r1 r2 flip (pc1BV g hb + 5 * q) (pc1BV g hb + 5 * q + t) +
            countCrossWRange g (pc1Gs g hb) r1 r2 flip (pc1BV g hb + 5 * q + t) (pc1BV g hb + 5 * q + (t + 1)) := fun t =>
          countCrossWRange_split g (pc1Gs g hb) r1 r2 flip (by omega) (by omega)
        rw [show pc1BV g hb + 5 * (q + 1) = pc1BV g hb + 5 * q + 5 by omega, hsp 4, hsp 3, hsp 2, hsp 1, hsp 0]
        have hz : countCrossWRange g (pc1Gs g hb) r1 r2 flip (pc1BV g hb + 5 * q) (pc1BV g hb + 5 * q + 0) = 0 := by
          unfold countCrossWRange; simp only [Nat.add_zero, Nat.sub_self, List.range_zero, List.countP_nil]
        rw [hz, Nat.zero_add,
            countCrossWRange_single g (pc1Gs g hb) r1 r2 flip (pc1BV g hb + 5 * q + 0) (hbd 0 (by omega)),
            countCrossWRange_single g (pc1Gs g hb) r1 r2 flip (pc1BV g hb + 5 * q + 1) (hbd 1 (by omega)),
            countCrossWRange_single g (pc1Gs g hb) r1 r2 flip (pc1BV g hb + 5 * q + 2) (hbd 2 (by omega)),
            countCrossWRange_single g (pc1Gs g hb) r1 r2 flip (pc1BV g hb + 5 * q + 3) (hbd 3 (by omega)),
            countCrossWRange_single g (pc1Gs g hb) r1 r2 flip (pc1BV g hb + 5 * q + 4) (hbd 4 (by omega)),
            wf.hget_v q hq 0 (by omega) _, wf.hget_v q hq 1 (by omega) _, wf.hget_v q hq 2 (by omega) _,
            wf.hget_v q hq 3 (by omega) _, wf.hget_v q hq 4 (by omega) _]
        have hi_eq := pre.hidxGe2_get q hq
        have hi_val := congrArg Fin.val hi_eq; dsimp only at hi_val
        let prev : Fin g.blocks := ⟨((pc1IdxGe2 g.blocks)[q]'hq).val - 1, by omega⟩
        have hprev_val : prev.val = q + 1 := by dsimp [prev]; omega
        have h0p : p0 ≠ prev := fun h => by have := congrArg Fin.val h; dsimp [p0, prev] at this; omega
        have hrep_v3 : evalWList (embed g.rep) (pc1Gs g hb) (pc1BV g hb + 5 * q + 3) =
            .atom (g.blockOrbit (c1Perm g ((pc1IdxGe2 g.blocks)[q]'hq))) true := by
          by_cases h2 : ((pc1IdxGe2 g.blocks)[q]'hq).val = 2
          · have hqz : q = 0 := by omega
            subst hqz; rw [Nat.mul_zero, Nat.add_zero, (hev_v_q0 g.rep).1, hrep_V2]; congr 3; exact Fin.ext (by simp [p2, hi_val])
          · have g0 : evalWList (embed g.rep) (pc1Gs g hb) (pc1BV g hb + 5 * q + 0) = .top := by
              rw [hstep_gs g.rep _ (hbd 0 (by omega)), wf.hget_v q hq 0 (by omega) _]
              simp only [pc1BuildV, h2, ite_false, List.getElem_cons_zero, ite_true, pc1PU0Ref, pc1URef, evalWRef, Mk.invPBool, Bool.false_eq_true, hrep_u, Mk.invP, Bool.not_false]
              exact Mk.join_ne_atoms _ _ trivial trivial (hatom_ne p0 prev true false h0p)
            have g1 : evalWList (embed g.rep) (pc1Gs g hb) (pc1BV g hb + 5 * q + 1) = .top := by
              rw [hstep_gs g.rep _ (hbd 1 (by omega)), wf.hget_v q hq 1 (by omega) _]
              simp only [pc1BuildV, h2, ite_false, List.getElem_cons_succ, List.getElem_cons_zero, ite_true, pc1PU0Ref, pc1PURef, evalWRef, Mk.invPBool, hrep_u, Mk.invP, Bool.not_false]
              exact Mk.join_ne_atoms _ _ trivial trivial (hatom_ne p0 prev true true h0p)
            have g2 : evalWList (embed g.rep) (pc1Gs g hb) (pc1BV g hb + 5 * q + 2) = .atom (g.blockOrbit (c1Perm g ((pc1IdxGe2 g.blocks)[q]'hq))) true := by
              rw [hstep_gs g.rep _ (hbd 2 (by omega)), wf.hget_v q hq 2 (by omega) _]
              simp only [pc1BuildV, h2, ite_false, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true]
              rw [hev_n g.rep _ (by omega), hrep_bv]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, g0, Mk.meet_top_right]; rfl
            rw [hstep_gs g.rep _ (hbd 3 (by omega)), wf.hget_v q hq 3 (by omega) _]
            simp only [pc1BuildV, h2, ite_false, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, evalWRef, Mk.invPBool, g2, g1, Mk.meet_top_right]
        have hpair0 : isDCrossPair r1.val r2.val flip (.atom (g.blockOrbit (c1Perm g p0)) true) (.atom (g.blockOrbit (c1Perm g prev)) false) =
            decide (a = p0 ∧ c.val = q + 1 ∧ flip = true) := by
          rw [hisCr_eq p0 prev true false]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
          constructor
          · intro ⟨h1, h2⟩; rcases h1 with ⟨h1a, h1c⟩ | ⟨h1a, h1c⟩
            · exact ⟨h1a.symm, by rw [← h1c, hprev_val], by cases flip <;> simp_all⟩
            · exfalso; have h1' := congrArg Fin.val h1a; have h2' := congrArg Fin.val h1c; dsimp only [p0, prev] at h1' h2'; omega
          · intro ⟨ha', hcv, hf⟩; rw [ha', hf]; exact ⟨Or.inl ⟨rfl, Fin.ext (hprev_val.trans hcv.symm)⟩, rfl⟩
        have hpair1 : isDCrossPair r1.val r2.val flip (.atom (g.blockOrbit (c1Perm g p0)) true) (.atom (g.blockOrbit (c1Perm g prev)) true) =
            decide (a = p0 ∧ c.val = q + 1 ∧ flip = false) := by
          rw [hisCr_eq p0 prev true true]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
          constructor
          · intro ⟨h1, h2⟩; rcases h1 with ⟨h1a, h1c⟩ | ⟨h1a, h1c⟩
            · exact ⟨h1a.symm, by rw [← h1c, hprev_val], by cases flip <;> simp_all⟩
            · exfalso; have h1' := congrArg Fin.val h1a; have h2' := congrArg Fin.val h1c; dsimp only [p0, prev] at h1' h2'; omega
          · intro ⟨ha', hcv, hf⟩; rw [ha', hf]; exact ⟨Or.inl ⟨rfl, Fin.ext (hprev_val.trans hcv.symm)⟩, rfl⟩
        have h4_0 : isDCrossPair r1.val r2.val flip (evalWRef (embed g.rep) (pc1Gs g hb) (pc1ZRef g ((pc1IdxGe2 g.blocks)[q]'hq)))
            (evalWRef (embed g.rep) (pc1Gs g hb) (.inr (pc1BV g hb + 5 * q + 3), false)) = false := by
          rw [hev_z g.rep _ (by omega), hrep_bv]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hrep_v3]
          rw [hisCr_eq _ _ false true]
          have : ¬ (((pc1IdxGe2 g.blocks)[q]'hq = a ∧ (pc1IdxGe2 g.blocks)[q]'hq = c) ∨ ((pc1IdxGe2 g.blocks)[q]'hq = c ∧ (pc1IdxGe2 g.blocks)[q]'hq = a)) := fun h => by
            rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> (have := congrArg Fin.val (h1'.symm.trans h2'); omega)
          simp [this]
        unfold pc1BuildV
        by_cases h2 : ((pc1IdxGe2 g.blocks)[q]'hq).val = 2
        · simp only [h2, ite_true, List.getElem_cons_zero, List.getElem_cons_succ, Bool.false_and, Bool.true_and, Nat.add_zero]
          rw [h4_0]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
          have ht0 : isDCrossPair r1.val r2.val flip (evalWRef (embed g.rep) (pc1Gs g hb) (pc1N0Ref g)) (evalWRef (embed g.rep) (pc1Gs g hb) (pc1ZRef g prev)) =
              decide (a = p0 ∧ c.val = q + 1 ∧ flip = true) := by
            rw [hev_n0 g.rep, hev_z g.rep prev (by dsimp [prev]; omega), hrep_bv, hrep_bv]; simp only [Mk.invP, Bool.not_false]; exact hpair0
          have ht1 : isDCrossPair r1.val r2.val flip (evalWRef (embed g.rep) (pc1Gs g hb) (pc1N0Ref g)) (evalWRef (embed g.rep) (pc1Gs g hb) (pc1V1Ref g)) =
              decide (a = p0 ∧ c.val = q + 1 ∧ flip = false) := by
            rw [hev_n0 g.rep, hrep_bv]; simp only [Mk.invP, Bool.not_false, pc1V1Ref, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (hev_c1 g.rep).2.2.1, hrep_V1]
            have hp1 : p1 = prev := Fin.ext (by dsimp [p1, prev]; omega)
            rw [hp1]; exact hpair1
          have hprev_eq : ∀ (h : 2 - 1 < g.blocks), (⟨2 - 1, h⟩ : Fin g.blocks) = prev := fun _ =>
            Fin.ext (by dsimp only; rw [hprev_val]; omega)
          simp only [hprev_eq]; rw [ht0, ht1]; by_cases hq' : a = p0 ∧ c.val = q + 1 <;> cases flip <;> simp [hq']
        · simp only [h2, ite_false, List.getElem_cons_zero, List.getElem_cons_succ, Bool.false_and, Bool.true_and, Nat.add_zero]
          rw [h4_0]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
          have ht0 : isDCrossPair r1.val r2.val flip (evalWRef (embed g.rep) (pc1Gs g hb) (pc1PU0Ref g)) (evalWRef (embed g.rep) (pc1Gs g hb) (pc1URef g prev)) =
              decide (a = p0 ∧ c.val = q + 1 ∧ flip = true) := by
            simp only [pc1PU0Ref, pc1URef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hrep_u, Mk.invP, Bool.not_false]; exact hpair0
          have ht1 : isDCrossPair r1.val r2.val flip (evalWRef (embed g.rep) (pc1Gs g hb) (pc1PU0Ref g)) (evalWRef (embed g.rep) (pc1Gs g hb) (pc1PURef g prev)) =
              decide (a = p0 ∧ c.val = q + 1 ∧ flip = false) := by
            simp only [pc1PU0Ref, pc1PURef, evalWRef, Mk.invPBool, hrep_u, Mk.invP, Bool.not_false]; exact hpair1
          rw [ht0, ht1]; by_cases hq' : a = p0 ∧ c.val = q + 1 <;> cases flip <;> simp [hq']
      have haux : ∀ m (hm : m ≤ (pc1IdxGe2 g.blocks).length),
          countCrossWRange g (pc1Gs g hb) r1 r2 flip (pc1BV g hb) (pc1BV g hb + 5 * m) = if a = p0 ∧ 1 ≤ c.val ∧ c.val ≤ m then 1 else 0 := by
        intro m; induction m with
        | zero =>
            intro _; unfold countCrossWRange
            simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_self, List.range_zero, List.countP_nil]
            split
            · rename_i h; exfalso; omega
            · rfl
        | succ m ih =>
            intro hm
            rw [countCrossWRange_split g (pc1Gs g hb) r1 r2 flip (show pc1BV g hb ≤ pc1BV g hb + 5 * m by omega) (show pc1BV g hb + 5 * m ≤ pc1BV g hb + 5 * (m + 1) by omega),
                ih (by omega), hstep5 m (by omega)]
            by_cases ha0 : a = p0
            · by_cases hc1 : 1 ≤ c.val
              · by_cases hle : c.val ≤ m
                · have hne : c.val ≠ m + 1 := by omega
                  have hle1 : c.val ≤ m + 1 := by omega
                  simp only [ha0, hc1, hle, hne, hle1, and_self, and_false, ite_true, ite_false, Nat.add_zero]
                · by_cases heq : c.val = m + 1
                  · have hle1 : c.val ≤ m + 1 := by omega
                    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hle h.2.2)),
                        ite_eq_left_of_eq_true _ _ (eq_true ⟨ha0, heq⟩),
                        ite_eq_left_of_eq_true _ _ (eq_true ⟨ha0, hc1, hle1⟩)]
                  · have hnle1 : ¬ (c.val ≤ m + 1) := by omega
                    simp only [ha0, hc1, hle, heq, hnle1, and_false, ite_false, Nat.add_zero]
              · have hne : c.val ≠ m + 1 := by omega
                simp only [ha0, hc1, hne, false_and, and_false, ite_false, Nat.add_zero]
            · simp only [ha0, false_and, ite_false, Nat.add_zero]
      rw [wf.hbP_eq, ← pre.hidxGe2_len, haux (pc1IdxGe2 g.blocks).length (Nat.le_refl _), pre.hidxGe2_len]
      by_cases ha0 : a = p0
      · by_cases hc1 : 1 ≤ c.val
        · by_cases hlt : c.val < g.blocks - 1
          · have hle : c.val ≤ g.blocks - 2 := by generalize c.val = cv at hlt ⊢; omega
            simp only [ha0, hc1, hlt, hle, and_self, ite_true]
          · have hnle : ¬ (c.val ≤ g.blocks - 2) := by generalize c.val = cv at hlt ⊢; omega
            simp only [ha0, hc1, hlt, hnle, and_false, ite_false]
        · simp only [ha0, hc1, false_and, and_false, ite_false]
      · simp only [ha0, false_and, ite_false]
    have hseg4 : countCrossWRange g (pc1Gs g hb) r1 r2 flip (pc1BP g hb) (pc1Gs3 g hb).length = if 1 ≤ a.val then 1 else 0 := by
      have h2c := c1Pairs_length_twice g.blocks (by omega)
      have hstep2 : ∀ (q : Nat) (hq : q < (c1Pairs g.blocks).length),
          countCrossWRange g (pc1Gs g hb) r1 r2 flip (pc1BP g hb + 2 * q) (pc1BP g hb + 2 * (q + 1)) =
            if (c1Pairs g.blocks)[q]'hq = (a, c) then 1 else 0 := fun q hq => by
        have hbd0 : pc1BP g hb + 2 * q < (pc1Gs g hb).length := by have := wf.hgs3_len; omega
        have hbd1 : pc1BP g hb + 2 * q + 1 < (pc1Gs g hb).length := by have := wf.hgs3_len; omega
        rw [show pc1BP g hb + 2 * (q + 1) = (pc1BP g hb + 2 * q + 1) + 1 by omega,
            countCrossWRange_split g (pc1Gs g hb) r1 r2 flip (a := pc1BP g hb + 2 * q) (b := pc1BP g hb + 2 * q + 1) (c := pc1BP g hb + 2 * q + 1 + 1) (by omega) (by omega),
            countCrossWRange_single g (pc1Gs g hb) r1 r2 flip (pc1BP g hb + 2 * q) hbd0,
            countCrossWRange_single g (pc1Gs g hb) r1 r2 flip (pc1BP g hb + 2 * q + 1) hbd1,
            (wf.hget_p q hq hbd0 hbd1).1, (wf.hget_p q hq hbd0 hbd1).2]
        have hpm := (mem_c1Pairs_iff ((c1Pairs g.blocks)[q]'hq).1 ((c1Pairs g.blocks)[q]'hq).2).mp (List.getElem_mem _)
        have hlt_q : ((c1Pairs g.blocks)[q]'hq).1.val < ((c1Pairs g.blocks)[q]'hq).2.val := hpm.2
        have hp_eq_iff : (((c1Pairs g.blocks)[q]'hq).2 = a ∧ ((c1Pairs g.blocks)[q]'hq).1 = c) ∨
            (((c1Pairs g.blocks)[q]'hq).2 = c ∧ ((c1Pairs g.blocks)[q]'hq).1 = a) ↔ (c1Pairs g.blocks)[q]'hq = (a, c) := by
          constructor
          · intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exfalso; have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2; omega
            · exact Prod.ext h2 h1
          · intro h; right; exact ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
        have ht0 : isDCrossPair r1.val r2.val flip
            (evalWRef (embed g.rep) (pc1Gs g hb) (pc1PURef g ((c1Pairs g.blocks)[q]'hq).2))
            (evalWRef (embed g.rep) (pc1Gs g hb) (pc1URef g ((c1Pairs g.blocks)[q]'hq).1)) =
            decide ((c1Pairs g.blocks)[q]'hq = (a, c) ∧ flip = true) := by
          simp only [pc1PURef, pc1URef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_true, ite_false, hrep_u, Mk.invP, Bool.not_false]
          rw [hisCr_eq _ _ true false]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff, hp_eq_iff]
          cases flip <;> simp
        have ht1 : isDCrossPair r1.val r2.val flip
            (evalWRef (embed g.rep) (pc1Gs g hb) (if ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2 then pc1V2Ref g hb else pc1PURef g ((c1Pairs g.blocks)[q]'hq).2))
            (evalWRef (embed g.rep) (pc1Gs g hb) (if ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2 then pc1V1Ref g else pc1PURef g ((c1Pairs g.blocks)[q]'hq).1)) =
            decide ((c1Pairs g.blocks)[q]'hq = (a, c) ∧ flip = false) := by
          have hpair_val :
              evalWRef (embed g.rep) (pc1Gs g hb) (if ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2 then pc1V2Ref g hb else pc1PURef g ((c1Pairs g.blocks)[q]'hq).2) =
                .atom (g.blockOrbit (c1Perm g ((c1Pairs g.blocks)[q]'hq).2)) true ∧
              evalWRef (embed g.rep) (pc1Gs g hb) (if ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2 then pc1V1Ref g else pc1PURef g ((c1Pairs g.blocks)[q]'hq).1) =
                .atom (g.blockOrbit (c1Perm g ((c1Pairs g.blocks)[q]'hq).1)) true := by
            by_cases h12 : ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2
            · simp only [h12, and_self, ite_true, pc1V2Ref, pc1V1Ref, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (hev_v_q0 g.rep).1, (hev_c1 g.rep).2.2.1, hrep_V2, hrep_V1]
              exact ⟨congrArg (fun u => Mk.atom (g.blockOrbit (c1Perm g u)) true) (Fin.ext h12.2.symm),
                     congrArg (fun u => Mk.atom (g.blockOrbit (c1Perm g u)) true) (Fin.ext h12.1.symm)⟩
            · simp only [h12, ite_false, pc1PURef, evalWRef, Mk.invPBool, hrep_u, Mk.invP, Bool.not_false]; exact ⟨rfl, rfl⟩
          rw [hpair_val.1, hpair_val.2, hisCr_eq _ _ true true]
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff, hp_eq_iff]
          cases flip <;> simp
        by_cases h12 : ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2
        · simp only [h12, and_self, ite_true] at ht1 ⊢
          simp only [Bool.true_and, ht0, ht1]
          by_cases he : (c1Pairs g.blocks)[q]'hq = (a, c) <;> cases flip <;> simp [he]
        · simp only [h12, ite_false] at ht1 ⊢
          simp only [Bool.true_and, ht0, ht1]
          by_cases he : (c1Pairs g.blocks)[q]'hq = (a, c) <;> cases flip <;> simp [he]
      have haux : ∀ m (hm : m ≤ (c1Pairs g.blocks).length),
          countCrossWRange g (pc1Gs g hb) r1 r2 flip (pc1BP g hb) (pc1BP g hb + 2 * m) =
            ((c1Pairs g.blocks).take m).countP (fun p => decide (p = (a, c))) := by
        intro m; induction m with
        | zero => intro _; unfold countCrossWRange; simp
        | succ m ih =>
            intro hm
            rw [countCrossWRange_split g (pc1Gs g hb) r1 r2 flip (show pc1BP g hb ≤ pc1BP g hb + 2 * m by omega) (show pc1BP g hb + 2 * m ≤ pc1BP g hb + 2 * (m + 1) by omega),
                ih (by omega), hstep2 m (by omega), List.take_succ_eq_append_getElem (by omega), List.countP_append, List.countP_cons, List.countP_nil]
            by_cases he : (c1Pairs g.blocks)[m]'(by omega) = (a, c) <;> simp [he]
      have hlen_eq : (pc1Gs3 g hb).length = pc1BP g hb + 2 * (c1Pairs g.blocks).length := by rw [wf.hgs3_len]; omega
      rw [hlen_eq, haux (c1Pairs g.blocks).length (Nat.le_refl _), List.take_length]
      by_cases ha1 : 1 ≤ a.val
      · simp only [ha1, ite_true]
        have hmem : (a, c) ∈ c1Pairs g.blocks := (mem_c1Pairs_iff a c).mpr ⟨ha1, hac_lt⟩
        have hnd := c1Pairs_nodup g.blocks
        rw [countP_eq_sumNat]
        have hcongr : sumNat (fun p => if decide (p = (a, c)) then 1 else 0) (c1Pairs g.blocks) =
            sumNat (fun p => if p = (a, c) then 1 else 0) (c1Pairs g.blocks) := by
          apply sumNat_congr; intro p _; by_cases he : p = (a, c) <;> simp [he]
        rw [hcongr, sumNat_ite_eq_of_mem (a, c) 1 _ hnd hmem]
      · simp only [ha1, ite_false]
        exact (countP_eq_zero_iff _ _).mpr (fun p hp => by
          have h1 := ((mem_c1Pairs_iff p.1 p.2).mp hp).1
          have hne : p ≠ (a, c) := fun h => by subst h; dsimp only at h1; omega
          simp [hne])
    rw [hseg1, hseg2, hseg3, hseg4, hseg5]
    by_cases ha0 : a.val = 0
    · have hap0 : a = p0 := Fin.ext ha0
      have hc_pos : 1 ≤ c.val := by omega
      have hc_lt : c.val < g.blocks := c.isLt
      by_cases hcs : c.val = g.blocks - 1
      · have hcp : c = ps := Fin.ext hcs
        have hnot1 : ¬ (1 ≤ p0.val) := by dsimp [p0]; omega
        have hnot2 : ¬ (ps.val < g.blocks - 1) := by dsimp [ps]; omega
        simp only [hap0, hcp, hnot1, hnot2, and_self, and_false, ite_true, ite_false]
      · have hne_cs : c ≠ ps := fun h => hcs (congrArg Fin.val h)
        have hnot1 : ¬ (1 ≤ p0.val) := by dsimp [p0]; omega
        have hlt_cs : c.val < g.blocks - 1 := by omega
        simp only [hap0, hne_cs, hc_pos, hlt_cs, hnot1, and_self, and_false, ite_true, ite_false]
    · have ha1 : 1 ≤ a.val := by omega
      have hne_ap0 : a ≠ p0 := fun h => ha0 (congrArg Fin.val h)
      simp only [ha1, hne_ap0, false_and, ite_true, ite_false]
  exact ⟨d, hexact, hlp_d, hpr_d, hsz_d, hdep_d, hcross_d⟩

/-- **Theorem H (`leaf-P` Simultaneous Optimal Size and Logarithmic Depth — `P1-14` Breakthrough)**:
    For EVERY cell `g : Cell k n` (across ALL signatures: `b = 1`, `b = 2, h = 0`, `b = 2, h ≥ 1`,
    and `b ≥ 3, h ≥ 0`), there exists a constant-free `IsLeafP` exact-guard DAG `d : Dag n` that is
    simultaneously:
    1. size-optimal (`d.size = exactLeafPDagSize g`);
    2. target-pruned (`IsTargetPruned (embed g.rep) d`);
    3. logarithmically shallow (`dagDepth d ≤ ceilLog2 (d.size + 1) + 14`);
    4. cross-bucket tight for `b ≥ 3` (`∀ r1 < r2, ∀ flip, crossDag (p := 0) g d r1 r2 flip = 1`).
    Conversely, EVERY size-optimal `IsLeafP` exact guard `d'` automatically satisfies
    `ceilLog2 (d'.size + 1) ≤ dagDepth d'`. -/
theorem theorem_H_leafP_optimal_size_log_depth {k n : Nat} (g : Cell k n) :
    (∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ IsTargetPruned (embed g.rep) d ∧
      d.size = exactLeafPDagSize g ∧ dagDepth d ≤ ceilLog2 (d.size + 1) + 14 ∧
      (3 ≤ g.blocks → ∀ r1 r2 : Fin g.blocks, r1.val < r2.val → ∀ flip : Bool, crossDag (p := 0) g d r1 r2 flip = 1)) ∧
    (∀ d' : Dag n, IsExactGuardDag g d' → d'.IsLeafP → d'.size = exactLeafPDagSize g →
      ceilLog2 (d'.size + 1) ≤ dagDepth d') := by
  refine ⟨?_, fun d' hd' hlp' hopt' => theorem_H_optimal_depth_lower_leafP g d' hd' hlp' hopt'⟩
  have hbpos := g.hblocks_pos
  by_cases hb1 : g.blocks = 1
  · obtain ⟨d, hd, hlp, hsz, hdep⟩ := theorem_H_leafP_b1 g hb1
    exact ⟨d, hd, hlp, isTargetPruned_of_optimal_leafP g d hd hlp hsz, hsz, by omega, fun h3 => by omega⟩
  · by_cases hb2 : g.blocks = 2
    · by_cases hh0 : g.hLen = 0
      · obtain ⟨d, hd, hlp, hsz, hdep⟩ := theorem_H_leafP_b2_h0 g hb2 hh0
        exact ⟨d, hd, hlp, isTargetPruned_of_optimal_leafP g d hd hlp hsz, hsz, by omega, fun h3 => by omega⟩
      · obtain ⟨d, hd, hlp, hsz, hdep⟩ := theorem_H_leafP_b2_mixed g hb2 (by omega)
        exact ⟨d, hd, hlp, isTargetPruned_of_optimal_leafP g d hd hlp hsz, hsz, by omega, fun h3 => by omega⟩
    · have hb3 : 3 ≤ g.blocks := by omega
      obtain ⟨d, hd, hlp, hpr, hsz, hdep, hcr⟩ := theorem_H_leafP_b_ge3 g hb3
      exact ⟨d, hd, hlp, hpr, hsz, hdep, fun _ => hcr⟩

end OddFlatCircuitComplexity
