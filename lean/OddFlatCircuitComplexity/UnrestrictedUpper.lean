/-
  OddFlatCircuitComplexity.UnrestrictedUpper — All four explicit `compileDag`
  upper-bound constructions for Theorem I (unrestricted straight-line binary-gate
  DAGs with free internal `P`):
    1. `b = 1` (all 3 regimes: `n`, `n + 1`, `n + 2`),
    2. `b ≥ 2` mixed (`h ≥ 1`) and `b = 2, h = 0` (`2b^2 + n - b + 1`, `n + 7` at `b = 2`),
    3. `b ≥ 3, h = 0` (`2b^2 + n - b` via cyclic `F_i, S_i, H_i`, nonadjacent `C_{p,r}`, `V ∧ PV`),
  together with complete exact **Theorem I** (`theorem_I_exact_unrestricted`).

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatCircuitComplexity.UnrestrictedLower

namespace OddFlatCircuitComplexity

/-! ### 1. Shared upper-bound helpers (`pushAllBlockConjs`, `nonAdjPairs`) -/

/-- Build `Z_0, ..., Z_{b-1}` (or `P Z_r` when `neg = true`) in `m - b` gates. -/
def pushAllBlockConjs {k n : Nat} (g : Cell k n) (neg : Bool) (gs : List (WGate n)) :
    List (WGate n) × List (WRef n) :=
  pushEach (fun acc r => pushMeetW acc (blockLitRefs g neg r).1 (blockLitRefs g neg r).2)
    gs (List.finRange g.blocks)

theorem sum_blockSize_sub_one {k n : Nat} (g : Cell k n) :
    sumNat (fun r : Fin g.blocks => g.blockSize r - 1) (List.finRange g.blocks) = g.mLen - g.blocks := by
  have ha := sumNat_add (fun r : Fin g.blocks => g.blockSize r - 1) (fun _ => 1) (List.finRange g.blocks)
  rw [sumNat_const, List.length_finRange, Nat.one_mul] at ha
  rw [sumNat_congr _ g.blockSize _ (fun r _ => Nat.sub_add_cancel (g.blockSize_pos r)), g.sum_blockSize] at ha
  omega

theorem pushAllBlockConjs_spec {k n : Nat} (g : Cell k n) (neg : Bool)
    (gs : List (WGate n)) (hwf : wfWList gs) :
    let res := pushAllBlockConjs g neg gs
    (∃ suf, res.1 = gs ++ suf ∧ suf.length = g.mLen - g.blocks) ∧
    wfWList res.1 ∧
    res.2.length = g.blocks ∧
    (∀ r ∈ res.2, r.wf res.1.length) ∧
    (lpWList gs → lpWList res.1 ∧ ∀ r ∈ res.2, r.lp) ∧
    ∀ (x : Word k n) (r : Fin g.blocks) (hr : r.val < res.2.length),
      evalWRef (embed x) res.1 (res.2[r.val]'hr) = Mk.invPBool neg (blockVal g x r) := by
  let step (acc : List (WGate n)) (r : Fin g.blocks) :=
    pushMeetW acc (blockLitRefs g neg r).1 (blockLitRefs g neg r).2
  obtain ⟨⟨suf, hsuf, hsufl⟩, hwfr, hlenr, hwf_refs, hevr⟩ :=
    pushEach_spec step (fun r => g.blockSize r - 1)
      (fun acc r h => let s := push_blockConj_spec g neg r acc h; ⟨s.1, s.2.1, s.2.2.1⟩)
      (List.finRange g.blocks) gs hwf
  rw [sum_blockSize_sub_one g] at hsufl
  rw [List.length_finRange] at hlenr
  refine ⟨⟨suf, hsuf, hsufl⟩, hwfr, hlenr, hwf_refs, ?_, ?_⟩
  · intro hlp
    exact pushEach_lp step (fun acc r h => let s := push_blockConj_spec g neg r acc h; ⟨s.2.1, s.2.2.2.1⟩)
      (List.finRange g.blocks) gs hwf hlp
  · intro x r hr
    have hfin_lt : r.val < (List.finRange g.blocks).length := by simp [r.isLt]
    have hget : (List.finRange g.blocks)[r.val]'hfin_lt = r := by simp
    have h := hevr k (embed x) (fun r' => Mk.invPBool neg (blockVal g x r'))
      (fun acc r' hacc => (push_blockConj_spec g neg r' acc hacc).2.2.2.2 x) r.val hr hfin_lt
    rwa [hget] at h

/-- Nonadjacent unordered pairs `0 ≤ p < r < b` with `r - p ≠ 1` and `r - p ≠ b - 1`. -/
def nonAdjPairs (b : Nat) : List (Fin b × Fin b) :=
  (allPairs (List.finRange b)).filter (fun q => decide (q.2.val - q.1.val ≠ 1 ∧ q.2.val - q.1.val ≠ b - 1))

theorem nonAdjPairs_length_mul_two (b : Nat) (hb : 3 ≤ b) :
    2 * (nonAdjPairs b).length = b * (b - 3) := by
  unfold nonAdjPairs
  rw [length_filter_eq_countP]
  let P (q : Fin b × Fin b) : Bool := decide (q.2.val - q.1.val ≠ 1 ∧ q.2.val - q.1.val ≠ b - 1)
  have hadd := countP_add_not P (allPairs (List.finRange b))
  rw [allPairs_length, List.length_finRange] at hadd
  -- Count adjacent pairs `!P q`: exactly `b` pairs (`(i, i+1)` for `i < b-1`, plus `(0, b-1)`).
  let adjList : List (Fin b × Fin b) :=
    (⟨0, by omega⟩, ⟨b - 1, by omega⟩) ::
      (List.finRange (b - 1)).map (fun i => (⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩))
  have hadj_len : adjList.length = b := by simp [adjList]; omega
  have hadj_nd : adjList.Nodup := by
    refine List.pairwise_cons.mpr ⟨?_, nodup_map_of_inj _ (fun x y h => by
      injection h with h1 _; exact Fin.ext (by simpa using congrArg Fin.val h1)) _ (List.nodup_finRange _)⟩
    intro q hq heq; subst heq
    rcases List.mem_map.mp hq with ⟨i, _, hi⟩
    injection hi with h1 h2
    have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2
    dsimp only at h1v h2v; omega
  have hadj_sub : ∀ q ∈ adjList, q ∈ allPairs (List.finRange b) := by
    intro q hq; dsimp only [adjList] at hq; cases hq with
    | head => exact mem_allPairs_of_lt _ (finRange_pairwise b) (List.mem_finRange _) (List.mem_finRange _) (by dsimp; omega)
    | tail _ hm =>
        rcases List.mem_map.mp hm with ⟨i, _, rfl⟩
        exact mem_allPairs_of_lt _ (finRange_pairwise b) (List.mem_finRange _) (List.mem_finRange _) (by dsimp; omega)
  have hcongr : (allPairs (List.finRange b)).filter (fun q => !P q) =
      (allPairs (List.finRange b)).filter (fun q => memDecList q adjList) := by
    apply filter_congr_mem; intro q hq
    have hlt := allPairs_lt_of_pairwise _ (finRange_pairwise b) hq
    cases hnp : !P q with
    | true =>
        symm; rw [memDecList_eq_true]
        simp only [P, Bool.not_eq_true', decide_eq_false_iff_not] at hnp
        dsimp only [adjList]; rw [List.mem_cons]
        by_cases h1 : q.2.val - q.1.val = 1
        · right; apply List.mem_map.mpr
          refine ⟨⟨q.1.val, by omega⟩, List.mem_finRange _, ?_⟩
          exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
        · have h2 : q.2.val - q.1.val = b - 1 := by
            by_cases h2' : q.2.val - q.1.val = b - 1; exact h2'
            exact absurd ⟨h1, h2'⟩ hnp
          left; exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    | false =>
        symm; rw [memDecList_eq_false]; intro hm
        simp only [P, Bool.not_eq_false', decide_eq_true_eq] at hnp
        dsimp only [adjList] at hm; rw [List.mem_cons] at hm
        rcases hm with rfl | htl
        · exact hnp.2 rfl
        · rcases List.mem_map.mp htl with ⟨i, _, hi⟩
          rw [← hi] at hnp; exact hnp.1 (by dsimp; omega)
  have hadj_cnt : (allPairs (List.finRange b)).countP (fun q => !P q) = b := by
    rw [← length_filter_eq_countP, hcongr,
        length_filter_memDecList adjList hadj_nd _ (allPairs_nodup_of_pairwise _ (finRange_pairwise b)) hadj_sub,
        hadj_len]
  have hch := choose_two_mul_two b
  have hmul : b * (b - 1) = b * (b - 3) + 2 * b := by
    calc b * (b - 1) = b * ((b - 3) + 2) := by congr 1; omega
      _ = b * (b - 3) + b * 2 := Nat.mul_add _ _ _
      _ = b * (b - 3) + 2 * b := by rw [Nat.mul_comm b 2]
  dsimp only [P] at hadd hadj_cnt
  omega

theorem mem_nonAdjPairs_iff {b : Nat} (p r : Fin b) :
    (p, r) ∈ nonAdjPairs b ↔ p.val < r.val ∧ r.val - p.val ≠ 1 ∧ r.val - p.val ≠ b - 1 := by
  unfold nonAdjPairs; rw [List.mem_filter]; simp only [decide_eq_true_eq]
  constructor
  · intro ⟨hm, h1, h2⟩
    exact ⟨allPairs_lt_of_pairwise _ (finRange_pairwise b) hm, h1, h2⟩
  · intro ⟨hlt, h1, h2⟩
    exact ⟨mem_allPairs_of_lt _ (finRange_pairwise b) (List.mem_finRange p) (List.mem_finRange r) hlt, h1, h2⟩

/-! ### 2. Regime 1: `b = 1` (all 3 subcases: `n`, `n + 1`, `n + 2`) -/

/-- **Theorem I Upper Bound (`b = 1`)**: Exact unrestricted DAG witnesses of sizes
    `n` (`h = 0`), `n + 1` (`h ≥ 1, c_0 = 1`), and `n + 2` (`h ≥ 1, c_0 ≥ 2`). -/
theorem theorem_I_upper_b1 {k n : Nat} (g : Cell k n) (hb : g.blocks = 1) :
    (g.hLen = 0 → ∃ d : Dag n, IsExactGuardDag g d ∧ d.size = n) ∧
    (1 ≤ g.hLen → g.blockSize ⟨0, g.hblocks_pos⟩ = 1 → ∃ d : Dag n, IsExactGuardDag g d ∧ d.size = n + 1) ∧
    (1 ≤ g.hLen → ∃ d : Dag n, IsExactGuardDag g d ∧ d.size = n + 2) := by
  let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  have hrm := g.b1_mLen_eq_blockSize hb
  have hmn := g.hLen_add_mLen
  have hcp := g.blockSize_pos r0
  have hr_all : ∀ r : Fin g.blocks, r = r0 := fun r => Fin.ext (by dsimp [r0]; omega)
  refine ⟨?_, ?_, ?_⟩
  · -- Subcase `h = 0`: `Z_0 ∨ P Z_0` (`c_0 = n` gates).
    intro hh
    obtain ⟨⟨s1, hs1, hs1l⟩, hwf1, hz1w, _, hz1e⟩ := push_blockConj_spec g false r0 [] wfWList_nil
    let gs := (pushMeetW [] (blockLitRefs g false r0).1 (blockLitRefs g false r0).2).1
    let zr := (pushMeetW [] (blockLitRefs g false r0).1 (blockLitRefs g false r0).2).2
    let gs' := gs ++ [⟨true, zr, zr.flip⟩]
    have hwf' : wfWList gs' := wfWList_snoc hwf1 hz1w (WRef.flip_wf hz1w)
    let outRef : WRef n := (.inr gs.length, false)
    have houtRef : outRef.wf gs'.length := by simp [outRef, WRef.wf, gs']
    refine ⟨compileDag gs' hwf' outRef houtRef, ?_,
      by dsimp only [compileDag, gs', gs]; rw [hs1]; simp [hs1l]; change g.mLen = g.blockSize r0 at hrm; omega⟩
    apply isExactGuardDag_of_cases
    · intro x hsc
      have ⟨_, hcls, hnf, _⟩ := (sameCell_iff_normVal g x).mp hsc
      rw [eval_compileDag]; simp only [outRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      rw [evalWList_snoc_last _ gs _ hz1w (WRef.flip_wf hz1w)]; simp only [ite_true, evalWRef_flip]
      have hz : evalWRef (embed x) gs zr = embed x (g.repCoord r0) := by
        have he := hz1e x; dsimp only [Mk.invPBool] at he
        rcases eval_blockVal_cases g x r0 with ⟨_, hbv⟩ | hbot
        · exact he.trans hbv
        · exfalso
          have hbv' : blockVal g x r0 = embed x (g.repCoord r0) := by
            unfold blockVal; cases hbl : g.blockList r0 with
            | nil => exact absurd hbl (g.blockList_ne_nil r0)
            | cons j js =>
                apply meetList_eq_const
                · exact hcls r0 j (by rw [hbl]; exact List.Mem.head _)
                · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
                  exact hcls r0 u (by rw [hbl]; exact List.Mem.tail _ hu)
          rw [hbv'] at hbot; have := hnf r0; rw [hbot] at this; cases this
      rw [hz]; exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf r0))
        (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf r0))) (Mk.invP_ne_self_of_nonFixed _ (hnf r0)).symm
    · intro x hdisj
      rw [eval_compileDag]; simp only [outRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      rw [evalWList_snoc_last _ gs _ hz1w (WRef.flip_wf hz1w)]; simp only [ite_true, evalWRef_flip]
      have hz : evalWRef (embed x) gs zr = .neut := by
        have he := hz1e x; dsimp only [Mk.invPBool] at he; rw [he]
        unfold blockVal; cases hbl : g.blockList r0 with
        | nil => exact absurd hbl (g.blockList_ne_nil r0)
        | cons j js =>
            have hmem_e : ∀ u ∈ g.blockList r0, normVal g x u = .neut := fun u hu =>
              (normVal_eq_neut_iff g x u).mpr (hdisj u (g.inBlock_inB_false (List.mem_filter.mp hu).2))
            apply meetList_eq_const .neut
            · exact hmem_e j (by rw [hbl]; exact List.Mem.head _)
            · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
              exact hmem_e u (by rw [hbl]; exact List.Mem.tail _ hu)
      rw [hz]; rfl
    · intro x hns hnd
      rw [eval_compileDag]; simp only [outRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      rw [evalWList_snoc_last _ gs _ hz1w (WRef.flip_wf hz1w)]; simp only [ite_true, evalWRef_flip]
      have hz : evalWRef (embed x) gs zr = .bot := by
        have he := hz1e x; dsimp only [Mk.invPBool] at he; rw [he]
        rcases eval_blockVal_cases g x r0 with ⟨hcls, hbv⟩ | hbot
        · exfalso; apply hns; apply (sameCell_iff_normVal g x).mpr
          refine ⟨(fun v hv => by rw [g.inB_false_of_hLen_zero hh v] at hv; cases hv),
                  (fun r => by rw [hr_all r]; exact hcls), fun r => ?_, fun r1 r2 hne => absurd ((hr_all r1).trans (hr_all r2).symm) hne⟩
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
  · -- Subcase `h ≥ 1, c_0 = 1`: `J = E ∨ u_0`, `G = J ∧ P J` (`h + 2 = n + 1` gates).
    intro hh hc1
    cases hnl : g.neutralList with
    | nil => unfold Cell.hLen at hh; rw [hnl] at hh; simp at hh
    | cons v0 vs =>
        have hhh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
        have hnl_iff : ∀ v : Fin n, g.inB v = true ↔ v ∈ v0 :: vs := fun v => by
          rw [← hnl]; exact ⟨fun h => List.mem_filter.mpr ⟨List.mem_finRange v, h⟩, fun h => (List.mem_filter.mp h).2⟩
        obtain ⟨⟨se, hse, hsel⟩, hwfe, hew, _, hee⟩ := pushNeutGuard_spec ([] : List (WGate n)) v0 vs wfWList_nil
        let gse := (pushNeutGuard [] v0 vs).1; let er := (pushNeutGuard [] v0 vs).2
        let yr : WRef n := (.inl (g.repCoord r0), false)
        let gs1 := gse ++ [⟨true, er, yr⟩]
        have hwf1 : wfWList gs1 := wfWList_snoc hwfe hew trivial
        let g1_b1 : WGate n := ⟨false, (.inr gse.length, false), (.inr gse.length, true)⟩
        let gs2 := gs1 ++ [g1_b1]
        have hwf2 : wfWList gs2 := wfWList_snoc (gt := g1_b1) hwf1 (by simp [g1_b1, WRef.wf, gs1]) (by simp [g1_b1, WRef.wf, gs1])
        let outRef2 : WRef n := (.inr gs1.length, false)
        have houtRef2 : outRef2.wf gs2.length := by simp [outRef2, WRef.wf, gs2]
        refine ⟨compileDag gs2 hwf2 outRef2 houtRef2, ?_,
          by dsimp only [compileDag, gs2, gs1, gse]; rw [hse]; simp [hsel]; change g.mLen = g.blockSize r0 at hrm; change g.blockSize r0 = 1 at hc1; omega⟩
        have hev_g : ∀ x : Word k n, evalDag (embed x) (compileDag gs2 hwf2 outRef2 houtRef2) =
            Mk.meet (Mk.join (neutVal x v0 vs) (embed x (g.repCoord r0)))
                    (Mk.invP (Mk.join (neutVal x v0 vs) (embed x (g.repCoord r0)))) := by
          intro x; rw [eval_compileDag]; simp only [outRef2, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
          rw [evalWList_snoc_last (embed x) gs1 g1_b1 (by simp [g1_b1, WRef.wf, gs1]) (by simp [g1_b1, WRef.wf, gs1])]
          simp only [g1_b1, Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool, ite_true]
          rw [evalWList_snoc_last (embed x) gse ⟨true, er, yr⟩ hew trivial]; simp only [ite_true, er, gse, hee k x]; rfl
        -- Notice `c_0 = 1` means `g.repCoord r0` is the ONLY element of `g.blockList r0`!
        have honly : ∀ j ∈ g.blockList r0, j = g.repCoord r0 := by
          intro j hj; by_cases he : j = g.repCoord r0; exact he
          exfalso
          have hrep_in : g.repCoord r0 ∈ g.blockList r0 := List.mem_filter.mpr ⟨List.mem_finRange _, g.repCoord_inBlock r0⟩
          have hnd : (g.blockList r0).Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
          have h2 : 2 ≤ (g.blockList r0).length := by
            have hle := sumNat_le (fun u : Fin n => (if u = j then 1 else 0) + (if u = g.repCoord r0 then 1 else 0))
              (fun _ => 1) (g.blockList r0) (fun u _ => by
                by_cases h1 : u = j <;> by_cases h2 : u = g.repCoord r0 <;> simp_all)
            rw [sumNat_add, sumNat_ite_eq j 1 _ hnd, sumNat_ite_eq (g.repCoord r0) 1 _ hnd,
                ite_eq_left hj, ite_eq_left hrep_in, sumNat_const, Nat.one_mul] at hle; omega
          change g.blockSize r0 = 1 at hc1
          unfold Cell.blockSize at hc1; omega
        apply isExactGuardDag_of_cases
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
                have hjeq := honly j (List.mem_filter.mpr ⟨List.mem_finRange j, hjb⟩)
                rw [hjeq, hxr]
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
  · -- Subcase `h ≥ 1`, general `c_0 ≥ 1`: `J = E ∨ P u_0`, `A = Z_0 ∧ J`, `G = A ∨ P A` (`n + 2` gates).
    intro hh
    cases hnl : g.neutralList with
    | nil => unfold Cell.hLen at hh; rw [hnl] at hh; simp at hh
    | cons v0 vs =>
        have hhh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
        have hnl_iff : ∀ v : Fin n, g.inB v = true ↔ v ∈ v0 :: vs := fun v => by
          rw [← hnl]; exact ⟨fun h => List.mem_filter.mpr ⟨List.mem_finRange v, h⟩, fun h => (List.mem_filter.mp h).2⟩
        obtain ⟨⟨se, hse, hsel⟩, hwfe, hew, _, hee⟩ := pushNeutGuard_spec ([] : List (WGate n)) v0 vs wfWList_nil
        let gse := (pushNeutGuard [] v0 vs).1; let er := (pushNeutGuard [] v0 vs).2
        obtain ⟨⟨sz, hsz, hszl⟩, hwfz, hzw, _, hze⟩ := push_blockConj_spec g false r0 gse hwfe
        let gsz := (pushMeetW gse (blockLitRefs g false r0).1 (blockLitRefs g false r0).2).1
        let zr := (pushMeetW gse (blockLitRefs g false r0).1 (blockLitRefs g false r0).2).2
        have hewz : er.wf gsz.length := WRef.wf_mono (by dsimp only [gsz]; rw [hsz, List.length_append]; exact Nat.le_add_right _ _) hew
        let pu0 : WRef n := (.inl (g.repCoord r0), true)
        let gt1 : WGate n := ⟨true, er, pu0⟩
        let gs1 := gsz ++ [gt1]
        let gt2 : WGate n := ⟨false, zr, (.inr gsz.length, false)⟩
        let gs2 := gs1 ++ [gt2]
        let gt3 : WGate n := ⟨true, (.inr gs1.length, false), (.inr gs1.length, true)⟩
        let gs3 := gs2 ++ [gt3]
        have hwf1 : wfWList gs1 := wfWList_snoc (gt := gt1) hwfz hewz trivial
        have hwf2 : wfWList gs2 := wfWList_snoc (gt := gt2) hwf1 (WRef.wf_mono (by dsimp only [gs1]; rw [List.length_append]; exact Nat.le_add_right _ _) hzw) (by simp [gt2, WRef.wf, gs1])
        have hwf3 : wfWList gs3 := wfWList_snoc (gt := gt3) hwf2 (by simp [gt3, WRef.wf, gs2]) (by simp [gt3, WRef.wf, gs2])
        let outRef3 : WRef n := (.inr gs2.length, false)
        have houtRef3 : outRef3.wf gs3.length := by simp [outRef3, WRef.wf, gs3]
        refine ⟨compileDag gs3 hwf3 outRef3 houtRef3, ?_,
          by have hl1 : gse.length = vs.length + 1 := by dsimp only [gse]; rw [hse]; simp [hsel]
             have hl2 : gsz.length = gse.length + (g.blockSize r0 - 1) := by dsimp only [gsz]; rw [hsz, List.length_append, hszl]
             dsimp only [compileDag, gs3, gs2, gs1]; simp only [List.length_append, List.length_cons, List.length_nil]
             change g.mLen = g.blockSize r0 at hrm; omega⟩
        have hev_g : ∀ x : Word k n, evalDag (embed x) (compileDag gs3 hwf3 outRef3 houtRef3) =
            let A := Mk.meet (blockVal g x r0) (Mk.join (neutVal x v0 vs) (Mk.invP (embed x (g.repCoord r0))))
            Mk.join A (Mk.invP A) := by
          intro x; rw [eval_compileDag]; simp only [outRef3, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
          rw [evalWList_snoc_last (embed x) gs2 gt3 (by simp [gt3, WRef.wf, gs2]) (by simp [gt3, WRef.wf, gs2])]
          simp only [gt3, ite_true, evalWRef, Mk.invPBool]
          rw [evalWList_snoc_last (embed x) gs1 gt2 (WRef.wf_mono (by dsimp only [gs1]; rw [List.length_append]; exact Nat.le_add_right _ _) hzw) (by simp [gt2, WRef.wf, gs1])]
          simp only [gt2, Bool.false_eq_true, ite_false]
          have hzr_ev : evalWRef (embed x) gs1 zr = blockVal g x r0 := by
            dsimp only [gs1]; rw [evalWRef_append_left _ gsz _ hzw]; simpa [Mk.invPBool] using hze x
          have hj_ev : evalWRef (embed x) gs1 (.inr gsz.length, false) = Mk.join (neutVal x v0 vs) (Mk.invP (embed x (g.repCoord r0))) := by
            simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
            rw [evalWList_snoc_last (embed x) gsz gt1 hewz trivial]; simp only [gt1, ite_true]
            have her_ev : evalWRef (embed x) gsz er = neutVal x v0 vs := by
              rw [show gsz = gse ++ sz from hsz, evalWRef_append_left _ gse sz hew]; exact hee k x
            rw [her_ev]; rfl
          rw [hzr_ev, hj_ev]
        apply isExactGuardDag_of_cases
        · intro x hsc; rw [hev_g]; dsimp only
          have ⟨hB, hcls, hnf, _⟩ := (sameCell_iff_normVal g x).mp hsc
          have he : neutVal x v0 vs = .neut := (eval_neutVal x v0 vs).1 (fun v hv => hB v ((hnl_iff v).mpr hv))
          have hbv : blockVal g x r0 = embed x (g.repCoord r0) := by
            unfold blockVal; cases hbl : g.blockList r0 with
            | nil => exact absurd hbl (g.blockList_ne_nil r0)
            | cons j js =>
                apply meetList_eq_const
                · exact hcls r0 j (by rw [hbl]; exact List.Mem.head _)
                · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
                  exact hcls r0 u (by rw [hbl]; exact List.Mem.tail _ hu)
          have hjtop : Mk.join .neut (Mk.invP (embed x (g.repCoord r0))) = .top := by
            apply Mk.join_ne_atoms .neut _ trivial (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf r0)))
            have h0 := hnf r0; cases h : embed x (g.repCoord r0) with
            | bot | top | neut => rw [h] at h0; cases h0
            | atom _ _ => simp only [Mk.invP]; exact fun hc => nomatch hc
          rw [he, hbv, hjtop, Mk.meet_top_right]
          exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf r0))
            (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf r0))) (Mk.invP_ne_self_of_nonFixed _ (hnf r0)).symm
        · intro x hdisj; rw [hev_g]; dsimp only
          have hu : embed x (g.repCoord r0) = .neut := by simp [embed, hdisj _ (g.repCoord_inB_false r0), embedAtom]
          have hbv : blockVal g x r0 = .neut := by
            unfold blockVal; cases hbl : g.blockList r0 with
            | nil => exact absurd hbl (g.blockList_ne_nil r0)
            | cons j js =>
                have hm : ∀ u ∈ g.blockList r0, normVal g x u = .neut := fun u hu' =>
                  (normVal_eq_neut_iff g x u).mpr (hdisj u (g.inBlock_inB_false (List.mem_filter.mp hu').2))
                apply meetList_eq_const .neut
                · exact hm j (by rw [hbl]; exact List.Mem.head _)
                · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu', rfl⟩; exact hm u (by rw [hbl]; exact List.Mem.tail _ hu')
          rw [hbv, hu, Mk.invP]
          rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
          · rw [(eval_neutVal x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (hall w hw))]; rfl
          · rw [(eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩]; rfl
        · intro x hns hnd; rw [hev_g]; dsimp only
          rcases eval_blockVal_cases g x r0 with ⟨hcls, hbv⟩ | hbot
          · rw [hbv]
            have hxr_nf : Mk.isNonFixed (embed x (g.repCoord r0)) := by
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
            rw [he_bot, Mk.join_bot_left,
                Mk.meet_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed hxr_nf)
                  (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hxr_nf))
                  (Mk.invP_ne_self_of_nonFixed _ hxr_nf).symm]; rfl
          · rw [hbot, Mk.meet_bot_left]; rfl

/-! ### 3. Regime 2: `b ≥ 2` mixed (`h ≥ 1`) and `b = 2, h = 0` (`2b^2 + n - b + 1` gates) -/

/-- Chain builder `A_i = Z_i ∧ T_{i-1}`, `T_i = A_i ∨ P A_i` for a list of `Z_i` refs. -/
private def pushChainT {n : Nat} (gs : List (WGate n)) (tRef : WRef n) :
    List (WRef n) → List (WGate n) × WRef n
  | [] => (gs, tRef)
  | z :: zs =>
      let gs1 := gs ++ [⟨false, z, tRef⟩]
      let aRef : WRef n := (.inr gs.length, false)
      let gs2 := gs1 ++ [⟨true, aRef, aRef.flip⟩]
      pushChainT gs2 (.inr gs1.length, false) zs

private def chainSem {k : Nat} (t0 : Mk k) : List (Mk k) → Mk k
  | [] => t0
  | z :: zs => let a := Mk.meet z t0; chainSem (Mk.join a (Mk.invP a)) zs

private theorem pushChainT_spec {n : Nat} :
    (zs : List (WRef n)) → (gs : List (WGate n)) → (tRef : WRef n) →
    wfWList gs → tRef.wf gs.length → (∀ r ∈ zs, r.wf gs.length) →
    let res := pushChainT gs tRef zs
    (∃ suf, res.1 = gs ++ suf ∧ suf.length = 2 * zs.length) ∧
    wfWList res.1 ∧ res.2.wf res.1.length ∧
    ∀ (k : Nat) (x : Fin n → Mk k),
      evalWRef x res.1 res.2 = chainSem (evalWRef x gs tRef) (zs.map (evalWRef x gs))
  | [], gs, tRef, hwf, ht, _ => ⟨⟨[], by simp [pushChainT]⟩, hwf, ht, fun _ _ => rfl⟩
  | z :: zs, gs, tRef, hwf, ht, hzs => by
      have hz := hzs z (List.Mem.head _)
      let gs1 := gs ++ [⟨false, z, tRef⟩]
      let aRef : WRef n := (.inr gs.length, false)
      let gs2 := gs1 ++ [⟨true, aRef, aRef.flip⟩]
      have hwf1 : wfWList gs1 := wfWList_snoc hwf hz ht
      have ha1 : aRef.wf gs1.length := by simp [aRef, WRef.wf, gs1]
      have hwf2 : wfWList gs2 := wfWList_snoc hwf1 ha1 (WRef.flip_wf ha1)
      have ht2 : WRef.wf gs2.length ((.inr gs1.length, false) : WRef n) := by simp [WRef.wf, gs2]
      have hzs2 : ∀ r ∈ zs, r.wf gs2.length := fun r hr =>
        WRef.wf_mono (by simp [gs2, gs1]) (hzs r (List.Mem.tail _ hr))
      obtain ⟨⟨suf, hsuf, hsufl⟩, hwfr, houtw, hevr⟩ := pushChainT_spec zs gs2 (.inr gs1.length, false) hwf2 ht2 hzs2
      refine ⟨⟨⟨false, z, tRef⟩ :: ⟨true, aRef, aRef.flip⟩ :: suf,
        by simp only [pushChainT]; rw [hsuf]; simp [gs2, gs1, List.append_assoc],
        by simp [hsufl]; omega⟩, hwfr, houtw, fun k x => ?_⟩
      simp only [pushChainT, List.map_cons, chainSem]
      rw [hevr k x]
      have hev_t2 : evalWRef x gs2 (.inr gs1.length, false) =
          Mk.join (Mk.meet (evalWRef x gs z) (evalWRef x gs tRef))
                  (Mk.invP (Mk.meet (evalWRef x gs z) (evalWRef x gs tRef))) := by
        simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
        rw [evalWList_snoc_last x gs1 ⟨true, aRef, aRef.flip⟩ ha1 (WRef.flip_wf ha1)]
        simp only [ite_true]
        rw [evalWRef_flip]
        simp only [aRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
        rw [evalWList_snoc_last x gs ⟨false, z, tRef⟩ hz ht]
        rfl
      have hmap : zs.map (evalWRef x gs2) = zs.map (evalWRef x gs) := by
        apply List.map_congr_left; intro r hr
        have h1 := evalWRef_append_left x gs [⟨false, z, tRef⟩, ⟨true, aRef, aRef.flip⟩] (hzs r (List.Mem.tail _ hr))
        simpa [gs2, gs1, List.append_assoc] using h1
      rw [hev_t2, hmap]

private theorem chainSem_bot {k : Nat} (zs : List (Mk k)) : chainSem .bot zs = .bot := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp only [chainSem, Mk.meet_bot_right, Mk.invP, Mk.join_self]; exact ih

private theorem chainSem_mem_bot {k : Nat} (t0 : Mk k) (zs : List (Mk k))
    (h : ∃ z ∈ zs, z = .bot) : chainSem t0 zs = .bot := by
  induction zs generalizing t0 with
  | nil => obtain ⟨_, hm, _⟩ := h; cases hm
  | cons z zs ih =>
      obtain ⟨w, hw, rfl⟩ := h
      cases hw with
      | head => simp only [chainSem, Mk.meet_bot_left, Mk.invP, Mk.join_self]; exact chainSem_bot zs
      | tail _ hm => exact ih _ ⟨.bot, hm, rfl⟩

private theorem chainSem_all_neut {k : Nat} (zs : List (Mk k))
    (h : ∀ z ∈ zs, z = .neut) : chainSem .neut zs = .neut := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
      simp only [chainSem, h z (List.Mem.head _), Mk.meet_self, Mk.invP, Mk.join_self]
      exact ih (fun u hu => h u (List.Mem.tail _ hu))

private theorem chainSem_all_nf {k : Nat} (zs : List (Mk k))
    (h : ∀ z ∈ zs, Mk.isNonFixed z) : chainSem .top zs = .top := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
      have hnf := h z (List.Mem.head _)
      simp only [chainSem, Mk.meet_top_right]
      rw [Mk.join_ne_atoms z (Mk.invP z) (Mk.isCarrierAtom_of_nonFixed hnf)
            (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hnf))
            (Mk.invP_ne_self_of_nonFixed z hnf).symm]
      exact ih (fun u hu => h u (List.Mem.tail _ hu))

private theorem chainSem_le_neut_or_bot {k : Nat} (t0 : Mk k) (zs : List (Mk k))
    (ht0 : t0 = .neut ∨ t0 = .bot) (hz : ∀ z ∈ zs, Mk.isCarrierAtom z) :
    chainSem t0 zs = .neut ∨ chainSem t0 zs = .bot := by
  induction zs generalizing t0 with
  | nil => exact ht0
  | cons z zs ih =>
      have hza := hz z (List.Mem.head _)
      rcases ht0 with rfl | rfl
      · by_cases hze : z = .neut
        · subst hze; simp only [chainSem, Mk.meet_self, Mk.invP, Mk.join_self]
          exact ih .neut (Or.inl rfl) (fun u hu => hz u (List.Mem.tail _ hu))
        · simp only [chainSem, Mk.meet_ne_atoms z .neut hza trivial hze, Mk.invP, Mk.join_self]
          exact Or.inr (chainSem_bot zs)
      · exact Or.inr (chainSem_bot (z :: zs))

private theorem chainSem_neut_after_top {k : Nat} (t0 : Mk k) (zs : List (Mk k))
    (ht0 : t0 = .top ∨ t0 = .neut ∨ t0 = .bot)
    (hz : ∀ z ∈ zs, Mk.isCarrierAtom z) (hhas : ∃ z ∈ zs, z = .neut) :
    chainSem t0 zs = .neut ∨ chainSem t0 zs = .bot := by
  induction zs generalizing t0 with
  | nil => obtain ⟨_, hm, _⟩ := hhas; cases hm
  | cons z zs ih =>
      have hza := hz z (List.Mem.head _)
      have hz' := fun u hu => hz u (List.Mem.tail _ hu)
      rcases ht0 with rfl | hnb
      · obtain ⟨w, hw, rfl⟩ := hhas
        cases hw with
        | head =>
            simp only [chainSem, Mk.meet_top_right, Mk.invP, Mk.join_self]
            exact chainSem_le_neut_or_bot .neut zs (Or.inl rfl) hz'
        | tail _ hm =>
            by_cases hze : z = .neut
            · subst hze; simp only [chainSem, Mk.meet_top_right, Mk.invP, Mk.join_self]
              exact chainSem_le_neut_or_bot .neut zs (Or.inl rfl) hz'
            · have hnf : Mk.isNonFixed z := by cases z <;> simp_all [Mk.isCarrierAtom, Mk.isNonFixed]
              simp only [chainSem, Mk.meet_top_right]
              rw [Mk.join_ne_atoms z (Mk.invP z) hza (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hnf))
                    (Mk.invP_ne_self_of_nonFixed z hnf).symm]
              exact ih .top (Or.inl rfl) hz' ⟨.neut, hm, rfl⟩
      · exact chainSem_le_neut_or_bot t0 (z :: zs) hnb hz

private theorem chainSem_neut_and_nf_bot {k : Nat} (zs : List (Mk k))
    (hz : ∀ z ∈ zs, Mk.isCarrierAtom z) (hhas : ∃ z ∈ zs, Mk.isNonFixed z) :
    chainSem .neut zs = .bot := by
  induction zs with
  | nil => obtain ⟨_, hm, _⟩ := hhas; cases hm
  | cons z zs ih =>
      obtain ⟨w, hw, hwnf⟩ := hhas
      cases hw with
      | head =>
          have hne : z ≠ .neut := by cases z <;> simp_all [Mk.isNonFixed]
          simp only [chainSem, Mk.meet_ne_atoms z .neut (Mk.isCarrierAtom_of_nonFixed hwnf) trivial hne,
                     Mk.invP, Mk.join_self]
          exact chainSem_bot zs
      | tail _ hm =>
          by_cases hze : z = .neut
          · subst hze; simp only [chainSem, Mk.meet_self, Mk.invP, Mk.join_self]
            exact ih (fun u hu => hz u (List.Mem.tail _ hu)) ⟨w, hm, hwnf⟩
          · simp only [chainSem, Mk.meet_ne_atoms z .neut (hz z (List.Mem.head _)) trivial hze,
                       Mk.invP, Mk.join_self]
            exact chainSem_bot zs

/-- **Theorem I Upper Bound (`b ≥ 2`, mixed or `b = 2, h = 0`)**:
    Explicit unrestricted DAG of exact size `2b^2 + n - b + 1` (at `b = 2`, `n + 7`). -/
theorem theorem_I_upper_mixed {k n : Nat} (g : Cell k n) (hb : 2 ≤ g.blocks) :
    ∃ d : Dag n, IsExactGuardDag g d ∧ d.size = 2 * g.blocks * g.blocks + n - g.blocks + 1 := by
  -- Step 1: build `Z_0, ..., Z_{b-1}` in `m - b` gates.
  obtain ⟨⟨sZ, hsZ, hsZl⟩, hwfZ, hlenZ, hwfZr, _, hevZ⟩ := pushAllBlockConjs_spec g false [] wfWList_nil
  let resZ := pushAllBlockConjs g false []
  -- Step 2: build `E` (if `h ≥ 1`, `h` gates; else `0` gates) and `T_0` (`1` gate).
  let gsePair : List (WGate n) × WRef n :=
    match g.neutralList with
    | [] => (resZ.1 ++ [⟨true, (.inl (g.repCoord ⟨0, g.hblocks_pos⟩), false),
                                (.inl (g.repCoord ⟨0, g.hblocks_pos⟩), true)⟩],
             (.inr resZ.1.length, false))
    | v0 :: vs =>
        let rE := pushNeutGuard resZ.1 v0 vs
        (rE.1 ++ [⟨true, rE.2, (.inl (g.repCoord ⟨0, g.hblocks_pos⟩), false)⟩],
         (.inr rE.1.length, false))
  have hgse : (∃ suf, gsePair.1 = resZ.1 ++ suf ∧ suf.length = g.hLen + 1) ∧
      wfWList gsePair.1 ∧ gsePair.2.wf gsePair.1.length ∧
      ∀ x : Word k n, evalWRef (embed x) gsePair.1 gsePair.2 =
        match g.neutralList with
        | [] => Mk.join (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)) (Mk.invP (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
        | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)) := by
    dsimp only [gsePair]
    cases hnl : g.neutralList with
    | nil =>
        have hwf1 : wfWList (resZ.1 ++ [⟨true, (.inl (g.repCoord ⟨0, g.hblocks_pos⟩), false), (.inl (g.repCoord ⟨0, g.hblocks_pos⟩), true)⟩]) :=
          wfWList_snoc hwfZ trivial trivial
        refine ⟨⟨_, rfl, by unfold Cell.hLen; rw [hnl]; rfl⟩, hwf1, by simp [WRef.wf], fun x => ?_⟩
        simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
        rw [evalWList_snoc_last (embed x) resZ.1 ⟨true, (.inl (g.repCoord ⟨0, g.hblocks_pos⟩), false), (.inl (g.repCoord ⟨0, g.hblocks_pos⟩), true)⟩ trivial trivial]; rfl
    | cons v0 vs =>
        obtain ⟨⟨sE, hsE, hsEl⟩, hwfE, hEw, _, hevE⟩ := pushNeutGuard_spec resZ.1 v0 vs hwfZ
        let rE := pushNeutGuard resZ.1 v0 vs
        have hwf1 : wfWList (rE.1 ++ [⟨true, rE.2, (.inl (g.repCoord ⟨0, g.hblocks_pos⟩), false)⟩]) :=
          wfWList_snoc hwfE hEw trivial
        refine ⟨⟨sE ++ [⟨true, rE.2, (.inl (g.repCoord ⟨0, g.hblocks_pos⟩), false)⟩],
          by dsimp only [rE]; rw [hsE, List.append_assoc],
          by unfold Cell.hLen; rw [hnl]; simp [hsEl]⟩, hwf1, by simp [WRef.wf], fun x => ?_⟩
        simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
        rw [evalWList_snoc_last (embed x) rE.1 ⟨true, rE.2, (.inl (g.repCoord ⟨0, g.hblocks_pos⟩), false)⟩ hEw trivial]; simp only [ite_true, rE, hevE k x]; rfl
  obtain ⟨⟨sE, hsE, hsEl⟩, hwfE, hT0w, hevT0⟩ := hgse
  -- Split `resZ.2 = z0 :: zTail`.
  cases hzlist : resZ.2 with
  | nil => exfalso; rw [hzlist, List.length_nil] at hlenZ; omega
  | cons z0 zTail =>
      have hzt_len : zTail.length = g.blocks - 1 := by
        have := congrArg List.length hzlist; rw [hlenZ] at this; simp at this; omega
      have hle_ZE : resZ.1.length ≤ gsePair.1.length := by rw [hsE, List.length_append]; exact Nat.le_add_right _ _
      have hz0w : z0.wf gsePair.1.length := WRef.wf_mono hle_ZE (hwfZr z0 (by rw [hzlist]; exact List.Mem.head _))
      have hztw : ∀ r ∈ zTail, r.wf gsePair.1.length := fun r hr =>
        WRef.wf_mono hle_ZE (hwfZr r (by rw [hzlist]; exact List.Mem.tail _ hr))
      -- Step 3: build chain `T_1, ..., T_{b-1}` in `2 * (b - 1)` gates.
      obtain ⟨⟨sCh, hsCh, hsChl⟩, hwfCh, hTbw, hevCh⟩ := pushChainT_spec zTail gsePair.1 gsePair.2 hwfE hT0w hztw
      let resCh := pushChainT gsePair.1 gsePair.2 zTail
      -- Step 4: build `b * (b - 1)` cross joins `(u_i ∨ u_j)` and `(u_i ∨ P u_j)` for `i < j`.
      let crossGates : List (Fin g.blocks × Fin g.blocks × Bool) :=
        (allPairs (List.finRange g.blocks)).flatMap (fun q => [(q.1, q.2, false), (q.1, q.2, true)])
      have hcg_len : crossGates.length = g.blocks * (g.blocks - 1) := by
        have h1 : ∀ l : List (Fin g.blocks × Fin g.blocks),
            (l.flatMap (fun q => [(q.1, q.2, false), (q.1, q.2, true)])).length = 2 * l.length := by
          intro l; induction l with | nil => rfl | cons _ ls ih => simp [List.flatMap_cons, ih]; omega
        rw [h1, allPairs_length, List.length_finRange, choose_two_mul_two]
      let stepCr (acc : List (WGate n)) (t : Fin g.blocks × Fin g.blocks × Bool) : List (WGate n) × WRef n :=
        (acc ++ [⟨true, (.inl (g.repCoord t.1), false), (.inl (g.repCoord t.2.1), t.2.2)⟩], (.inr acc.length, false))
      obtain ⟨⟨sCr, hsCr, hsCrl⟩, hwfCr, hlenCr, hwfCrr, hevCr⟩ :=
        pushEach_spec stepCr (fun _ => 1)
          (fun acc t h => ⟨⟨_, rfl, rfl⟩, wfWList_snoc (gt := ⟨true, (.inl (g.repCoord t.1), false), (.inl (g.repCoord t.2.1), t.2.2)⟩) h trivial trivial, by simp [stepCr, WRef.wf]⟩)
          crossGates resCh.1 hwfCh
      let resCr := pushEach stepCr resCh.1 crossGates
      -- Step 5: build `W = pushMeetW` of `P Z_0` with `T_{b-1} :: crossRefs`, then `G = W ∨ P W`.
      have hle_ECr : gsePair.1.length ≤ resCr.1.length := by
        dsimp only [resCr, resCh]; rw [hsCr, hsCh, List.length_append, List.length_append]; omega
      have hle_ChCr : resCh.1.length ≤ resCr.1.length := by
        dsimp only [resCr]; rw [hsCr, List.length_append]; exact Nat.le_add_right _ _
      have hpz0w : z0.flip.wf resCr.1.length := WRef.flip_wf (WRef.wf_mono hle_ECr hz0w)
      have htbw' : resCh.2.wf resCr.1.length := WRef.wf_mono hle_ChCr hTbw
      obtain ⟨⟨sW, hsW, hsWl⟩, hwfW, hWw, _, hevW⟩ :=
        pushMeetW_spec (resCh.2 :: resCr.2) resCr.1 z0.flip hwfCr hpz0w
          (fun r hr => by cases hr with | head => exact htbw' | tail _ hm => exact hwfCrr r hm)
      let resW := pushMeetW resCr.1 z0.flip (resCh.2 :: resCr.2)
      let gsFinal := resW.1 ++ [⟨true, resW.2, resW.2.flip⟩]
      have hwfFinal : wfWList gsFinal := wfWList_snoc hwfW hWw (WRef.flip_wf hWw)
      let outFinal : WRef n := (.inr resW.1.length, false)
      have houtFinal : outFinal.wf gsFinal.length := by simp [outFinal, WRef.wf, gsFinal]
      let dFinal : Dag n := compileDag gsFinal hwfFinal outFinal houtFinal
      refine ⟨dFinal, ?_, ?_⟩
      · -- Semantic evaluation of `dFinal`!
        have hev_all : ∀ x : Word k n,
            let t0Val := match g.neutralList with
              | [] => Mk.join (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)) (Mk.invP (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
              | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord ⟨0, g.hblocks_pos⟩))
            let zValsTail := ((List.finRange g.blocks).drop 1).map (blockVal g x)
            let tbVal := chainSem t0Val zValsTail
            let crVals := crossGates.map (fun t => Mk.join (embed x (g.repCoord t.1)) (Mk.invPBool t.2.2 (embed x (g.repCoord t.2.1))))
            let wVal := meetList (Mk.invP (blockVal g x ⟨0, g.hblocks_pos⟩)) (tbVal :: crVals)
            evalDag (embed x) dFinal = Mk.join wVal (Mk.invP wVal) := by
          intro x; dsimp only [dFinal]
          rw [eval_compileDag]; simp only [outFinal, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
          rw [evalWList_snoc_last _ resW.1 ⟨true, resW.2, resW.2.flip⟩ hWw (WRef.flip_wf hWw)]; simp only [ite_true, evalWRef_flip]
          have hW_eq : evalWRef (embed x) resW.1 resW.2 =
              meetList (Mk.invP (blockVal g x ⟨0, g.hblocks_pos⟩))
                (chainSem (match g.neutralList with
                   | [] => Mk.join (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)) (Mk.invP (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
                   | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
                   (((List.finRange g.blocks).drop 1).map (blockVal g x)) ::
                 crossGates.map (fun t => Mk.join (embed x (g.repCoord t.1)) (Mk.invPBool t.2.2 (embed x (g.repCoord t.2.1))))) := by
            rw [hevW k (embed x)]; simp only [List.map_cons]
            have h1 : evalWRef (embed x) resCr.1 z0.flip = Mk.invP (blockVal g x ⟨0, g.hblocks_pos⟩) := by
              rw [evalWRef_flip, show resCr.1 = resZ.1 ++ (sE ++ sCh ++ sCr) by dsimp only [resCr, resCh]; rw [hsCr, hsCh, hsE]; simp [List.append_assoc],
                  evalWRef_append_left _ resZ.1 _ (hwfZr z0 (by rw [hzlist]; exact List.Mem.head _))]
              have hz0e := hevZ x ⟨0, g.hblocks_pos⟩ (by change 0 < resZ.2.length; rw [hzlist]; simp)
              change evalWRef (embed x) resZ.1 (resZ.2[0]'(by rw [hzlist]; simp)) = _ at hz0e
              simpa [hzlist, Mk.invPBool] using congrArg Mk.invP hz0e
            have h2 : evalWRef (embed x) resCr.1 resCh.2 =
                chainSem (match g.neutralList with
                  | [] => Mk.join (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)) (Mk.invP (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
                  | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
                  (((List.finRange g.blocks).drop 1).map (blockVal g x)) := by
              rw [show resCr.1 = resCh.1 ++ sCr from hsCr, evalWRef_append_left _ resCh.1 sCr hTbw,
                  hevCh k (embed x), hevT0 x]
              congr 1
              have hlen_m : (zTail.map (evalWRef (embed x) gsePair.1)).length =
                  (((List.finRange g.blocks).drop 1).map (blockVal g x)).length := by
                simp [hzt_len]
              refine List.ext_getElem hlen_m fun i hi1 hi2 => ?_
              simp only [List.getElem_map, List.getElem_drop, List.getElem_finRange]
              have hlt_z : i < zTail.length := by simpa using hi1
              have h_ev_gse : evalWRef (embed x) gsePair.1 (zTail[i]'hlt_z) = evalWRef (embed x) resZ.1 (zTail[i]'hlt_z) := by
                rw [hsE]; exact evalWRef_append_left _ resZ.1 sE (hwfZr _ (by rw [hzlist]; exact List.Mem.tail _ (List.getElem_mem hlt_z)))
              rw [h_ev_gse]
              have hz_ev := hevZ x ⟨1 + i, by omega⟩ (by change 1 + i < resZ.2.length; rw [hzlist]; simp; omega)
              change evalWRef (embed x) resZ.1 (resZ.2[1 + i]'(by rw [hzlist]; simp; omega)) = _ at hz_ev
              simpa [hzlist, Nat.add_comm 1 i, Mk.invPBool] using hz_ev
            have h3 : resCr.2.map (evalWRef (embed x) resCr.1) =
                crossGates.map (fun t => Mk.join (embed x (g.repCoord t.1)) (Mk.invPBool t.2.2 (embed x (g.repCoord t.2.1)))) := by
              have hlen_m : (resCr.2.map (evalWRef (embed x) resCr.1)).length =
                  (crossGates.map (fun t => Mk.join (embed x (g.repCoord t.1)) (Mk.invPBool t.2.2 (embed x (g.repCoord t.2.1))))).length := by
                simp [resCr, hlenCr]
              refine List.ext_getElem hlen_m fun i hi1 hi2 => ?_
              simp only [List.getElem_map]
              exact hevCr k (embed x) (fun t => Mk.join (embed x (g.repCoord t.1)) (Mk.invPBool t.2.2 (embed x (g.repCoord t.2.1))))
                (fun acc t _ => by
                  dsimp only [stepCr]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
                  rw [evalWList_snoc_last (embed x) acc ⟨true, (.inl (g.repCoord t.1), false), (.inl (g.repCoord t.2.1), t.2.2)⟩ trivial trivial]; rfl)
                i (by simpa using hi1) (by simpa using hi2)
            rw [h1, h2, h3]
          rw [hW_eq]; rfl
        -- Case split on `SameCell`, `disjointSupport`, and required `.bot`!
        apply isExactGuardDag_of_cases
        · intro x hsc; rw [hev_all x]
          have ⟨hB, hcls, hnf, hdiff⟩ := (sameCell_iff_normVal g x).mp hsc
          have hbv_eq : ∀ r : Fin g.blocks, blockVal g x r = embed x (g.repCoord r) := fun r => by
            unfold blockVal; cases hbl : g.blockList r with
            | nil => exact absurd hbl (g.blockList_ne_nil r)
            | cons j js =>
                apply meetList_eq_const
                · exact hcls r j (by rw [hbl]; exact List.Mem.head _)
                · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact hcls r u (by rw [hbl]; exact List.Mem.tail _ hu)
          have ht0_top : (match g.neutralList with
              | [] => Mk.join (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)) (Mk.invP (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
              | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord ⟨0, g.hblocks_pos⟩))) = .top := by
            cases hnl : g.neutralList with
            | nil =>
                have hn0 := hnf ⟨0, g.hblocks_pos⟩
                exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed hn0) (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hn0))
                  (Mk.invP_ne_self_of_nonFixed _ hn0).symm
            | cons v0 vs =>
                dsimp only
                have he : neutVal x v0 vs = .neut := (eval_neutVal x v0 vs).1 (fun v hv => hB v (List.mem_filter.mp (by rw [← hnl] at hv; exact hv)).2)
                rw [he]; apply Mk.join_ne_atoms .neut _ trivial (Mk.isCarrierAtom_of_nonFixed (hnf ⟨0, g.hblocks_pos⟩))
                have h0 := hnf ⟨0, g.hblocks_pos⟩; cases h : embed x (g.repCoord ⟨0, g.hblocks_pos⟩) with
                | bot | top | neut => rw [h] at h0; cases h0
                | atom _ _ => exact fun hc => nomatch hc
          have htb_top : chainSem .top (((List.finRange g.blocks).drop 1).map (blockVal g x)) = .top :=
            chainSem_all_nf _ (fun z hz => by rcases List.mem_map.mp hz with ⟨r, _, rfl⟩; rw [hbv_eq r]; exact hnf r)
          have hcr_top : ∀ v ∈ crossGates.map (fun t => Mk.join (embed x (g.repCoord t.1)) (Mk.invPBool t.2.2 (embed x (g.repCoord t.2.1)))), v = .top := by
            intro v hv; rcases List.mem_map.mp hv with ⟨⟨r1, r2, fl⟩, hmem, rfl⟩
            rcases List.mem_flatMap.mp hmem with ⟨q, hq, hqm⟩
            have hlt := allPairs_lt_of_pairwise _ (finRange_pairwise g.blocks) hq
            have hne_r : r1 ≠ r2 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
              rcases hqm with h | h <;> injection h with e1 e2 <;> injection e2 with e3 _ <;>
                (subst e1; subst e3; exact fun h' => by have := congrArg Fin.val h'; omega)
            cases h1 : x (g.repCoord r1) with
            | none => have := hnf r1; simp [embed, h1, embedAtom, Mk.isNonFixed] at this
            | some ob1 =>
                cases h2 : x (g.repCoord r2) with
                | none => have := hnf r2; simp [embed, h2, embedAtom, Mk.isNonFixed] at this
                | some ob2 =>
                    have hne_o := hdiff r1 r2 hne_r ob1.1 ob1.2 ob2.1 ob2.2 (by simp [embed, h1, embedAtom]) (by simp [embed, h2, embedAtom])
                    simp only [embed, h1, h2, embedAtom, Mk.invPBool_atom]
                    exact Mk.join_ne_atoms _ _ trivial trivial (fun h => hne_o (by injection h))
          have hrest_top : meetList .top (crossGates.map (fun t => Mk.join (embed x (g.repCoord t.1)) (Mk.invPBool t.2.2 (embed x (g.repCoord t.2.1))))) = .top :=
            (meetList_eq_top_iff _ _).mpr ⟨rfl, hcr_top⟩
          have hw_eq : meetList (Mk.invP (blockVal g x ⟨0, g.hblocks_pos⟩))
              (chainSem (match g.neutralList with
                 | [] => Mk.join (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)) (Mk.invP (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
                 | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
                 (((List.finRange g.blocks).drop 1).map (blockVal g x)) ::
               crossGates.map (fun t => Mk.join (embed x (g.repCoord t.1)) (Mk.invPBool t.2.2 (embed x (g.repCoord t.2.1))))) =
              Mk.invP (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)) := by
            rw [ht0_top, htb_top, hbv_eq]
            simp only [meetList, Mk.meet_top_right]
            have hgen : ∀ (a : Mk k) (l : List (Mk k)), (∀ v ∈ l, v = .top) → meetList a l = a := by
              intro a l; induction l generalizing a with
              | nil => intro _; rfl
              | cons u us ih => intro hall; simp only [meetList, hall u (List.Mem.head _), Mk.meet_top_right]; exact ih a (fun v hv => hall v (List.Mem.tail _ hv))
            exact hgen _ _ hcr_top
          rw [hw_eq, Mk.invP_invP]
          have hn0 := hnf ⟨0, g.hblocks_pos⟩
          exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hn0))
            (Mk.isCarrierAtom_of_nonFixed hn0) (Mk.invP_ne_self_of_nonFixed _ hn0)
        · intro x hdisj; rw [hev_all x]
          have hu_e : ∀ r : Fin g.blocks, embed x (g.repCoord r) = .neut := fun r => by
            simp [embed, hdisj _ (g.repCoord_inB_false r), embedAtom]
          have hbv_e : ∀ r : Fin g.blocks, blockVal g x r = .neut := fun r => by
            unfold blockVal; cases hbl : g.blockList r with
            | nil => exact absurd hbl (g.blockList_ne_nil r)
            | cons j js =>
                have hm : ∀ u ∈ g.blockList r, normVal g x u = .neut := fun u hu' =>
                  (normVal_eq_neut_iff g x u).mpr (hdisj u (g.inBlock_inB_false (List.mem_filter.mp hu').2))
                apply meetList_eq_const .neut
                · exact hm j (by rw [hbl]; exact List.Mem.head _)
                · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu', rfl⟩; exact hm u (by rw [hbl]; exact List.Mem.tail _ hu')
          have ht0_e : (match g.neutralList with
              | [] => Mk.join (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)) (Mk.invP (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
              | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord ⟨0, g.hblocks_pos⟩))) = .neut := by
            cases hnl : g.neutralList with
            | nil => dsimp only; rw [hu_e]; rfl
            | cons v0 vs =>
                dsimp only; rw [hu_e]
                rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
                · rw [(eval_neutVal x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (hall w hw))]; rfl
                · rw [(eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩]; rfl
          have htb_e : chainSem .neut (((List.finRange g.blocks).drop 1).map (blockVal g x)) = .neut :=
            chainSem_all_neut _ (fun z hz => by rcases List.mem_map.mp hz with ⟨r, _, rfl⟩; exact hbv_e r)
          have hw_e : meetList (Mk.invP (blockVal g x ⟨0, g.hblocks_pos⟩))
              (chainSem (match g.neutralList with
                 | [] => Mk.join (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)) (Mk.invP (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
                 | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
                 (((List.finRange g.blocks).drop 1).map (blockVal g x)) ::
               crossGates.map (fun t => Mk.join (embed x (g.repCoord t.1)) (Mk.invPBool t.2.2 (embed x (g.repCoord t.2.1))))) = .neut := by
            rw [ht0_e, htb_e, hbv_e]
            apply meetList_eq_const .neut
            · rfl
            · intro v hv; cases hv with
            | head => rfl
            | tail _ hm =>
                rcases List.mem_map.mp hm with ⟨t, _, rfl⟩
                rw [hu_e, hu_e, Mk.invPBool_neut, Mk.join_self]
          rw [hw_e]; rfl
        · intro x hns hnd; rw [hev_all x]
          -- Suffices to show `wVal = .bot`!
          suffices hw_bot : meetList (Mk.invP (blockVal g x ⟨0, g.hblocks_pos⟩))
              (chainSem (match g.neutralList with
                 | [] => Mk.join (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)) (Mk.invP (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
                 | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
                 (((List.finRange g.blocks).drop 1).map (blockVal g x)) ::
               crossGates.map (fun t => Mk.join (embed x (g.repCoord t.1)) (Mk.invPBool t.2.2 (embed x (g.repCoord t.2.1))))) = .bot by
            rw [hw_bot]; rfl
          rcases classify_word_blocks g x hnd with ⟨r, hbot⟩ | ⟨hall_ok, hcases⟩
          · by_cases hr0 : r.val = 0
            · have hreq : r = ⟨0, g.hblocks_pos⟩ := Fin.ext hr0; subst hreq
              exact meetList_bot_of_mem _ _ (Or.inl (by rw [hbot]; rfl))
            · apply meetList_bot_of_mem _ _ (Or.inr ⟨_, List.Mem.head _, ?_⟩)
              apply chainSem_mem_bot
              refine ⟨.bot, List.mem_map.mpr ⟨r, ?_, hbot⟩, rfl⟩
              have hmem : r = ((List.finRange g.blocks).drop 1)[r.val - 1]'(by simp; omega) := by
                apply Fin.ext; simp; omega
              rw [hmem]; exact List.getElem_mem _
          · have hbv_eq : ∀ r : Fin g.blocks, blockVal g x r = embed x (g.repCoord r) := fun r => (hall_ok r).2
            rcases hcases with ⟨r1, r2, hne_r, o, s1, s2, hx1, hx2⟩ | ⟨hdiff, ⟨r_occ, hrocc⟩, hmiss | hall_occ⟩
            · -- Orbit merge `r1 ≠ r2` with `x (repCoord r1) = (o, s1)`, `x (repCoord r2) = (o, s2)`.
              -- Order `p < q` so `(p, q) ∈ allPairs`!
              let p' : Fin g.blocks := if r1.val < r2.val then r1 else r2
              let q' : Fin g.blocks := if r1.val < r2.val then r2 else r1
              let sp : Bool := if r1.val < r2.val then s1 else s2
              let sq : Bool := if r1.val < r2.val then s2 else s1
              have hpq_lt : p'.val < q'.val := by
                dsimp [p', q']; have : r1.val ≠ r2.val := fun h => hne_r (Fin.ext h)
                by_cases h : r1.val < r2.val <;> simp [h] <;> omega
              have hxp : embed x (g.repCoord p') = .atom o sp := by
                dsimp [p', sp]; by_cases h : r1.val < r2.val <;> simp [h, embed, hx1, hx2, embedAtom]
              have hxq : embed x (g.repCoord q') = .atom o sq := by
                dsimp [q', sq]; by_cases h : r1.val < r2.val <;> simp [h, embed, hx1, hx2, embedAtom]
              let fl : Bool := xor sp sq
              have hcr_mem : (p', q', fl) ∈ crossGates := by
                apply List.mem_flatMap.mpr
                refine ⟨(p', q'), mem_allPairs_of_lt _ (finRange_pairwise g.blocks) (List.mem_finRange _) (List.mem_finRange _) hpq_lt, ?_⟩
                cases fl <;> simp
              have hcr_val : Mk.join (embed x (g.repCoord p')) (Mk.invPBool fl (embed x (g.repCoord q'))) = .atom o sp := by
                rw [hxp, hxq, Mk.invPBool_atom, show xor fl sq = sp by dsimp only [fl]; cases sp <;> cases sq <;> rfl, Mk.join_self]
              let tlW : List (Mk k) :=
                chainSem (match g.neutralList with
                  | [] => Mk.join (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)) (Mk.invP (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
                  | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
                  (((List.finRange g.blocks).drop 1).map (blockVal g x)) ::
                crossGates.map (fun t => Mk.join (embed x (g.repCoord t.1)) (Mk.invPBool t.2.2 (embed x (g.repCoord t.2.1))))
              have hle_pz0 := (meetList_le_elem (Mk.invP (blockVal g x ⟨0, g.hblocks_pos⟩)) tlW).1
              have hle_cr := (meetList_le_elem (Mk.invP (blockVal g x ⟨0, g.hblocks_pos⟩)) tlW).2
                (.atom o sp) (List.Mem.tail _ (List.mem_map.mpr ⟨(p', q', fl), hcr_mem, hcr_val⟩))
              -- If `P Z_0 ≠ .atom o sp`, their meet is `.bot`!
              by_cases hsame0 : Mk.invP (blockVal g x ⟨0, g.hblocks_pos⟩) = .atom o sp
              · -- Then `u_0 = .atom o (!sp)`! So `p' ≠ 0` (else `sp = !sp`), and `(0, p')` ALSO merges with `u_0 ∨ P^{true} u_{p'} = .atom o (!sp)`!
                rw [hbv_eq] at hsame0
                have hu0 : embed x (g.repCoord ⟨0, g.hblocks_pos⟩) = .atom o (!sp) := by
                  have := congrArg Mk.invP hsame0; rw [Mk.invP_invP] at this; exact this
                have hp0 : 0 < p'.val := by
                  by_cases h0 : p'.val = 0
                  · exfalso; have hpeq : p' = ⟨0, g.hblocks_pos⟩ := Fin.ext h0; rw [hpeq] at hxp
                    rw [hu0] at hxp; injection hxp with _ hs; cases sp <;> simp at hs
                  · omega
                have hcr0_mem : (⟨0, g.hblocks_pos⟩, p', true) ∈ crossGates := by
                  apply List.mem_flatMap.mpr
                  refine ⟨(⟨0, g.hblocks_pos⟩, p'), mem_allPairs_of_lt _ (finRange_pairwise g.blocks) (List.mem_finRange _) (List.mem_finRange _) hp0, by simp⟩
                have hcr0_val : Mk.join (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)) (Mk.invPBool true (embed x (g.repCoord p'))) = .atom o (!sp) := by
                  rw [hu0, hxp, Mk.invPBool_atom]; simp [Mk.join_self]
                have hle_cr0 := (meetList_le_elem (Mk.invP (blockVal g x ⟨0, g.hblocks_pos⟩)) tlW).2
                  (.atom o (!sp)) (List.Mem.tail _ (List.mem_map.mpr ⟨(⟨0, g.hblocks_pos⟩, p', true), hcr0_mem, hcr0_val⟩))
                rcases hle_cr with hb1 | htop | heq1
                · exact hb1
                · cases htop
                · rw [heq1] at hle_cr0
                  rcases hle_cr0 with hc | hc | heq2
                  · cases hc
                  · cases hc
                  · injection heq2 with _ hs; cases sp <;> simp at hs
              · rcases hle_pz0 with hb1 | htop | heq1
                · exact hb1
                · rw [hbv_eq] at htop; have := embedAtom_isCarrierAtom (x (g.repCoord ⟨0, g.hblocks_pos⟩))
                  have := (Mk.isCarrierAtom_invP_iff _).mpr this; unfold embed at htop; rw [htop] at this; cases this
                · rw [heq1] at hle_cr
                  rcases hle_cr with hb2 | htop | heq2
                  · exact heq1.trans hb2
                  · cases htop
                  · exact absurd heq2 hsame0
            · -- Missing block `r0` (`x (repCoord r0) = none`), some occupied block `r_occ`.
              obtain ⟨r0_m, hr0m⟩ := hmiss
              have hzt_atoms : ∀ z ∈ ((List.finRange g.blocks).drop 1).map (blockVal g x), Mk.isCarrierAtom z := by
                intro z hz; rcases List.mem_map.mp hz with ⟨r, _, rfl⟩; rw [hbv_eq r]; exact embedAtom_isCarrierAtom _
              cases hu0 : x (g.repCoord ⟨0, g.hblocks_pos⟩) with
              | none =>
                  -- `u_0 = e`, so `T_0 = e`, and some later block `r_occ` (`r_occ.val ≥ 1`) is nonfixed!
                  have ht0_e : (match g.neutralList with
                      | [] => Mk.join (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)) (Mk.invP (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
                      | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord ⟨0, g.hblocks_pos⟩))) = .neut := by
                    simp only [embed, hu0, embedAtom, Mk.invP]
                    cases hnl : g.neutralList with
                    | nil => rfl
                    | cons v0 vs =>
                        dsimp only
                        rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
                        · rw [(eval_neutVal x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (hall w hw))]; rfl
                        · rw [(eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩]; rfl
                  have hrocc_pos : 1 ≤ r_occ.val := by
                    by_cases h0 : r_occ.val = 0
                    · exfalso; exact hrocc (by rw [show r_occ = ⟨0, g.hblocks_pos⟩ from Fin.ext h0, hu0])
                    · omega
                  have hrocc_mem : blockVal g x r_occ ∈ ((List.finRange g.blocks).drop 1).map (blockVal g x) := by
                    apply List.mem_map.mpr; refine ⟨r_occ, ?_, rfl⟩
                    have hmem : r_occ = ((List.finRange g.blocks).drop 1)[r_occ.val - 1]'(by simp; omega) := by
                      apply Fin.ext; simp; omega
                    rw [hmem]; exact List.getElem_mem _
                  have hrocc_nf : Mk.isNonFixed (blockVal g x r_occ) := by
                    rw [hbv_eq]; cases h : x (g.repCoord r_occ) with
                    | none => exact absurd h hrocc
                    | some _ => simp [embed, h, embedAtom, Mk.isNonFixed]
                  apply meetList_bot_of_mem _ _ (Or.inr ⟨_, List.Mem.head _, ?_⟩)
                  rw [ht0_e]; exact chainSem_neut_and_nf_bot _ hzt_atoms ⟨_, hrocc_mem, hrocc_nf⟩
              | some ob0 =>
                  -- `u_0 = .atom ob0.1 ob0.2` (nonfixed), and some later block `r0_m` (`r0_m.val ≥ 1`) is `e`!
                  have hr0m_pos : 1 ≤ r0_m.val := by
                    by_cases h0 : r0_m.val = 0
                    · exfalso; rw [show r0_m = ⟨0, g.hblocks_pos⟩ from Fin.ext h0, hu0] at hr0m; cases hr0m
                    · omega
                  have hr0m_mem : Mk.neut ∈ ((List.finRange g.blocks).drop 1).map (blockVal g x) := by
                    apply List.mem_map.mpr; refine ⟨r0_m, ?_, by rw [hbv_eq, embed, hr0m]; rfl⟩
                    have hmem : r0_m = ((List.finRange g.blocks).drop 1)[r0_m.val - 1]'(by simp; omega) := by
                      apply Fin.ext; simp; omega
                    rw [hmem]; exact List.getElem_mem _
                  have ht0_cases :
                      (match g.neutralList with
                       | [] => Mk.join (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)) (Mk.invP (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
                       | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord ⟨0, g.hblocks_pos⟩))) = .top ∨
                      (match g.neutralList with
                       | [] => Mk.join (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)) (Mk.invP (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
                       | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord ⟨0, g.hblocks_pos⟩))) = .atom ob0.1 ob0.2 := by
                    simp only [embed, hu0, embedAtom, Mk.invP]
                    cases hnl : g.neutralList with
                    | nil => left; exact Mk.join_ne_atoms _ _ trivial trivial (by cases ob0.2 <;> intro h <;> cases h)
                    | cons v0 vs =>
                        dsimp only
                        rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
                        · left; rw [(eval_neutVal x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (hall w hw))]
                          exact Mk.join_ne_atoms .neut (.atom ob0.1 ob0.2) trivial trivial (fun h => nomatch h)
                        · right; rw [(eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩, Mk.join_bot_left]
                  rcases ht0_cases with ht0_top | ht0_atom
                  · have htb_nb := chainSem_neut_after_top _ _ (Or.inl ht0_top) hzt_atoms ⟨.neut, hr0m_mem, rfl⟩
                    let tlW2 : List (Mk k) :=
                      chainSem (match g.neutralList with
                        | [] => Mk.join (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)) (Mk.invP (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
                        | v0 :: vs => Mk.join (neutVal x v0 vs) (embed x (g.repCoord ⟨0, g.hblocks_pos⟩)))
                        (((List.finRange g.blocks).drop 1).map (blockVal g x)) ::
                      crossGates.map (fun t => Mk.join (embed x (g.repCoord t.1)) (Mk.invPBool t.2.2 (embed x (g.repCoord t.2.1))))
                    have hle1 := (meetList_le_elem (Mk.invP (blockVal g x ⟨0, g.hblocks_pos⟩)) tlW2).1
                    have hle2 := (meetList_le_elem (Mk.invP (blockVal g x ⟨0, g.hblocks_pos⟩)) tlW2).2 _ (List.Mem.head _)
                    rcases htb_nb with he | hbt
                    · rw [he] at hle2
                      have hpz0 : Mk.invP (blockVal g x ⟨0, g.hblocks_pos⟩) = .atom ob0.1 (!ob0.2) := by
                        rw [hbv_eq, embed, hu0, embedAtom, Mk.invP]
                      rw [hpz0] at hle1 hle2
                      rcases hle1 with h1 | h1 | h1
                      · change meetList (Mk.invP (blockVal g x ⟨0, g.hblocks_pos⟩)) tlW2 = .bot
                        rw [hpz0]; exact h1
                      · cases h1
                      · rw [h1] at hle2; rcases hle2 with h2 | h2 | h2 <;> cases h2
                    · exact meetList_bot_of_mem _ _ (Or.inr ⟨_, List.Mem.head _, hbt⟩)
                  · -- `T_0 = .atom ob0.1 ob0.2`, and `z_1 = embed x (repCoord 1) ≠ .atom ob0.1 ob0.2` (since distinct orbits or `e`), so `A_1 = .bot`!
                    apply meetList_bot_of_mem _ _ (Or.inr ⟨_, List.Mem.head _, ?_⟩)
                    rw [ht0_atom]
                    have hdrop : ∃ z1 zs', ((List.finRange g.blocks).drop 1).map (blockVal g x) = z1 :: zs' ∧
                        z1 = embed x (g.repCoord ⟨1, by omega⟩) := by
                      cases h : ((List.finRange g.blocks).drop 1).map (blockVal g x) with
                      | nil => exfalso; have := congrArg List.length h; simp at this; omega
                      | cons z1 zs' =>
                          refine ⟨z1, zs', rfl, ?_⟩
                          have h0 := congrArg (fun l => l[0]?) h; simp at h0
                          have h1 : (List.finRange g.blocks).drop 1 = ⟨1, by omega⟩ :: (List.finRange g.blocks).drop 2 := by
                            have hlen : ((List.finRange g.blocks).drop 1).length = (⟨1, by omega⟩ :: (List.finRange g.blocks).drop 2).length := by simp; omega
                            refine List.ext_getElem hlen fun i hi1 hi2 => ?_
                            cases i with | zero => simp | succ i => simp; omega
                          rw [h1] at h; simp at h; rw [← h.1, hbv_eq]
                    obtain ⟨z1, zs', hdrop_eq, hz1_eq⟩ := hdrop
                    rw [hdrop_eq, chainSem]
                    have hne_z1 : z1 ≠ .atom ob0.1 ob0.2 := by
                      rw [hz1_eq]; cases hx1 : x (g.repCoord ⟨1, by omega⟩) with
                      | none => simp only [embed, hx1, embedAtom]; exact fun hc => nomatch hc
                      | some ob1 =>
                          simp only [embed, hx1, embedAtom]; intro hc; injection hc with ho _
                          exact hdiff ⟨1, by omega⟩ ⟨0, g.hblocks_pos⟩ (fun h => by have := congrArg Fin.val h; simp at this)
                            ob1.1 ob1.2 ob0.1 ob0.2 hx1 hu0 ho
                    have hz1_a : Mk.isCarrierAtom z1 := by rw [hz1_eq]; exact embedAtom_isCarrierAtom _
                    rw [Mk.meet_ne_atoms z1 (.atom ob0.1 ob0.2) hz1_a trivial hne_z1]; exact chainSem_bot zs'
            · -- All occupied in distinct orbits → must fail neutral (`h ≥ 1`, `E = .bot`)!
              cases hnl : g.neutralList with
              | nil =>
                  exfalso; apply hns; apply (sameCell_iff_normVal g x).mpr
                  refine ⟨(fun v hv => by exfalso; have : v ∈ g.neutralList := List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩; rw [hnl] at this; cases this),
                          fun r => (hall_ok r).1,
                          (fun r => by cases h : x (g.repCoord r) with | none => exact absurd h (hall_occ r) | some _ => simp [embed, h, embedAtom, Mk.isNonFixed]),
                          fun r1 r2 hne o1 s1 o2 s2 h1 h2 => by
                            cases hx1 : x (g.repCoord r1) with
                            | none => simp [embed, hx1, embedAtom] at h1
                            | some ob1 =>
                                cases hx2 : x (g.repCoord r2) with
                                | none => simp [embed, hx2, embedAtom] at h2
                                | some ob2 =>
                                    simp [embed, hx1, hx2, embedAtom] at h1 h2
                                    exact hdiff r1 r2 hne o1 s1 o2 s2 (by rw [hx1]; exact congrArg some (Prod.ext h1.1 h1.2)) (by rw [hx2]; exact congrArg some (Prod.ext h2.1 h2.2))⟩
              | cons v0 vs =>
                  have he_bot : neutVal x v0 vs = .bot := by
                    rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
                    · exfalso; apply hns; apply (sameCell_iff_normVal g x).mpr
                      refine ⟨fun v hv => Option.isNone_iff_eq_none.mp (hall v (by rw [← hnl]; exact List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩)),
                              fun r => (hall_ok r).1,
                              (fun r => by cases h : x (g.repCoord r) with | none => exact absurd h (hall_occ r) | some _ => simp [embed, h, embedAtom, Mk.isNonFixed]),
                              fun r1 r2 hne o1 s1 o2 s2 h1 h2 => by
                                cases hx1 : x (g.repCoord r1) with
                                | none => simp [embed, hx1, embedAtom] at h1
                                | some ob1 =>
                                    cases hx2 : x (g.repCoord r2) with
                                    | none => simp [embed, hx2, embedAtom] at h2
                                    | some ob2 =>
                                        simp [embed, hx1, hx2, embedAtom] at h1 h2
                                        exact hdiff r1 r2 hne o1 s1 o2 s2 (by rw [hx1]; exact congrArg some (Prod.ext h1.1 h1.2)) (by rw [hx2]; exact congrArg some (Prod.ext h2.1 h2.2))⟩
                    · exact (eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩
                  apply meetList_bot_of_mem _ _ (Or.inr ⟨_, List.Mem.head _, ?_⟩)
                  dsimp only; rw [he_bot, Mk.join_bot_left]
                  have hdrop : ∃ z1 zs', ((List.finRange g.blocks).drop 1).map (blockVal g x) = z1 :: zs' ∧
                      z1 = embed x (g.repCoord ⟨1, by omega⟩) := by
                    have h1 : (List.finRange g.blocks).drop 1 = ⟨1, by omega⟩ :: (List.finRange g.blocks).drop 2 := by
                      have hlen : ((List.finRange g.blocks).drop 1).length = (⟨1, by omega⟩ :: (List.finRange g.blocks).drop 2).length := by simp; omega
                      refine List.ext_getElem hlen fun i hi1 hi2 => ?_
                      cases i with | zero => simp | succ i => simp; omega
                    rw [h1]; exact ⟨_, _, rfl, hbv_eq _⟩
                  obtain ⟨z1, zs', hdrop_eq, hz1_eq⟩ := hdrop
                  rw [hdrop_eq, chainSem, hz1_eq]
                  cases hx0 : x (g.repCoord ⟨0, g.hblocks_pos⟩) with
                  | none => exact absurd hx0 (hall_occ _)
                  | some ob0 =>
                      cases hx1 : x (g.repCoord ⟨1, by omega⟩) with
                      | none => exact absurd hx1 (hall_occ _)
                      | some ob1 =>
                          have hne_o := hdiff ⟨1, by omega⟩ ⟨0, g.hblocks_pos⟩ (fun h => by have := congrArg Fin.val h; simp at this)
                            ob1.1 ob1.2 ob0.1 ob0.2 hx1 hx0
                          simp only [embed, hx0, hx1, embedAtom]
                          rw [Mk.meet_ne_atoms (.atom ob1.1 ob1.2) (.atom ob0.1 ob0.2) trivial trivial (fun h => hne_o (by injection h))]; exact chainSem_bot zs'
      · -- Gate count: `(m - b) + (h + 1) + 2*(b - 1) + b*(b - 1) + (1 + b*(b - 1)) + 1 = 2b^2 + n - b + 1`!
        have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
        have hmul : g.blocks * (g.blocks - 1) + g.blocks = g.blocks * g.blocks := by
          calc g.blocks * (g.blocks - 1) + g.blocks = g.blocks * (g.blocks - 1) + g.blocks * 1 := by simp
            _ = g.blocks * ((g.blocks - 1) + 1) := (Nat.mul_add _ _ _).symm
            _ = g.blocks * g.blocks := by rw [Nat.sub_add_cancel g.hblocks_pos]
        have h2b : 2 * g.blocks * g.blocks = 2 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
        have hlZ : resZ.1.length = g.mLen - g.blocks := by dsimp only [resZ]; rw [hsZ]; simp [hsZl]
        have hlE : gsePair.1.length = resZ.1.length + (g.hLen + 1) := by rw [hsE, List.length_append, hsEl]
        have hlCh : resCh.1.length = gsePair.1.length + 2 * (g.blocks - 1) := by
          dsimp only [resCh]; rw [hsCh, List.length_append, hsChl, hzt_len]
        have hlCr : resCr.1.length = resCh.1.length + g.blocks * (g.blocks - 1) := by
          dsimp only [resCr]; rw [hsCr, List.length_append, hsCrl, sumNat_const, Nat.one_mul, hcg_len]
        have hlW : resW.1.length = resCr.1.length + (1 + g.blocks * (g.blocks - 1)) := by
          dsimp only [resW]; rw [hsW, List.length_append, hsWl, List.length_cons, hlenCr, hcg_len]; omega
        change gsFinal.length = _
        dsimp only [gsFinal]; rw [List.length_append, List.length_cons, List.length_nil]
        omega

/-! ### 4. Regime 3: `b ≥ 3, h = 0` (`2b^2 + n - b` gates) -/

private theorem ne_neut_of_nonFixed {k : Nat} {a : Mk k} (h : Mk.isNonFixed a) : a ≠ .neut := by
  cases a <;> cases h <;> exact fun hc => nomatch hc

private theorem invP_ne_neut_of_nonFixed {k : Nat} {a : Mk k} (h : Mk.isNonFixed a) : Mk.invP a ≠ .neut :=
  ne_neut_of_nonFixed (Mk.isNonFixed_invP h)

def bGe3FSem {k n : Nat} (g : Cell k n) (x : Word k n) (i : Fin g.blocks) : Mk k :=
  Mk.join (blockVal g x i) (Mk.meet (Mk.invP (blockVal g x i))
    (Mk.join (embed x (g.repCoord (cycShift g.hblocks_pos i 1)))
             (embed x (g.repCoord (cycShift g.hblocks_pos i 2)))))

def bGe3SSem {k n : Nat} (g : Cell k n) (x : Word k n) (i : Fin g.blocks) : Mk k :=
  Mk.meet (Mk.invP (blockVal g x (cycShift g.hblocks_pos i 1))) (bGe3FSem g x i)

def bGe3HSem {k n : Nat} (g : Cell k n) (x : Word k n) (i : Fin g.blocks) : Mk k :=
  Mk.join (Mk.invP (bGe3SSem g x (cycShift g.hblocks_pos i (g.blocks - 1)))) (bGe3SSem g x i)

def bGe3CSem {k n : Nat} (g : Cell k n) (x : Word k n) (q : Fin g.blocks × Fin g.blocks) : Mk k :=
  Mk.join (embed x (g.repCoord (cycShift g.hblocks_pos q.1 1)))
    (Mk.meet (Mk.invP (embed x (g.repCoord (cycShift g.hblocks_pos q.2 1))))
      (Mk.join (embed x (g.repCoord q.1)) (embed x (g.repCoord q.2))))

def bGe3VSem {k n : Nat} (g : Cell k n) (x : Word k n) : Mk k :=
  meetList (bGe3HSem g x ⟨0, g.hblocks_pos⟩)
    ((((List.finRange g.blocks).drop 1).map (bGe3HSem g x)) ++ ((nonAdjPairs g.blocks).map (bGe3CSem g x)))

private theorem bGe3_cyc_pred_succ {b : Nat} (hbpos : 0 < b) (i : Fin b) :
    cycShift hbpos (cycShift hbpos i (b - 1)) 1 = i := by
  apply Fin.ext; simp only [cycShift]
  rw [Nat.mod_add_mod, show i.val + (b - 1) + 1 = i.val + b by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private theorem bGe3_cyc_succ_pred {b : Nat} (hbpos : 0 < b) (i : Fin b) :
    cycShift hbpos (cycShift hbpos i 1) (b - 1) = i := by
  apply Fin.ext; simp only [cycShift]
  rw [Nat.mod_add_mod, show i.val + 1 + (b - 1) = i.val + b by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private theorem bGe3_cyc_add {b : Nat} (hbpos : 0 < b) (i : Fin b) (a d : Nat) :
    cycShift hbpos (cycShift hbpos i a) d = cycShift hbpos i (a + d) := by
  apply Fin.ext; simp only [cycShift]; rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem bGe3VSem_le_H {k n : Nat} (g : Cell k n) (x : Word k n) (i : Fin g.blocks) :
    Mk.le (bGe3VSem g x) (bGe3HSem g x i) := by
  unfold bGe3VSem
  by_cases hi0 : i.val = 0
  · rw [show i = ⟨0, g.hblocks_pos⟩ from Fin.ext hi0]; exact (meetList_le_elem _ _).1
  · apply (meetList_le_elem _ _).2; apply List.mem_append_left; apply List.mem_map.mpr
    refine ⟨i, ?_, rfl⟩
    have hmem : i = ((List.finRange g.blocks).drop 1)[i.val - 1]'(by simp; omega) := by
      exact Fin.ext (by simp; omega)
    rw [hmem]; exact List.getElem_mem _

private theorem bGe3VSem_le_C {k n : Nat} (g : Cell k n) (x : Word k n)
    (q : Fin g.blocks × Fin g.blocks) (hq : q ∈ nonAdjPairs g.blocks) :
    Mk.le (bGe3VSem g x) (bGe3CSem g x q) :=
  (meetList_le_elem _ _).2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))

private theorem bGe3_kill_of_le_nf {k : Nat} (v a : Mk k) (hle : Mk.le v a)
    (ha : a = .bot ∨ Mk.isNonFixed a) : Mk.meet v (Mk.invP v) = .bot := by
  rcases hle with rfl | htop | rfl
  · rfl
  · rcases ha with rfl | hnf <;> cases htop <;> simp [Mk.isNonFixed] at hnf
  · rcases ha with rfl | hnf
    · rfl
    · exact Mk.meet_ne_atoms v (Mk.invP v) (Mk.isCarrierAtom_of_nonFixed hnf)
        (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hnf)) (Mk.invP_ne_self_of_nonFixed v hnf).symm

/-- Unified missing-block kill for `b ≥ 3`: whenever every block is consistent, at least one block
    is occupied, and at least one block is missing, `bGe3VSem g x ∧ P (bGe3VSem g x) = .bot`. -/
private theorem bGe3Sem_missing_kill {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (x : Word k n)
    (hbv_eq : ∀ r : Fin g.blocks, blockVal g x r = embed x (g.repCoord r))
    (r_occ : Fin g.blocks) (hrocc : x (g.repCoord r_occ) ≠ none)
    (r_miss : Fin g.blocks) (hrmiss : x (g.repCoord r_miss) = none) :
    Mk.meet (bGe3VSem g x) (Mk.invP (bGe3VSem g x)) = .bot := by
  have hbpos := g.hblocks_pos
  have hS_le : ∀ i : Fin g.blocks, Mk.le (bGe3SSem g x i) (Mk.invP (embed x (g.repCoord (cycShift hbpos i 1)))) := fun i => by
    unfold bGe3SSem; rw [hbv_eq]; exact Mk.meet_le_left _ _
  have hstep : ∃ i : Fin g.blocks, x (g.repCoord i) ≠ none ∧ x (g.repCoord (cycShift hbpos i 1)) = none := by
    have hwalk : ∀ (t : Nat) (cur : Fin g.blocks), x (g.repCoord cur) ≠ none →
        (∃ d ≤ t, x (g.repCoord (cycShift hbpos cur d)) = none) →
        ∃ i : Fin g.blocks, x (g.repCoord i) ≠ none ∧ x (g.repCoord (cycShift hbpos i 1)) = none := by
      intro t; induction t with
      | zero =>
          intro cur hcur ⟨d, hd0, hdn⟩
          have hd : d = 0 := by omega
          subst hd; simp only [cycShift, Nat.add_zero, Nat.mod_eq_of_lt cur.isLt] at hdn; exact absurd hdn hcur
      | succ t ih =>
          intro cur hcur ⟨d, hdt, hdn⟩
          cases hnxt : x (g.repCoord (cycShift hbpos cur 1)) with
          | none => exact ⟨cur, hcur, hnxt⟩
          | some _ =>
              have hdpos : 1 ≤ d := by
                by_cases h0 : d = 0
                · subst h0; simp only [cycShift, Nat.add_zero, Nat.mod_eq_of_lt cur.isLt] at hdn; exact absurd hdn hcur
                · omega
              apply ih (cycShift hbpos cur 1) (by rw [hnxt]; intro hc; cases hc)
              refine ⟨d - 1, by omega, ?_⟩
              rw [bGe3_cyc_add, show 1 + (d - 1) = d by omega]; exact hdn
    let dist := (r_miss.val + g.blocks - r_occ.val) % g.blocks
    apply hwalk dist r_occ hrocc
    refine ⟨dist, Nat.le_refl _, ?_⟩
    have heq_m : cycShift hbpos r_occ dist = r_miss := Fin.ext (by
      simp only [cycShift, dist]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show r_occ.val + (r_miss.val + g.blocks - r_occ.val) = r_miss.val + g.blocks by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt r_miss.isLt])
    rw [heq_m]; exact hrmiss
  obtain ⟨i, hi_occ, hi1_miss⟩ := hstep
  have hui1_e : embed x (g.repCoord (cycShift hbpos i 1)) = .neut := by simp [embed, hi1_miss, embedAtom]
  let isConsec (a : Fin g.blocks) : Bool :=
    !(x (g.repCoord a)).isNone && (x (g.repCoord (cycShift hbpos a 1))).isNone && (x (g.repCoord (cycShift hbpos a 2))).isNone
  by_cases hcon : (List.finRange g.blocks).any isConsec = true
  · obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hcon
    simp only [isConsec, Bool.and_eq_true, Bool.not_eq_true'] at ha
    have ha1_m := Option.isNone_iff_eq_none.mp ha.1.2
    have ha2_m := Option.isNone_iff_eq_none.mp ha.2
    have hua_nf : Mk.isNonFixed (embed x (g.repCoord a)) := by
      cases h : x (g.repCoord a) with | none => simp [h] at ha | some _ => simp [embed, h, embedAtom, Mk.isNonFixed]
    have hFa : bGe3FSem g x a = embed x (g.repCoord a) := by
      unfold bGe3FSem; rw [hbv_eq, show embed x (g.repCoord (cycShift hbpos a 1)) = .neut by simp [embed, ha1_m, embedAtom],
        show embed x (g.repCoord (cycShift hbpos a 2)) = .neut by simp [embed, ha2_m, embedAtom], Mk.join_self,
        Mk.meet_ne_atoms _ .neut (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hua_nf)) trivial (invP_ne_neut_of_nonFixed hua_nf),
        Mk.join_bot_right]
    have hSa : bGe3SSem g x a = .bot := by
      unfold bGe3SSem; rw [hbv_eq, show embed x (g.repCoord (cycShift hbpos a 1)) = .neut by simp [embed, ha1_m, embedAtom],
        Mk.invP, hFa]
      exact Mk.meet_ne_atoms .neut _ trivial (Mk.isCarrierAtom_of_nonFixed hua_nf) (ne_neut_of_nonFixed hua_nf).symm
    have hHa : Mk.le (bGe3HSem g x a) (embed x (g.repCoord a)) := by
      unfold bGe3HSem; rw [hSa, Mk.join_bot_right]
      have h1 := Mk.le_invP (hS_le (cycShift hbpos a (g.blocks - 1)))
      rwa [bGe3_cyc_pred_succ hbpos a, Mk.invP_invP] at h1
    exact bGe3_kill_of_le_nf _ _ (Mk.le_trans (bGe3VSem_le_H g x a) hHa) (Or.inr hua_nf)
  · have hno_consec : ∀ j : Fin g.blocks, x (g.repCoord j) = none → x (g.repCoord (cycShift hbpos j 1)) ≠ none := by
      intro j hjm hj1m
      have hback : ∀ (t : Nat) (cur : Fin g.blocks), x (g.repCoord cur) = none →
          x (g.repCoord (cycShift hbpos cur 1)) = none →
          (∃ d ≤ t, x (g.repCoord (cycShift hbpos cur (d * (g.blocks - 1)))) ≠ none) → False := by
        intro t; induction t with
        | zero =>
            intro cur hcm _ ⟨d, hd0, hdo⟩
            have hd : d = 0 := Nat.eq_zero_of_le_zero hd0; subst hd
            have h0 : cycShift hbpos cur (0 * (g.blocks - 1)) = cur := Fin.ext (by simp [cycShift]; exact Nat.mod_eq_of_lt cur.isLt)
            rw [h0] at hdo; exact hdo hcm
        | succ t ih =>
            intro cur hcm hcm1 ⟨d, hdt, hdo⟩
            let prev := cycShift hbpos cur (g.blocks - 1)
            cases hprev : x (g.repCoord prev) with
            | some _ =>
                apply hcon; apply List.any_eq_true.mpr
                refine ⟨prev, List.mem_finRange prev, ?_⟩
                have hp1 : cycShift hbpos prev 1 = cur := bGe3_cyc_pred_succ hbpos cur
                have hp2 : cycShift hbpos prev 2 = cycShift hbpos cur 1 := by
                  rw [(bGe3_cyc_add hbpos prev 1 1).symm, hp1]
                simp only [isConsec, hprev, Option.isNone_some, Bool.not_false, Bool.true_and,
                           hp1, hcm, hp2, hcm1, Option.isNone_none]
            | none =>
                have hd1 : 1 ≤ d := by
                  by_cases h0 : d = 0
                  · subst h0; simp only [Nat.zero_mul, cycShift, Nat.add_zero, Nat.mod_eq_of_lt cur.isLt] at hdo; exact absurd hcm hdo
                  · omega
                apply ih prev hprev (by rw [bGe3_cyc_pred_succ]; exact hcm)
                refine ⟨d - 1, by omega, ?_⟩
                dsimp only [prev]; rw [bGe3_cyc_add]
                have heq_d : g.blocks - 1 + (d - 1) * (g.blocks - 1) = d * (g.blocks - 1) := by
                  calc g.blocks - 1 + (d - 1) * (g.blocks - 1) = 1 * (g.blocks - 1) + (d - 1) * (g.blocks - 1) := by simp
                    _ = (1 + (d - 1)) * (g.blocks - 1) := (Nat.add_mul _ _ _).symm
                    _ = d * (g.blocks - 1) := by rw [Nat.add_sub_of_le hd1]
                rw [heq_d]; exact hdo
      let dist := (j.val + g.blocks - i.val) % g.blocks
      apply hback dist j hjm hj1m ⟨dist, Nat.le_refl _, ?_⟩
      have heqi : cycShift hbpos j (dist * (g.blocks - 1)) = i := Fin.ext (by
        simp only [cycShift]
        by_cases hd0 : dist = 0
        · rw [hd0, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt j.isLt]
          dsimp only [dist] at hd0
          by_cases hji : i.val ≤ j.val
          · rw [show j.val + g.blocks - i.val = (j.val - i.val) + g.blocks by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd0; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hd0; omega
        · have hle_d : dist < g.blocks := Nat.mod_lt _ hbpos
          have hmod : j.val + dist * (g.blocks - 1) = (j.val + g.blocks - dist) + (dist - 1) * g.blocks := by
            have h1 : dist * (g.blocks - 1) + dist = dist * g.blocks := by
              calc dist * (g.blocks - 1) + dist = dist * (g.blocks - 1) + dist * 1 := by simp
                _ = dist * ((g.blocks - 1) + 1) := (Nat.mul_add _ _ _).symm
                _ = dist * g.blocks := by rw [Nat.sub_add_cancel hbpos]
            have h2 : (dist - 1) * g.blocks + g.blocks = dist * g.blocks := by
              calc (dist - 1) * g.blocks + g.blocks = (dist - 1) * g.blocks + 1 * g.blocks := by simp
                _ = ((dist - 1) + 1) * g.blocks := (Nat.add_mul _ _ _).symm
                _ = dist * g.blocks := by rw [Nat.sub_add_cancel (by omega)]
            omega
          rw [hmod, Nat.add_mul_mod_self_right]; dsimp only [dist]
          by_cases hji : i.val ≤ j.val
          · have hinner : (j.val + g.blocks - i.val) % g.blocks = j.val - i.val := by
              rw [show j.val + g.blocks - i.val = (j.val - i.val) + g.blocks by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hinner, show j.val + g.blocks - (j.val - i.val) = i.val + g.blocks by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          · have hinner : (j.val + g.blocks - i.val) % g.blocks = j.val + g.blocks - i.val :=
              Nat.mod_eq_of_lt (by omega)
            rw [hinner, show j.val + g.blocks - (j.val + g.blocks - i.val) = i.val by omega,
                Nat.mod_eq_of_lt i.isLt])
      rw [heqi]; exact hi_occ
    let i1 := cycShift hbpos i 1
    by_cases hother : (List.finRange g.blocks).any (fun j => decide (j ≠ i1) && (x (g.repCoord j)).isNone) = true
    · obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hother
      simp only [Bool.and_eq_true, decide_eq_true_iff] at hj
      have hj_miss := Option.isNone_iff_eq_none.mp hj.2
      let p := if i1.val < j.val then i1 else j
      let r := if i1.val < j.val then j else i1
      have hpr_lt : p.val < r.val := by
        dsimp [p, r]; have : i1.val ≠ j.val := fun h => hj.1 (Fin.ext h.symm)
        by_cases h : i1.val < j.val <;> simp [h] <;> omega
      have hpm : x (g.repCoord p) = none := by dsimp [p]; by_cases h : i1.val < j.val <;> simp [h, hi1_miss, hj_miss, i1]
      have hrm : x (g.repCoord r) = none := by dsimp [r]; by_cases h : i1.val < j.val <;> simp [h, hi1_miss, hj_miss, i1]
      have hna : r.val - p.val ≠ 1 ∧ r.val - p.val ≠ g.blocks - 1 := by
        constructor
        · intro h1; apply hno_consec p hpm
          have : cycShift hbpos p 1 = r := Fin.ext (by simp [cycShift]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rw [this]; exact hrm
        · intro h2; apply hno_consec r hrm
          have : cycShift hbpos r 1 = p := Fin.ext (by simp [cycShift]; rw [show r.val + 1 = g.blocks by omega, Nat.mod_self]; omega)
          rw [this]; exact hpm
      have hmem := (mem_nonAdjPairs_iff p r).mpr ⟨hpr_lt, hna.1, hna.2⟩
      have hp1_nf : Mk.isNonFixed (embed x (g.repCoord (cycShift hbpos p 1))) := by
        cases h : x (g.repCoord (cycShift hbpos p 1)) with
        | none => exact absurd h (hno_consec p hpm)
        | some _ => simp [embed, h, embedAtom, Mk.isNonFixed]
      have hr1_nf : Mk.isNonFixed (embed x (g.repCoord (cycShift hbpos r 1))) := by
        cases h : x (g.repCoord (cycShift hbpos r 1)) with
        | none => exact absurd h (hno_consec r hrm)
        | some _ => simp [embed, h, embedAtom, Mk.isNonFixed]
      have hc_val : bGe3CSem g x (p, r) = embed x (g.repCoord (cycShift hbpos p 1)) := by
        unfold bGe3CSem
        rw [show embed x (g.repCoord p) = .neut by simp [embed, hpm, embedAtom],
            show embed x (g.repCoord r) = .neut by simp [embed, hrm, embedAtom], Mk.join_self,
            Mk.meet_ne_atoms _ .neut (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hr1_nf)) trivial (invP_ne_neut_of_nonFixed hr1_nf),
            Mk.join_bot_right]
      exact bGe3_kill_of_le_nf _ _ (by rw [← hc_val]; exact bGe3VSem_le_C g x (p, r) hmem) (Or.inr hp1_nf)
    · have h1_nf : Mk.isNonFixed (embed x (g.repCoord (cycShift hbpos i1 1))) := by
        cases h : x (g.repCoord (cycShift hbpos i1 1)) with
        | none => exact absurd h (hno_consec i1 hi1_miss)
        | some _ => simp [embed, h, embedAtom, Mk.isNonFixed]
      have h2_nf : Mk.isNonFixed (embed x (g.repCoord (cycShift hbpos i1 2))) := by
        cases h : x (g.repCoord (cycShift hbpos i1 2)) with
        | some _ => simp [embed, h, embedAtom, Mk.isNonFixed]
        | none =>
            exfalso; apply hother; apply List.any_eq_true.mpr
            refine ⟨cycShift hbpos i1 2, List.mem_finRange _, ?_⟩
            have hne2 : cycShift hbpos i1 2 ≠ i1 := fun h' => by
              have := congrArg Fin.val h'; simp only [cycShift] at this
              by_cases hc : i1.val + 2 < g.blocks
              · rw [Nat.mod_eq_of_lt hc] at this; omega
              · rw [show i1.val + 2 = (i1.val + 2 - g.blocks) + g.blocks by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this; omega
            simp [hne2, h]
      have hFi1 : bGe3FSem g x i1 = .neut := by
        unfold bGe3FSem; rw [hbv_eq, hui1_e, Mk.invP]
        by_cases he : embed x (g.repCoord (cycShift hbpos i1 1)) = embed x (g.repCoord (cycShift hbpos i1 2))
        · rw [he, Mk.join_self, Mk.meet_ne_atoms .neut _ trivial (Mk.isCarrierAtom_of_nonFixed h2_nf) (ne_neut_of_nonFixed h2_nf).symm,
              Mk.join_bot_right]
        · rw [Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed h1_nf) (Mk.isCarrierAtom_of_nonFixed h2_nf) he,
              Mk.meet_top_right, Mk.join_self]
      have hSi1 : bGe3SSem g x i1 = .bot := by
        unfold bGe3SSem; rw [hbv_eq, hFi1]
        exact Mk.meet_ne_atoms _ .neut (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP h1_nf)) trivial (invP_ne_neut_of_nonFixed h1_nf)
      have hHi2 : Mk.le (bGe3HSem g x (cycShift hbpos i1 1)) (Mk.invP (embed x (g.repCoord (cycShift hbpos i1 2)))) := by
        unfold bGe3HSem; rw [bGe3_cyc_succ_pred hbpos i1, hSi1, Mk.invP, Mk.join_bot_left]
        rw [(bGe3_cyc_add hbpos i1 1 1).symm]
        exact hS_le _
      exact bGe3_kill_of_le_nf _ _ (Mk.le_trans (bGe3VSem_le_H g x _) hHi2) (Or.inr (Mk.isNonFixed_invP h2_nf))

theorem bGe3Sem_is_exact_guard {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (hh : g.hLen = 0)
    (d : Dag n) (hev : ∀ x : Word k n, evalDag (embed x) d = Mk.meet (bGe3VSem g x) (Mk.invP (bGe3VSem g x))) :
    IsExactGuardDag g d := by
  have hbpos := g.hblocks_pos
  apply isExactGuardDag_of_cases
  · intro x hsc; rw [hev x]
    have ⟨_, hcls, hnf, hdiff⟩ := (sameCell_iff_normVal g x).mp hsc
    have hbv_eq : ∀ r : Fin g.blocks, blockVal g x r = embed x (g.repCoord r) := fun r => by
      unfold blockVal; cases hbl : g.blockList r with
      | nil => exact absurd hbl (g.blockList_ne_nil r)
      | cons j js =>
          apply meetList_eq_const (embed x (g.repCoord r))
          · exact hcls r j (by rw [hbl]; exact List.Mem.head _)
          · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
            exact hcls r u (by rw [hbl]; exact List.Mem.tail _ hu)
    have hne_u : ∀ (r1 r2 : Fin g.blocks) (fl : Bool), r1 ≠ r2 →
        embed x (g.repCoord r1) ≠ Mk.invPBool fl (embed x (g.repCoord r2)) := by
      intro r1 r2 fl hne heq
      cases h1 : x (g.repCoord r1) with
      | none => have := hnf r1; simp [embed, h1, embedAtom, Mk.isNonFixed] at this
      | some ob1 =>
          cases h2 : x (g.repCoord r2) with
          | none => have := hnf r2; simp [embed, h2, embedAtom, Mk.isNonFixed] at this
          | some ob2 =>
              simp only [embed, h1, h2, embedAtom, Mk.invPBool_atom] at heq
              exact hdiff r1 r2 hne ob1.1 ob1.2 ob2.1 ob2.2 (by simp [embed, h1, embedAtom]) (by simp [embed, h2, embedAtom]) (by injection heq)
    have hcyc_ne1 : ∀ i : Fin g.blocks, cycShift hbpos i 1 ≠ cycShift hbpos i 2 := fun i h => by
      have := congrArg Fin.val h; simp only [cycShift] at this
      by_cases hc : i.val + 2 < g.blocks
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hc] at this; omega
      · by_cases hc1 : i.val + 1 < g.blocks
        · rw [Nat.mod_eq_of_lt hc1, show i.val + 2 = g.blocks by omega, Nat.mod_self] at this; omega
        · rw [show i.val + 1 = g.blocks by omega, Nat.mod_self,
              show i.val + 2 = g.blocks + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at this; omega
    have hcyc_ne01 : ∀ i : Fin g.blocks, i ≠ cycShift hbpos i 1 := fun i h => by
      have := congrArg Fin.val h; simp only [cycShift] at this
      by_cases hc : i.val + 1 < g.blocks
      · rw [Nat.mod_eq_of_lt hc] at this; omega
      · rw [show i.val + 1 = g.blocks by omega, Nat.mod_self] at this; omega
    have hF_top : ∀ i : Fin g.blocks, bGe3FSem g x i = .top := fun i => by
      unfold bGe3FSem; rw [hbv_eq i]
      rw [Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf _)) (Mk.isCarrierAtom_of_nonFixed (hnf _)) (hne_u _ _ false (hcyc_ne1 i)),
          Mk.meet_top_right]
      exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf i)) (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf i)))
        (Mk.invP_ne_self_of_nonFixed _ (hnf i)).symm
    have hS_val : ∀ i : Fin g.blocks, bGe3SSem g x i = Mk.invP (embed x (g.repCoord (cycShift hbpos i 1))) := fun i => by
      unfold bGe3SSem; rw [hbv_eq, hF_top i, Mk.meet_top_right]
    have hH_top : ∀ i : Fin g.blocks, bGe3HSem g x i = .top := fun i => by
      unfold bGe3HSem; rw [hS_val, hS_val, bGe3_cyc_pred_succ hbpos i, Mk.invP_invP]
      exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf i))
        (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf _))) (hne_u i _ true (hcyc_ne01 i))
    have hC_top : ∀ q ∈ nonAdjPairs g.blocks, bGe3CSem g x q = .top := fun q hq => by
      have ⟨hlt, _, _⟩ := (mem_nonAdjPairs_iff q.1 q.2).mp hq
      have hne_q : q.1 ≠ q.2 := fun h => by have := congrArg Fin.val h; omega
      have hne_q1 : cycShift hbpos q.1 1 ≠ cycShift hbpos q.2 1 := fun h => by
        have := congrArg (fun z => cycShift hbpos z (g.blocks - 1)) h
        rw [bGe3_cyc_succ_pred, bGe3_cyc_succ_pred] at this; exact hne_q this
      unfold bGe3CSem
      rw [Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf _)) (Mk.isCarrierAtom_of_nonFixed (hnf _)) (hne_u _ _ false hne_q),
          Mk.meet_top_right]
      exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf _))
        (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf _))) (hne_u _ _ true hne_q1)
    have hV_top : bGe3VSem g x = .top := by
      unfold bGe3VSem; rw [meetList_eq_top_iff]; refine ⟨hH_top _, fun v hv => ?_⟩
      rcases List.mem_append.mp hv with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩; exact hH_top i
      · rcases List.mem_map.mp h2 with ⟨q, hq, rfl⟩; exact hC_top q hq
    rw [hV_top]; rfl
  · intro x hdisj; rw [hev x]
    have hu_e : ∀ r : Fin g.blocks, embed x (g.repCoord r) = .neut := fun r => by
      simp [embed, hdisj _ (g.repCoord_inB_false r), embedAtom]
    have hbv_e : ∀ r : Fin g.blocks, blockVal g x r = .neut := fun r => by
      unfold blockVal; cases hbl : g.blockList r with
      | nil => exact absurd hbl (g.blockList_ne_nil r)
      | cons j js =>
          have hm : ∀ u ∈ g.blockList r, normVal g x u = .neut := fun u hu' =>
            (normVal_eq_neut_iff g x u).mpr (hdisj u (g.inBlock_inB_false (List.mem_filter.mp hu').2))
          apply meetList_eq_const .neut
          · exact hm j (by rw [hbl]; exact List.Mem.head _)
          · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu', rfl⟩
            exact hm u (by rw [hbl]; exact List.Mem.tail _ hu')
    have hH_e : ∀ i, bGe3HSem g x i = .neut := fun i => by simp [bGe3HSem, bGe3SSem, bGe3FSem, hbv_e, hu_e, Mk.invP, Mk.join_self, Mk.meet_self]
    have hC_e : ∀ q, bGe3CSem g x q = .neut := fun q => by simp [bGe3CSem, hu_e, Mk.invP, Mk.join_self, Mk.meet_self]
    have hV_e : bGe3VSem g x = .neut := by
      unfold bGe3VSem
      apply meetList_eq_const .neut
      · exact hH_e _
      · intro v hv; rcases List.mem_append.mp hv with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩; exact hH_e i
        · rcases List.mem_map.mp h2 with ⟨q, _, rfl⟩; exact hC_e q
    rw [hV_e]; rfl
  · intro x hns hnd; rw [hev x]
    rcases classify_word_blocks g x hnd with ⟨r, hbot⟩ | ⟨hall_ok, hcases⟩
    · have hHr : bGe3HSem g x r = .bot := by
        unfold bGe3HSem bGe3SSem bGe3FSem
        simp only [bGe3_cyc_pred_succ hbpos r, hbot, Mk.invP, Mk.meet_bot_left, Mk.meet_bot_right, Mk.join_self]
      exact bGe3_kill_of_le_nf _ _ (bGe3VSem_le_H g x r) (Or.inl hHr)
    · have hbv_eq : ∀ r : Fin g.blocks, blockVal g x r = embed x (g.repCoord r) := fun r => (hall_ok r).2
      have hS_le : ∀ i : Fin g.blocks, Mk.le (bGe3SSem g x i) (Mk.invP (embed x (g.repCoord (cycShift hbpos i 1)))) := fun i => by
        unfold bGe3SSem; rw [hbv_eq]; exact Mk.meet_le_left _ _
      have hH_le : ∀ i : Fin g.blocks, Mk.le (bGe3HSem g x i)
          (Mk.join (embed x (g.repCoord i)) (Mk.invP (embed x (g.repCoord (cycShift hbpos i 1))))) := fun i => by
        unfold bGe3HSem
        have h1 := Mk.le_invP (hS_le (cycShift hbpos i (g.blocks - 1)))
        rw [bGe3_cyc_pred_succ hbpos i, Mk.invP_invP] at h1
        exact Mk.le_join h1 (hS_le i)
      rcases hcases with ⟨r1, r2, hne_r, o, s1, s2, hx1, hx2⟩ | ⟨hdiff, ⟨r_occ, hrocc⟩, hmiss | hall_occ⟩
      · by_cases hall_ne : (List.finRange g.blocks).all (fun r => !(x (g.repCoord r)).isNone) = true
        · have hnf_all : ∀ r : Fin g.blocks, Mk.isNonFixed (embed x (g.repCoord r)) := fun r => by
            have h := List.all_eq_true.mp hall_ne r (List.mem_finRange r)
            cases hx : x (g.repCoord r) with | none => simp [hx] at h | some _ => simp [embed, hx, embedAtom, Mk.isNonFixed]
          let isOpp (q : Fin g.blocks × Fin g.blocks) : Bool :=
            decide (q.1 ≠ q.2) && decide (embed x (g.repCoord q.1) = Mk.invP (embed x (g.repCoord q.2)))
          let allP := (List.finRange g.blocks).flatMap (fun a => (List.finRange g.blocks).map (fun c => (a, c)))
          by_cases hopp : allP.any isOpp = true
          · obtain ⟨⟨p, r⟩, _, hop⟩ := List.any_eq_true.mp hopp
            simp only [isOpp, Bool.and_eq_true, decide_eq_true_iff] at hop
            have ⟨hne_pr, heq_pr⟩ := hop
            by_cases hadj1 : r = cycShift hbpos p 1
            · subst hadj1
              have hle := hH_le p; rw [heq_pr, Mk.join_self] at hle
              exact bGe3_kill_of_le_nf _ _ (Mk.le_trans (bGe3VSem_le_H g x p) hle) (Or.inr (Mk.isNonFixed_invP (hnf_all _)))
            · by_cases hadj2 : p = cycShift hbpos r 1
              · subst hadj2
                have heq_rp : embed x (g.repCoord r) = Mk.invP (embed x (g.repCoord (cycShift hbpos r 1))) := by
                  have := congrArg Mk.invP heq_pr; rw [Mk.invP_invP] at this; exact this.symm
                have hle := hH_le r; rw [heq_rp, Mk.join_self] at hle
                exact bGe3_kill_of_le_nf _ _ (Mk.le_trans (bGe3VSem_le_H g x r) hle) (Or.inr (Mk.isNonFixed_invP (hnf_all _)))
              · let p' := cycShift hbpos p (g.blocks - 1)
                let r' := cycShift hbpos r (g.blocks - 1)
                have hne_pr' : p' ≠ r' := fun h => hne_pr (by
                  have := congrArg (fun z => cycShift hbpos z 1) h
                  dsimp only [p', r'] at this
                  rwa [bGe3_cyc_pred_succ, bGe3_cyc_pred_succ] at this)
                let a := if p'.val < r'.val then p' else r'
                let c := if p'.val < r'.val then r' else p'
                have hac_lt : a.val < c.val := by
                  dsimp [a, c]; have : p'.val ≠ r'.val := fun h => hne_pr' (Fin.ext h)
                  by_cases h : p'.val < r'.val <;> simp [h] <;> omega
                have hnot_adj : c.val - a.val ≠ 1 ∧ c.val - a.val ≠ g.blocks - 1 := by
                  constructor
                  · intro h1
                    have hcs : c = cycShift hbpos a 1 := Fin.ext (by simp [cycShift]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                    have hcs' : cycShift hbpos c 1 = cycShift hbpos (cycShift hbpos a 1) 1 := congrArg (fun z => cycShift hbpos z 1) hcs
                    dsimp only [a, c] at hcs'
                    by_cases h : p'.val < r'.val
                    · simp only [h, ite_true] at hcs'; dsimp only [p', r'] at hcs'
                      rw [bGe3_cyc_pred_succ, bGe3_cyc_pred_succ] at hcs'; exact hadj1 hcs'
                    · simp only [h, ite_false] at hcs'; dsimp only [p', r'] at hcs'
                      rw [bGe3_cyc_pred_succ, bGe3_cyc_pred_succ] at hcs'; exact hadj2 hcs'
                  · intro h2
                    have has : a = cycShift hbpos c 1 := Fin.ext (by simp [cycShift]; rw [show c.val + 1 = g.blocks by omega, Nat.mod_self]; omega)
                    have has' : cycShift hbpos a 1 = cycShift hbpos (cycShift hbpos c 1) 1 := congrArg (fun z => cycShift hbpos z 1) has
                    dsimp only [a, c] at has'
                    by_cases h : p'.val < r'.val
                    · simp only [h, ite_true] at has'; dsimp only [p', r'] at has'
                      rw [bGe3_cyc_pred_succ, bGe3_cyc_pred_succ] at has'; exact hadj2 has'
                    · simp only [h, ite_false] at has'; dsimp only [p', r'] at has'
                      rw [bGe3_cyc_pred_succ, bGe3_cyc_pred_succ] at has'; exact hadj1 has'
                have hmem_ac : (a, c) ∈ nonAdjPairs g.blocks := (mem_nonAdjPairs_iff a c).mpr ⟨hac_lt, hnot_adj.1, hnot_adj.2⟩
                have hc_abs : bGe3CSem g x (a, c) = embed x (g.repCoord (cycShift hbpos a 1)) := by
                  unfold bGe3CSem
                  have hmatch : Mk.invP (embed x (g.repCoord (cycShift hbpos c 1))) = embed x (g.repCoord (cycShift hbpos a 1)) := by
                    dsimp only [a, c]; by_cases h : p'.val < r'.val
                    · simp only [h, ite_true]; dsimp only [p', r']
                      rw [bGe3_cyc_pred_succ, bGe3_cyc_pred_succ]; exact heq_pr.symm
                    · simp only [h, ite_false]; dsimp only [p', r']
                      rw [bGe3_cyc_pred_succ, bGe3_cyc_pred_succ]
                      have := congrArg Mk.invP heq_pr; rw [Mk.invP_invP] at this; exact this
                  rw [hmatch, Mk.join_meet_absorb]
                exact bGe3_kill_of_le_nf _ _ (by rw [← hc_abs]; exact bGe3VSem_le_C g x (a, c) hmem_ac) (Or.inr (hnf_all _))
          · have hno_opp : ∀ a c : Fin g.blocks, a ≠ c → embed x (g.repCoord a) ≠ Mk.invP (embed x (g.repCoord c)) := by
              intro a c hne heq; apply hopp; apply List.any_eq_true.mpr
              refine ⟨(a, c), List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩,
                      by simp [isOpp, hne, heq]⟩
            have hs12 : s1 = s2 := by
              by_cases hs : s1 = s2; exact hs
              exfalso; apply hno_opp r1 r2 hne_r
              simp only [embed, hx1, hx2, embedAtom, Mk.invP]; congr 1
              cases s1 <;> cases s2 <;> first | rfl | exact absurd rfl hs
            subst hs12
            let p := if r1.val < r2.val then r1 else r2
            let r := if r1.val < r2.val then r2 else r1
            have hpr_lt : p.val < r.val := by
              dsimp [p, r]; have : r1.val ≠ r2.val := fun h => hne_r (Fin.ext h)
              by_cases h : r1.val < r2.val <;> simp [h] <;> omega
            have hup : embed x (g.repCoord p) = .atom o s1 := by
              dsimp [p]; by_cases h : r1.val < r2.val <;> simp [h, embed, hx1, hx2, embedAtom]
            have hur : embed x (g.repCoord r) = .atom o s1 := by
              dsimp [r]; by_cases h : r1.val < r2.val <;> simp [h, embed, hx1, hx2, embedAtom]
            by_cases hna : r.val - p.val ≠ 1 ∧ r.val - p.val ≠ g.blocks - 1
            · have hmem : (p, r) ∈ nonAdjPairs g.blocks := (mem_nonAdjPairs_iff p r).mpr ⟨hpr_lt, hna.1, hna.2⟩
              have hne_pr1 : cycShift hbpos r 1 ≠ p := fun h => by
                have := congrArg Fin.val h; simp only [cycShift] at this
                by_cases hr1 : r.val + 1 < g.blocks
                · rw [Nat.mod_eq_of_lt hr1] at this; omega
                · rw [show r.val + 1 = g.blocks by omega, Nat.mod_self] at this
                  exact hna.2 (by omega)
              have hne_pur1 : Mk.invP (embed x (g.repCoord (cycShift hbpos r 1))) ≠ .atom o s1 := by
                intro heq; rw [← hup] at heq; exact hno_opp p _ hne_pr1.symm heq.symm
              have hc_eq : bGe3CSem g x (p, r) = embed x (g.repCoord (cycShift hbpos p 1)) := by
                unfold bGe3CSem; rw [hup, hur, Mk.join_self,
                  Mk.meet_ne_atoms _ (.atom o s1) (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf_all _))) trivial hne_pur1,
                  Mk.join_bot_right]
              exact bGe3_kill_of_le_nf _ _ (by rw [← hc_eq]; exact bGe3VSem_le_C g x (p, r) hmem) (Or.inr (hnf_all _))
            · have hadj_i : ∃ i : Fin g.blocks,
                  embed x (g.repCoord (cycShift hbpos i 1)) = .atom o s1 ∧
                  embed x (g.repCoord (cycShift hbpos i 2)) = .atom o s1 := by
                by_cases h1 : r.val - p.val = 1
                · refine ⟨cycShift hbpos p (g.blocks - 1), by rw [bGe3_cyc_pred_succ]; exact hup, ?_⟩
                  rw [bGe3_cyc_add, show g.blocks - 1 + 2 = g.blocks + 1 by omega]
                  have heqr : cycShift hbpos p (g.blocks + 1) = r := Fin.ext (by
                    simp only [cycShift]; rw [show p.val + (g.blocks + 1) = (p.val + 1) + g.blocks by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega)
                  rw [heqr]; exact hur
                · have h2 : r.val - p.val = g.blocks - 1 := by
                    by_cases h2' : r.val - p.val = g.blocks - 1; exact h2'; exact absurd ⟨h1, h2'⟩ hna
                  refine ⟨cycShift hbpos r (g.blocks - 1), by rw [bGe3_cyc_pred_succ]; exact hur, ?_⟩
                  rw [bGe3_cyc_add, show g.blocks - 1 + 2 = g.blocks + 1 by omega]
                  have heqp : cycShift hbpos r (g.blocks + 1) = p := Fin.ext (by
                    simp only [cycShift]; rw [show r.val + (g.blocks + 1) = 2 * g.blocks by omega, Nat.mul_mod_left]; omega)
                  rw [heqp]; exact hup
              obtain ⟨i, hu1, hu2⟩ := hadj_i
              have hne_i1 : i ≠ cycShift hbpos i 1 := fun h => by
                have := congrArg Fin.val h; simp only [cycShift] at this
                by_cases hc : i.val + 1 < g.blocks
                · rw [Nat.mod_eq_of_lt hc] at this; omega
                · rw [show i.val + 1 = g.blocks by omega, Nat.mod_self] at this; omega
              have hne_pui : Mk.invP (embed x (g.repCoord i)) ≠ .atom o s1 := by
                intro heq; rw [← hu1] at heq; exact hno_opp _ i hne_i1.symm heq.symm
              have hFi : bGe3FSem g x i = embed x (g.repCoord i) := by
                unfold bGe3FSem; rw [hbv_eq, hu1, hu2, Mk.join_self,
                  Mk.meet_ne_atoms _ (.atom o s1) (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf_all i))) trivial hne_pui,
                  Mk.join_bot_right]
              have hne_ui_pc : Mk.invP (.atom o s1) ≠ embed x (g.repCoord i) := by
                intro heq; rw [← hu1] at heq; exact hno_opp i _ hne_i1 heq.symm
              have hSi : bGe3SSem g x i = .bot := by
                unfold bGe3SSem; rw [hbv_eq, hu1, hFi]
                exact Mk.meet_ne_atoms _ _ trivial (Mk.isCarrierAtom_of_nonFixed (hnf_all i)) hne_ui_pc
              have hHi1 : Mk.le (bGe3HSem g x (cycShift hbpos i 1)) (Mk.invP (embed x (g.repCoord (cycShift hbpos (cycShift hbpos i 1) 1)))) := by
                unfold bGe3HSem; rw [bGe3_cyc_succ_pred hbpos i, hSi, Mk.invP, Mk.join_bot_left]; exact hS_le _
              exact bGe3_kill_of_le_nf _ _ (Mk.le_trans (bGe3VSem_le_H g x _) hHi1) (Or.inr (Mk.isNonFixed_invP (hnf_all _)))
        · have ⟨r0_m, hr0m⟩ : ∃ r0_m : Fin g.blocks, x (g.repCoord r0_m) = none := by
            rcases all_true_or_false (fun r : Fin g.blocks => !(x (g.repCoord r)).isNone) (List.finRange g.blocks) with ha | ⟨r0_m, _, hr0m⟩
            · exact absurd (List.all_eq_true.mpr ha) hall_ne
            · exact ⟨r0_m, Option.isNone_iff_eq_none.mp (by cases h : (x (g.repCoord r0_m)).isNone <;> simp_all)⟩
          exact bGe3Sem_missing_kill g hb x hbv_eq r1 (by rw [hx1]; intro hc; cases hc) r0_m hr0m
      · obtain ⟨r0_m, hr0m⟩ := hmiss
        exact bGe3Sem_missing_kill g hb x hbv_eq r_occ hrocc r0_m hr0m
      · exfalso; apply hns; apply (sameCell_iff_normVal g x).mpr
        refine ⟨(fun v hv => by rw [g.inB_false_of_hLen_zero hh v] at hv; cases hv),
                fun r => (hall_ok r).1,
                (fun r => by cases h : x (g.repCoord r) with | none => exact absurd h (hall_occ r) | some _ => simp [embed, h, embedAtom, Mk.isNonFixed]),
                fun r1 r2 hne o1 s1 o2 s2 h1 h2 => by
                  cases hx1 : x (g.repCoord r1) with
                  | none => simp [embed, hx1, embedAtom] at h1
                  | some ob1 =>
                      cases hx2 : x (g.repCoord r2) with
                      | none => simp [embed, hx2, embedAtom] at h2
                      | some ob2 =>
                          simp [embed, hx1, hx2, embedAtom] at h1 h2
                          exact hdiff r1 r2 hne o1 s1 o2 s2 (by rw [hx1]; exact congrArg some (Prod.ext h1.1 h1.2))
                            (by rw [hx2]; exact congrArg some (Prod.ext h2.1 h2.2))⟩

/-- **Theorem I Upper Bound (`b ≥ 3, h = 0`)**:
    Explicit unrestricted DAG of exact size `2b^2 + n - b` via cyclic `F_i, S_i, H_i`,
    nonadjacent `C_{p,r}`, and `G = V ∧ P V`. -/
theorem theorem_I_upper_even_b_ge3 {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (hh : g.hLen = 0) :
    ∃ d : Dag n, IsExactGuardDag g d ∧ d.size = 2 * g.blocks * g.blocks + n - g.blocks := by
  have hbpos := g.hblocks_pos
  -- Step 1: `Z_0, ..., Z_{b-1}` in `m - b` gates.
  obtain ⟨⟨sZ, hsZ, hsZl⟩, hwfZ, hlenZ, hwfZr, _, hevZ⟩ := pushAllBlockConjs_spec g false [] wfWList_nil
  let resZ := pushAllBlockConjs g false []
  let getZ (i : Fin g.blocks) : WRef n := resZ.2[i.val]'(by rw [hlenZ]; exact i.isLt)
  have hgetZ_wf : ∀ i : Fin g.blocks, (getZ i).wf resZ.1.length := fun i => hwfZr _ (List.getElem_mem _)
  -- Step 2: `F_i = Z_i ∨ (P Z_i ∧ (u_{i+1} ∨ u_{i+2}))` (`3` gates per block = `3b`).
  let stepF (acc : List (WGate n)) (i : Fin g.blocks) : List (WGate n) × WRef n :=
    let zi := getZ i
    let u1 : WRef n := (.inl (g.repCoord (cycShift hbpos i 1)), false)
    let u2 : WRef n := (.inl (g.repCoord (cycShift hbpos i 2)), false)
    let gs1 := acc ++ [⟨true, u1, u2⟩]
    let gs2 := gs1 ++ [⟨false, zi.flip, (.inr acc.length, false)⟩]
    let gs3 := gs2 ++ [⟨true, zi, (.inr gs1.length, false)⟩]
    (gs3, (.inr gs2.length, false))
  have hstepF : ∀ acc i, wfWList acc → resZ.1.length ≤ acc.length →
      (∃ suf, (stepF acc i).1 = acc ++ suf ∧ suf.length = 3) ∧
      wfWList (stepF acc i).1 ∧ (stepF acc i).2.wf (stepF acc i).1.length := by
    intro acc i hwf hle
    have hzw := WRef.wf_mono hle (hgetZ_wf i)
    let gF1 : WGate n := ⟨true, (.inl (g.repCoord (cycShift hbpos i 1)), false), (.inl (g.repCoord (cycShift hbpos i 2)), false)⟩
    let gs1 := acc ++ [gF1]
    let gF2 : WGate n := ⟨false, (getZ i).flip, (.inr acc.length, false)⟩
    let gs2 := gs1 ++ [gF2]
    let gF3 : WGate n := ⟨true, getZ i, (.inr gs1.length, false)⟩
    let gs3 := gs2 ++ [gF3]
    have h1 : wfWList gs1 := wfWList_snoc (gt := gF1) hwf trivial trivial
    have h2 : wfWList gs2 := wfWList_snoc (gt := gF2) h1 (WRef.flip_wf (WRef.wf_mono (by simp [gs1]) hzw)) (by simp [gF2, WRef.wf, gs1])
    have h3 : wfWList gs3 := wfWList_snoc (gt := gF3) h2 (WRef.wf_mono (by simp [gs2, gs1]) hzw) (by simp [gF3, WRef.wf, gs2])
    exact ⟨⟨[gF1, gF2, gF3], by simp [stepF, gs1, gF1, gF2, gF3, List.append_assoc], rfl⟩, h3, by simp [stepF, WRef.wf]⟩
  -- Build `F_0..F_{b-1}`, `S_0..S_{b-1}`, `H_0..H_{b-1}`, `C_{p,r}` cleanly!
  let pushFList : (l : List (Fin g.blocks)) → List (WGate n) → List (WGate n) × List (WRef n) :=
    fun l acc => pushEach stepF acc l
  have hF_spec : ∀ (l : List (Fin g.blocks)) (acc : List (WGate n)),
      wfWList acc → resZ.1.length ≤ acc.length →
      (∀ (x : Fin n → Mk k) (i : Fin g.blocks), evalWRef x acc (getZ i) = evalWRef x resZ.1 (getZ i)) →
      let res := pushEach stepF acc l
      (∃ suf, res.1 = acc ++ suf ∧ suf.length = 3 * l.length) ∧
      wfWList res.1 ∧ res.2.length = l.length ∧
      (∀ r ∈ res.2, r.wf res.1.length) ∧
      ∀ (x : Word k n) (idx : Nat) (h1 : idx < res.2.length) (h2 : idx < l.length),
        let i := l[idx]'h2
        evalWRef (embed x) res.1 (res.2[idx]'h1) =
          Mk.join (blockVal g x i)
            (Mk.meet (Mk.invP (blockVal g x i))
              (Mk.join (embed x (g.repCoord (cycShift hbpos i 1))) (embed x (g.repCoord (cycShift hbpos i 2))))) := by
    intro l; induction l with
    | nil => intro acc hwf _ _; exact ⟨⟨[], by simp [pushEach]⟩, hwf, rfl, (fun _ h => by cases h), fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
    | cons i is ih =>
        intro acc hwf hle hev_acc
        obtain ⟨⟨s1, hs1, hs1l⟩, hwf1, hr1w⟩ := hstepF acc i hwf hle
        have hle1 : resZ.1.length ≤ (stepF acc i).1.length := by rw [hs1, List.length_append]; omega
        have hev1 : ∀ (x : Fin n → Mk k) (r : Fin g.blocks), evalWRef x (stepF acc i).1 (getZ r) = evalWRef x resZ.1 (getZ r) := fun x r => by
          rw [hs1, evalWRef_append_left x acc s1 (WRef.wf_mono hle (hgetZ_wf r))]; exact hev_acc x r
        obtain ⟨⟨s2, hs2, hs2l⟩, hwf2, hlen2, hwf2r, hev2⟩ := ih (stepF acc i).1 hwf1 hle1 hev1
        refine ⟨⟨s1 ++ s2, by simp only [pushEach]; rw [hs2, hs1, List.append_assoc], by simp [hs1l, hs2l]; omega⟩,
                hwf2, by simp [pushEach, hlen2], ?_, ?_⟩
        · intro r hr; simp only [pushEach, List.mem_cons] at hr
          rcases hr with rfl | hm
          · have hlen_le : (stepF acc i).1.length ≤ (pushEach stepF (stepF acc i).1 is).1.length := by
              rw [hs2, @List.length_append _ (stepF acc i).1 s2]; exact Nat.le_add_right _ _
            exact WRef.wf_mono hlen_le hr1w
          · exact hwf2r r hm
        · intro x idx h1 h2; cases idx with
          | zero =>
              simp only [pushEach, List.getElem_cons_zero]
              rw [hs2, evalWRef_append_left _ (stepF acc i).1 s2 hr1w]
              dsimp only [stepF]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
              have hzw := WRef.wf_mono hle (hgetZ_wf i)
              let gF1 : WGate n := ⟨true, (.inl (g.repCoord (cycShift hbpos i 1)), false), (.inl (g.repCoord (cycShift hbpos i 2)), false)⟩
              let gs1 := acc ++ [gF1]
              let gF2 : WGate n := ⟨false, (getZ i).flip, (.inr acc.length, false)⟩
              let gs2 := gs1 ++ [gF2]
              let gF3 : WGate n := ⟨true, getZ i, (.inr gs1.length, false)⟩
              rw [evalWList_snoc_last (embed x) gs2 gF3 (WRef.wf_mono (by simp [gs2, gs1]) hzw) (by simp [gF3, WRef.wf, gs2])]
              simp only [gF3, ite_true]
              have hza : evalWRef (embed x) acc (getZ i) = blockVal g x i := by
                rw [hev_acc]; simpa [getZ, Mk.invPBool] using hevZ x i (by rw [hlenZ]; exact i.isLt)
              have hza1 : evalWRef (embed x) gs1 (getZ i) = blockVal g x i := by
                rw [evalWRef_append_left _ acc _ hzw, hza]
              have hza2 : evalWRef (embed x) gs2 (getZ i) = blockVal g x i := by
                rw [evalWRef_append_left _ gs1 _ (WRef.wf_mono (by simp [gs1]) hzw), hza1]
              rw [hza2]
              have hmid : evalWRef (embed x) gs2 (.inr gs1.length, false) =
                  Mk.meet (Mk.invP (blockVal g x i))
                    (Mk.join (embed x (g.repCoord (cycShift hbpos i 1))) (embed x (g.repCoord (cycShift hbpos i 2)))) := by
                simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
                rw [evalWList_snoc_last (embed x) gs1 gF2 (WRef.flip_wf (WRef.wf_mono (by simp [gs1]) hzw)) (by simp [gF2, WRef.wf, gs1])]
                simp only [gF2, Bool.false_eq_true, ite_false, evalWRef_flip, hza1]
                simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
                rw [evalWList_snoc_last (embed x) acc gF1 trivial trivial]; rfl
              rw [hmid]
          | succ idx => exact hev2 x idx (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
  obtain ⟨⟨sF, hsF, hsFl⟩, hwfF, hlenF, hwfFr, hevF⟩ :=
    hF_spec (List.finRange g.blocks) resZ.1 hwfZ (Nat.le_refl _) (fun _ _ => rfl)
  let resF := pushEach stepF resZ.1 (List.finRange g.blocks)
  let getF (i : Fin g.blocks) : WRef n := resF.2[i.val]'(by rw [hlenF, List.length_finRange]; exact i.isLt)
  have hgetF_wf : ∀ i : Fin g.blocks, (getF i).wf resF.1.length := fun i => hwfFr _ (List.getElem_mem _)
  -- Step 3: `S_i = P Z_{i+1} ∧ F_i` (`1` gate per block = `b`).
  let stepS (acc : List (WGate n)) (i : Fin g.blocks) : List (WGate n) × WRef n :=
    (acc ++ [⟨false, (getZ (cycShift hbpos i 1)).flip, getF i⟩], (.inr acc.length, false))
  have hle_ZF : resZ.1.length ≤ resF.1.length := by dsimp only [resF]; rw [hsF, List.length_append]; exact Nat.le_add_right _ _
  have hS_spec : ∀ (l : List (Fin g.blocks)) (acc : List (WGate n)),
      wfWList acc → resF.1.length ≤ acc.length →
      (∀ (x : Fin n → Mk k) (i : Fin g.blocks), evalWRef x acc (getZ i) = evalWRef x resZ.1 (getZ i)) →
      (∀ (x : Fin n → Mk k) (i : Fin g.blocks), evalWRef x acc (getF i) = evalWRef x resF.1 (getF i)) →
      let res := pushEach stepS acc l
      (∃ suf, res.1 = acc ++ suf ∧ suf.length = l.length) ∧
      wfWList res.1 ∧ res.2.length = l.length ∧
      (∀ r ∈ res.2, r.wf res.1.length) ∧
      ∀ (x : Word k n) (idx : Nat) (h1 : idx < res.2.length) (h2 : idx < l.length),
        let i := l[idx]'h2
        evalWRef (embed x) res.1 (res.2[idx]'h1) =
          Mk.meet (Mk.invP (blockVal g x (cycShift hbpos i 1))) (evalWRef (embed x) resF.1 (getF i)) := by
    intro l; induction l with
    | nil => intro acc hwf _ _ _; exact ⟨⟨[], by simp [pushEach]⟩, hwf, rfl, (fun _ h => by cases h), fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
    | cons i is ih =>
        intro acc hwf hle hz_acc hf_acc
        have hzw := WRef.flip_wf (WRef.wf_mono (Nat.le_trans hle_ZF hle) (hgetZ_wf (cycShift hbpos i 1)))
        have hfw := WRef.wf_mono hle (hgetF_wf i)
        have hwf1 : wfWList (stepS acc i).1 := wfWList_snoc hwf hzw hfw
        have hle1 : resF.1.length ≤ (stepS acc i).1.length := by simp [stepS]; omega
        obtain ⟨⟨s2, hs2, hs2l⟩, hwf2, hlen2, hwf2r, hev2⟩ := ih (stepS acc i).1 hwf1 hle1
          (fun x r => by dsimp only [stepS]; rw [evalWRef_append_left _ acc _ (WRef.wf_mono (Nat.le_trans hle_ZF hle) (hgetZ_wf r))]; exact hz_acc x r)
          (fun x r => by dsimp only [stepS]; rw [evalWRef_append_left _ acc _ (WRef.wf_mono hle (hgetF_wf r))]; exact hf_acc x r)
        refine ⟨⟨⟨false, (getZ (cycShift hbpos i 1)).flip, getF i⟩ :: s2,
          by simp only [pushEach, stepS]; rw [hs2, List.append_assoc]; rfl, by simp [hs2l]⟩,
          hwf2, by simp [pushEach, hlen2], ?_, ?_⟩
        · intro r hr; simp only [pushEach, List.mem_cons] at hr
          rcases hr with rfl | hm
          · have hlen_le : (stepS acc i).1.length ≤ (pushEach stepS (stepS acc i).1 is).1.length := by
              rw [hs2, @List.length_append _ (stepS acc i).1 s2]; exact Nat.le_add_right _ _
            exact WRef.wf_mono hlen_le (by simp [stepS, WRef.wf])
          · exact hwf2r r hm
        · intro x idx h1 h2; cases idx with
          | zero =>
              simp only [pushEach, List.getElem_cons_zero]
              rw [hs2, evalWRef_append_left _ (stepS acc i).1 s2 (by simp [stepS, WRef.wf])]
              dsimp only [stepS]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
              rw [evalWList_snoc_last (embed x) acc ⟨false, (getZ (cycShift hbpos i 1)).flip, getF i⟩ hzw hfw]; simp only [Bool.false_eq_true, ite_false, evalWRef_flip, hz_acc, hf_acc]
              have hze : evalWRef (embed x) resZ.1 (getZ (cycShift hbpos i 1)) = blockVal g x (cycShift hbpos i 1) := by
                simpa [getZ, Mk.invPBool] using hevZ x (cycShift hbpos i 1) (by rw [hlenZ]; exact (cycShift hbpos i 1).isLt)
              rw [hze]; rfl
          | succ idx => exact hev2 x idx (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
  obtain ⟨⟨sS, hsS, hsSl⟩, hwfS, hlenS, hwfSr, hevS⟩ :=
    hS_spec (List.finRange g.blocks) resF.1 hwfF (Nat.le_refl _)
      (fun x r => by dsimp only [resF]; rw [hsF, evalWRef_append_left _ resZ.1 sF (hgetZ_wf r)])
      (fun _ _ => rfl)
  let resS := pushEach stepS resF.1 (List.finRange g.blocks)
  let getS (i : Fin g.blocks) : WRef n := resS.2[i.val]'(by rw [hlenS, List.length_finRange]; exact i.isLt)
  have hgetS_wf : ∀ i : Fin g.blocks, (getS i).wf resS.1.length := fun i => hwfSr _ (List.getElem_mem _)
  -- Step 4: `H_i = P S_{i-1} ∨ S_i` (`1` gate per block = `b`).
  let stepH (acc : List (WGate n)) (i : Fin g.blocks) : List (WGate n) × WRef n :=
    (acc ++ [⟨true, (getS (cycShift hbpos i (g.blocks - 1))).flip, getS i⟩], (.inr acc.length, false))
  have hH_spec : ∀ (l : List (Fin g.blocks)) (acc : List (WGate n)),
      wfWList acc → resS.1.length ≤ acc.length →
      (∀ (x : Fin n → Mk k) (i : Fin g.blocks), evalWRef x acc (getS i) = evalWRef x resS.1 (getS i)) →
      let res := pushEach stepH acc l
      (∃ suf, res.1 = acc ++ suf ∧ suf.length = l.length) ∧
      wfWList res.1 ∧ res.2.length = l.length ∧
      (∀ r ∈ res.2, r.wf res.1.length) ∧
      ∀ (x : Word k n) (idx : Nat) (h1 : idx < res.2.length) (h2 : idx < l.length),
        let i := l[idx]'h2
        evalWRef (embed x) res.1 (res.2[idx]'h1) =
          Mk.join (Mk.invP (evalWRef (embed x) resS.1 (getS (cycShift hbpos i (g.blocks - 1)))))
                  (evalWRef (embed x) resS.1 (getS i)) := by
    intro l; induction l with
    | nil => intro acc hwf _ _; exact ⟨⟨[], by simp [pushEach]⟩, hwf, rfl, (fun _ h => by cases h), fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
    | cons i is ih =>
        intro acc hwf hle hs_acc
        have hs1w := WRef.flip_wf (WRef.wf_mono hle (hgetS_wf (cycShift hbpos i (g.blocks - 1))))
        have hs2w := WRef.wf_mono hle (hgetS_wf i)
        have hwf1 : wfWList (stepH acc i).1 := wfWList_snoc hwf hs1w hs2w
        have hle1 : resS.1.length ≤ (stepH acc i).1.length := by simp [stepH]; omega
        obtain ⟨⟨s2, hs2, hs2l⟩, hwf2, hlen2, hwf2r, hev2⟩ := ih (stepH acc i).1 hwf1 hle1
          (fun x r => by dsimp only [stepH]; rw [evalWRef_append_left _ acc _ (WRef.wf_mono hle (hgetS_wf r))]; exact hs_acc x r)
        refine ⟨⟨⟨true, (getS (cycShift hbpos i (g.blocks - 1))).flip, getS i⟩ :: s2,
          by simp only [pushEach, stepH]; rw [hs2, List.append_assoc]; rfl, by simp [hs2l]⟩,
          hwf2, by simp [pushEach, hlen2], ?_, ?_⟩
        · intro r hr; simp only [pushEach, List.mem_cons] at hr
          rcases hr with rfl | hm
          · have hlen_le : (stepH acc i).1.length ≤ (pushEach stepH (stepH acc i).1 is).1.length := by
              rw [hs2, @List.length_append _ (stepH acc i).1 s2]; exact Nat.le_add_right _ _
            exact WRef.wf_mono hlen_le (by simp [stepH, WRef.wf])
          · exact hwf2r r hm
        · intro x idx h1 h2; cases idx with
          | zero =>
              simp only [pushEach, List.getElem_cons_zero]
              rw [hs2, evalWRef_append_left _ (stepH acc i).1 s2 (by simp [stepH, WRef.wf])]
              dsimp only [stepH]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
              rw [evalWList_snoc_last (embed x) acc ⟨true, (getS (cycShift hbpos i (g.blocks - 1))).flip, getS i⟩ hs1w hs2w]
              simp only [ite_true, evalWRef_flip, hs_acc]
              rfl
          | succ idx => exact hev2 x idx (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
  obtain ⟨⟨sH, hsH, hsHl⟩, hwfH, hlenH, hwfHr, hevH⟩ :=
    hH_spec (List.finRange g.blocks) resS.1 hwfS (Nat.le_refl _) (fun _ _ => rfl)
  let resH := pushEach stepH resS.1 (List.finRange g.blocks)
  -- Step 5: nonadjacent factors `C_{p,r} = u_{p+1} ∨ (P u_{r+1} ∧ (u_p ∨ u_r))` (`3` gates each).
  let stepC (acc : List (WGate n)) (q : Fin g.blocks × Fin g.blocks) : List (WGate n) × WRef n :=
    let up : WRef n := (.inl (g.repCoord q.1), false)
    let ur : WRef n := (.inl (g.repCoord q.2), false)
    let up1 : WRef n := (.inl (g.repCoord (cycShift hbpos q.1 1)), false)
    let pur1 : WRef n := (.inl (g.repCoord (cycShift hbpos q.2 1)), true)
    let gs1 := acc ++ [⟨true, up, ur⟩]
    let gs2 := gs1 ++ [⟨false, pur1, (.inr acc.length, false)⟩]
    let gs3 := gs2 ++ [⟨true, up1, (.inr gs1.length, false)⟩]
    (gs3, (.inr gs2.length, false))
  obtain ⟨⟨sC, hsC, hsCl⟩, hwfC, hlenC, hwfCr, hevC⟩ :=
    pushEach_spec stepC (fun _ => 3)
      (fun acc q h =>
        let gC1 : WGate n := ⟨true, (.inl (g.repCoord q.1), false), (.inl (g.repCoord q.2), false)⟩
        let gs1 := acc ++ [gC1]
        let gC2 : WGate n := ⟨false, (.inl (g.repCoord (cycShift hbpos q.2 1)), true), (.inr acc.length, false)⟩
        let gs2 := gs1 ++ [gC2]
        let gC3 : WGate n := ⟨true, (.inl (g.repCoord (cycShift hbpos q.1 1)), false), (.inr gs1.length, false)⟩
        let h1 : wfWList gs1 := wfWList_snoc (gt := gC1) h trivial trivial
        let h2 : wfWList gs2 := wfWList_snoc (gt := gC2) h1 trivial (by simp [gC2, WRef.wf, gs1])
        let h3 : wfWList (gs2 ++ [gC3]) := wfWList_snoc (gt := gC3) h2 trivial (by simp [gC3, WRef.wf, gs2])
        ⟨⟨[gC1, gC2, gC3], by simp [stepC, gs1, gC1, gC2, gC3, List.append_assoc], rfl⟩, h3, by simp [stepC, WRef.wf]⟩)
      (nonAdjPairs g.blocks) resH.1 hwfH
  let resC := pushEach stepC resH.1 (nonAdjPairs g.blocks)
  -- Step 6: `V = pushMeetW` of `H_0` with `(H_1..H_{b-1}) ++ C_refs`, then `G = V ∧ P V`.
  cases hhlist : resH.2 with
  | nil => exfalso; rw [hhlist, List.length_nil, List.length_finRange] at hlenH; omega
  | cons h0 hTail =>
      have hht_len : hTail.length = g.blocks - 1 := by
        have := congrArg List.length hhlist; rw [hlenH, List.length_finRange] at this; simp at this; omega
      have hle_HC : resH.1.length ≤ resC.1.length := by dsimp only [resC]; rw [hsC, List.length_append]; exact Nat.le_add_right _ _
      have hh0w : h0.wf resC.1.length := WRef.wf_mono hle_HC (hwfHr h0 (by rw [hhlist]; exact List.Mem.head _))
      have htlw : ∀ r ∈ hTail ++ resC.2, r.wf resC.1.length := fun r hr => by
        rcases List.mem_append.mp hr with h1 | h2
        · exact WRef.wf_mono hle_HC (hwfHr r (by rw [hhlist]; exact List.Mem.tail _ h1))
        · exact hwfCr r h2
      obtain ⟨⟨sV, hsV, hsVl⟩, hwfV, hVw, _, hevV⟩ := pushMeetW_spec (hTail ++ resC.2) resC.1 h0 hwfC hh0w htlw
      let resV := pushMeetW resC.1 h0 (hTail ++ resC.2)
      let gsFinal := resV.1 ++ [⟨false, resV.2, resV.2.flip⟩]
      have hwfFinal : wfWList gsFinal := wfWList_snoc hwfV hVw (WRef.flip_wf hVw)
      let outFinalV : WRef n := (.inr resV.1.length, false)
      have houtFinalV : outFinalV.wf gsFinal.length := by simp [outFinalV, WRef.wf, gsFinal]
      let dFinal : Dag n := compileDag gsFinal hwfFinal outFinalV houtFinalV
      refine ⟨dFinal, ?_, ?_⟩
      · -- Semantic evaluation of `F_i, S_i, H_i, C_{p,r}, V, G` via `bGe3Sem_is_exact_guard`!
        have hF_ev : ∀ x i, evalWRef (embed x) resF.1 (getF i) = bGe3FSem g x i := fun x i => by
          have h := hevF x i.val (by rw [hlenF, List.length_finRange]; exact i.isLt) (by simp [i.isLt])
          simpa [getF, bGe3FSem] using h
        have hS_ev : ∀ x i, evalWRef (embed x) resS.1 (getS i) = bGe3SSem g x i := fun x i => by
          have h := hevS x i.val (by rw [hlenS, List.length_finRange]; exact i.isLt) (by simp [i.isLt])
          simpa [getS, bGe3SSem, hF_ev] using h
        have hH_ev : ∀ (x : Word k n) (i : Fin g.blocks) (hi : i.val < resH.2.length),
            evalWRef (embed x) resC.1 (resH.2[i.val]'hi) = bGe3HSem g x i := fun x i hi => by
          rw [show resC.1 = resH.1 ++ sC from hsC, evalWRef_append_left _ resH.1 sC (hwfHr _ (List.getElem_mem hi))]
          have h := hevH x i.val hi (by simp [i.isLt])
          simpa [bGe3HSem, hS_ev] using h
        have hV_ev : ∀ x : Word k n, evalWRef (embed x) resV.1 resV.2 = bGe3VSem g x := by
          intro x; unfold bGe3VSem; rw [hevV k (embed x), List.map_append]
          have h0_eq : evalWRef (embed x) resC.1 h0 = bGe3HSem g x ⟨0, hbpos⟩ := by
            have h := hH_ev x ⟨0, hbpos⟩ (by rw [hhlist]; simp); simpa [hhlist] using h
          have ht_eq : hTail.map (evalWRef (embed x) resC.1) = ((List.finRange g.blocks).drop 1).map (bGe3HSem g x) := by
            have hlen : (hTail.map (evalWRef (embed x) resC.1)).length = (((List.finRange g.blocks).drop 1).map (bGe3HSem g x)).length := by
              simp [hht_len]
            refine List.ext_getElem hlen fun j hj1 hj2 => ?_
            simp only [List.getElem_map, List.getElem_drop, List.getElem_finRange]
            have h := hH_ev x ⟨1 + j, by simp at hj2; omega⟩ (by rw [hhlist]; simp [hht_len]; simp at hj2; omega)
            simpa [hhlist, Nat.add_comm 1 j] using h
          have hc_eq : resC.2.map (evalWRef (embed x) resC.1) = (nonAdjPairs g.blocks).map (bGe3CSem g x) := by
            have hlen : (resC.2.map (evalWRef (embed x) resC.1)).length = ((nonAdjPairs g.blocks).map (bGe3CSem g x)).length := by
              simp [resC, hlenC]
            refine List.ext_getElem hlen fun j hj1 hj2 => ?_
            simp only [List.getElem_map]
            exact hevC k (embed x) (bGe3CSem g x)
              (fun acc q _ => by
                dsimp only [stepC]; unfold bGe3CSem; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
                let gC1 : WGate n := ⟨true, (.inl (g.repCoord q.1), false), (.inl (g.repCoord q.2), false)⟩
                let gs1 := acc ++ [gC1]
                let gC2 : WGate n := ⟨false, (.inl (g.repCoord (cycShift hbpos q.2 1)), true), (.inr acc.length, false)⟩
                let gs2 := gs1 ++ [gC2]
                let gC3 : WGate n := ⟨true, (.inl (g.repCoord (cycShift hbpos q.1 1)), false), (.inr gs1.length, false)⟩
                rw [evalWList_snoc_last (embed x) gs2 gC3 trivial (by simp [gC3, WRef.wf, gs2])]
                simp only [gC3, ite_true, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
                rw [evalWList_snoc_last (embed x) gs1 gC2 trivial (by simp [gC2, WRef.wf, gs1])]
                simp only [gC2, Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool, ite_true]
                rw [evalWList_snoc_last (embed x) acc gC1 trivial trivial]; rfl)
              j (by simpa using hj1) (by simpa using hj2)
          rw [h0_eq, ht_eq, hc_eq]
        have hG_ev : ∀ x : Word k n, evalDag (embed x) dFinal = Mk.meet (bGe3VSem g x) (Mk.invP (bGe3VSem g x)) := by
          intro x; dsimp only [dFinal]; rw [eval_compileDag]
          simp only [outFinalV, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
          rw [evalWList_snoc_last (embed x) resV.1 ⟨false, resV.2, resV.2.flip⟩ hVw (WRef.flip_wf hVw)]
          simp only [Bool.false_eq_true, ite_false, evalWRef_flip, hV_ev]
        exact bGe3Sem_is_exact_guard g hb hh dFinal hG_ev
      · -- Gate count: `(m - b) + 3b + b + b + 3*L + (b - 1 + L) + 1 = m + 5b + 4L = 2b^2 + n - b`!
        have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
        have hna := nonAdjPairs_length_mul_two g.blocks hb
        have hmul : g.blocks * (g.blocks - 3) + 3 * g.blocks = g.blocks * g.blocks := by
          calc g.blocks * (g.blocks - 3) + 3 * g.blocks = g.blocks * (g.blocks - 3) + g.blocks * 3 := by rw [Nat.mul_comm 3 g.blocks]
            _ = g.blocks * ((g.blocks - 3) + 3) := (Nat.mul_add _ _ _).symm
            _ = g.blocks * g.blocks := by rw [Nat.sub_add_cancel hb]
        have h2b : 2 * g.blocks * g.blocks = 2 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
        have hlZ : resZ.1.length = g.mLen - g.blocks := by dsimp only [resZ]; rw [hsZ]; simp [hsZl]
        have hlF : resF.1.length = resZ.1.length + 3 * g.blocks := by
          dsimp only [resF]; rw [hsF, List.length_append, hsFl, List.length_finRange]
        have hlS : resS.1.length = resF.1.length + g.blocks := by
          dsimp only [resS]; rw [hsS, List.length_append, hsSl, List.length_finRange]
        have hlH : resH.1.length = resS.1.length + g.blocks := by
          dsimp only [resH]; rw [hsH, List.length_append, hsHl, List.length_finRange]
        have hlC : resC.1.length = resH.1.length + 3 * (nonAdjPairs g.blocks).length := by
          dsimp only [resC]; rw [hsC, List.length_append, hsCl, sumNat_const]
        have hlV : resV.1.length = resC.1.length + (g.blocks - 1 + (nonAdjPairs g.blocks).length) := by
          dsimp only [resV]; rw [hsV, List.length_append, hsVl, List.length_append, hht_len, hlenC]
        change gsFinal.length = _
        dsimp only [gsFinal]; rw [List.length_append, List.length_cons, List.length_nil]
        omega

/-! ### 5. Complete Exact Theorem I (`theorem_I_exact_unrestricted`) -/

/-- **Theorem I (Exact Unrestricted Straight-Line DAG Complexity)**:
    For every ambient rank `k ≥ b ≥ 1` and every cell `g : Cell k n`, there exists an
    exact-guard DAG of size `exactUnrestrictedDagSize g`, and no exact-guard DAG has
    strictly smaller size. -/
theorem theorem_I_exact_unrestricted {k n : Nat} (g : Cell k n) :
    (∃ d : Dag n, IsExactGuardDag g d ∧ d.size = exactUnrestrictedDagSize g) ∧
    (∀ d : Dag n, IsExactGuardDag g d → exactUnrestrictedDagSize g ≤ d.size) := by
  refine ⟨?_, fun d hd => theorem_I_lower g d hd⟩
  unfold exactUnrestrictedDagSize
  by_cases hb1 : g.blocks = 1
  · simp only [hb1, ite_true]
    have ⟨h1, h2, h3⟩ := theorem_I_upper_b1 g hb1
    by_cases hh : g.hLen = 0
    · simp only [hh, ite_true]; exact h1 hh
    · simp only [hh, ite_false]
      by_cases hc1 : g.blockSize ⟨0, g.hblocks_pos⟩ = 1
      · simp only [hc1, ite_true]; exact h2 (by omega) hc1
      · simp only [hc1, ite_false]; exact h3 (by omega)
  · simp only [hb1, ite_false]
    have hb2 : 2 ≤ g.blocks := by have := g.hblocks_pos; omega
    by_cases hb2eq : g.blocks = 2
    · simp only [hb2eq, ite_true]
      obtain ⟨d, hd, hsz⟩ := theorem_I_upper_mixed g hb2
      rw [hb2eq] at hsz; exact ⟨d, hd, by omega⟩
    · simp only [hb2eq, ite_false]
      have hb3 : 3 ≤ g.blocks := by omega
      by_cases hh : g.hLen = 0
      · simp only [hh, ite_true]; exact theorem_I_upper_even_b_ge3 g hb3 hh
      · simp only [hh, ite_false]; exact theorem_I_upper_mixed g hb2

end OddFlatCircuitComplexity
