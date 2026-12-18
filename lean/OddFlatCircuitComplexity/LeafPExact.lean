/-
  OddFlatCircuitComplexity.LeafPExact — Complete exact classification of
  leaf-only-P (`Dag.IsLeafP`) guard DAG complexity across ALL cell signatures:
    - `exactLeafPDagSize`: complete closed-form exact `leaf-P` DAG complexity
      for every valid `Cell k n`;
    - Lemma A (`lemma_A_joint_signed_block_connectivity`): joint signed block
      connectivity `2 * c_r - 1 ≤ a_r + d_r` (`δ_r ≥ d_r - 1`, and
      `c_r = 1 → δ_r ≥ 2 * (d_r - 1)`);
    - Local `outdeg = 1` single-color taint engine (`local_top_fanout_one_taint`),
      Lemma B (`lemma_B_isolated_last_join`, `lemma_B_isolated_penultimate_join`),
      and third-from-last disjoint-pair exclusion (`exclude_third_last_isolated_disjoint_pair`);
    - Theorem C (`theorem_C_leafP_mixed_lower_pin`): exact `D_0 + 1` mixed lower
      bound for all `b ≥ 2, h ≥ 1` (arbitrary pinned-`e` wires `p : Nat`);
    - Theorem D (`theorem_D_leafP_even_b_ge3_lower_pin`): exact
      `D_0 + 3 - [m > b]` no-neutral lower bound for all `b ≥ 3, h = 0`;
    - Construction C1 (`buildC1Gates`, `theorem_C1_leafP_b_ge3_exact_upper`):
      unified `b ≥ 3` exact `leaf-P` construction with `IsTargetPruned` and
      surviving multiplicity `1` in EVERY signed cross bucket;
    - Construction C2 (`buildC2Gates`, `theorem_C2_leafP_b2_mixed_upper`) and
      Theorem E (`theorem_E_leafP_b2_mixed_lower_pin`): exact `2m + h + 7`
      complexity for `b = 2, h ≥ 1` (12 gates at `(2, 1, (1, 1))`, `IsTargetPruned`,
      all `2/2` cross buckets `= 1`);
    - Complete Theorem J assembly (`theorem_J_complete_exact_leafP`).

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice, zero set_option.
-/

import OddFlatCircuitComplexity.LeafPUpper

namespace OddFlatCircuitComplexity

/-! ### 1. Complete exact `leaf-P` complexity formula -/

/-- Complete exact constant-free `leaf-P` binary-gate DAG complexity
    `S_DAG^{leaf-P}(k, g)` for EVERY valid cell `g : Cell k n` (`k ≥ b ≥ 1`). -/
def exactLeafPDagSize {k n : Nat} (g : Cell k n) : Nat :=
  if g.blocks = 1 then exactLeafPB1Size g
  else if g.blocks = 2 then
    if g.hLen = 0 then exactLeafPB2H0Size g
    else 2 * g.mLen + g.hLen + 7
  else if g.hLen = 0 then
    2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) + 2 - (if g.blocks < g.mLen then 1 else 0)
  else
    2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) + g.hLen + 2

/-! ### 2. Lemma A: Joint signed block connectivity (`2 c_r - 1 ≤ a_r + d_r`) -/

/-- **Lemma A (Joint Signed Block Connectivity)**:
    In a target-pruned `IsLeafP` guard DAG (`Dag (n + p)`, arbitrary pinned-`e` wires `p`),
    whenever `b ≥ 2` or `c_r ≥ 2`, the joint signed block graph on `2 c_r` vertices
    `C_r × {+, -}` with `a_r` same-sign `M_aa` edges and `d_r` internal-join edges is
    connected, yielding `2 * c_r - 1 ≤ a_r + d_r`, hence:
      - `2 * c_r + d_r - 1 ≤ a_r + 2 * d_r` (`δ_r ≥ d_r - 1`),
      - `c_r = 1 → 2 * d_r ≤ a_r + 2 * d_r` (`δ_r ≥ 2 * (d_r - 1)`). -/
theorem lemma_A_joint_signed_block_connectivity {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hlp : d.IsLeafP) (r : Fin g.blocks)
    (hnondeg : 2 ≤ g.blocks ∨ 2 ≤ g.blockSize r) :
    2 * g.blockSize r - 1 ≤ aClsDag g d r + dIntDag g d r ∧
    2 * g.blockSize r + dIntDag g d r - 1 ≤ aClsDag g d r + 2 * dIntDag g d r ∧
    (g.blockSize r = 1 → 2 * dIntDag g d r ≤ aClsDag g d r + 2 * dIntDag g d r) := by
  let x0 := embed (padNeut p g.rep)
  let mkPos (j : Fin n) : Fin (2 * n) := ⟨2 * j.val, by omega⟩
  let mkNeg (j : Fin n) : Fin (2 * n) := ⟨2 * j.val + 1, by omega⟩
  let V : List (Fin (2 * n)) := (g.blockList r).flatMap (fun j => [mkPos j, mkNeg j])
  have hV_len : V.length = 2 * g.blockSize r := by
    have haux : ∀ l : List (Fin n), (l.flatMap (fun j => [mkPos j, mkNeg j])).length = 2 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a as ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
    exact haux (g.blockList r)
  have hV_nd : V.Nodup := by
    have haux : ∀ l : List (Fin n), l.Nodup → (l.flatMap (fun j => [mkPos j, mkNeg j])).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.Pairwise.nil
      | cons a as ih =>
          intro hnd
          rcases List.pairwise_cons.mp hnd with ⟨hna, hnas⟩
          simp only [List.flatMap_cons]
          refine List.pairwise_append.mpr ⟨?_, ih hnas, fun u hu v hv heq => ?_⟩
          · refine List.pairwise_cons.mpr ⟨fun v hv => ?_, List.pairwise_singleton _ _⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            subst hv
            intro he
            have hval := congrArg Fin.val he; dsimp only [mkPos, mkNeg] at hval; omega
          · subst heq
            rcases List.mem_flatMap.mp hv with ⟨b, hb, hvb⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hvb
            have hab : a = b := by
              rcases hu with rfl | rfl <;> rcases hvb with h | h <;>
                (have hv' := congrArg Fin.val h; dsimp only [mkPos, mkNeg] at hv'; exact Fin.ext (by omega))
            exact hna b hb hab
    exact haux (g.blockList r) (List.Pairwise.filter _ (List.nodup_finRange n))
  -- Collect `a_r^+`, `a_r^-`, and `d_r` edges on `Fin (2 * n)`.
  let isPosMaa (i : Fin d.size) : Bool :=
    isMaaGate x0 d i && decide (evalDagGate x0 d i.val i.isLt = .atom (g.blockOrbit r) false)
  let isNegMaa (i : Fin d.size) : Bool :=
    isMaaGate x0 d i && decide (evalDagGate x0 d i.val i.isLt = .atom (g.blockOrbit r) true)
  let isIntJ (i : Fin d.size) : Bool :=
    d.isJoin i && isDIntPair r.val
      (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
      (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i))
  let posEdges : List (Fin (2 * n) × Fin (2 * n)) :=
    ((List.finRange d.size).filter isPosMaa).map (fun i =>
      (mkPos (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)),
       mkPos (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i))))
  let negEdges : List (Fin (2 * n) × Fin (2 * n)) :=
    ((List.finRange d.size).filter isNegMaa).map (fun i =>
      (mkNeg (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)),
       mkNeg (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i))))
  let intEdges : List (Fin (2 * n) × Fin (2 * n)) :=
    ((List.finRange d.size).filter isIntJ).map (fun i =>
      (mkPos (intJoinArmRep g d r false i), mkNeg (intJoinArmRep g d r true i)))
  let allEdges := posEdges ++ negEdges ++ intEdges
  have hall_len : allEdges.length = aClsDag g d r + dIntDag g d r := by
    have hp : posEdges.length = aClsPosDag g d r := by
      rw [List.length_map, length_filter_eq_countP]; rfl
    have hn : negEdges.length = aClsNegDag g d r := by
      rw [List.length_map, length_filter_eq_countP]; rfl
    have hi : intEdges.length = dIntDag g d r := by
      rw [List.length_map, length_filter_eq_countP]; rfl
    simp only [allEdges, List.length_append, hp, hn, hi, aClsDag]
  let comp := ufRun (fun v : Fin (2 * n) => v.val) allEdges
  let compP (j : Fin n) : Nat := comp (mkPos j)
  let compN (j : Fin n) : Nat := comp (mkNeg j)
  have hcompP : ∀ i : Fin d.size, isMaaGate x0 d i = true →
      evalDagGate x0 d i.val i.isLt = .atom (g.blockOrbit r) false →
      compP (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)) =
      compP (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)) := by
    intro i hm hev
    have hi_in : i ∈ (List.finRange d.size).filter isPosMaa :=
      List.mem_filter.mpr ⟨List.mem_finRange i, by simp [isPosMaa, hm, hev]⟩
    have he_in : (mkPos (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)),
                  mkPos (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i))) ∈ allEdges :=
      List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i, hi_in, rfl⟩))))
    exact ufRun_eq_of_mem allEdges _ _ he_in
  have hcompN : ∀ i : Fin d.size, isMaaGate x0 d i = true →
      evalDagGate x0 d i.val i.isLt = .atom (g.blockOrbit r) true →
      compN (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)) =
      compN (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)) := by
    intro i hm hev
    have hi_in : i ∈ (List.finRange d.size).filter isNegMaa :=
      List.mem_filter.mpr ⟨List.mem_finRange i, by simp [isNegMaa, hm, hev]⟩
    have he_in : (mkNeg (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)),
                  mkNeg (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i))) ∈ allEdges :=
      List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i, hi_in, rfl⟩))))
    exact ufRun_eq_of_mem allEdges _ _ he_in
  have hcompInt : ∀ q : Fin d.size, d.isJoin q = true →
      isDIntPair r.val
        (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q))
        (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q)) = true →
      compP (intJoinArmRep g d r false q) = compN (intJoinArmRep g d r true q) := by
    intro q hjq hdi
    have hq_in : q ∈ (List.finRange d.size).filter isIntJ :=
      List.mem_filter.mpr ⟨List.mem_finRange q, by simp [isIntJ, hjq, hdi]⟩
    have he_in : (mkPos (intJoinArmRep g d r false q), mkNeg (intJoinArmRep g d r true q)) ∈ allEdges :=
      List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨q, hq_in, rfl⟩))
    exact ufRun_eq_of_mem allEdges _ _ he_in
  -- Step 1: Every `j ∈ C_r` has `compP j = compN j` via `singleton_hits_internal_join_leafP`!
  have hpn_eq : ∀ j : Fin n, g.inBlock r j = true → compP j = compN j := by
    intro j hj
    obtain ⟨q, hjq, hdi, hcp, hcn⟩ :=
      singleton_hits_internal_join_leafP g d hd hlp r hnondeg compP compN hcompP hcompN j hj
    exact hcp.symm.trans ((hcompInt q hjq hdi).trans hcn)
  -- Step 2: `numActiveColors (2 * n) V comp ≤ 1` via `sign_flip_contradiction`!
  have hle1 : numActiveColors (2 * n) V comp ≤ 1 := by
    by_cases hge2 : 2 ≤ numActiveColors (2 * n) V comp
    · exfalso
      have hpos2 : 0 < numActiveColors (2 * n) V comp := by omega
      obtain ⟨c0, hc0_rng, hc0_act⟩ := (countP_pos_iff_exists _ _).mp hpos2
      obtain ⟨u1, hu1m, hu1c⟩ := List.any_eq_true.mp hc0_act
      have hc0_eq : comp u1 = c0 := decide_eq_true_iff.mp hu1c
      have hex_c1 : ∃ c1 ∈ List.range (2 * n), c1 ≠ c0 ∧ V.any (fun v => decide (comp v = c1)) = true := by
        rcases all_true_or_false (fun c => decide (c = c0) || !(V.any (fun v => decide (comp v = c)))) (List.range (2 * n)) with hall | ⟨c1, hc1m, hc1f⟩
        · exfalso
          have hle1' : numActiveColors (2 * n) V comp ≤ (List.range (2 * n)).countP (fun c => decide (c = c0)) := by
            unfold numActiveColors; apply countP_le_of_imp; intro c hc hact
            have h := hall c hc; rw [hact] at h; simpa using h
          rw [countP_eq_beq c0 _ (nodup_range_cf (2 * n)), ite_eq_left hc0_rng] at hle1'; omega
        · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at hc1f
          exact ⟨c1, hc1m, hc1f.1, hc1f.2⟩
      obtain ⟨c1, _, hc1ne, hc1_act⟩ := hex_c1
      obtain ⟨u2, hu2m, hu2c⟩ := List.any_eq_true.mp hc1_act
      have hc1_eq : comp u2 = c1 := decide_eq_true_iff.mp hu2c
      -- Extract `j1, j2 ∈ g.blockList r` with `compP j1 = c0` and `compP j2 = c1`.
      rcases List.mem_flatMap.mp hu1m with ⟨j1, hj1m, hu1j1⟩
      rcases List.mem_flatMap.mp hu2m with ⟨j2, hj2m, hu2j2⟩
      have hj1b : g.inBlock r j1 = true := (List.mem_filter.mp hj1m).2
      have hj2b : g.inBlock r j2 = true := (List.mem_filter.mp hj2m).2
      have hcp1 : compP j1 = c0 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu1j1
        rcases hu1j1 with rfl | rfl
        · exact hc0_eq
        · exact (hpn_eq j1 hj1b).trans hc0_eq
      have hcp2 : compP j2 = c1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu2j2
        rcases hu2j2 with rfl | rfl
        · exact hc1_eq
        · exact (hpn_eq j2 hj2b).trans hc1_eq
      apply sign_flip_contradiction g d hd r (fun j => decide (compP j = c0))
        ⟨j1, hj1m, decide_eq_true_iff.mpr hcp1⟩
        ⟨j2, hj2m, decide_eq_false_iff_not.mpr (by rw [hcp2]; exact hc1ne)⟩
      · intro i hm ⟨s, hs⟩
        have hl_blk : g.inBlock r (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)) = true := by
          have hm' := hm; simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hm'
          have hl_ev : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) = .atom (g.blockOrbit r) s := by
            have hev := hs; rw [evalDagGate_eq x0 d i, hm'.1.1.1] at hev
            simp only [Bool.false_eq_true, ite_false] at hev
            rw [hm'.2, Mk.meet_self] at hev; exact hm'.2.trans hev
          exact wireRepBlockRef_inBlock g d hd.pruned r (Nat.le_of_lt i.isLt) (d.lhs i) s hl_ev
        have hr_blk : g.inBlock r (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)) = true := by
          have hm' := hm; simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hm'
          have hr_ev : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) = .atom (g.blockOrbit r) s := by
            have hev := hs; rw [evalDagGate_eq x0 d i, hm'.1.1.1] at hev
            simp only [Bool.false_eq_true, ite_false] at hev
            rw [hm'.2, Mk.meet_self] at hev; exact hev
          exact wireRepBlockRef_inBlock g d hd.pruned r (Nat.le_of_lt i.isLt) (d.rhs i) s hr_ev
        cases s with
        | false => exact congrArg (fun c => decide (c = c0)) (hcompP i hm hs)
        | true =>
            have h1 := hpn_eq _ hl_blk
            have h2 := hpn_eq _ hr_blk
            have h3 := hcompN i hm hs
            exact congrArg (fun c => decide (c = c0)) (h1.trans (h3.trans h2.symm))
      · intro q hjq hdi
        have hl_ev_cases : (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) = .atom (g.blockOrbit r) false ∧
                            evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) = .atom (g.blockOrbit r) true) ∨
                           (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) = .atom (g.blockOrbit r) true ∧
                            evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) = .atom (g.blockOrbit r) false) := by
          have ⟨hau, hav, _⟩ := hd.pruned.join_atoms q hjq
          cases hl : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) with
          | bot | top => rw [hl] at hau; cases hau
          | neut => rw [hl] at hdi; cases hdi
          | atom o1 s1 =>
              cases hr : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) with
              | bot | top => rw [hr] at hav; cases hav
              | neut => rw [hl, hr] at hdi; cases hdi
              | atom o2 s2 =>
                  rw [hl, hr] at hdi; simp only [isDIntPair, decide_eq_true_eq] at hdi
                  have ho1 : o1 = g.blockOrbit r := Fin.ext hdi.1
                  have ho2 : o2 = g.blockOrbit r := Fin.ext hdi.2.1
                  subst ho1; subst ho2
                  cases s1 <;> cases s2
                  · exact absurd rfl hdi.2.2
                  · exact Or.inl ⟨rfl, rfl⟩
                  · exact Or.inr ⟨rfl, rfl⟩
                  · exact absurd rfl hdi.2.2
        have hint_eq := hcompInt q hjq hdi
        have htr_blk : g.inBlock r (intJoinArmRep g d r true q) = true :=
          intJoinArmRep_inBlock g d hd.pruned r q hjq hdi true
        have hp_eq : compP (intJoinArmRep g d r false q) = compP (intJoinArmRep g d r true q) :=
          hint_eq.trans (hpn_eq _ htr_blk).symm
        rcases hl_ev_cases with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · have hf : intJoinArmRep g d r false q = wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q) := by
            unfold intJoinArmRep; dsimp only; dsimp only [x0] at hl; rw [hl]; simp
          have ht : intJoinArmRep g d r true q = wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.rhs q) := by
            unfold intJoinArmRep; dsimp only; dsimp only [x0] at hl; rw [hl]; simp
          rw [hf, ht] at hp_eq
          exact congrArg (fun c => decide (c = c0)) hp_eq
        · have hf : intJoinArmRep g d r false q = wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.rhs q) := by
            unfold intJoinArmRep; dsimp only; dsimp only [x0] at hl; rw [hl]; simp
          have ht : intJoinArmRep g d r true q = wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q) := by
            unfold intJoinArmRep; dsimp only; dsimp only [x0] at hl; rw [hl]; simp
          rw [hf, ht] at hp_eq
          exact congrArg (fun c => decide (c = c0)) hp_eq.symm
    · omega
  have huf := ufRun_numActiveColors_le (2 * n) V allEdges (fun v : Fin (2 * n) => v.val)
  rw [numActiveColors_init_fin V hV_nd, hV_len, hall_len] at huf
  change 2 * g.blockSize r ≤ numActiveColors (2 * n) V comp + (aClsDag g d r + dIntDag g d r) at huf
  have h1 : 2 * g.blockSize r - 1 ≤ aClsDag g d r + dIntDag g d r := by omega
  have hd_pos : 1 ≤ dIntDag g d r := by
    have ⟨ht1, _, hdt⟩ := (lemma_I3_block_contrib g d hd r hnondeg).1
    omega
  exact ⟨h1, by omega, fun hc1 => by omega⟩

/-- Excess accounting identity for any target-pruned `IsLeafP` guard DAG with `b ≥ 2`. -/
theorem leafP_excess_accounting {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hlp : d.IsLeafP) (hb : 2 ≤ g.blocks)
    {o : Fin d.size} {fo : Bool} (ho : d.out = .gate o fo) :
    let x0 := embed (padNeut p g.rep)
    let B0 := 2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks)
    d.size + 1 =
      B0 +
      sumNat (fun r => aClsDag g d r + 2 * dIntDag g d r - 2 * g.blockSize r) (List.finRange g.blocks) +
      2 * (totalCrossJoins g d - g.blocks * (g.blocks - 1)) +
      (aBDag g d + 2 * eBDag g d) +
      excessTopFanout x0 d o := by
  intro x0 B0
  have hx0 : ∀ v : Fin (n + p), Mk.isCarrierAtom (x0 v) := fun v => embedAtom_isCarrierAtom _
  have hacc := (lemma_I2_top_gate_accounting hx0 hd.pruned ho).2
  have hj := pruned_J_decomp g d hd.pruned
  have ha := pruned_A_decomp g d
  have hjpos := pruned_joins_pos hx0 hd.pruned
  have hcr := lemma_I5_cross_joins_ge g d hd
  have hblk_sum :
      sumNat (fun r => aClsDag g d r + 2 * dIntDag g d r) (List.finRange g.blocks) =
      2 * g.mLen + sumNat (fun r => aClsDag g d r + 2 * dIntDag g d r - 2 * g.blockSize r) (List.finRange g.blocks) := by
    have hsplit : sumNat (fun r => aClsDag g d r + 2 * dIntDag g d r) (List.finRange g.blocks) =
        sumNat (fun r => 2 * g.blockSize r + (aClsDag g d r + 2 * dIntDag g d r - 2 * g.blockSize r)) (List.finRange g.blocks) := by
      apply sumNat_congr; intro r _
      have hj1 := (lemma_J1_block_contrib_leafP g d hd hlp r (Or.inl hb)).2.2.1
      omega
    rw [hsplit, sumNat_add, sumNat_mul_left, g.sum_blockSize]
  have hsd : sumNat (fun r => aClsDag g d r + 2 * dIntDag g d r) (List.finRange g.blocks) =
      sumNat (aClsDag g d) (List.finRange g.blocks) + 2 * sumNat (dIntDag g d) (List.finRange g.blocks) := by
    rw [sumNat_add, sumNat_mul_left]
  have hbm := g.blocks_le_mLen
  have hsq : g.blocks ≤ g.blocks * g.blocks := Nat.le_mul_self g.blocks
  have hbb : 2 * (g.blocks * (g.blocks - 1)) + 2 * g.mLen = B0 := by
    dsimp only [B0]
    have h1 : g.blocks * (g.blocks - 1) + g.blocks = g.blocks * g.blocks := by
      cases hb' : g.blocks with
      | zero => omega
      | succ b' => simp only [Nat.succ_sub_one, Nat.mul_succ]
    have h2 : 2 * g.blocks * g.blocks = 2 * (g.blocks * g.blocks) := Nat.mul_assoc 2 g.blocks g.blocks
    omega
  dsimp only [B0, x0] at hacc hbb ⊢
  omega

/-! ### 3. Local `outdeg = 1` Single-Color Taint Engine & Lemma B -/

/-- Forward reachability of gates from a distinguished gate `q` inside `d`, computed bottom-up. -/
def depFromGate {N : Nat} (d : Dag N) (q : Fin d.size) : Nat → Bool
  | i =>
      if hi : i < d.size then
        if i = q.val then true
        else
          let depR {m : Nat} (_hm : m ≤ i) : DagRef N m → Bool
            | .inp _ _ => false
            | .gate j _ => depFromGate d q j.val
          depR (Nat.le_refl i) (d.lhs ⟨i, hi⟩) || depR (Nat.le_refl i) (d.rhs ⟨i, hi⟩)
      else false
termination_by i => i

def refDepFrom {N len : Nat} (d : Dag N) (q : Fin d.size) : DagRef N len → Bool
  | .inp _ _ => false
  | .gate j _ => depFromGate d q j.val

theorem depFromGate_eq {N : Nat} (d : Dag N) (q : Fin d.size) (i : Fin d.size) :
    depFromGate d q i.val =
      if i.val = q.val then true
      else refDepFrom d q (d.lhs i) || refDepFrom d q (d.rhs i) := by
  conv => lhs; unfold depFromGate
  simp only [i.isLt, dite_true]
  by_cases h : i.val = q.val
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    cases d.lhs i <;> cases d.rhs i <;> rfl

theorem depFromGate_self {N : Nat} (d : Dag N) (q : Fin d.size) :
    depFromGate d q q.val = true := by
  rw [depFromGate_eq]; simp

theorem depFromGate_lt_false {N : Nat} (d : Dag N) (q : Fin d.size) :
    ∀ (i : Nat) (_hi : i < q.val), depFromGate d q i = false := by
  intro i; induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi
      have hilt : i < d.size := Nat.lt_trans hi q.isLt
      rw [depFromGate_eq d q ⟨i, hilt⟩]
      have hne : i ≠ q.val := by omega
      simp only [hne, ite_false]
      have hl : refDepFrom d q (d.lhs ⟨i, hilt⟩) = false := by
        cases d.lhs ⟨i, hilt⟩ with
        | inp _ _ => rfl
        | gate j _ => exact ih j.val j.isLt (Nat.lt_trans j.isLt hi)
      have hr : refDepFrom d q (d.rhs ⟨i, hilt⟩) = false := by
        cases d.rhs ⟨i, hilt⟩ with
        | inp _ _ => rfl
        | gate j _ => exact ih j.val j.isLt (Nat.lt_trans j.isLt hi)
      rw [hl, hr]; rfl

/-- Helper: if `u` is referenced by gate `g1` (`lhs` or `rhs`), then `1 ≤ outdeg d u`;
    moreover if `outdeg d u = 1`, then `u` is referenced ONLY by `g1`! -/
private theorem outdeg_ge_of_consumer {N : Nat} (d : Dag N) (u g1 : Fin d.size) :
    refUsesGate u.val (d.lhs g1) + refUsesGate u.val (d.rhs g1) ≤ outdeg d u := by
  unfold outdeg
  exact single_le_sumNat (fun j : Fin d.size => refUsesGate u.val (d.lhs j) + refUsesGate u.val (d.rhs j))
    (List.finRange d.size) (List.mem_finRange g1)

private theorem unique_consumer_of_outdeg_one {N : Nat} (d : Dag N) (u g1 : Fin d.size)
    (hout : outdeg d u = 1)
    (huse : 1 ≤ refUsesGate u.val (d.lhs g1) + refUsesGate u.val (d.rhs g1)) :
    ∀ g2 : Fin d.size, g2 ≠ g1 →
      refUsesGate u.val (d.lhs g2) = 0 ∧ refUsesGate u.val (d.rhs g2) = 0 := by
  have hsum : sumNat (fun j : Fin d.size => refUsesGate u.val (d.lhs j) + refUsesGate u.val (d.rhs j)) (List.finRange d.size) = 1 :=
    hout
  intro g2 hne
  have htwo := sumNat_le
    (fun j : Fin d.size =>
      (if j = g1 then refUsesGate u.val (d.lhs g1) + refUsesGate u.val (d.rhs g1) else 0) +
      (if j = g2 then refUsesGate u.val (d.lhs g2) + refUsesGate u.val (d.rhs g2) else 0))
    (fun j : Fin d.size => refUsesGate u.val (d.lhs j) + refUsesGate u.val (d.rhs j))
    (List.finRange d.size)
    (fun j _ => by
      by_cases h1 : j = g1
      · subst h1; simp [hne.symm]
      · by_cases h2 : j = g2
        · subst h2; simp [h1]
        · simp [h1, h2])
  rw [sumNat_add,
      sumNat_ite_eq_of_mem g1 _ _ (List.nodup_finRange _) (List.mem_finRange g1),
      sumNat_ite_eq_of_mem g2 _ _ (List.nodup_finRange _) (List.mem_finRange g2)] at htwo
  exact ⟨by omega, by omega⟩

private theorem refUsesGate_out_zero_of_consumer {k N : Nat} {x0 : Fin N → Mk k} {d : Dag N}
    (hpr : IsTargetPruned x0 d) (u g1 : Fin d.size)
    (huse : 1 ≤ refUsesGate u.val (d.lhs g1) + refUsesGate u.val (d.rhs g1)) :
    refUsesGate u.val d.out = 0 := by
  have hlt : u.val < g1.val := by
    cases hl : d.lhs g1 with
    | inp _ _ =>
        cases hr : d.rhs g1 with
        | inp _ _ => rw [hl, hr] at huse; simp [refUsesGate] at huse
        | gate v _ =>
            rw [hl, hr] at huse; simp only [refUsesGate] at huse
            by_cases he : v.val = u.val
            · rw [← he]; exact v.isLt
            · simp [he] at huse
    | gate v _ =>
        by_cases he : v.val = u.val
        · rw [← he]; exact v.isLt
        · rw [hl] at huse; simp only [refUsesGate, he, ite_false, Nat.zero_add] at huse
          cases hr : d.rhs g1 with
          | inp _ _ => rw [hr] at huse; simp at huse
          | gate w _ =>
              rw [hr] at huse; simp only [] at huse
              by_cases he2 : w.val = u.val
              · rw [← he2]; exact w.isLt
              · simp [he2] at huse
  obtain ⟨o, fo, ho⟩ := hpr.out_gate
  -- Every gate `g1` has `g1.val ≤ o.val` in a target-pruned DAG (no gate `> o` can have `outdeg > 0`!).
  have hg1_le : g1.val ≤ o.val := by
    by_cases hgt : o.val < g1.val
    · exfalso
      have hmax : ∀ (s : Nat), s < d.size → o.val < s → False := by
        intro s hs hgt'
        have hstep : ∀ (t : Nat) (ht : t < d.size), d.size - 1 - t ≤ d.size → o.val < d.size - 1 - t → False := by
          intro t; induction t with
          | zero =>
              intro ht _ hgt0
              let m : Fin d.size := ⟨d.size - 1, by omega⟩
              have hm_ne : m ≠ o := fun h => by have := congrArg Fin.val h; dsimp [m] at this; omega
              have hpos := hpr.outdeg_pos o fo ho m hm_ne
              unfold outdeg at hpos
              have hzero : sumNat (fun j : Fin d.size => refUsesGate m.val (d.lhs j) + refUsesGate m.val (d.rhs j)) (List.finRange d.size) = 0 := by
                apply (sumNat_eq_zero_iff _ _).mpr; intro j _
                have hzl : refUsesGate m.val (d.lhs j) = 0 := by
                  cases d.lhs j with
                  | inp _ _ => rfl
                  | gate v _ =>
                      have hvne : v.val ≠ m.val := by have := v.isLt; have := j.isLt; dsimp [m]; omega
                      simp only [refUsesGate, hvne, ite_false]
                have hzr : refUsesGate m.val (d.rhs j) = 0 := by
                  cases d.rhs j with
                  | inp _ _ => rfl
                  | gate v _ =>
                      have hvne : v.val ≠ m.val := by have := v.isLt; have := j.isLt; dsimp [m]; omega
                      simp only [refUsesGate, hvne, ite_false]
                omega
              omega
          | succ t ih =>
              intro ht _ hgt'
              let m : Fin d.size := ⟨d.size - 1 - (t + 1), by omega⟩
              have hm_ne : m ≠ o := fun h => by have := congrArg Fin.val h; dsimp [m] at this; omega
              have hpos := hpr.outdeg_pos o fo ho m hm_ne
              unfold outdeg at hpos
              have hex_j : ∃ j : Fin d.size, 0 < refUsesGate m.val (d.lhs j) + refUsesGate m.val (d.rhs j) := by
                rcases all_true_or_false (fun j : Fin d.size => decide (refUsesGate m.val (d.lhs j) + refUsesGate m.val (d.rhs j) = 0)) (List.finRange d.size) with hall | ⟨j, _, hj⟩
                · exfalso
                  have hz : sumNat (fun j : Fin d.size => refUsesGate m.val (d.lhs j) + refUsesGate m.val (d.rhs j)) (List.finRange d.size) = 0 :=
                    (sumNat_eq_zero_iff _ _).mpr (fun j hj => decide_eq_true_iff.mp (hall j hj))
                  omega
                · exact ⟨j, by have := decide_eq_false_iff_not.mp hj; omega⟩
              obtain ⟨j, hjpos⟩ := hex_j
              have hmlt : m.val < j.val := by
                cases hl : d.lhs j with
                | inp _ _ =>
                    cases hr : d.rhs j with
                    | inp _ _ => rw [hl, hr] at hjpos; simp [refUsesGate] at hjpos
                    | gate v _ =>
                        rw [hl, hr] at hjpos; simp only [refUsesGate] at hjpos
                        by_cases he : v.val = m.val; rw [← he]; exact v.isLt; simp [he] at hjpos
                | gate v _ =>
                    by_cases he : v.val = m.val; rw [← he]; exact v.isLt
                    rw [hl] at hjpos; simp only [refUsesGate, he, ite_false, Nat.zero_add] at hjpos
                    cases hr : d.rhs j with
                    | inp _ _ => rw [hr] at hjpos; simp at hjpos
                    | gate w _ =>
                        rw [hr] at hjpos; simp only [] at hjpos
                        by_cases he2 : w.val = m.val; rw [← he2]; exact w.isLt; simp [he2] at hjpos
              exact ih (by omega) (by omega) (by dsimp [m] at hmlt; omega)
        exact hstep (d.size - 1 - s) (by omega) (by omega) (by omega)
      exact hmax g1.val g1.isLt hgt
    · omega
  rw [ho]; simp only [refUsesGate]
  have : o.val ≠ u.val := by omega
  simp [this]

/-- Helper: in a target-pruned DAG, a gate `i` whose target is an atom (`isCarrierAtom`)
    cannot be referenced by a `.top`-target `M_tt` gate, and in an `IsLeafP` DAG every
    `M_aa` or `M_ta` gate preserves the exact target atom of its atomic operand(s). -/
private theorem leafP_atom_gate_operand_eq {k N : Nat} {x0 : Fin N → Mk k} {d : Dag N}
    (hpr : IsTargetPruned x0 d) (hlp : d.IsLeafP) (i : Fin d.size)
    (hntop : evalDagGate x0 d i.val i.isLt ≠ .top) :
    d.isJoin i = false ∧
    (∀ u f, d.lhs i = .gate u f →
      evalDagGate x0 d u.val (Nat.lt_trans u.isLt i.isLt) = .top ∨
      evalDagGate x0 d u.val (Nat.lt_trans u.isLt i.isLt) = evalDagGate x0 d i.val i.isLt) ∧
    (∀ u f, d.rhs i = .gate u f →
      evalDagGate x0 d u.val (Nat.lt_trans u.isLt i.isLt) = .top ∨
      evalDagGate x0 d u.val (Nat.lt_trans u.isLt i.isLt) = evalDagGate x0 d i.val i.isLt) := by
  have hl_lp := (hlp.1 i).1
  have hr_lp := (hlp.1 i).2
  rcases pruned_gate_cases hpr i with ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
  · exact absurd ht hntop
  · exact absurd ht hntop
  · simp only [isMtaGate, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hmta
    have hjf : d.isJoin i = false := hmta.1
    have hev : evalDagGate x0 d i.val i.isLt =
        Mk.meet (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
                (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) := by
      rw [evalDagGate_eq x0 d i, hjf]; rfl
    refine ⟨hjf, fun u f hlu => ?_, fun u f hru => ?_⟩
    · rw [hlu] at hl_lp; dsimp only [DagRef.isLeafP] at hl_lp; subst hl_lp
      rcases hmta.2 with ⟨hltop, _⟩ | ⟨_, hrtop⟩
      · left; rw [hlu] at hltop; simpa [evalDagRef, Mk.invPBool] using hltop
      · right; rw [hev, hrtop, Mk.meet_top_right, hlu]; rfl
    · rw [hru] at hr_lp; dsimp only [DagRef.isLeafP] at hr_lp; subst hr_lp
      rcases hmta.2 with ⟨hltop, _⟩ | ⟨_, hrtop⟩
      · right; rw [hev, hltop, Mk.meet_top_left, hru]; rfl
      · left; rw [hru] at hrtop; simpa [evalDagRef, Mk.invPBool] using hrtop
  · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmaa
    have hjf : d.isJoin i = false := hmaa.1.1.1
    have heq := hmaa.2
    have hev : evalDagGate x0 d i.val i.isLt =
        Mk.meet (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
                (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) := by
      rw [evalDagGate_eq x0 d i, hjf]; rfl
    refine ⟨hjf, fun u f hlu => ?_, fun u f hru => ?_⟩
    · rw [hlu] at hl_lp; dsimp only [DagRef.isLeafP] at hl_lp; subst hl_lp
      right; rw [hev, heq, Mk.meet_self, ← heq, hlu]; rfl
    · rw [hru] at hr_lp; dsimp only [DagRef.isLeafP] at hr_lp; subst hr_lp
      right; rw [hev, heq, Mk.meet_self, hru]; rfl

/-- **Local `outdeg = 1` Single-Color Taint Engine**:
    In a target-pruned `IsLeafP` DAG `d`, consider a `.top`-target gate `q` and a boundary
    `bound ≤ d.size` (`q.val < bound`) such that:
      1. There are NO joins strictly between `q` and `bound`, AND
      2. Every `.top`-target gate `t` in `[q.val, bound)` that depends on `q` has `outdeg d t = 1`.
    Then EITHER:
      - **(a) Pure-top-chain escape**: NO atom-target gate `< bound` depends on `q`, AND there is
        a unique `.top`-target gate `t_end` (`q.val ≤ t_end.val < bound`, `depFromGate d q t_end.val = true`)
        such that every OTHER `.top`-target gate `< bound` depending on `q` has its unique consumer `< bound`
        (so no gate `≥ bound` and not `d.out` can reference any `t ≠ t_end` in `[q, bound)` depending on `q`); OR
      - **(b) Single-color atomic capture**: NO `.top`-target gate `< bound` depending on `q` can be
        referenced at/after `bound` (or by `d.out`), AND there is a single target atom `a0`
        (`a0.isCarrierAtom`) such that EVERY atom-target gate `< bound` depending on `q` has
        target value `= a0`! -/
theorem local_top_fanout_one_taint {k N : Nat} {x0 : Fin N → Mk k} {d : Dag N}
    (hpr : IsTargetPruned x0 d) (hlp : d.IsLeafP)
    (q : Fin d.size) (hq_top : evalDagGate x0 d q.val q.isLt = .top)
    (bound : Nat) (hbound_le : bound ≤ d.size) (hq_lt : q.val < bound)
    (hno_join : ∀ i : Fin d.size, q.val < i.val → i.val < bound →
      d.isJoin i = true → depFromGate d q i.val = false)
    (hout1 : ∀ t : Fin d.size, q.val ≤ t.val → t.val < bound →
      evalDagGate x0 d t.val t.isLt = .top → depFromGate d q t.val = true → outdeg d t = 1) :
    ( (∀ i : Fin d.size, i.val < bound → evalDagGate x0 d i.val i.isLt ≠ .top → depFromGate d q i.val = false) ∧
      (∃ t_end : Fin d.size, q.val ≤ t_end.val ∧ t_end.val < bound ∧
        evalDagGate x0 d t_end.val t_end.isLt = .top ∧ depFromGate d q t_end.val = true ∧
        ∀ t : Fin d.size, t.val < bound → evalDagGate x0 d t.val t.isLt = .top →
          depFromGate d q t.val = true → t ≠ t_end →
          refUsesGate t.val d.out = 0 ∧
          ∀ g2 : Fin d.size, bound ≤ g2.val → refUsesGate t.val (d.lhs g2) = 0 ∧ refUsesGate t.val (d.rhs g2) = 0) ) ∨
    ( (∀ t : Fin d.size, t.val < bound → evalDagGate x0 d t.val t.isLt = .top →
        depFromGate d q t.val = true →
        refUsesGate t.val d.out = 0 ∧
        ∀ g2 : Fin d.size, bound ≤ g2.val → refUsesGate t.val (d.lhs g2) = 0 ∧ refUsesGate t.val (d.rhs g2) = 0) ∧
      (∃ a0 : Mk k, a0.isCarrierAtom ∧
        ∀ i : Fin d.size, i.val < bound → evalDagGate x0 d i.val i.isLt ≠ .top →
          depFromGate d q i.val = true → evalDagGate x0 d i.val i.isLt = a0) ) := by
  -- Helper: any `.top`-target gate `t` in `[q, bound)` with `depFromGate d q t = true` whose
  -- unique consumer is `< bound` cannot be referenced by `d.out` or any gate `≥ bound`.
  have hcons_lt : ∀ (t g1 : Fin d.size), q.val ≤ t.val → t.val < bound →
      evalDagGate x0 d t.val t.isLt = .top → depFromGate d q t.val = true →
      g1.val < bound →
      1 ≤ refUsesGate t.val (d.lhs g1) + refUsesGate t.val (d.rhs g1) →
      refUsesGate t.val d.out = 0 ∧
      ∀ g2 : Fin d.size, bound ≤ g2.val → refUsesGate t.val (d.lhs g2) = 0 ∧ refUsesGate t.val (d.rhs g2) = 0 := by
    intro t g1 hqt htb htt htd hg1b huse
    have ho0 := refUsesGate_out_zero_of_consumer hpr t g1 huse
    have huniq := unique_consumer_of_outdeg_one d t g1 (hout1 t hqt htb htt htd) huse
    exact ⟨ho0, fun g2 hg2 => huniq g2 (fun h => by subst h; omega)⟩
  -- Auxiliary induction on `m` (`q.val < m ≤ bound`): track whether the unique active `.top`-tip
  -- is still alive (`Option (Fin d.size)`) or has been captured into a single atomic color `a0`!
  have hstep : ∀ (m : Nat) (hm_gt : q.val < m) (hm_le : m ≤ bound),
      ( (∀ i : Fin d.size, i.val < m → evalDagGate x0 d i.val i.isLt ≠ .top → depFromGate d q i.val = false) ∧
        (∃ t_end : Fin d.size, q.val ≤ t_end.val ∧ t_end.val < m ∧
          evalDagGate x0 d t_end.val t_end.isLt = .top ∧ depFromGate d q t_end.val = true ∧
          ∀ t : Fin d.size, t.val < m → evalDagGate x0 d t.val t.isLt = .top →
            depFromGate d q t.val = true → t ≠ t_end →
            ∃ g1 : Fin d.size, g1.val < m ∧ 1 ≤ refUsesGate t.val (d.lhs g1) + refUsesGate t.val (d.rhs g1)) ) ∨
      ( (∀ t : Fin d.size, t.val < m → evalDagGate x0 d t.val t.isLt = .top →
          depFromGate d q t.val = true →
          ∃ g1 : Fin d.size, g1.val < m ∧ 1 ≤ refUsesGate t.val (d.lhs g1) + refUsesGate t.val (d.rhs g1)) ∧
        (∃ a0 : Mk k, a0.isCarrierAtom ∧
          ∀ i : Fin d.size, i.val < m → evalDagGate x0 d i.val i.isLt ≠ .top →
            depFromGate d q i.val = true → evalDagGate x0 d i.val i.isLt = a0) ) := by
    intro m; induction m with
    | zero => intro h; exact absurd h (Nat.not_lt_zero _)
    | succ m ih =>
        intro hm_gt hm_le
        by_cases hm_eq : m = q.val
        · -- Base case `m = q.val`, so `[0, q.val + 1)`: only gate `q` depends on `q`!
          left
          refine ⟨fun i hi hnt => ?_, ⟨q, Nat.le_refl _, by omega, hq_top, depFromGate_self d q, fun t ht _ htd hne => ?_⟩⟩
          · have hlt : i.val < q.val := by
              by_cases he : i.val = q.val
              · exfalso; exact hnt (by have hfe : i = q := Fin.ext he; subst hfe; exact hq_top)
              · omega
            exact depFromGate_lt_false d q i.val hlt
          · exfalso
            have hlt : t.val < q.val := by
              have hne' : t.val ≠ q.val := fun h => hne (Fin.ext h)
              omega
            rw [depFromGate_lt_false d q t.val hlt] at htd; cases htd
        · -- Inductive step from `m` to `m + 1` (`q.val < m < bound`).
          have hqm : q.val < m := by omega
          have hm_sz : m < d.size := Nat.lt_of_lt_of_le (by omega : m < bound) hbound_le
          let cur : Fin d.size := ⟨m, hm_sz⟩
          have hcur_jnd : d.isJoin cur = true → depFromGate d q cur.val = false :=
            fun hj => hno_join cur (by dsimp [cur]; omega) (by dsimp [cur]; omega) hj
          rcases ih hqm (by omega) with ⟨hno_atom, ⟨t_end, hqt, htm, htt, htd, hprev_cons⟩⟩ | ⟨hall_cons, ⟨a0, ha0_at, hatom_col⟩⟩
          · -- Currently in pure-top-chain mode with active tip `t_end < m`.
            have href_dep_eq_tend : ∀ (ref : DagRef N cur.val),
                (ref = d.lhs cur ∨ ref = d.rhs cur) →
                refDepFrom d q ref = true →
                ∃ f : Bool, ref = .gate ⟨t_end.val, htm⟩ f := by
              intro ref hlr href
              cases ref with
              | inp _ _ => cases href
              | gate u f =>
                  dsimp only [refDepFrom] at href
                  let u' : Fin d.size := ⟨u.val, Nat.lt_trans u.isLt cur.isLt⟩
                  have hu_top : evalDagGate x0 d u'.val u'.isLt = .top := by
                    by_cases ht : evalDagGate x0 d u'.val u'.isLt = .top
                    · exact ht
                    · exfalso; rw [hno_atom u' u.isLt ht] at href; cases href
                  have hu_eq : u' = t_end := by
                    by_cases he : u' = t_end
                    · exact he
                    · exfalso
                      obtain ⟨g1, hg1m, huse1⟩ := hprev_cons u' u.isLt hu_top href he
                      have hqu : q.val ≤ u'.val := by
                        by_cases hlt : u'.val < q.val
                        · rw [depFromGate_lt_false d q u'.val hlt] at href; cases href
                        · omega
                      have hub : u'.val < bound := Nat.lt_of_lt_of_le (by have := u.isLt; dsimp [u', cur] at *; omega) hm_le
                      have huniq := unique_consumer_of_outdeg_one d u' g1 (hout1 u' hqu hub hu_top href) huse1
                      have hne : cur ≠ g1 := fun h => by have := congrArg Fin.val h; dsimp [cur] at this; omega
                      have ⟨hl0, hr0⟩ := huniq cur hne
                      rcases hlr with hEq | hEq
                      · rw [← hEq] at hl0; simp [refUsesGate, u'] at hl0
                      · rw [← hEq] at hr0; simp [refUsesGate, u'] at hr0
                  exact ⟨f, by congr 1; exact Fin.ext (by have := congrArg Fin.val hu_eq; dsimp [u'] at this; exact this)⟩
            by_cases hdep_cur : depFromGate d q cur.val = true
            · -- `cur` depends on `q`, so `cur` consumes `t_end`!
              have hcur_uses_tend : 1 ≤ refUsesGate t_end.val (d.lhs cur) + refUsesGate t_end.val (d.rhs cur) := by
                have hdeq := hdep_cur
                rw [depFromGate_eq d q cur] at hdeq
                have hne_cq : cur.val ≠ q.val := by dsimp [cur]; omega
                simp only [hne_cq, ite_false, Bool.or_eq_true] at hdeq
                rcases hdeq with hl | hr
                · obtain ⟨f, hf⟩ := href_dep_eq_tend (d.lhs cur) (Or.inl rfl) hl
                  rw [hf]; simp [refUsesGate]
                · obtain ⟨f, hf⟩ := href_dep_eq_tend (d.rhs cur) (Or.inr rfl) hr
                  rw [hf]; simp [refUsesGate]
              by_cases hcur_top : evalDagGate x0 d cur.val cur.isLt = .top
              · -- `cur` is `.top`-target: advance tip from `t_end` to `cur`!
                left
                refine ⟨fun i hi hnt => ?_, ⟨cur, by dsimp [cur]; omega, by dsimp [cur]; omega, hcur_top, hdep_cur, fun t ht htt htd hne => ?_⟩⟩
                · have hilt : i.val < m := by
                    by_cases he : i.val = m
                    · exfalso; exact hnt (by have hfe : i = cur := Fin.ext he; subst hfe; exact hcur_top)
                    · omega
                  exact hno_atom i hilt hnt
                · have htlt : t.val < m := by
                    have hne' : t.val ≠ m := fun h => hne (Fin.ext h)
                    omega
                  by_cases hte : t = t_end
                  · subst hte; exact ⟨cur, by dsimp [cur]; omega, hcur_uses_tend⟩
                  · obtain ⟨g1, hg1m, huse1⟩ := hprev_cons t htlt htt htd hte
                    exact ⟨g1, by omega, huse1⟩
              · -- `cur` is atom-target: captured into single color `a0 = evalDagGate x0 d cur`!
                right
                have ha0_at : (evalDagGate x0 d cur.val cur.isLt).isCarrierAtom := by
                  rcases pruned_gate_cases hpr cur with ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨_, ha⟩ | ⟨_, ha⟩
                  · exact absurd ht hcur_top
                  · exact absurd ht hcur_top
                  · exact ha
                  · exact ha
                refine ⟨fun t ht htt htd => ?_, ⟨evalDagGate x0 d cur.val cur.isLt, ha0_at, fun i hi hnt hid => ?_⟩⟩
                · have htlt : t.val < m := by
                    by_cases he : t.val = m
                    · exfalso; exact hcur_top (by have hfe : t = cur := Fin.ext he; subst hfe; exact htt)
                    · omega
                  by_cases hte : t = t_end
                  · subst hte; exact ⟨cur, by dsimp [cur]; omega, hcur_uses_tend⟩
                  · obtain ⟨g1, hg1m, huse1⟩ := hprev_cons t htlt htt htd hte
                    exact ⟨g1, by omega, huse1⟩
                · by_cases he : i.val = m
                  · have hfe : i = cur := Fin.ext he; subst hfe; rfl
                  · exfalso; rw [hno_atom i (by omega) hnt] at hid; cases hid
            · -- `cur` does NOT depend on `q`: keep pure-top-chain mode with `t_end`!
              have hdep_f : depFromGate d q cur.val = false := Bool.eq_false_iff.mpr hdep_cur
              left
              refine ⟨fun i hi hnt => ?_, ⟨t_end, hqt, by omega, htt, htd, fun t ht htt htd hne => ?_⟩⟩
              · by_cases he : i.val = m
                · have hfe : i = cur := Fin.ext he; subst hfe; exact hdep_f
                · exact hno_atom i (by omega) hnt
              · have htlt : t.val < m := by
                  by_cases he : t.val = m
                  · exfalso; have hfe : t = cur := Fin.ext he; subst hfe; rw [hdep_f] at htd; cases htd
                  · omega
                obtain ⟨g1, hg1m, huse1⟩ := hprev_cons t htlt htt htd hne
                exact ⟨g1, by omega, huse1⟩
          · -- Already in single-color capture mode (`a0`).
            -- No `.top`-target gate `< m` depending on `q` can be referenced by `cur`!
            have hcur_no_top_dep : ∀ (ref : DagRef N cur.val),
                (ref = d.lhs cur ∨ ref = d.rhs cur) →
                ∀ u f, ref = .gate u f →
                evalDagGate x0 d u.val (Nat.lt_trans u.isLt cur.isLt) = .top →
                depFromGate d q u.val = false := by
              intro ref hlr u f href hu_top
              cases hdu : depFromGate d q u.val with
              | false => rfl
              | true =>
                  exfalso
                  let u' : Fin d.size := ⟨u.val, Nat.lt_trans u.isLt cur.isLt⟩
                  obtain ⟨g1, hg1m, huse1⟩ := hall_cons u' u.isLt hu_top hdu
                  have hqu : q.val ≤ u'.val := by
                    by_cases hlt : u'.val < q.val
                    · rw [depFromGate_lt_false d q u'.val hlt] at hdu; cases hdu
                    · omega
                  have hub : u'.val < bound := Nat.lt_of_lt_of_le (by have := u.isLt; dsimp [u', cur] at *; omega) hm_le
                  have huniq := unique_consumer_of_outdeg_one d u' g1 (hout1 u' hqu hub hu_top hdu) huse1
                  have hne : cur ≠ g1 := fun h => by have := congrArg Fin.val h; dsimp [cur] at this; omega
                  have ⟨hl0, hr0⟩ := huniq cur hne
                  rcases hlr with hEq | hEq
                  · rw [← hEq, href] at hl0; simp [refUsesGate, u'] at hl0
                  · rw [← hEq, href] at hr0; simp [refUsesGate, u'] at hr0
            -- If `cur` is `.top`-target, it must be `M_tt` (not a join), so `depFromGate d q cur = false`!
            have hcur_top_ndep : evalDagGate x0 d cur.val cur.isLt = .top → depFromGate d q cur.val = false := by
              intro hct
              rcases pruned_gate_cases hpr cur with ⟨hjc, _⟩ | ⟨hmtt, _⟩ | ⟨_, ha⟩ | ⟨_, ha⟩
              · exact hcur_jnd hjc
              · rw [depFromGate_eq d q cur]
                have hne_cq : cur.val ≠ q.val := by dsimp [cur]; omega
                simp only [hne_cq, ite_false]
                simp only [isMttGate, Bool.and_eq_true, decide_eq_true_eq] at hmtt
                have hl : refDepFrom d q (d.lhs cur) = false := by
                  cases hlu : d.lhs cur with
                  | inp _ _ => rfl
                  | gate u f =>
                      have htop_u : evalDagGate x0 d u.val (Nat.lt_trans u.isLt cur.isLt) = .top := by
                        have ht := hmtt.1.2; rw [hlu] at ht
                        exact (Mk.invPBool_eq_top_iff f _).mp ht
                      exact hcur_no_top_dep (d.lhs cur) (Or.inl rfl) u f hlu htop_u
                have hr : refDepFrom d q (d.rhs cur) = false := by
                  cases hru : d.rhs cur with
                  | inp _ _ => rfl
                  | gate u f =>
                      have htop_u : evalDagGate x0 d u.val (Nat.lt_trans u.isLt cur.isLt) = .top := by
                        have ht := hmtt.2; rw [hru] at ht
                        exact (Mk.invPBool_eq_top_iff f _).mp ht
                      exact hcur_no_top_dep (d.rhs cur) (Or.inr rfl) u f hru htop_u
                rw [hl, hr]; rfl
              · rw [hct] at ha; cases ha
              · rw [hct] at ha; cases ha
            right
            refine ⟨fun t ht htt htd => ?_, ⟨a0, ha0_at, fun i hi hnt hid => ?_⟩⟩
            · have htlt : t.val < m := by
                by_cases he : t.val = m
                · exfalso; have hfe : t = cur := Fin.ext he; subst hfe
                  rw [hcur_top_ndep htt] at htd; cases htd
                · omega
              obtain ⟨g1, hg1m, huse1⟩ := hall_cons t htlt htt htd
              exact ⟨g1, by omega, huse1⟩
            · by_cases he : i.val = m
              · have hfe : i = cur := Fin.ext he; subst hfe
                have ⟨_, hlo, hro⟩ := leafP_atom_gate_operand_eq hpr hlp cur hnt
                rw [depFromGate_eq d q cur] at hid
                have hne_cq : cur.val ≠ q.val := by dsimp [cur]; omega
                simp only [hne_cq, ite_false, Bool.or_eq_true] at hid
                rcases hid with hl | hr
                · cases hlu : d.lhs cur with
                  | inp _ _ => rw [hlu] at hl; cases hl
                  | gate u f =>
                      rw [hlu] at hl; dsimp only [refDepFrom] at hl
                      rcases hlo u f hlu with hut | hueq
                      · rw [hcur_no_top_dep (d.lhs cur) (Or.inl rfl) u f hlu hut] at hl; cases hl
                      · have hu_nt : evalDagGate x0 d u.val (Nat.lt_trans u.isLt cur.isLt) ≠ .top := by rw [hueq]; exact hnt
                        exact hueq.symm.trans (hatom_col ⟨u.val, Nat.lt_trans u.isLt cur.isLt⟩ u.isLt hu_nt hl)
                · cases hru : d.rhs cur with
                  | inp _ _ => rw [hru] at hr; cases hr
                  | gate u f =>
                      rw [hru] at hr; dsimp only [refDepFrom] at hr
                      rcases hro u f hru with hut | hueq
                      · rw [hcur_no_top_dep (d.rhs cur) (Or.inr rfl) u f hru hut] at hr; cases hr
                      · have hu_nt : evalDagGate x0 d u.val (Nat.lt_trans u.isLt cur.isLt) ≠ .top := by rw [hueq]; exact hnt
                        exact hueq.symm.trans (hatom_col ⟨u.val, Nat.lt_trans u.isLt cur.isLt⟩ u.isLt hu_nt hr)
              · exact hatom_col i (by omega) hnt hid
  rcases hstep bound hq_lt (Nat.le_refl _) with ⟨hno_atom, ⟨t_end, hqt, htb, htt, htd, hprev⟩⟩ | ⟨hall, ⟨a0, ha0_at, hcol⟩⟩
  · left
    refine ⟨hno_atom, ⟨t_end, hqt, htb, htt, htd, fun t htb' htt' htd' hne => ?_⟩⟩
    obtain ⟨g1, hg1b, huse1⟩ := hprev t htb' htt' htd' hne
    have hqt' : q.val ≤ t.val := by
      by_cases hlt : t.val < q.val
      · rw [depFromGate_lt_false d q t.val hlt] at htd'; cases htd'
      · omega
    exact hcons_lt t g1 hqt' htb' htt' htd' hg1b huse1
  · right
    refine ⟨fun t htb' htt' htd' => ?_, ⟨a0, ha0_at, hcol⟩⟩
    obtain ⟨g1, hg1b, huse1⟩ := hall t htb' htt' htd'
    have hqt' : q.val ≤ t.val := by
      by_cases hlt : t.val < q.val
      · rw [depFromGate_lt_false d q t.val hlt] at htd'; cases htd'
      · omega
    exact hcons_lt t g1 hqt' htb' htt' htd' hg1b huse1

/-- Helper: in a target-pruned DAG `d`, every gate strictly after the last join has target `.top`
    (because an atom-target gate can only feed into a `.top`-target output via a later join). -/
theorem after_last_join_all_top {k N : Nat} {x0 : Fin N → Mk k} {d : Dag N}
    (hpr : IsTargetPruned x0 d) (q : Fin d.size)
    (hlast : ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q.val) :
    ∀ i : Fin d.size, q.val < i.val → evalDagGate x0 d i.val i.isLt = .top := by
  obtain ⟨o, fo, ho⟩ := hpr.out_gate
  have ho_top : evalDagGate x0 d o.val o.isLt = .top := by
    have h := hpr.eval_top; unfold evalDag at h; rw [ho] at h; exact (Mk.invPBool_eq_top_iff fo _).mp h
  -- Backward induction on `d.size - 1 - i.val`!
  have hback : ∀ (rem : Nat) (i : Fin d.size), d.size - 1 - i.val ≤ rem → q.val < i.val →
      evalDagGate x0 d i.val i.isLt = .top := by
    intro rem; induction rem with
    | zero =>
        intro i hrem hqi
        have hie : i = o := by
          by_cases h : i = o
          · exact h
          · exfalso
            have hpos := hpr.outdeg_pos o fo ho i h
            unfold outdeg at hpos
            have hsum0 : sumNat (fun j : Fin d.size => refUsesGate i.val (d.lhs j) + refUsesGate i.val (d.rhs j)) (List.finRange d.size) = 0 := by
              rw [sumNat_eq_zero_iff]; intro j _
              have hjlt : j.val ≤ i.val := by have := j.isLt; omega
              have h1 : refUsesGate i.val (d.lhs j) = 0 := by
                cases hl : d.lhs j with
                | inp _ _ => rfl
                | gate u _ => simp [refUsesGate, show u.val ≠ i.val by have := u.isLt; omega]
              have h2 : refUsesGate i.val (d.rhs j) = 0 := by
                cases hr : d.rhs j with
                | inp _ _ => rfl
                | gate u _ => simp [refUsesGate, show u.val ≠ i.val by have := u.isLt; omega]
              omega
            have hout0 : refUsesGate i.val d.out = 0 := by
              rw [ho]; simp [refUsesGate, show o.val ≠ i.val by intro h'; exact h (Fin.ext h'.symm)]
            omega
        subst hie; exact ho_top
    | succ rem ih =>
        intro i hrem hqi
        by_cases hio : i = o
        · subst hio; exact ho_top
        · by_cases ht : evalDagGate x0 d i.val i.isLt = .top
          · exact ht
          · exfalso
            have hpos := hpr.outdeg_pos o fo ho i hio
            have hout0 : refUsesGate i.val d.out = 0 := by
              rw [ho]; simp [refUsesGate, show o.val ≠ i.val by intro h'; exact hio (Fin.ext h'.symm)]
            unfold outdeg at hpos
            have hsum_pos : 0 < sumNat (fun j : Fin d.size => refUsesGate i.val (d.lhs j) + refUsesGate i.val (d.rhs j)) (List.finRange d.size) := by omega
            have hex : ∃ j : Fin d.size, 0 < refUsesGate i.val (d.lhs j) + refUsesGate i.val (d.rhs j) := by
              rcases all_true_or_false (fun j : Fin d.size => decide (refUsesGate i.val (d.lhs j) + refUsesGate i.val (d.rhs j) = 0)) (List.finRange d.size) with hall | ⟨j, _, hj⟩
              · exfalso
                have hz : sumNat (fun j : Fin d.size => refUsesGate i.val (d.lhs j) + refUsesGate i.val (d.rhs j)) (List.finRange d.size) = 0 :=
                  (sumNat_eq_zero_iff _ _).mpr (fun j hj => decide_eq_true_iff.mp (hall j hj))
                omega
              · exact ⟨j, by have := decide_eq_false_iff_not.mp hj; omega⟩
            obtain ⟨j, hjpos⟩ := hex
            have hij : i.val < j.val := by
              by_cases hl : 0 < refUsesGate i.val (d.lhs j)
              · cases hlu : d.lhs j with
                | inp _ _ => rw [hlu] at hl; simp [refUsesGate] at hl
                | gate u _ =>
                    rw [hlu] at hl; simp only [refUsesGate] at hl
                    by_cases he : u.val = i.val; rw [← he]; exact u.isLt; simp [he] at hl
              · have hr : 0 < refUsesGate i.val (d.rhs j) := by omega
                cases hru : d.rhs j with
                | inp _ _ => rw [hru] at hr; simp [refUsesGate] at hr
                | gate u _ =>
                    rw [hru] at hr; simp only [refUsesGate] at hr
                    by_cases he : u.val = i.val; rw [← he]; exact u.isLt; simp [he] at hr
            have hj_top : evalDagGate x0 d j.val j.isLt = .top := ih j (by omega) (by omega)
            have hj_nj : d.isJoin j = false := by
              cases hjj : d.isJoin j with
              | false => rfl
              | true => exfalso; have := hlast j hjj; omega
            -- Since `j` is `.top`-target and not a join, `j` must be `M_tt`, so both operands of `j` are `.top`!
            rcases pruned_gate_cases hpr j with ⟨hjj, _⟩ | ⟨hmtt, _⟩ | ⟨_, ha⟩ | ⟨_, ha⟩
            · rw [hj_nj] at hjj; cases hjj
            · simp only [isMttGate, Bool.and_eq_true, decide_eq_true_eq] at hmtt
              by_cases hl : 0 < refUsesGate i.val (d.lhs j)
              · cases hlu : d.lhs j with
                | inp _ _ => rw [hlu] at hl; simp [refUsesGate] at hl
                | gate u f =>
                    rw [hlu] at hl; simp only [refUsesGate] at hl
                    have he : u.val = i.val := by by_cases h' : u.val = i.val; exact h'; simp [h'] at hl
                    have htop_u : evalDagGate x0 d u.val (Nat.lt_trans u.isLt j.isLt) = .top := by
                      have h' := hmtt.1.2; rw [hlu] at h'; exact (Mk.invPBool_eq_top_iff f _).mp h'
                    have hui : (⟨u.val, Nat.lt_trans u.isLt j.isLt⟩ : Fin d.size) = i := Fin.ext he
                    rw [show evalDagGate x0 d i.val i.isLt = evalDagGate x0 d u.val (Nat.lt_trans u.isLt j.isLt) from by cases hui; rfl] at ht
                    exact ht htop_u
              · have hr : 0 < refUsesGate i.val (d.rhs j) := by omega
                cases hru : d.rhs j with
                | inp _ _ => rw [hru] at hr; simp [refUsesGate] at hr
                | gate u f =>
                    rw [hru] at hr; simp only [refUsesGate] at hr
                    have he : u.val = i.val := by by_cases h' : u.val = i.val; exact h'; simp [h'] at hr
                    have htop_u : evalDagGate x0 d u.val (Nat.lt_trans u.isLt j.isLt) = .top := by
                      have h' := hmtt.2; rw [hru] at h'; exact (Mk.invPBool_eq_top_iff f _).mp h'
                    have hui : (⟨u.val, Nat.lt_trans u.isLt j.isLt⟩ : Fin d.size) = i := Fin.ext he
                    rw [show evalDagGate x0 d i.val i.isLt = evalDagGate x0 d u.val (Nat.lt_trans u.isLt j.isLt) from by cases hui; rfl] at ht
                    exact ht htop_u
            · rw [hj_top] at ha; cases ha
            · rw [hj_top] at ha; cases ha
  exact fun i hqi => hback d.size i (by omega) hqi

/-- **Lemma B(1) (Isolated Last Join Obstruction — regardless of `F_top`)**:
    In a target-pruned `IsLeafP` DAG `d`, if `q` is the LAST join gate (`∀ i, d.isJoin i → i ≤ q`),
    there CANNOT be a word `xw` with `evalDag xw d = .bot`, `evalDagGate xw d q = c` (carrier atom),
    and every `.top`-target gate `< q` evaluating to `.top` at `xw`. -/
theorem lemma_B_isolated_last_join {k N : Nat} {x0 xw : Fin N → Mk k} {d : Dag N}
    (hx0 : ∀ v : Fin N, Mk.isCarrierAtom (x0 v))
    (hpr : IsTargetPruned x0 d) (hlp : d.IsLeafP)
    (q : Fin d.size) (_hjq : d.isJoin q = true)
    (hlast : ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q.val)
    (c : Mk k) (hc : c.isCarrierAtom)
    (hq_val : evalDagGate xw d q.val q.isLt = c)
    (hprev_top : ∀ i : Fin d.size, i.val < q.val → evalDagGate x0 d i.val i.isLt = .top →
      evalDagGate xw d i.val i.isLt = .top)
    (hbot : evalDag xw d = .bot) : False := by
  have hin : ∀ (m : Nat) (hm : m < d.size), evalDagGate x0 d m hm = .top →
      Mk.inUp c (evalDagGate xw d m hm) = true := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm hm_top
        by_cases hlt : m < q.val
        · rw [hprev_top ⟨m, hm⟩ hlt hm_top]; simp [Mk.inUp]
        · by_cases heq : m = q.val
          · subst heq; rw [hq_val]; simp [Mk.inUp]
          · have hgt : q.val < m := by omega
            have hnj : d.isJoin ⟨m, hm⟩ = false := by
              cases h : d.isJoin ⟨m, hm⟩ with
              | false => rfl
              | true => exfalso; have := hlast ⟨m, hm⟩ h; dsimp at this; omega
            rcases pruned_gate_cases hpr ⟨m, hm⟩ with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨_, ha⟩ | ⟨_, ha⟩
            · rw [hnj] at hj; cases hj
            · simp only [isMttGate, Bool.and_eq_true, decide_eq_true_eq] at hmtt
              have href_in : ∀ (ref : DagRef N m), ref.isLeafP →
                  evalDagRef x0 d (Nat.le_of_lt hm) ref = .top →
                  Mk.inUp c (evalDagRef xw d (Nat.le_of_lt hm) ref) = true := by
                intro ref hrl hrt
                cases ref with
                | inp v f =>
                    exfalso
                    have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (hx0 v)
                    simp only [evalDagRef] at hrt; rw [hrt] at ha; cases ha
                | gate u f =>
                    dsimp only [DagRef.isLeafP] at hrl; subst hrl
                    simp only [evalDagRef, Mk.invPBool] at hrt ⊢
                    exact ih u.val u.isLt (Nat.lt_trans u.isLt hm) hrt
              rw [evalDagGate_eq xw d ⟨m, hm⟩, hnj]; simp only [Bool.false_eq_true, ite_false]
              rw [Mk.inUp_meet _ _ _ hc, Bool.and_eq_true]
              exact ⟨href_in _ (hlp.1 ⟨m, hm⟩).1 hmtt.1.2, href_in _ (hlp.1 ⟨m, hm⟩).2 hmtt.2⟩
            · rw [hm_top] at ha; cases ha
            · rw [hm_top] at ha; cases ha
  obtain ⟨o, fo, ho⟩ := hpr.out_gate
  have hfo : fo = false := by have h := hlp.2; rw [ho] at h; exact h
  subst hfo
  have ho_top : evalDagGate x0 d o.val o.isLt = .top := by
    have h := hpr.eval_top; unfold evalDag at h; rw [ho] at h; exact h
  have ho_in := hin o.val o.isLt ho_top
  unfold evalDag at hbot; rw [ho] at hbot; simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hbot
  rw [hbot] at ho_in; cases c <;> simp [Mk.inUp, Mk.isCarrierAtom] at hc ho_in

/-- Helper: if a `.top`-target gate `q2` (`q1 < q2`) is the LAST join, and at `xw` every
    `.top`-target gate `< q2` that is NOT consumed `< q2` (or more simply every `.top`-target gate
    `< q2` with `depFromGate d q1 = false`) evaluates to `.top`, and `evalDagGate xw d q2 ∈ ↑c`
    for a carrier atom `c`, AND no `.top`-target gate `< q2` with `depFromGate d q1 = true` is
    referenced at/after `q2` or by `d.out`, then `evalDag xw d ∈ ↑c` (contradicting `= .bot`)! -/
private theorem finish_after_last_join_no_dep_escape {k N : Nat} {x0 xw : Fin N → Mk k} {d : Dag N}
    (hx0 : ∀ v : Fin N, Mk.isCarrierAtom (x0 v))
    (hpr : IsTargetPruned x0 d) (hlp : d.IsLeafP)
    (q1 q2 : Fin d.size) (_hq12 : q1.val < q2.val)
    (hlast : ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q2.val)
    (hno_esc : ∀ t : Fin d.size, t.val < q2.val → evalDagGate x0 d t.val t.isLt = .top →
      depFromGate d q1 t.val = true →
      refUsesGate t.val d.out = 0 ∧
      ∀ g2 : Fin d.size, q2.val ≤ g2.val → refUsesGate t.val (d.lhs g2) = 0 ∧ refUsesGate t.val (d.rhs g2) = 0)
    (hind_top : ∀ t : Fin d.size, t.val < q2.val → evalDagGate x0 d t.val t.isLt = .top →
      depFromGate d q1 t.val = false → evalDagGate xw d t.val t.isLt = .top)
    (c : Mk k) (hc : c.isCarrierAtom)
    (hq2_in : Mk.inUp c (evalDagGate xw d q2.val q2.isLt) = true)
    (hbot : evalDag xw d = .bot) : False := by
  have hin : ∀ (m : Nat) (hm : m < d.size), q2.val ≤ m → evalDagGate x0 d m hm = .top →
      Mk.inUp c (evalDagGate xw d m hm) = true := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm hge hm_top
        by_cases heq : m = q2.val
        · subst heq; exact hq2_in
        · have hgt : q2.val < m := by omega
          have hnj : d.isJoin ⟨m, hm⟩ = false := by
            cases h : d.isJoin ⟨m, hm⟩ with
            | false => rfl
            | true => exfalso; have := hlast ⟨m, hm⟩ h; dsimp at this; omega
          rcases pruned_gate_cases hpr ⟨m, hm⟩ with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨_, ha⟩ | ⟨_, ha⟩
          · rw [hnj] at hj; cases hj
          · simp only [isMttGate, Bool.and_eq_true, decide_eq_true_eq] at hmtt
            have href_in : ∀ (ref : DagRef N m),
                (ref = d.lhs ⟨m, hm⟩ ∨ ref = d.rhs ⟨m, hm⟩) → ref.isLeafP →
                evalDagRef x0 d (Nat.le_of_lt hm) ref = .top →
                Mk.inUp c (evalDagRef xw d (Nat.le_of_lt hm) ref) = true := by
              intro ref hlr hrl hrt
              cases ref with
              | inp v f =>
                  exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (hx0 v)
                  simp only [evalDagRef] at hrt; rw [hrt] at ha; cases ha
              | gate u f =>
                  dsimp only [DagRef.isLeafP] at hrl; subst hrl
                  simp only [evalDagRef, Mk.invPBool] at hrt ⊢
                  by_cases hu_ge : q2.val ≤ u.val
                  · exact ih u.val u.isLt (Nat.lt_trans u.isLt hm) hu_ge hrt
                  · have hu_lt : u.val < q2.val := by omega
                    let u' : Fin d.size := ⟨u.val, Nat.lt_trans u.isLt hm⟩
                    have hndep : depFromGate d q1 u'.val = false := by
                      cases hdu : depFromGate d q1 u'.val with
                      | false => rfl
                      | true =>
                          exfalso
                          have ⟨hl0, hr0⟩ := (hno_esc u' hu_lt hrt hdu).2 ⟨m, hm⟩ hge
                          rcases hlr with hEq | hEq
                          · rw [← hEq] at hl0; simp [refUsesGate, u'] at hl0
                          · rw [← hEq] at hr0; simp [refUsesGate, u'] at hr0
                    rw [hind_top u' hu_lt hrt hndep]; simp [Mk.inUp]
            rw [evalDagGate_eq xw d ⟨m, hm⟩, hnj]; simp only [Bool.false_eq_true, ite_false]
            rw [Mk.inUp_meet _ _ _ hc, Bool.and_eq_true]
            exact ⟨href_in _ (Or.inl rfl) (hlp.1 ⟨m, hm⟩).1 hmtt.1.2,
                   href_in _ (Or.inr rfl) (hlp.1 ⟨m, hm⟩).2 hmtt.2⟩
          · rw [hm_top] at ha; cases ha
          · rw [hm_top] at ha; cases ha
  obtain ⟨o, fo, ho⟩ := hpr.out_gate
  have hfo : fo = false := by have h := hlp.2; rw [ho] at h; exact h
  subst hfo
  have ho_top : evalDagGate x0 d o.val o.isLt = .top := by
    have h := hpr.eval_top; unfold evalDag at h; rw [ho] at h; exact h
  have ho_in : Mk.inUp c (evalDagGate xw d o.val o.isLt) = true := by
    by_cases hge : q2.val ≤ o.val
    · exact hin o.val o.isLt hge ho_top
    · have ho_lt : o.val < q2.val := by omega
      have hndep : depFromGate d q1 o.val = false := by
        cases hdo : depFromGate d q1 o.val with
        | false => rfl
        | true =>
            exfalso
            have ho0 := (hno_esc o ho_lt ho_top hdo).1
            rw [ho] at ho0; simp [refUsesGate] at ho0
      rw [hind_top o ho_lt ho_top hndep]; simp [Mk.inUp]
  unfold evalDag at hbot; rw [ho] at hbot; simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hbot
  rw [hbot] at ho_in; cases c <;> simp [Mk.inUp, Mk.isCarrierAtom] at hc ho_in

/-- **Lemma B(2) & (3) (Isolated Penultimate Join Obstruction under Local `outdeg = 1`)**:
    In a target-pruned `IsLeafP` DAG `d`, let `q1 < q2` be the LAST TWO joins
    (`∀ i, d.isJoin i → i ≤ q1 ∨ i = q2`). Suppose every `.top`-target gate `t` in `[q1, q2)`
    depending on `q1` has `outdeg d t = 1` (in particular, this holds whenever `F_top = 0`, or
    whenever no `.top`-target gate at or downstream of `q1` before `q2` has excess fan-out).
    Then there CANNOT be a word `xw` with:
      - `evalDag xw d = .bot`,
      - `evalDagGate xw d q1 = c` for a carrier atom `c`,
      - every `.top`-target gate `< q2` independent of `q1` evaluates to `.top` at `xw`,
      - every atom-target wire `< q2` independent of `q1` evaluates to a carrier atom at `xw`
        (and if BOTH arms of `q2` are independent of `q1`, then `evalDagGate xw d q2 = .top` or `∈ ↑c`). -/
theorem lemma_B_isolated_penultimate_join {k N : Nat} {x0 xw : Fin N → Mk k} {d : Dag N}
    (hx0 : ∀ v : Fin N, Mk.isCarrierAtom (x0 v))
    (hpr : IsTargetPruned x0 d) (hlp : d.IsLeafP)
    (q1 q2 : Fin d.size) (hjq1 : d.isJoin q1 = true) (hjq2 : d.isJoin q2 = true)
    (hq12 : q1.val < q2.val)
    (hlast2 : ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q1.val ∨ i = q2)
    (hout1 : ∀ t : Fin d.size, q1.val ≤ t.val → t.val < q2.val →
      evalDagGate x0 d t.val t.isLt = .top → depFromGate d q1 t.val = true → outdeg d t = 1)
    (c : Mk k) (hc : c.isCarrierAtom)
    (hq1_val : evalDagGate xw d q1.val q1.isLt = c)
    (hind_top : ∀ t : Fin d.size, t.val < q2.val → evalDagGate x0 d t.val t.isLt = .top →
      depFromGate d q1 t.val = false → evalDagGate xw d t.val t.isLt = .top)
    (hind_lhs : refDepFrom d q1 (d.lhs q2) = false →
      (evalDagRef xw d (Nat.le_of_lt q2.isLt) (d.lhs q2)).isCarrierAtom)
    (hind_rhs : refDepFrom d q1 (d.rhs q2) = false →
      (evalDagRef xw d (Nat.le_of_lt q2.isLt) (d.rhs q2)).isCarrierAtom)
    (hq2_ind_in : refDepFrom d q1 (d.lhs q2) = false → refDepFrom d q1 (d.rhs q2) = false →
      Mk.inUp c (evalDagGate xw d q2.val q2.isLt) = true)
    (hbot : evalDag xw d = .bot) : False := by
  have hq1_top : evalDagGate x0 d q1.val q1.isLt = .top := by
    have ⟨ha1, ha2, hne⟩ := hpr.join_atoms q1 hjq1
    rw [evalDagGate_eq x0 d q1, hjq1]; simp only [ite_true]; exact Mk.join_ne_atoms _ _ ha1 ha2 hne
  have hno_join : ∀ i : Fin d.size, q1.val < i.val → i.val < q2.val →
      d.isJoin i = true → depFromGate d q1 i.val = false := by
    intro i h1 h2 h
    exfalso
    rcases hlast2 i h with hle | heq
    · omega
    · subst heq; omega
  have hlast : ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q2.val := by
    intro i hi; rcases hlast2 i hi with hle | rfl <;> omega
  rcases local_top_fanout_one_taint hpr hlp q1 hq1_top q2.val (Nat.le_of_lt q2.isLt) hq12 hno_join hout1 with
    ⟨hno_atom, ⟨t_end, _, _, _, _, _⟩⟩ | ⟨hno_esc, ⟨a0, _, hatom_col⟩⟩
  · -- Case (a): NO atom-target gate `< q2` depends on `q1`, so BOTH arms of `q2` are independent of `q1`!
    have hndep_arm : ∀ (ref : DagRef N q2.val),
        (evalDagRef x0 d (Nat.le_of_lt q2.isLt) ref).isCarrierAtom →
        refDepFrom d q1 ref = false := by
      intro ref hrat; cases ref with
      | inp _ _ => rfl
      | gate u f =>
          dsimp only [refDepFrom]
          have hu_nt : evalDagGate x0 d u.val (Nat.lt_trans u.isLt q2.isLt) ≠ .top := by
            intro ht; simp only [evalDagRef, ht, Mk.invPBool_top] at hrat; cases hrat
          exact hno_atom ⟨u.val, Nat.lt_trans u.isLt q2.isLt⟩ u.isLt hu_nt
    have ⟨ha1, ha2, _⟩ := hpr.join_atoms q2 hjq2
    have hq2_in_w : Mk.inUp c (evalDagGate xw d q2.val q2.isLt) = true :=
      hq2_ind_in (hndep_arm _ ha1) (hndep_arm _ ha2)
    -- Now EVERY `.top`-target gate in `d` evaluates to `∈ ↑c` at `xw`!
    have hin : ∀ (m : Nat) (hm : m < d.size), evalDagGate x0 d m hm = .top →
        Mk.inUp c (evalDagGate xw d m hm) = true := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ih =>
          intro hm hm_top
          by_cases heq1 : m = q1.val
          · subst heq1; rw [hq1_val]; simp [Mk.inUp]
          · by_cases heq2 : m = q2.val
            · subst heq2; exact hq2_in_w
            · by_cases hlt : m < q1.val
              · rw [hind_top ⟨m, hm⟩ (by dsimp; omega) hm_top (depFromGate_lt_false d q1 m hlt)]; simp [Mk.inUp]
              · have hnj : d.isJoin ⟨m, hm⟩ = false := by
                  cases h : d.isJoin ⟨m, hm⟩ with
                  | false => rfl
                  | true =>
                      exfalso
                      rcases hlast2 ⟨m, hm⟩ h with hle | heq
                      · dsimp at hle; omega
                      · exact heq2 (congrArg Fin.val heq)
                rcases pruned_gate_cases hpr ⟨m, hm⟩ with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨_, ha⟩ | ⟨_, ha⟩
                · rw [hnj] at hj; cases hj
                · simp only [isMttGate, Bool.and_eq_true, decide_eq_true_eq] at hmtt
                  have href_in : ∀ (ref : DagRef N m), ref.isLeafP →
                      evalDagRef x0 d (Nat.le_of_lt hm) ref = .top →
                      Mk.inUp c (evalDagRef xw d (Nat.le_of_lt hm) ref) = true := by
                    intro ref hrl hrt
                    cases ref with
                    | inp v f =>
                        exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (hx0 v)
                        simp only [evalDagRef] at hrt; rw [hrt] at ha; cases ha
                    | gate u f =>
                        dsimp only [DagRef.isLeafP] at hrl; subst hrl
                        simp only [evalDagRef, Mk.invPBool] at hrt ⊢
                        exact ih u.val u.isLt (Nat.lt_trans u.isLt hm) hrt
                  rw [evalDagGate_eq xw d ⟨m, hm⟩, hnj]; simp only [Bool.false_eq_true, ite_false]
                  rw [Mk.inUp_meet _ _ _ hc, Bool.and_eq_true]
                  exact ⟨href_in _ (hlp.1 ⟨m, hm⟩).1 hmtt.1.2, href_in _ (hlp.1 ⟨m, hm⟩).2 hmtt.2⟩
                · rw [hm_top] at ha; cases ha
                · rw [hm_top] at ha; cases ha
    obtain ⟨o, fo, ho⟩ := hpr.out_gate
    have hfo : fo = false := by have h := hlp.2; rw [ho] at h; exact h
    subst hfo
    have ho_top : evalDagGate x0 d o.val o.isLt = .top := by
      have h := hpr.eval_top; unfold evalDag at h; rw [ho] at h; exact h
    have ho_in := hin o.val o.isLt ho_top
    unfold evalDag at hbot; rw [ho] at hbot; simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hbot
    rw [hbot] at ho_in; cases c <;> simp [Mk.inUp, Mk.isCarrierAtom] at hc ho_in
  · -- Case (b): single-color atomic capture (`a0`); at least one arm of `q2` has target `≠ a0`!
    have ⟨ha1, ha2, hne12⟩ := hpr.join_atoms q2 hjq2
    have hndep_of_ne : ∀ (ref : DagRef N q2.val), ref.isLeafP →
        (evalDagRef x0 d (Nat.le_of_lt q2.isLt) ref).isCarrierAtom →
        evalDagRef x0 d (Nat.le_of_lt q2.isLt) ref ≠ a0 →
        refDepFrom d q1 ref = false := by
      intro ref hrl hrat hne; cases ref with
      | inp _ _ => rfl
      | gate u f =>
          dsimp only [DagRef.isLeafP] at hrl; subst hrl
          dsimp only [refDepFrom]
          simp only [evalDagRef, Mk.invPBool] at hrat hne
          cases hdu : depFromGate d q1 u.val with
          | false => rfl
          | true =>
              exfalso
              have hu_nt : evalDagGate x0 d u.val (Nat.lt_trans u.isLt q2.isLt) ≠ .top := by
                intro ht; rw [ht] at hrat; cases hrat
              exact hne (hatom_col ⟨u.val, Nat.lt_trans u.isLt q2.isLt⟩ u.isLt hu_nt hdu)
    -- Pick the arm of `q2` whose target atom is `≠ a0`.
    have hex_arm : ∃ a1 : Mk k, a1.isCarrierAtom ∧ Mk.inUp a1 (evalDagGate xw d q2.val q2.isLt) = true := by
      by_cases hl_ne : evalDagRef x0 d (Nat.le_of_lt q2.isLt) (d.lhs q2) ≠ a0
      · have hnd := hndep_of_ne (d.lhs q2) (hlp.1 q2).1 ha1 hl_ne
        have hat := hind_lhs hnd
        refine ⟨evalDagRef xw d (Nat.le_of_lt q2.isLt) (d.lhs q2), hat, ?_⟩
        rw [evalDagGate_eq xw d q2, hjq2]; simp only [ite_true]
        exact Mk.inUp_join_of_left _ _ _ hat (by simp [Mk.inUp])
      · have hr_ne : evalDagRef x0 d (Nat.le_of_lt q2.isLt) (d.rhs q2) ≠ a0 := by
          intro h; apply hne12
          have hl_eq : evalDagRef x0 d (Nat.le_of_lt q2.isLt) (d.lhs q2) = a0 := by
            by_cases h' : evalDagRef x0 d (Nat.le_of_lt q2.isLt) (d.lhs q2) = a0
            · exact h'
            · exact absurd h' hl_ne
          exact hl_eq.trans h.symm
        have hnd := hndep_of_ne (d.rhs q2) (hlp.1 q2).2 ha2 hr_ne
        have hat := hind_rhs hnd
        refine ⟨evalDagRef xw d (Nat.le_of_lt q2.isLt) (d.rhs q2), hat, ?_⟩
        rw [evalDagGate_eq xw d q2, hjq2]; simp only [ite_true]
        exact Mk.inUp_join_of_right _ _ _ hat (by simp [Mk.inUp])
    obtain ⟨a1, ha1_at, hq2_in⟩ := hex_arm
    exact finish_after_last_join_no_dep_escape hx0 hpr hlp q1 q2 hq12 hlast hno_esc hind_top a1 ha1_at hq2_in hbot

/-- Helper: extract the unique largest join gate in a nonempty pruned DAG. -/
theorem exists_last_join {k N : Nat} {x0 : Fin N → Mk k} {d : Dag N}
    (hx0 : ∀ v : Fin N, Mk.isCarrierAtom (x0 v)) (hpr : IsTargetPruned x0 d) :
    ∃ q : Fin d.size, d.isJoin q = true ∧ ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q.val := by
  have hjpos := pruned_joins_pos hx0 hpr
  obtain ⟨j0, _, hj0⟩ := (countP_pos_iff_exists _ _).mp (by omega : 0 < countJoins d)
  have hmax : ∀ (rem : Nat), (∃ j : Fin d.size, d.size - 1 - j.val ≤ rem ∧ d.isJoin j = true) →
      ∃ q : Fin d.size, d.isJoin q = true ∧ ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q.val := by
    intro rem; induction rem with
    | zero => intro ⟨j, hj, hjj⟩; exact ⟨j, hjj, fun i _ => by have := i.isLt; omega⟩
    | succ rem ih =>
        intro ⟨j, hj, hjj⟩
        by_cases hex' : (List.finRange d.size).any (fun u => decide (d.size - 1 - u.val ≤ rem) && d.isJoin u) = true
        · obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hex'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
          exact ih ⟨u, hu.1, hu.2⟩
        · refine ⟨j, hjj, fun u hu => ?_⟩
          by_cases hle : u.val ≤ j.val
          · exact hle
          · exfalso; exact hex' (List.any_eq_true.mpr ⟨u, List.mem_finRange u, by
              simp only [hu, Bool.and_true, decide_eq_true_eq]; omega⟩)
  exact hmax d.size ⟨j0, by omega, hj0⟩

/-- Helper: extract the penultimate join gate when `2 ≤ countJoins d`. -/
theorem exists_penultimate_join {N : Nat} {d : Dag N}
    (q2 : Fin d.size) (_hjq2 : d.isJoin q2 = true)
    (hlast : ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q2.val)
    (hj2 : 2 ≤ countJoins d) :
    ∃ q1 : Fin d.size, d.isJoin q1 = true ∧ q1.val < q2.val ∧
      ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q1.val ∨ i = q2 := by
  have hex_lt : ∃ j : Fin d.size, j.val < q2.val ∧ d.isJoin j = true := by
    rcases all_true_or_false (fun i : Fin d.size => decide (i = q2) || !(d.isJoin i)) (List.finRange d.size) with hall | ⟨j, _, hj⟩
    · exfalso
      have hle1 : countJoins d ≤ (List.finRange d.size).countP (fun i => decide (i = q2)) := by
        unfold countJoins; apply countP_le_of_imp; intro i hi hji
        have h := hall i hi; rw [hji] at h; simpa using h
      rw [countP_eq_beq_of_mem q2 _ (List.nodup_finRange _) (List.mem_finRange q2)] at hle1; omega
    · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at hj
      have hle := hlast j hj.2
      have hne : j.val ≠ q2.val := fun h => hj.1 (Fin.ext h)
      exact ⟨j, by omega, hj.2⟩
  obtain ⟨j0, hj0lt, hj0⟩ := hex_lt
  have hmax : ∀ (rem : Nat), (∃ j : Fin d.size, q2.val - 1 - j.val ≤ rem ∧ j.val < q2.val ∧ d.isJoin j = true) →
      ∃ q1 : Fin d.size, d.isJoin q1 = true ∧ q1.val < q2.val ∧
        ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q1.val ∨ i = q2 := by
    intro rem; induction rem with
    | zero =>
        intro ⟨j, hj, hjlt, hjj⟩
        refine ⟨j, hjj, hjlt, fun i hi => ?_⟩
        by_cases h : i = q2
        · exact Or.inr h
        · left; have hle := hlast i hi; have hne : i.val ≠ q2.val := fun h' => h (Fin.ext h'); omega
    | succ rem ih =>
        intro ⟨j, hj, hjlt, hjj⟩
        by_cases hex' : (List.finRange d.size).any (fun u => decide (q2.val - 1 - u.val ≤ rem ∧ u.val < q2.val) && d.isJoin u) = true
        · obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hex'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
          exact ih ⟨u, hu.1.1, hu.1.2, hu.2⟩
        · refine ⟨j, hjj, hjlt, fun u hu => ?_⟩
          by_cases h : u = q2
          · exact Or.inr h
          · left
            by_cases hle : u.val ≤ j.val
            · exact hle
            · exfalso
              have hle2 := hlast u hu; have hne : u.val ≠ q2.val := fun h' => h (Fin.ext h')
              exact hex' (List.any_eq_true.mpr ⟨u, List.mem_finRange u, by
                simp only [hu, Bool.and_true, decide_eq_true_eq]; exact ⟨by omega, by omega⟩⟩)
  exact hmax q2.val ⟨j0, by omega, hj0lt, hj0⟩

/-! ### 4. Standard Isolation Tests (Merge, Erasure, Bad Neutral) & Theorem C -/

/-- Under a map `φ : Mk k → Mk k` commuting with `invPBool` and sending carrier atoms to carrier
    atoms, if `φ` preserves `Mk.meet` on `Mk k`, and `xw` satisfies `xw v = φ (x0 v)` on all
    inputs, and EVERY join gate `j` with `j.val < bound` and `depFromGate d q j = false` satisfies
    `φ (join u v) = join (φ u) (φ v)` (i.e. `φ` does not collapse `j`'s two target arms), then
    EVERY gate `m < bound` with `depFromGate d q m = false` satisfies
    `evalDagGate xw d m = φ (evalDagGate x0 d m)`! -/
theorem eval_eq_map_of_not_dep {k N : Nat} {d : Dag N} {x0 xw : Fin N → Mk k}
    (φ : Mk k → Mk k)
    (hφ_p : ∀ f u, φ (Mk.invPBool f u) = Mk.invPBool f (φ u))
    (hφ_m : ∀ u v, φ (Mk.meet u v) = Mk.meet (φ u) (φ v))
    (hinp : ∀ v : Fin N, xw v = φ (x0 v))
    (q : Fin d.size) (bound : Nat) (_hbound : bound ≤ d.size)
    (hjoin_pres : ∀ i : Fin d.size, i.val < bound → d.isJoin i = true →
      depFromGate d q i.val = false →
      φ (Mk.join (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
                 (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i))) =
      Mk.join (φ (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i)))
              (φ (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)))) :
    ∀ (m : Nat) (hm : m < d.size), m < bound → depFromGate d q m = false →
      evalDagGate xw d m hm = φ (evalDagGate x0 d m hm) := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
      intro hm hmb hndep
      have hdeq := hndep
      rw [depFromGate_eq d q ⟨m, hm⟩] at hdeq
      have hne_mq : m ≠ q.val := by intro h; subst h; simp at hdeq
      simp only [hne_mq, ite_false, Bool.or_eq_false_iff] at hdeq
      have href : ∀ (ref : DagRef N m),
          refDepFrom d q ref = false →
          evalDagRef xw d (Nat.le_of_lt hm) ref = φ (evalDagRef x0 d (Nat.le_of_lt hm) ref) := by
        intro ref hrf; cases ref with
        | inp v f => simp only [evalDagRef, hinp, hφ_p]
        | gate u f =>
            simp only [evalDagRef]
            rw [ih u.val u.isLt (Nat.lt_trans u.isLt hm) (Nat.lt_trans u.isLt hmb) hrf, hφ_p]
      have hl := href (d.lhs ⟨m, hm⟩) hdeq.1
      have hr := href (d.rhs ⟨m, hm⟩) hdeq.2
      rw [evalDagGate_eq xw d ⟨m, hm⟩, evalDagGate_eq x0 d ⟨m, hm⟩]
      cases hj : d.isJoin ⟨m, hm⟩ with
      | false => simp only [Bool.false_eq_true, ite_false]; rw [hl, hr, hφ_m]
      | true =>
          simp only [ite_true]; rw [hl, hr]
          exact (hjoin_pres ⟨m, hm⟩ hmb hj hndep).symm

/-- `mergeMkMap` preserves `Mk.meet` on all of `Mk k`? Wait: on distinct atoms merged together,
    `mergeMkMap (meet a b) = mergeMkMap bot = bot`, while `meet (mergeMkMap a) (mergeMkMap b) = a' ≠ bot`!
    On a TARGET-PRUNED DAG, every `M_tt`, `M_ta`, `M_aa` gate has target inputs `(⊤, ⊤)`, `(⊤, a)`,
    `(a, ⊤)`, or `(a, a)`, on ALL of which `mergeMkMap` AND `eraseMkMap` preserve `Mk.meet` EXACTLY! -/
theorem eval_eq_map_pruned_of_not_dep {k N : Nat} {d : Dag N} {x0 xw : Fin N → Mk k}
    (hpr : IsTargetPruned x0 d)
    (φ : Mk k → Mk k) (hφ_top : φ .top = .top)
    (hφ_p : ∀ f u, φ (Mk.invPBool f u) = Mk.invPBool f (φ u))
    (hinp : ∀ v : Fin N, xw v = φ (x0 v))
    (q : Fin d.size) (bound : Nat) (_hbound : bound ≤ d.size)
    (hjoin_pres : ∀ i : Fin d.size, i.val < bound → d.isJoin i = true →
      depFromGate d q i.val = false →
      φ (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i)) ≠
      φ (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)))
    (hφ_at : ∀ u : Mk k, u.isCarrierAtom → (φ u).isCarrierAtom) :
    ∀ (m : Nat) (hm : m < d.size), m < bound → depFromGate d q m = false →
      evalDagGate xw d m hm = φ (evalDagGate x0 d m hm) := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
      intro hm hmb hndep
      have hdeq := hndep
      rw [depFromGate_eq d q ⟨m, hm⟩] at hdeq
      have hne_mq : m ≠ q.val := by intro h; subst h; simp at hdeq
      simp only [hne_mq, ite_false, Bool.or_eq_false_iff] at hdeq
      have href : ∀ (ref : DagRef N m),
          refDepFrom d q ref = false →
          evalDagRef xw d (Nat.le_of_lt hm) ref = φ (evalDagRef x0 d (Nat.le_of_lt hm) ref) := by
        intro ref hrf; cases ref with
        | inp v f => simp only [evalDagRef, hinp, hφ_p]
        | gate u f =>
            simp only [evalDagRef]
            rw [ih u.val u.isLt (Nat.lt_trans u.isLt hm) (Nat.lt_trans u.isLt hmb) hrf, hφ_p]
      have hl := href (d.lhs ⟨m, hm⟩) hdeq.1
      have hr := href (d.rhs ⟨m, hm⟩) hdeq.2
      rcases pruned_gate_cases hpr ⟨m, hm⟩ with ⟨hj, ht⟩ | ⟨hmtt, ht⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
      · rw [evalDagGate_eq xw d ⟨m, hm⟩, hj, hl, hr, ht, hφ_top]
        simp only [ite_true]
        have ⟨ha1, ha2, _⟩ := hpr.join_atoms ⟨m, hm⟩ hj
        exact Mk.join_ne_atoms _ _ (hφ_at _ ha1) (hφ_at _ ha2) (hjoin_pres ⟨m, hm⟩ hmb hj hndep)
      · simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmtt
        rw [evalDagGate_eq xw d ⟨m, hm⟩, hmtt.1.1, hl, hr, hmtt.1.2, hmtt.2, ht, hφ_top]
        simp [Mk.meet_self]
      · simp only [isMtaGate, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hmta
        rw [evalDagGate_eq xw d ⟨m, hm⟩, evalDagGate_eq x0 d ⟨m, hm⟩, hmta.1, hl, hr]
        simp only [Bool.false_eq_true, ite_false]
        rcases hmta.2 with ⟨hlt, _⟩ | ⟨_, hrt⟩
        · rw [hlt, hφ_top, Mk.meet_top_left, Mk.meet_top_left]
        · rw [hrt, hφ_top, Mk.meet_top_right, Mk.meet_top_right]
      · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmaa
        rw [evalDagGate_eq xw d ⟨m, hm⟩, evalDagGate_eq x0 d ⟨m, hm⟩, hmaa.1.1.1, hl, hr, hmaa.2]
        simp [Mk.meet_self]

/-- Helper: under `eval_eq_map_pruned_of_not_dep`, any `ref : DagRef N bound` with
    `refDepFrom d q ref = false` satisfies `evalDagRef xw d ref = φ (evalDagRef x0 d ref)`. -/
private theorem evalRef_eq_map_of_not_dep {k N : Nat} {d : Dag N} {x0 xw : Fin N → Mk k}
    (φ : Mk k → Mk k) (hφ_p : ∀ f u, φ (Mk.invPBool f u) = Mk.invPBool f (φ u))
    (hinp : ∀ v : Fin N, xw v = φ (x0 v))
    (q : Fin d.size) (bound : Nat) (hbound : bound ≤ d.size)
    (heq_g : ∀ (m : Nat) (hm : m < d.size), m < bound → depFromGate d q m = false →
      evalDagGate xw d m hm = φ (evalDagGate x0 d m hm))
    (ref : DagRef N bound) (hnd : refDepFrom d q ref = false) :
    evalDagRef xw d hbound ref = φ (evalDagRef x0 d hbound ref) := by
  cases ref with
  | inp v f => simp only [evalDagRef, hinp, hφ_p]
  | gate u f =>
      simp only [evalDagRef]
      rw [heq_g u.val (Nat.lt_of_lt_of_le u.isLt hbound) u.isLt hnd, hφ_p]

/-- Reusable **Isolation Classifier**:
    In a target-pruned `IsLeafP` guard `d : Dag (n + p)`, call a join `q` **isolated** if there
    exists a required bottom word `xw : Word k n` (so `evalDag xw' d = .bot`) and a carrier atom
    `c` such that `evalDagGate xw' d q = c`, every gate `m` with `depFromGate d q m = false` and
    target `.top` stays `.top` at `xw'`, AND for every join `j ≠ q`:
      - each arm of `j` independent of `q` (`refDepFrom d q arm = false`) evaluates to a carrier
        atom at `xw'`, and
      - if BOTH arms of `j` are independent of `q`, then `evalDagGate xw' d j = .top`. -/
def IsIsolatedJoin {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) (q : Fin d.size) : Prop :=
  let x0 := embed (padNeut p g.rep)
  ∃ (xw : Word k n) (c : Mk k),
    let xw' := embed (padNeut p xw)
    evalDag xw' d = .bot ∧
    c.isCarrierAtom ∧
    evalDagGate xw' d q.val q.isLt = c ∧
    (∀ m : Fin d.size, depFromGate d q m.val = false →
      evalDagGate x0 d m.val m.isLt = .top → evalDagGate xw' d m.val m.isLt = .top) ∧
    (∀ j : Fin d.size, d.isJoin j = true → j ≠ q →
      (refDepFrom d q (d.lhs j) = false → (evalDagRef xw' d (Nat.le_of_lt j.isLt) (d.lhs j)).isCarrierAtom) ∧
      (refDepFrom d q (d.rhs j) = false → (evalDagRef xw' d (Nat.le_of_lt j.isLt) (d.rhs j)).isCarrierAtom) ∧
      (refDepFrom d q (d.lhs j) = false → refDepFrom d q (d.rhs j) = false →
        evalDagGate xw' d j.val j.isLt = .top))

/-- Corollary of Lemma B(1): an isolated join CANNOT be the last join! -/
theorem not_last_of_isolated {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hlp : d.IsLeafP)
    (q : Fin d.size) (hjq : d.isJoin q = true)
    (hlast : ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q.val)
    (hiso : IsIsolatedJoin g d q) : False := by
  obtain ⟨xw, c, hbot, hc, hqv, hpres, _⟩ := hiso
  exact lemma_B_isolated_last_join (fun v => embedAtom_isCarrierAtom _) hd.pruned hlp q hjq hlast c hc hqv
    (fun i hilt ht => hpres i (depFromGate_lt_false d q i.val hilt) ht) hbot

/-- Corollary of Lemma B(2)-(3): an isolated join CANNOT be penultimate when every `.top`-target
    gate in `[q1, q2)` depending on `q1` has `outdeg = 1` (e.g., whenever `F_top = 0`)! -/
theorem not_penultimate_of_isolated {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hlp : d.IsLeafP)
    (q1 q2 : Fin d.size) (hjq1 : d.isJoin q1 = true) (hjq2 : d.isJoin q2 = true)
    (hq12 : q1.val < q2.val)
    (hlast2 : ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q1.val ∨ i = q2)
    (hout1 : ∀ t : Fin d.size, q1.val ≤ t.val → t.val < q2.val →
      evalDagGate (embed (padNeut p g.rep)) d t.val t.isLt = .top →
      depFromGate d q1 t.val = true → outdeg d t = 1)
    (hiso : IsIsolatedJoin g d q1) : False := by
  obtain ⟨xw, c, hbot, hc, hqv, hpres, hj_spec⟩ := hiso
  have hne12 : q2 ≠ q1 := fun h => by subst h; omega
  have ⟨hl_at, hr_at, hj_top⟩ := hj_spec q2 hjq2 hne12
  exact lemma_B_isolated_penultimate_join (fun v => embedAtom_isCarrierAtom _) hd.pruned hlp
    q1 q2 hjq1 hjq2 hq12 hlast2 hout1 c hc hqv
    (fun t _ ht hnd => hpres t hnd ht) hl_at hr_at
    (fun hl hr => by rw [hj_top hl hr]; simp [Mk.inUp]) hbot

/-- **Isolation Test 1 (Unique Cross Join)**:
    If `q` is the UNIQUE join in signed cross bucket `(r1, r2, flip)` (`r1 < r2`, `crossDag = 1`),
    then `q` is isolated via the orbit-merge test `mergeAtomMap oi oj flip`! -/
theorem isolated_of_unique_cross_join {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (r1 r2 : Fin g.blocks) (hlt : r1.val < r2.val) (flip : Bool)
    (q : Fin d.size) (hjq : d.isJoin q = true)
    (hcr_q : isDCrossPair r1.val r2.val flip
      (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.lhs q))
      (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.rhs q)) = true)
    (huniq : crossDag g d r1 r2 flip = 1) :
    IsIsolatedJoin g d q := by
  let x0 := embed (padNeut p g.rep)
  let oi := g.blockOrbit r1
  let oj := g.blockOrbit r2
  have hne_o : oi ≠ oj := fun h => by have := congrArg Fin.val h; dsimp [oi, oj, Cell.blockOrbit] at this; omega
  have hne_r : r1 ≠ r2 := fun h => by have := congrArg Fin.val h; omega
  let xw : Word k n := fun v => mergeAtomMap oi oj flip (g.rep v)
  let φ := mergeMkMap oi oj flip
  have hinp : ∀ v : Fin (n + p), embed (padNeut p xw) v = φ (x0 v) := fun v => by
    simp only [x0, embed, padNeut]; split
    · exact (mergeMkMap_embedAtom oi oj flip _).symm
    · rfl
  have hbot : evalDag (embed (padNeut p xw)) d = .bot := by
    apply hd.bot_off xw
    · exact not_match_of_orbit_merge g hne_r (g.repCoord_inBlock r1) (g.repCoord_inBlock r2) (o := oj) (s1 := flip) (s2 := false)
        (by
          have h1 : (⟨r1.val, Nat.lt_of_lt_of_le r1.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oi := rfl
          simp [xw, mergeAtomMap, g.repCoord_val r1, h1])
        (by
          have h2 : (⟨r2.val, Nat.lt_of_lt_of_le r2.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oj := rfl
          simp [xw, mergeAtomMap, g.repCoord_val r2, h2, hne_o.symm])
    · exact not_disjoint_of_supp_some g (g.repCoord_inB_false r2)
        (by
          have h2 : (⟨r2.val, Nat.lt_of_lt_of_le r2.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oj := rfl
          simp [xw, mergeAtomMap, g.repCoord_val r2, h2, hne_o.symm])
  -- Any join `j ≠ q` cannot lie in bucket `(r1, r2, flip)` (since `crossDag = 1` and `q` is in it).
  have hother_nc : ∀ j : Fin d.size, d.isJoin j = true → j ≠ q →
      isDCrossPair oi.val oj.val flip
        (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j))
        (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) = false := by
    intro j hjj hne
    cases h : isDCrossPair oi.val oj.val flip
        (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j))
        (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) with
    | false => rfl
    | true =>
        exfalso
        have h2 : 2 ≤ crossDag g d r1 r2 flip := by
          unfold crossDag; rw [countP_eq_sumNat]
          have hle := sumNat_le (fun i : Fin d.size => (if i = j then 1 else 0) + (if i = q then 1 else 0))
            (fun i => if d.isJoin i && isDCrossPair r1.val r2.val flip
              (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
              (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) then 1 else 0)
            (List.finRange d.size)
            (fun i _ => by
              by_cases h1 : i = j
              · subst h1; dsimp only [oi, oj, Cell.blockOrbit] at h; simp [hne, hjj, h]
              · by_cases h2 : i = q
                · subst h2; dsimp only [x0]; simp [h1, hjq, hcr_q]
                · simp [h1, h2])
          rw [sumNat_add,
              sumNat_ite_eq_of_mem j 1 _ (List.nodup_finRange _) (List.mem_finRange j),
              sumNat_ite_eq_of_mem q 1 _ (List.nodup_finRange _) (List.mem_finRange q)] at hle
          omega
        omega
  have hjoin_ne : ∀ j : Fin d.size, d.isJoin j = true → j ≠ q →
      φ (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j)) ≠
      φ (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) := by
    intro j hjj hne
    have ⟨ha1, ha2, hne_j⟩ := hd.pruned.join_atoms j hjj
    have hnc := hother_nc j hjj hne
    intro heq
    dsimp only [φ] at heq
    have hjoin := (mergeMkMap_eq_of_not_cross hne_o flip _ _ hnc).2
    rw [heq, Mk.join_self] at hjoin
    have hat := mergeMkMap_isCarrierAtom oi oj flip ha1
    rw [Mk.join_ne_atoms _ _ ha1 ha2 hne_j] at hjoin
    rw [heq, ← hjoin] at hat; cases hat
  have hmap : ∀ (m : Nat) (hm : m < d.size), depFromGate d q m = false →
      evalDagGate (embed (padNeut p xw)) d m hm = φ (evalDagGate x0 d m hm) := by
    intro m hm hnd
    exact eval_eq_map_pruned_of_not_dep hd.pruned φ rfl (mergeMkMap_invPBool oi oj flip) hinp
      q d.size (Nat.le_refl _)
      (fun i _ hji hndi => hjoin_ne i hji (fun h => by subst h; rw [depFromGate_self] at hndi; cases hndi))
      (fun _ hu => mergeMkMap_isCarrierAtom oi oj flip hu) m hm hm hnd
  -- At `q`, BOTH arms are `< q` (hence `depFromGate d q = false`) and map under `φ` to the SAME atom `c`!
  have hq_arms_eq : φ (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q)) =
                    φ (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q)) := by
    have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms q hjq
    cases hl : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) with
    | bot | top => rw [hl] at ha1; cases ha1
    | neut => rw [hl] at hcr_q; cases hcr_q
    | atom o1 s1 =>
        cases hr : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) with
        | bot | top => rw [hr] at ha2; cases ha2
        | neut => rw [hl, hr] at hcr_q; cases hcr_q
        | atom o2 s2 =>
            rw [hl, hr] at hcr_q
            simp only [isDCrossPair, decide_eq_true_eq] at hcr_q
            rcases hcr_q.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have ho1 : o1 = oi := Fin.ext h1; have ho2 : o2 = oj := Fin.ext h2
              subst ho1; subst ho2
              simp only [φ, mergeMkMap, ite_true, hne_o.symm, ite_false]
              congr 1; cases s1 <;> cases s2 <;> cases flip <;> simp at hcr_q <;> rfl
            · have ho1 : o1 = oj := Fin.ext h1; have ho2 : o2 = oi := Fin.ext h2
              subst ho1; subst ho2
              simp only [φ, mergeMkMap, ite_true, hne_o.symm, ite_false]
              congr 1; cases s1 <;> cases s2 <;> cases flip <;> simp at hcr_q <;> rfl
  let c := φ (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q))
  have hc : c.isCarrierAtom := mergeMkMap_isCarrierAtom oi oj flip (hd.pruned.join_atoms q hjq).1
  have hql : evalDagRef (embed (padNeut p xw)) d (Nat.le_of_lt q.isLt) (d.lhs q) = c := by
    exact evalRef_eq_map_of_not_dep φ (mergeMkMap_invPBool oi oj flip) hinp q q.val (Nat.le_of_lt q.isLt)
      (fun m hm hlt hnd => hmap m hm hnd) (d.lhs q)
      (by cases d.lhs q with | inp _ _ => rfl | gate u _ => exact depFromGate_lt_false d q u.val u.isLt)
  have hqr : evalDagRef (embed (padNeut p xw)) d (Nat.le_of_lt q.isLt) (d.rhs q) = c := by
    rw [show c = φ (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q)) from hq_arms_eq]
    exact evalRef_eq_map_of_not_dep φ (mergeMkMap_invPBool oi oj flip) hinp q q.val (Nat.le_of_lt q.isLt)
      (fun m hm hlt hnd => hmap m hm hnd) (d.rhs q)
      (by cases d.rhs q with | inp _ _ => rfl | gate u _ => exact depFromGate_lt_false d q u.val u.isLt)
  refine ⟨xw, c, hbot, hc, ?_, ?_, ?_⟩
  · rw [evalDagGate_eq _ d q, hjq]; simp only [ite_true]; rw [hql, hqr, Mk.join_self]
  · intro m hnd ht
    rw [hmap m.val m.isLt hnd, ht]; rfl
  · intro j hjj hne
    have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms j hjj
    refine ⟨fun hndl => ?_, fun hndr => ?_, fun hndl hndr => ?_⟩
    · rw [evalRef_eq_map_of_not_dep φ (mergeMkMap_invPBool oi oj flip) hinp q j.val (Nat.le_of_lt j.isLt)
        (fun m hm _ hnd => hmap m hm hnd) (d.lhs j) hndl]
      exact mergeMkMap_isCarrierAtom oi oj flip ha1
    · rw [evalRef_eq_map_of_not_dep φ (mergeMkMap_invPBool oi oj flip) hinp q j.val (Nat.le_of_lt j.isLt)
        (fun m hm _ hnd => hmap m hm hnd) (d.rhs j) hndr]
      exact mergeMkMap_isCarrierAtom oi oj flip ha2
    · have h1 := evalRef_eq_map_of_not_dep φ (mergeMkMap_invPBool oi oj flip) hinp q j.val (Nat.le_of_lt j.isLt)
        (fun m hm _ hnd => hmap m hm hnd) (d.lhs j) hndl
      have h2 := evalRef_eq_map_of_not_dep φ (mergeMkMap_invPBool oi oj flip) hinp q j.val (Nat.le_of_lt j.isLt)
        (fun m hm _ hnd => hmap m hm hnd) (d.rhs j) hndr
      rw [evalDagGate_eq _ d j, hjj]; simp only [ite_true]; rw [h1, h2]
      exact Mk.join_ne_atoms _ _ (mergeMkMap_isCarrierAtom oi oj flip ha1) (mergeMkMap_isCarrierAtom oi oj flip ha2) (hjoin_ne j hjj hne)

/-- **Isolation Test 2 (Unique Internal Join of a Non-Neutral-Partner Block)**:
    If `b ≥ 2`, `q` is the UNIQUE internal join of block `r` (`dIntDag g d r = 1`), AND NO
    surviving neutral join touches block `r`, then `q` is isolated via `eraseAtomMap (g.blockOrbit r)`! -/
theorem isolated_of_unique_internal_join {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hb : 2 ≤ g.blocks) (r : Fin g.blocks)
    (q : Fin d.size) (hjq : d.isJoin q = true)
    (hint_q : isDIntPair r.val
      (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.lhs q))
      (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.rhs q)) = true)
    (huniq : dIntDag g d r = 1)
    (hno_neut_r : ∀ j : Fin d.size, d.isJoin j = true →
      isEBPair (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt j.isLt) (d.lhs j))
               (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt j.isLt) (d.rhs j)) = true →
      (∀ s, evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt j.isLt) (d.lhs j) ≠ .atom (g.blockOrbit r) s) ∧
      (∀ s, evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt j.isLt) (d.rhs j) ≠ .atom (g.blockOrbit r) s)) :
    IsIsolatedJoin g d q := by
  let x0 := embed (padNeut p g.rep)
  let oi := g.blockOrbit r
  let r' : Fin g.blocks := if r.val = 0 then ⟨1, by omega⟩ else ⟨0, g.hblocks_pos⟩
  have hne_r : r' ≠ r := fun h => by
    have := congrArg Fin.val h; dsimp [r'] at this
    by_cases h0 : r.val = 0 <;> simp [h0] at this <;> omega
  have hne_o : g.blockOrbit r' ≠ oi := fun h =>
    hne_r (Fin.ext (by have := congrArg Fin.val h; dsimp [oi, Cell.blockOrbit] at this; exact this))
  let xw : Word k n := fun v => eraseAtomMap oi (g.rep v)
  let φ := eraseMkMap oi
  have hinp : ∀ v : Fin (n + p), embed (padNeut p xw) v = φ (x0 v) := fun v => by
    simp only [x0, embed, padNeut]; split
    · exact (eraseMkMap_embedAtom oi _).symm
    · rfl
  have hbot : evalDag (embed (padNeut p xw)) d = .bot := by
    apply hd.bot_off xw
    · exact not_match_of_support_diff g (i := g.repCoord r)
        (Or.inl ⟨by simp [xw, eraseAtomMap, g.repCoord_val r, oi, Cell.blockOrbit], by rw [g.repCoord_val r]; intro h; cases h⟩)
    · exact not_disjoint_of_supp_some g (g.repCoord_inB_false r')
        (by
          have hne_o' : (⟨r'.val, Nat.lt_of_lt_of_le r'.isLt (nonfixed_block_count_le g)⟩ : Fin k) ≠ oi := hne_o
          simp [xw, eraseAtomMap, g.repCoord_val r', hne_o'])
  have hother_nint : ∀ j : Fin d.size, d.isJoin j = true → j ≠ q →
      isDIntPair r.val
        (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j))
        (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) = false := by
    intro j hjj hne
    cases h : isDIntPair r.val
        (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j))
        (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) with
    | false => rfl
    | true =>
        exfalso
        have h2 : 2 ≤ dIntDag g d r := by
          unfold dIntDag; rw [countP_eq_sumNat]
          have hle := sumNat_le (fun i : Fin d.size => (if i = j then 1 else 0) + (if i = q then 1 else 0))
            (fun i => if d.isJoin i && isDIntPair r.val
              (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
              (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) then 1 else 0)
            (List.finRange d.size)
            (fun i _ => by
              by_cases h1 : i = j
              · subst h1; simp [hne, hjj, h]
              · by_cases h2 : i = q
                · subst h2; dsimp only [x0]; simp [h1, hjq, hint_q]
                · simp [h1, h2])
          rw [sumNat_add,
              sumNat_ite_eq_of_mem j 1 _ (List.nodup_finRange _) (List.mem_finRange j),
              sumNat_ite_eq_of_mem q 1 _ (List.nodup_finRange _) (List.mem_finRange q)] at hle
          omega
        omega
  have hjoin_ne : ∀ j : Fin d.size, d.isJoin j = true → j ≠ q →
      φ (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j)) ≠
      φ (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) := by
    intro j hjj hne
    have ⟨ha1, ha2, hne_j⟩ := hd.pruned.join_atoms j hjj
    have hni := hother_nint j hjj hne
    cases hl : evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j) with
    | bot | top => rw [hl] at ha1; cases ha1
    | neut =>
        cases hr : evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j) with
        | bot | top => rw [hr] at ha2; cases ha2
        | neut => rw [hl, hr] at hne_j; exact absurd rfl hne_j
        | atom o2 s2 =>
            have heb : isEBPair (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j))
                                (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) = true := by
              rw [hl, hr]; rfl
            have hnr := (hno_neut_r j hjj heb).2 s2
            have ho2 : o2 ≠ oi := fun h => hnr (by rw [hr, h])
            simp [φ, eraseMkMap, ho2]
    | atom o1 s1 =>
        cases hr : evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j) with
        | bot | top => rw [hr] at ha2; cases ha2
        | neut =>
            have heb : isEBPair (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j))
                                (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) = true := by
              rw [hl, hr]; rfl
            have hnr := (hno_neut_r j hjj heb).1 s1
            have ho1 : o1 ≠ oi := fun h => hnr (by rw [hl, h])
            simp [φ, eraseMkMap, ho1]
        | atom o2 s2 =>
            by_cases h1 : o1 = oi
            · subst h1
              by_cases h2 : o2 = oi
              · subst h2
                have hsne : s1 ≠ s2 := fun h => hne_j (by rw [hl, hr, h])
                rw [hl, hr] at hni; simp [isDIntPair, oi, Cell.blockOrbit, hsne] at hni
              · simp [φ, eraseMkMap, h2]
            · by_cases h2 : o2 = oi
              · subst h2; simp [φ, eraseMkMap, h1]
              · simp only [φ, eraseMkMap, h1, h2, ite_false]
                intro heq; rw [hl, hr] at hne_j; exact hne_j heq
  have hmap : ∀ (m : Nat) (hm : m < d.size), depFromGate d q m = false →
      evalDagGate (embed (padNeut p xw)) d m hm = φ (evalDagGate x0 d m hm) := by
    intro m hm hnd
    exact eval_eq_map_pruned_of_not_dep hd.pruned φ rfl (eraseMkMap_invPBool oi) hinp
      q d.size (Nat.le_refl _)
      (fun i _ hji hndi => hjoin_ne i hji (fun h => by subst h; rw [depFromGate_self] at hndi; cases hndi))
      (fun _ hu => eraseMkMap_isCarrierAtom oi hu) m hm hm hnd
  have hql : evalDagRef (embed (padNeut p xw)) d (Nat.le_of_lt q.isLt) (d.lhs q) = .neut := by
    have h1 := evalRef_eq_map_of_not_dep φ (eraseMkMap_invPBool oi) hinp q q.val (Nat.le_of_lt q.isLt)
      (fun m hm _ hnd => hmap m hm hnd) (d.lhs q)
      (by cases d.lhs q with | inp _ _ => rfl | gate u _ => exact depFromGate_lt_false d q u.val u.isLt)
    rw [h1]
    have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms q hjq
    cases hl : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) with
    | bot | top => rw [hl] at ha1; cases ha1
    | neut => rfl
    | atom o1 s1 =>
        cases hr : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) with
        | bot | top => rw [hr] at ha2; cases ha2
        | neut => rw [hl, hr] at hint_q; cases hint_q
        | atom o2 s2 =>
            rw [hl, hr] at hint_q; simp only [isDIntPair, decide_eq_true_eq] at hint_q
            have ho1 : o1 = oi := Fin.ext hint_q.1
            simp [φ, eraseMkMap, ho1]
  have hqr : evalDagRef (embed (padNeut p xw)) d (Nat.le_of_lt q.isLt) (d.rhs q) = .neut := by
    have h1 := evalRef_eq_map_of_not_dep φ (eraseMkMap_invPBool oi) hinp q q.val (Nat.le_of_lt q.isLt)
      (fun m hm _ hnd => hmap m hm hnd) (d.rhs q)
      (by cases d.rhs q with | inp _ _ => rfl | gate u _ => exact depFromGate_lt_false d q u.val u.isLt)
    rw [h1]
    have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms q hjq
    cases hr : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) with
    | bot | top => rw [hr] at ha2; cases ha2
    | neut => rfl
    | atom o2 s2 =>
        cases hl : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) with
        | bot | top => rw [hl] at ha1; cases ha1
        | neut => rw [hl, hr] at hint_q; cases hint_q
        | atom o1 s1 =>
            rw [hl, hr] at hint_q; simp only [isDIntPair, decide_eq_true_eq] at hint_q
            have ho2 : o2 = oi := Fin.ext hint_q.2.1
            simp [φ, eraseMkMap, ho2]
  refine ⟨xw, .neut, hbot, trivial, ?_, ?_, ?_⟩
  · rw [evalDagGate_eq _ d q, hjq]; simp only [ite_true]; rw [hql, hqr, Mk.join_self]
  · intro m hnd ht
    rw [hmap m.val m.isLt hnd, ht]; rfl
  · intro j hjj hne
    have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms j hjj
    refine ⟨fun hndl => ?_, fun hndr => ?_, fun hndl hndr => ?_⟩
    · rw [evalRef_eq_map_of_not_dep φ (eraseMkMap_invPBool oi) hinp q j.val (Nat.le_of_lt j.isLt)
        (fun m hm _ hnd => hmap m hm hnd) (d.lhs j) hndl]
      exact eraseMkMap_isCarrierAtom oi ha1
    · rw [evalRef_eq_map_of_not_dep φ (eraseMkMap_invPBool oi) hinp q j.val (Nat.le_of_lt j.isLt)
        (fun m hm _ hnd => hmap m hm hnd) (d.rhs j) hndr]
      exact eraseMkMap_isCarrierAtom oi ha2
    · have h1 := evalRef_eq_map_of_not_dep φ (eraseMkMap_invPBool oi) hinp q j.val (Nat.le_of_lt j.isLt)
        (fun m hm _ hnd => hmap m hm hnd) (d.lhs j) hndl
      have h2 := evalRef_eq_map_of_not_dep φ (eraseMkMap_invPBool oi) hinp q j.val (Nat.le_of_lt j.isLt)
        (fun m hm _ hnd => hmap m hm hnd) (d.rhs j) hndr
      rw [evalDagGate_eq _ d j, hjj]; simp only [ite_true]; rw [h1, h2]
      exact Mk.join_ne_atoms _ _ (eraseMkMap_isCarrierAtom oi ha1) (eraseMkMap_isCarrierAtom oi ha2) (hjoin_ne j hjj hne)

/-- **Isolation Test 3 (Unique Neutral Join when `h ≥ 1`)**:
    If `h ≥ 1` and `q` is the UNIQUE neutral join (`eBDag g d = 1`), then ANY bad neutral word
    `xw` preserving all occupied blocks isolates `q` (forcing `evalDagGate xw' d q = c` where
    `c` is the non-neutral target atom of `q`, while every non-neutral wire and every other gate
    independent of `q` keeps its target value!). -/
theorem isolated_of_unique_neutral_join {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hh : 1 ≤ g.hLen)
    (q : Fin d.size) (hjq : d.isJoin q = true)
    (heb_q : isEBPair
      (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.lhs q))
      (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.rhs q)) = true)
    (huniq : eBDag g d = 1) :
    IsIsolatedJoin g d q := by
  let x0 := embed (padNeut p g.rep)
  obtain ⟨v0, hv0⟩ := g.exists_neutral_of_hLen_pos hh
  let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  let xw : Word k n := fun v => if g.inB v then some (g.blockOrbit r0, false) else g.rep v
  let xw' := embed (padNeut p xw)
  have hbot : evalDag xw' d = .bot := by
    apply hd.bot_off xw
    · exact not_match_of_support_diff g (i := v0) (Or.inr ⟨by simp [xw, hv0], g.embed_inB_true hv0⟩)
    · exact not_disjoint_of_supp_some g g.hj0
        (by simp only [xw, g.hj0, Bool.false_eq_true, ite_false]; rw [Cell.j0, g.repCoord_val]; intro h; nomatch h)
  -- Every gate `m` with `depFromGate d q m = false` whose target is NOT `.neut` retains its EXACT target value at `xw'`!
  have hother_neb : ∀ j : Fin d.size, d.isJoin j = true → j ≠ q →
      isEBPair (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j))
               (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) = false := by
    intro j hjj hne
    cases h : isEBPair (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j))
                       (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) with
    | false => rfl
    | true =>
        exfalso
        have h2 : 2 ≤ eBDag g d := by
          unfold eBDag; rw [countP_eq_sumNat]
          have hle := sumNat_le (fun i : Fin d.size => (if i = j then 1 else 0) + (if i = q then 1 else 0))
            (fun i => if d.isJoin i && isEBPair
              (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
              (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) then 1 else 0)
            (List.finRange d.size)
            (fun i _ => by
              by_cases h1 : i = j
              · subst h1; simp [hne, hjj, h]
              · by_cases h2 : i = q
                · subst h2; dsimp only [x0]; simp [h1, hjq, heb_q]
                · simp [h1, h2])
          rw [sumNat_add,
              sumNat_ite_eq_of_mem j 1 _ (List.nodup_finRange _) (List.mem_finRange j),
              sumNat_ite_eq_of_mem q 1 _ (List.nodup_finRange _) (List.mem_finRange q)] at hle
          omega
        omega
  have hpres_nonneut : ∀ (m : Nat) (hm : m < d.size), depFromGate d q m = false →
      evalDagGate x0 d m hm ≠ .neut →
      evalDagGate xw' d m hm = evalDagGate x0 d m hm := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm hnd hnn
        have hdeq := hnd; rw [depFromGate_eq d q ⟨m, hm⟩] at hdeq
        have hne_mq : m ≠ q.val := by intro h; subst h; simp at hdeq
        simp only [hne_mq, ite_false, Bool.or_eq_false_iff] at hdeq
        have href : ∀ (ref : DagRef (n + p) m),
            refDepFrom d q ref = false →
            evalDagRef x0 d (Nat.le_of_lt hm) ref ≠ .neut →
            evalDagRef xw' d (Nat.le_of_lt hm) ref = evalDagRef x0 d (Nat.le_of_lt hm) ref := by
          intro ref hrf hnnr; cases ref with
          | inp v f =>
              simp only [evalDagRef, x0, xw', embed, padNeut] at hnnr ⊢
              by_cases hv : v.val < n
              · simp only [hv, dite_true] at hnnr ⊢
                have hnb : g.inB ⟨v.val, hv⟩ = false := by
                  cases hb' : g.inB ⟨v.val, hv⟩
                  · rfl
                  · exfalso; exact hnnr (by rw [g.embed_inB_true hb', embedAtom, Mk.invPBool_neut])
                simp [xw, hnb]
              · exfalso; simp only [hv, dite_false, embedAtom, Mk.invPBool_neut] at hnnr; exact hnnr rfl
          | gate u f =>
              simp only [evalDagRef] at hnnr ⊢
              have hunn : evalDagGate x0 d u.val (Nat.lt_trans u.isLt hm) ≠ .neut := fun h => by
                rw [h, Mk.invPBool_neut] at hnnr; exact hnnr rfl
              rw [ih u.val u.isLt (Nat.lt_trans u.isLt hm) hrf hunn]
        rcases pruned_gate_cases hd.pruned ⟨m, hm⟩ with ⟨hj, ht⟩ | ⟨hmtt, _⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
        · have hneb := hother_neb ⟨m, hm⟩ hj (fun h => hne_mq (congrArg Fin.val h))
          have ⟨ha1, ha2, hnej⟩ := hd.pruned.join_atoms ⟨m, hm⟩ hj
          have hln : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) ≠ .neut := by
            intro hl
            cases hr : evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩) with
            | bot | top => rw [hr] at ha2; cases ha2
            | neut => rw [hl, hr] at hnej; exact hnej rfl
            | atom _ _ => rw [hl, hr] at hneb; cases hneb
          have hrn : evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩) ≠ .neut := by
            intro hr
            cases hl : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) with
            | bot | top => rw [hl] at ha1; cases ha1
            | neut => rw [hl, hr] at hnej; exact hnej rfl
            | atom _ _ => rw [hl, hr] at hneb; cases hneb
          rw [evalDagGate_eq xw' d ⟨m, hm⟩, evalDagGate_eq x0 d ⟨m, hm⟩, hj,
              href _ hdeq.1 hln, href _ hdeq.2 hrn]
        · simp only [isMttGate, Bool.and_eq_true, decide_eq_true_eq] at hmtt
          have hln : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) ≠ .neut := by rw [hmtt.1.2]; intro h; cases h
          have hrn : evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩) ≠ .neut := by rw [hmtt.2]; intro h; cases h
          rw [evalDagGate_eq xw' d ⟨m, hm⟩, evalDagGate_eq x0 d ⟨m, hm⟩,
              href _ hdeq.1 hln, href _ hdeq.2 hrn]
        · simp only [isMtaGate, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hmta
          have hln : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) ≠ .neut := by
            rcases hmta.2 with ⟨hlt, _⟩ | ⟨_, hrt⟩
            · rw [hlt]; intro h; cases h
            · intro hl; apply hnn; rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmta.1]
              simp only [Bool.false_eq_true, ite_false]; rw [hl, hrt, Mk.meet_top_right]
          have hrn : evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩) ≠ .neut := by
            rcases hmta.2 with ⟨hlt, _⟩ | ⟨_, hrt⟩
            · intro hr; apply hnn; rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmta.1]
              simp only [Bool.false_eq_true, ite_false]; rw [hlt, hr, Mk.meet_top_left]
            · rw [hrt]; intro h; cases h
          rw [evalDagGate_eq xw' d ⟨m, hm⟩, evalDagGate_eq x0 d ⟨m, hm⟩,
              href _ hdeq.1 hln, href _ hdeq.2 hrn]
        · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmaa
          have hln : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) ≠ .neut := by
            intro hl; apply hnn; rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmaa.1.1.1]
            simp only [Bool.false_eq_true, ite_false]; rw [hmaa.2, Mk.meet_self, ← hmaa.2, hl]
          have hrn : evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩) ≠ .neut := by
            rw [← hmaa.2]; exact hln
          rw [evalDagGate_eq xw' d ⟨m, hm⟩, evalDagGate_eq x0 d ⟨m, hm⟩,
              href _ hdeq.1 hln, href _ hdeq.2 hrn]
  -- Now look at `q`: its non-neutral arm retains its target atom `c`, while `evalDagGate xw' d q`
  -- CANNOT be `.top` (else ALL gates independent of `q` plus `q` keep target value -> output = `.top`, contradicting `hbot`)!
  have href_nn : ∀ (m : Nat) (hm : m ≤ d.size) (ref : DagRef (n + p) m),
      refDepFrom d q ref = false →
      evalDagRef x0 d hm ref ≠ .neut →
      evalDagRef xw' d hm ref = evalDagRef x0 d hm ref := by
    intro m hm ref hrf hnnr; cases ref with
    | inp v f =>
        simp only [evalDagRef, x0, xw', embed, padNeut] at hnnr ⊢
        by_cases hv : v.val < n
        · simp only [hv, dite_true] at hnnr ⊢
          have hnb : g.inB ⟨v.val, hv⟩ = false := by
            cases hb' : g.inB ⟨v.val, hv⟩; rfl
            exfalso; exact hnnr (by rw [g.embed_inB_true hb', embedAtom, Mk.invPBool_neut])
          simp [xw, hnb]
        · exfalso; simp only [hv, dite_false, embedAtom, Mk.invPBool_neut] at hnnr; exact hnnr rfl
    | gate u f =>
        simp only [evalDagRef] at hnnr ⊢
        have hunn : evalDagGate x0 d u.val (Nat.lt_of_lt_of_le u.isLt hm) ≠ .neut := fun h => by
          rw [h, Mk.invPBool_neut] at hnnr; exact hnnr rfl
        rw [hpres_nonneut u.val (Nat.lt_of_lt_of_le u.isLt hm) hrf hunn]
  -- Extract the non-neutral arm `c` of `q`!
  have hex_c : ∃ c : Mk k, c.isCarrierAtom ∧ c ≠ .neut ∧
      (evalDagGate xw' d q.val q.isLt = c ∨ evalDagGate xw' d q.val q.isLt = .top) := by
    have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms q hjq
    cases hl : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) with
    | bot | top => rw [hl] at ha1; cases ha1
    | neut =>
        cases hr : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) with
        | bot | top | neut => rw [hl, hr] at heb_q; cases heb_q
        | atom o s =>
            have hnr : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) ≠ .neut := by rw [hr]; intro h; cases h
            have hreq := href_nn q.val (Nat.le_of_lt q.isLt) (d.rhs q)
              (by cases d.rhs q with | inp _ _ => rfl | gate u _ => exact depFromGate_lt_false d q u.val u.isLt) hnr
            rw [hr] at hreq
            refine ⟨.atom o s, trivial, (fun h => by cases h), ?_⟩
            rw [evalDagGate_eq xw' d q, hjq]; simp only [ite_true]; rw [hreq]
            cases evalDagRef xw' d (Nat.le_of_lt q.isLt) (d.lhs q) with
            | bot => left; exact Mk.join_bot_left _
            | top => right; exact Mk.join_top_left _
            | neut => right; exact Mk.join_ne_atoms .neut (.atom o s) trivial trivial (fun h => nomatch h)
            | atom o' s' =>
                by_cases he : Mk.atom o' s' = .atom o s
                · left; rw [he, Mk.join_self]
                · right; exact Mk.join_ne_atoms (.atom o' s') (.atom o s) trivial trivial he
    | atom o s =>
        have hnl : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) ≠ .neut := by rw [hl]; intro h; cases h
        have hleq := href_nn q.val (Nat.le_of_lt q.isLt) (d.lhs q)
          (by cases d.lhs q with | inp _ _ => rfl | gate u _ => exact depFromGate_lt_false d q u.val u.isLt) hnl
        rw [hl] at hleq
        refine ⟨.atom o s, trivial, (fun h => by cases h), ?_⟩
        rw [evalDagGate_eq xw' d q, hjq]; simp only [ite_true]; rw [hleq]
        cases evalDagRef xw' d (Nat.le_of_lt q.isLt) (d.rhs q) with
        | bot => left; exact Mk.join_bot_right _
        | top => right; exact Mk.join_top_right _
        | neut => right; exact Mk.join_ne_atoms (.atom o s) .neut trivial trivial (fun h => nomatch h)
        | atom o' s' =>
            by_cases he : Mk.atom o s = .atom o' s'
            · left; rw [he, Mk.join_self]
            · right; exact Mk.join_ne_atoms (.atom o s) (.atom o' s') trivial trivial he
  obtain ⟨c, hc_at, _, hq_cases⟩ := hex_c
  have hq_eq_c : evalDagGate xw' d q.val q.isLt = c := by
    rcases hq_cases with h | htop_q
    · exact h
    · exfalso
      -- If `evalDagGate xw' d q = .top`, then EVERY gate with target `≠ .neut` retains its exact target value!
      have hall_nn : ∀ (m : Nat) (hm : m < d.size), evalDagGate x0 d m hm ≠ .neut →
          evalDagGate xw' d m hm = evalDagGate x0 d m hm := by
        intro m; induction m using Nat.strongRecOn with
        | ind m ih =>
            intro hm hnn
            by_cases hmq : m = q.val
            · subst hmq
              have hqt : evalDagGate x0 d q.val q.isLt = .top := by
                have ⟨ha1, ha2, hne⟩ := hd.pruned.join_atoms q hjq
                rw [evalDagGate_eq x0 d q, hjq]; simp only [ite_true]; exact Mk.join_ne_atoms _ _ ha1 ha2 hne
              rw [htop_q, hqt]
            · have href' : ∀ (ref : DagRef (n + p) m), evalDagRef x0 d (Nat.le_of_lt hm) ref ≠ .neut →
                  evalDagRef xw' d (Nat.le_of_lt hm) ref = evalDagRef x0 d (Nat.le_of_lt hm) ref := by
                intro ref hnnr; cases ref with
                | inp v f =>
                    simp only [evalDagRef, x0, xw', embed, padNeut] at hnnr ⊢
                    by_cases hv : v.val < n
                    · simp only [hv, dite_true] at hnnr ⊢
                      have hnb : g.inB ⟨v.val, hv⟩ = false := by
                        cases hb' : g.inB ⟨v.val, hv⟩; rfl
                        exfalso; exact hnnr (by rw [g.embed_inB_true hb', embedAtom, Mk.invPBool_neut])
                      simp [xw, hnb]
                    · exfalso; simp only [hv, dite_false, embedAtom, Mk.invPBool_neut] at hnnr; exact hnnr rfl
                | gate u f =>
                    simp only [evalDagRef] at hnnr ⊢
                    have hunn : evalDagGate x0 d u.val (Nat.lt_trans u.isLt hm) ≠ .neut := fun h => by
                      rw [h, Mk.invPBool_neut] at hnnr; exact hnnr rfl
                    rw [ih u.val u.isLt (Nat.lt_trans u.isLt hm) hunn]
              rcases pruned_gate_cases hd.pruned ⟨m, hm⟩ with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
              · have hneb := hother_neb ⟨m, hm⟩ hj (fun h => hmq (congrArg Fin.val h))
                have ⟨ha1, ha2, hnej⟩ := hd.pruned.join_atoms ⟨m, hm⟩ hj
                have hln : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) ≠ .neut := by
                  intro hl; cases hr : evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩) with
                  | bot | top => rw [hr] at ha2; cases ha2
                  | neut => rw [hl, hr] at hnej; exact hnej rfl
                  | atom _ _ => rw [hl, hr] at hneb; cases hneb
                have hrn : evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩) ≠ .neut := by
                  intro hr; cases hl : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) with
                  | bot | top => rw [hl] at ha1; cases ha1
                  | neut => rw [hl, hr] at hnej; exact hnej rfl
                  | atom _ _ => rw [hl, hr] at hneb; cases hneb
                rw [evalDagGate_eq xw' d ⟨m, hm⟩, evalDagGate_eq x0 d ⟨m, hm⟩, hj, href' _ hln, href' _ hrn]
              · simp only [isMttGate, Bool.and_eq_true, decide_eq_true_eq] at hmtt
                rw [evalDagGate_eq xw' d ⟨m, hm⟩, evalDagGate_eq x0 d ⟨m, hm⟩,
                    href' _ (by rw [hmtt.1.2]; intro h; cases h), href' _ (by rw [hmtt.2]; intro h; cases h)]
              · simp only [isMtaGate, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hmta
                have hln : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) ≠ .neut := by
                  rcases hmta.2 with ⟨hlt, _⟩ | ⟨_, hrt⟩
                  · rw [hlt]; intro h; cases h
                  · intro hl; apply hnn; rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmta.1]
                    simp only [Bool.false_eq_true, ite_false]; rw [hl, hrt, Mk.meet_top_right]
                have hrn : evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩) ≠ .neut := by
                  rcases hmta.2 with ⟨hlt, _⟩ | ⟨_, hrt⟩
                  · intro hr; apply hnn; rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmta.1]
                    simp only [Bool.false_eq_true, ite_false]; rw [hlt, hr, Mk.meet_top_left]
                  · rw [hrt]; intro h; cases h
                rw [evalDagGate_eq xw' d ⟨m, hm⟩, evalDagGate_eq x0 d ⟨m, hm⟩, href' _ hln, href' _ hrn]
              · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmaa
                have hln : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) ≠ .neut := by
                  intro hl; apply hnn; rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmaa.1.1.1]
                  simp only [Bool.false_eq_true, ite_false]; rw [hmaa.2, Mk.meet_self, ← hmaa.2, hl]
                rw [evalDagGate_eq xw' d ⟨m, hm⟩, evalDagGate_eq x0 d ⟨m, hm⟩, href' _ hln, href' _ (by rw [← hmaa.2]; exact hln)]
      obtain ⟨o, fo, ho⟩ := hd.pruned.out_gate
      have ho_top : evalDagGate x0 d o.val o.isLt = .top := by
        have h := hd.pruned.eval_top; unfold evalDag at h; rw [ho] at h; exact (Mk.invPBool_eq_top_iff fo _).mp h
      have heq := hall_nn o.val o.isLt (by rw [ho_top]; intro h; cases h)
      unfold evalDag at hbot; rw [ho] at hbot; simp only [evalDagRef, heq, ho_top, Mk.invPBool_top] at hbot; cases hbot
  refine ⟨xw, c, hbot, hc_at, hq_eq_c, ?_, ?_⟩
  · intro m hnd ht
    rw [hpres_nonneut m.val m.isLt hnd (by rw [ht]; intro h; cases h), ht]
  · intro j hjj hne
    have hneb := hother_neb j hjj hne
    have ⟨ha1, ha2, hnej⟩ := hd.pruned.join_atoms j hjj
    have hln : evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j) ≠ .neut := by
      intro hl; cases hr : evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j) with
      | bot | top => rw [hr] at ha2; cases ha2
      | neut => rw [hl, hr] at hnej; exact hnej rfl
      | atom _ _ => rw [hl, hr] at hneb; cases hneb
    have hrn : evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j) ≠ .neut := by
      intro hr; cases hl : evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j) with
      | bot | top => rw [hl] at ha1; cases ha1
      | neut => rw [hl, hr] at hnej; exact hnej rfl
      | atom _ _ => rw [hl, hr] at hneb; cases hneb
    refine ⟨fun hndl => ?_, fun hndr => ?_, fun hndl hndr => ?_⟩
    · rw [href_nn j.val (Nat.le_of_lt j.isLt) (d.lhs j) hndl hln]; exact ha1
    · rw [href_nn j.val (Nat.le_of_lt j.isLt) (d.rhs j) hndr hrn]; exact ha2
    · rw [evalDagGate_eq xw' d j, hjj]; simp only [ite_true]
      rw [href_nn j.val (Nat.le_of_lt j.isLt) (d.lhs j) hndl hln,
          href_nn j.val (Nat.le_of_lt j.isLt) (d.rhs j) hndr hrn]
      exact Mk.join_ne_atoms _ _ ha1 ha2 hnej

/-- Helper: classify any surviving join gate `q` into one of:
    internal (`r`), neutral (`E`), or signed cross (`r1 < r2, flip`). -/
theorem classify_join_gate {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hpr : IsTargetPruned (embed (padNeut p g.rep)) d) (q : Fin d.size) (hjq : d.isJoin q = true) :
    (∃ r : Fin g.blocks, isDIntPair r.val
      (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.lhs q))
      (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.rhs q)) = true) ∨
    isEBPair (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.lhs q))
             (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.rhs q)) = true ∨
    (∃ (r1 r2 : Fin g.blocks) (flip : Bool), r1.val < r2.val ∧
      isDCrossPair r1.val r2.val flip
        (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.lhs q))
        (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.rhs q)) = true) := by
  let x0 := embed (padNeut p g.rep)
  have ⟨ha1, ha2, hne⟩ := hpr.join_atoms q hjq
  have hrg1 := dag_inRgExt_pin g d (Nat.le_of_lt q.isLt) (d.lhs q)
  have hrg2 := dag_inRgExt_pin g d (Nat.le_of_lt q.isLt) (d.rhs q)
  cases hl : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) with
  | bot | top => rw [hl] at ha1; cases ha1
  | neut =>
      cases hr : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) with
      | bot | top => rw [hr] at ha2; cases ha2
      | neut => rw [hl, hr] at hne; exact absurd rfl hne
      | atom _ _ => exact Or.inr (Or.inl rfl)
  | atom o1 s1 =>
      cases hr : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) with
      | bot | top => rw [hr] at ha2; cases ha2
      | neut => exact Or.inr (Or.inl rfl)
      | atom o2 s2 =>
          rw [hl] at hrg1; rw [hr] at hrg2; dsimp only [InRgExt] at hrg1 hrg2
          let r1 : Fin g.blocks := ⟨o1.val, hrg1⟩
          let r2 : Fin g.blocks := ⟨o2.val, hrg2⟩
          by_cases ho : o1.val = o2.val
          · left; refine ⟨r1, ?_⟩
            have hsne : s1 ≠ s2 := fun hs => hne (by rw [hl, hr, Fin.ext ho, hs])
            simp [isDIntPair, r1, ho, hsne]
          · right; right
            by_cases hlt : o1.val < o2.val
            · exact ⟨r1, r2, xor s1 s2, hlt, by simp [isDCrossPair, r1, r2]⟩
            · exact ⟨r2, r1, xor s1 s2, by dsimp [r1, r2]; omega, by simp [isDCrossPair, r1, r2]⟩

/-- Helper: in any target-pruned DAG `d` with `d.out = .gate o fo`, every gate `u` satisfies
    `u.val ≤ o.val` (since every gate `u ≠ o` has `outdeg d u ≥ 1` and feeds a strictly larger gate). -/
theorem pruned_gate_le_out {k N : Nat} {x0 : Fin N → Mk k} {d : Dag N}
    (hpr : IsTargetPruned x0 d) {o : Fin d.size} {fo : Bool} (ho : d.out = .gate o fo)
    (u : Fin d.size) : u.val ≤ o.val := by
  have hle_o : ∀ (rem : Nat) (v : Fin d.size), d.size - 1 - v.val ≤ rem → v.val ≤ o.val := by
    intro rem; induction rem with
    | zero =>
        intro v hrem
        by_cases hv : v = o; exact Nat.le_of_eq (congrArg Fin.val hv)
        exfalso
        have hp := hpr.outdeg_pos o fo ho v hv
        unfold outdeg at hp
        have hs0 : sumNat (fun j : Fin d.size => refUsesGate v.val (d.lhs j) + refUsesGate v.val (d.rhs j)) (List.finRange d.size) = 0 := by
          rw [sumNat_eq_zero_iff]; intro j _
          have hjl : j.val ≤ v.val := by have := j.isLt; omega
          have h1 : refUsesGate v.val (d.lhs j) = 0 := by
            cases d.lhs j with | inp _ _ => rfl | gate w _ => simp [refUsesGate, show w.val ≠ v.val by have := w.isLt; omega]
          have h2 : refUsesGate v.val (d.rhs j) = 0 := by
            cases d.rhs j with | inp _ _ => rfl | gate w _ => simp [refUsesGate, show w.val ≠ v.val by have := w.isLt; omega]
          omega
        have ho0' : refUsesGate v.val d.out = 0 := by rw [ho]; simp [refUsesGate, show o.val ≠ v.val by intro h'; exact hv (Fin.ext h'.symm)]
        omega
    | succ rem ih =>
        intro v hrem
        by_cases hv : v = o; exact Nat.le_of_eq (congrArg Fin.val hv)
        have hp := hpr.outdeg_pos o fo ho v hv
        have ho0' : refUsesGate v.val d.out = 0 := by rw [ho]; simp [refUsesGate, show o.val ≠ v.val by intro h'; exact hv (Fin.ext h'.symm)]
        unfold outdeg at hp
        have hex : ∃ j : Fin d.size, 0 < refUsesGate v.val (d.lhs j) + refUsesGate v.val (d.rhs j) := by
          rcases all_true_or_false (fun j : Fin d.size => decide (refUsesGate v.val (d.lhs j) + refUsesGate v.val (d.rhs j) = 0)) (List.finRange d.size) with hall | ⟨j, _, hj⟩
          · exfalso; have hz := (sumNat_eq_zero_iff _ _).mpr (fun j hj => decide_eq_true_iff.mp (hall j hj)); omega
          · exact ⟨j, by have := decide_eq_false_iff_not.mp hj; omega⟩
        obtain ⟨j, hjpos⟩ := hex
        have hvj : v.val < j.val := by
          by_cases hl : 0 < refUsesGate v.val (d.lhs j)
          · cases hlu : d.lhs j with
            | inp _ _ => rw [hlu] at hl; simp [refUsesGate] at hl
            | gate w _ =>
                rw [hlu] at hl; dsimp only [refUsesGate] at hl
                have hwv : w.val = v.val := by
                  by_cases he : w.val = v.val; exact he; simp [he] at hl
                have := w.isLt; omega
          · have hr : 0 < refUsesGate v.val (d.rhs j) := by omega
            cases hru : d.rhs j with
            | inp _ _ => rw [hru] at hr; simp [refUsesGate] at hr
            | gate w _ =>
                rw [hru] at hr; dsimp only [refUsesGate] at hr
                have hwv : w.val = v.val := by
                  by_cases he : w.val = v.val; exact he; simp [he] at hr
                have := w.isLt; omega
        have := ih j (by omega); omega
  exact hle_o d.size u (by omega)

/-- **Theorem C (Pruned Core Lower Bound, all `p : Nat`)**:
    Every target-pruned `IsLeafP` guard `d' : Dag (n + p)` for `b ≥ 2, h ≥ 1` satisfies
    `leafPBaseD0 g + 1 ≤ d'.size`. -/
theorem theorem_C_leafP_mixed_lower_pruned {k n p : Nat} (g : Cell k n) (d' : Dag (n + p))
    (hpr : IsPrunedGuardPin g d') (hlp'd : d'.IsLeafP)
    (hb : 2 ≤ g.blocks) (hh : 1 ≤ g.hLen) :
    leafPBaseD0 g + 1 ≤ d'.size := by
  let x0 := embed (padNeut p g.rep)
  obtain ⟨o, fo, ho⟩ := hpr.pruned.out_gate
  have hex := leafP_excess_accounting g d' hpr hlp'd hb ho
  dsimp only at hex
  have ⟨hneut, hneut_eq⟩ := lemma_I4_neutral_contrib g d' hpr hh
  have hbase : leafPBaseD0 g ≤ d'.size := by
    unfold leafPBaseD0; simp only [hh, ite_true]; clear hneut_eq; omega
  by_cases hlt : d'.size < leafPBaseD0 g + 1
  · exfalso
    have heq_sz : d'.size = leafPBaseD0 g := by omega
    unfold leafPBaseD0 at heq_sz; simp only [hh, ite_true] at heq_sz
    have hF0 : excessTopFanout x0 d' o = 0 := by dsimp only [x0]; clear hneut_eq; omega
    have hE_eq : aBDag g d' + 2 * eBDag g d' = g.hLen + 2 := by clear hneut_eq; omega
    have ⟨haB_eq, hE1, _⟩ := hneut_eq hE_eq
    clear hneut_eq
    have hcr_eq : totalCrossJoins g d' = g.blocks * (g.blocks - 1) := by
      have hge := lemma_I5_cross_joins_ge g d' hpr; omega
    have hdelta0 : ∀ r : Fin g.blocks, aClsDag g d' r + 2 * dIntDag g d' r = 2 * g.blockSize r := by
      intro r
      have hsum0 : sumNat (fun r => aClsDag g d' r + 2 * dIntDag g d' r - 2 * g.blockSize r) (List.finRange g.blocks) = 0 := by omega
      have hr0 := (sumNat_eq_zero_iff _ _).mp hsum0 r (List.mem_finRange r)
      have hge := (lemma_J1_block_contrib_leafP g d' hpr hlp'd r (Or.inl hb)).2.2.1
      omega
    have hd1 : ∀ r : Fin g.blocks, dIntDag g d' r = 1 := fun r =>
      (lemma_J1_block_contrib_leafP g d' hpr hlp'd r (Or.inl hb)).2.2.2.1 (hdelta0 r)
    have hcr1 : ∀ r1 r2 : Fin g.blocks, r1.val < r2.val → ∀ flip : Bool, crossDag g d' r1 r2 flip = 1 := by
      intro r1 r2 hlt12 flip
      have hmem : (r1, r2) ∈ allPairs (List.finRange g.blocks) :=
        mem_allPairs_of_lt (List.finRange g.blocks) (finRange_pairwise g.blocks)
          (List.mem_finRange r1) (List.mem_finRange r2) hlt12
      have h2sum : sumNat (fun pr => (crossDag g d' pr.1 pr.2 false + crossDag g d' pr.1 pr.2 true) - 2) (allPairs (List.finRange g.blocks)) = 0 := by
        have hsp : sumNat (fun pr => crossDag g d' pr.1 pr.2 false + crossDag g d' pr.1 pr.2 true) (allPairs (List.finRange g.blocks)) =
            sumNat (fun _ => 2) (allPairs (List.finRange g.blocks)) +
            sumNat (fun pr => (crossDag g d' pr.1 pr.2 false + crossDag g d' pr.1 pr.2 true) - 2) (allPairs (List.finRange g.blocks)) := by
          rw [← sumNat_add]; apply sumNat_congr; intro pr hpr'
          have hltp := allPairs_lt_of_pairwise (List.finRange g.blocks) (finRange_pairwise g.blocks) hpr'
          have h1 := lemma_I5_cross_bucket_ge_one g d' hpr pr.1 pr.2 hltp false
          have h2 := lemma_I5_cross_bucket_ge_one g d' hpr pr.1 pr.2 hltp true
          omega
        rw [sumNat_const, allPairs_length, List.length_finRange] at hsp
        have hch := choose_two_mul_two g.blocks
        have hlen2 : (allPairs (List.finRange g.blocks)).length * 2 = g.blocks * (g.blocks - 1) := by
          rw [allPairs_length, List.length_finRange]; omega
        rw [Nat.mul_comm] at hsp
        change totalCrossJoins g d' = _ at hsp
        omega
      have hpr0 := (sumNat_eq_zero_iff _ _).mp h2sum (r1, r2) hmem
      dsimp only at hpr0
      have hf := lemma_I5_cross_bucket_ge_one g d' hpr r1 r2 hlt12 false
      have ht := lemma_I5_cross_bucket_ge_one g d' hpr r1 r2 hlt12 true
      cases flip <;> omega
    obtain ⟨qE, _, hqE⟩ := (countP_pos_iff_exists _ _).mp (by omega : 0 < eBDag g d')
    simp only [Bool.and_eq_true] at hqE
    have hqE_unique : ∀ j : Fin d'.size, d'.isJoin j = true →
        isEBPair (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j))
                 (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = true → j = qE := by
      intro j hjj hje
      by_cases h : j = qE; exact h
      exfalso
      have h2 : 2 ≤ eBDag g d' := by
        unfold eBDag; rw [countP_eq_sumNat]
        have hle := sumNat_le (fun i : Fin d'.size => (if i = j then 1 else 0) + (if i = qE then 1 else 0))
          (fun i => if d'.isJoin i && isEBPair (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.lhs i))
            (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i)) then 1 else 0)
          (List.finRange d'.size)
          (fun i _ => by
            by_cases h1 : i = j
            · subst h1; simp [h, hjj, hje]
            · by_cases h2 : i = qE
              · subst h2; dsimp only [x0]; simp [h1, hqE.1, hqE.2]
              · simp [h1, h2])
        rw [sumNat_add,
            sumNat_ite_eq_of_mem j 1 _ (List.nodup_finRange _) (List.mem_finRange j),
            sumNat_ite_eq_of_mem qE 1 _ (List.nodup_finRange _) (List.mem_finRange qE)] at hle
        omega
      omega
    have hex_rE : ∃ rE : Fin g.blocks,
        (∃ s, evalDagRef x0 d' (Nat.le_of_lt qE.isLt) (d'.lhs qE) = .atom (g.blockOrbit rE) s ∨
              evalDagRef x0 d' (Nat.le_of_lt qE.isLt) (d'.rhs qE) = .atom (g.blockOrbit rE) s) ∧
        ∀ r : Fin g.blocks, r ≠ rE →
          (∀ s, evalDagRef x0 d' (Nat.le_of_lt qE.isLt) (d'.lhs qE) ≠ .atom (g.blockOrbit r) s) ∧
          (∀ s, evalDagRef x0 d' (Nat.le_of_lt qE.isLt) (d'.rhs qE) ≠ .atom (g.blockOrbit r) s) := by
      have hrg1 := dag_inRgExt_pin g d' (Nat.le_of_lt qE.isLt) (d'.lhs qE)
      have hrg2 := dag_inRgExt_pin g d' (Nat.le_of_lt qE.isLt) (d'.rhs qE)
      have hqeb := hqE.2
      cases hl : evalDagRef x0 d' (Nat.le_of_lt qE.isLt) (d'.lhs qE) with
      | bot | top => rw [hl] at hqeb; cases hqeb
      | neut =>
          cases hr : evalDagRef x0 d' (Nat.le_of_lt qE.isLt) (d'.rhs qE) with
          | bot | top | neut => rw [hl, hr] at hqeb; cases hqeb
          | atom o s =>
              rw [hr] at hrg2; dsimp only [InRgExt] at hrg2
              refine ⟨⟨o.val, hrg2⟩, ⟨s, Or.inr (by congr 1)⟩, fun r hne => ⟨(fun _ h => by cases h), fun s' h => ?_⟩⟩
              injection h with ho'; apply hne; apply Fin.ext
              have hv := congrArg Fin.val ho'; dsimp [Cell.blockOrbit] at hv; exact hv.symm
      | atom o s =>
          cases hr : evalDagRef x0 d' (Nat.le_of_lt qE.isLt) (d'.rhs qE) with
          | bot | top | atom _ _ => rw [hl, hr] at hqeb; cases hqeb
          | neut =>
              rw [hl] at hrg1; dsimp only [InRgExt] at hrg1
              refine ⟨⟨o.val, hrg1⟩, ⟨s, Or.inl (by congr 1)⟩, fun r hne => ⟨fun s' h => ?_, (fun _ h => by cases h)⟩⟩
              injection h with ho'; apply hne; apply Fin.ext
              have hv := congrArg Fin.val ho'; dsimp [Cell.blockOrbit] at hv; exact hv.symm
    obtain ⟨rE, _, hrE_other⟩ := hex_rE
    have hiso_except_rE : ∀ j : Fin d'.size, d'.isJoin j = true →
        isDIntPair rE.val
          (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j))
          (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = false →
        IsIsolatedJoin g d' j := by
      intro j hjj hnrE
      rcases classify_join_gate g d' hpr.pruned j hjj with ⟨r, hr⟩ | heb | ⟨r1, r2, flip, hlt12, hcr⟩
      · have hr_ne : r ≠ rE := fun h => by subst h; rw [hr] at hnrE; cases hnrE
        exact isolated_of_unique_internal_join g d' hpr hb r j hjj hr (hd1 r) (fun j' hjj' hje' => by
          rw [hqE_unique j' hjj' hje']; exact hrE_other r hr_ne)
      · exact isolated_of_unique_neutral_join g d' hpr hh j hjj heb hE1
      · exact isolated_of_unique_cross_join g d' hpr r1 r2 hlt12 flip j hjj hcr (hcr1 r1 r2 hlt12 flip)
    have hj_ge2 : 2 ≤ countJoins d' := by
      have hj := pruned_J_decomp g d' hpr.pruned
      have hcr_ge := lemma_I5_cross_joins_ge g d' hpr
      have h2 : 2 ≤ g.blocks * (g.blocks - 1) := by
        have h := Nat.mul_le_mul hb (by omega : 1 ≤ g.blocks - 1)
        omega
      omega
    obtain ⟨q2, hjq2, hlast⟩ := exists_last_join (fun v => embedAtom_isCarrierAtom _) hpr.pruned
    obtain ⟨q1, hjq1, hq12, hlast2⟩ := exists_penultimate_join q2 hjq2 hlast hj_ge2
    have ⟨_, hout_all⟩ := (lemma_I2_excess_zero_iff hpr.pruned ho).mp hF0
    have hq2_rE : isDIntPair rE.val
        (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.lhs q2))
        (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.rhs q2)) = true := by
      cases h : isDIntPair rE.val
          (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.lhs q2))
          (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.rhs q2)) with
      | true => rfl
      | false => exfalso; exact not_last_of_isolated g d' hpr hlp'd q2 hjq2 hlast (hiso_except_rE q2 hjq2 h)
    have hq1_nrE : isDIntPair rE.val
        (evalDagRef x0 d' (Nat.le_of_lt q1.isLt) (d'.lhs q1))
        (evalDagRef x0 d' (Nat.le_of_lt q1.isLt) (d'.rhs q1)) = false := by
      cases h : isDIntPair rE.val
          (evalDagRef x0 d' (Nat.le_of_lt q1.isLt) (d'.lhs q1))
          (evalDagRef x0 d' (Nat.le_of_lt q1.isLt) (d'.rhs q1)) with
      | false => rfl
      | true =>
          exfalso
          have hne12 : q1 ≠ q2 := fun h' => by subst h'; omega
          have h2 : 2 ≤ dIntDag g d' rE := by
            unfold dIntDag; rw [countP_eq_sumNat]
            have hle := sumNat_le (fun i : Fin d'.size => (if i = q1 then 1 else 0) + (if i = q2 then 1 else 0))
              (fun i => if d'.isJoin i && isDIntPair rE.val
                (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.lhs i))
                (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i)) then 1 else 0)
              (List.finRange d'.size)
              (fun i _ => by
                by_cases h1 : i = q1
                · subst h1; simp [hne12, hjq1, h]
                · by_cases h2 : i = q2
                  · subst h2; simp [h1, hjq2, hq2_rE]
                  · simp [h1, h2])
            rw [sumNat_add,
                sumNat_ite_eq_of_mem q1 1 _ (List.nodup_finRange _) (List.mem_finRange q1),
                sumNat_ite_eq_of_mem q2 1 _ (List.nodup_finRange _) (List.mem_finRange q2)] at hle
            omega
          have := hd1 rE; omega
    exact not_penultimate_of_isolated g d' hpr hlp'd q1 q2 hjq1 hjq2 hq12 hlast2
      (fun t _ htlt htt _ => hout_all t (fun h => by
        subst h; have := pruned_gate_le_out hpr.pruned ho q2; omega) htt)
      (hiso_except_rE q1 hjq1 hq1_nrE)
  · omega

/-- **Theorem C (Exact Mixed `leaf-P` Lower Bound, arbitrary pinned `e` wires)**:
    For every `b ≥ 2, h ≥ 1`, every `IsLeafP` exact-guard `d : Dag (n + p)` satisfies
    `leafPBaseD0 g + 1 ≤ d.size`. -/
theorem theorem_C_leafP_mixed_lower_pin {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsExactGuardDagPin g p d) (hlp : d.IsLeafP)
    (hb : 2 ≤ g.blocks) (hh : 1 ≤ g.hLen) :
    leafPBaseD0 g + 1 ≤ d.size := by
  obtain ⟨d', hsz, hlp', hpr⟩ := prune_exact_guard_pin g d hd
  exact Nat.le_trans (theorem_C_leafP_mixed_lower_pruned g d' hpr (hlp' hlp) hb hh) hsz

/-- Constant-free specialization of **Theorem C** (`p = 0`): for every `b ≥ 2, h ≥ 1`,
    every `IsLeafP` exact-guard `d : Dag n` satisfies `leafPBaseD0 g + 1 ≤ d.size`. -/
theorem theorem_C_leafP_mixed_lower {k n : Nat} (g : Cell k n) (d : Dag n)
    (hd : IsExactGuardDag g d) (hlp : d.IsLeafP)
    (hb : 2 ≤ g.blocks) (hh : 1 ≤ g.hLen) :
    leafPBaseD0 g + 1 ≤ d.size :=
  theorem_C_leafP_mixed_lower_pin (p := 0) g d ((isExactGuardDagPin_zero_iff g d).mpr hd) hlp hb hh

/-! ### 5. Theorem D: Exact No-Neutral Lower Bound for `b ≥ 3, h = 0` (`D_0 + 3 - [m > b]`) -/

/-- Helper: when `totalCrossJoins g d = b * (b - 1)`, EVERY signed cross bucket has count `1`. -/
theorem all_cross_eq_one_of_total_eq {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hcr_eq : totalCrossJoins g d = g.blocks * (g.blocks - 1)) :
    ∀ r1 r2 : Fin g.blocks, r1.val < r2.val → ∀ flip : Bool, crossDag g d r1 r2 flip = 1 := by
  intro r1 r2 hlt12 flip
  have hmem : (r1, r2) ∈ allPairs (List.finRange g.blocks) :=
    mem_allPairs_of_lt (List.finRange g.blocks) (finRange_pairwise g.blocks)
      (List.mem_finRange r1) (List.mem_finRange r2) hlt12
  have h2sum : sumNat (fun pr => (crossDag g d pr.1 pr.2 false + crossDag g d pr.1 pr.2 true) - 2)
      (allPairs (List.finRange g.blocks)) = 0 := by
    have hsp : sumNat (fun pr => crossDag g d pr.1 pr.2 false + crossDag g d pr.1 pr.2 true)
        (allPairs (List.finRange g.blocks)) =
        sumNat (fun _ => 2) (allPairs (List.finRange g.blocks)) +
        sumNat (fun pr => (crossDag g d pr.1 pr.2 false + crossDag g d pr.1 pr.2 true) - 2)
          (allPairs (List.finRange g.blocks)) := by
      rw [← sumNat_add]; apply sumNat_congr; intro pr hpr'
      have hltp := allPairs_lt_of_pairwise (List.finRange g.blocks) (finRange_pairwise g.blocks) hpr'
      have h1 := lemma_I5_cross_bucket_ge_one g d hd pr.1 pr.2 hltp false
      have h2 := lemma_I5_cross_bucket_ge_one g d hd pr.1 pr.2 hltp true
      omega
    rw [sumNat_const, allPairs_length, List.length_finRange] at hsp
    have hch := choose_two_mul_two g.blocks
    have hlen2 : (allPairs (List.finRange g.blocks)).length * 2 = g.blocks * (g.blocks - 1) := by
      rw [allPairs_length, List.length_finRange]; omega
    rw [Nat.mul_comm] at hsp
    change totalCrossJoins g d = _ at hsp
    omega
  have hpr0 := (sumNat_eq_zero_iff _ _).mp h2sum (r1, r2) hmem
  dsimp only at hpr0
  have hf := lemma_I5_cross_bucket_ge_one g d hd r1 r2 hlt12 false
  have ht := lemma_I5_cross_bucket_ge_one g d hd r1 r2 hlt12 true
  cases flip <;> omega

/-- Helper: when `totalCrossJoins g d = b * (b - 1) + 1`, there exists a unique doubled signed
    cross bucket `(ra, rb, f0)` (`ra < rb`, `crossDag = 2`), and EVERY OTHER signed cross bucket
    has count `1`. -/
theorem unique_doubled_cross_bucket {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hcr_eq : totalCrossJoins g d = g.blocks * (g.blocks - 1) + 1) :
    ∃ (ra rb : Fin g.blocks) (f0 : Bool), ra.val < rb.val ∧ crossDag g d ra rb f0 = 2 ∧
      ∀ (r1 r2 : Fin g.blocks), r1.val < r2.val → ∀ flip : Bool,
        ¬ (r1 = ra ∧ r2 = rb ∧ flip = f0) → crossDag g d r1 r2 flip = 1 := by
  have hex_ge2 : ∃ pr ∈ allPairs (List.finRange g.blocks),
      2 ≤ crossDag g d pr.1 pr.2 false ∨ 2 ≤ crossDag g d pr.1 pr.2 true := by
    rcases all_true_or_false (fun pr : Fin g.blocks × Fin g.blocks =>
        decide (crossDag g d pr.1 pr.2 false ≤ 1 ∧ crossDag g d pr.1 pr.2 true ≤ 1))
        (allPairs (List.finRange g.blocks)) with hall | ⟨pr, hprm, hprf⟩
    · exfalso
      have hle : totalCrossJoins g d ≤ sumNat (fun _ => 2) (allPairs (List.finRange g.blocks)) := by
        unfold totalCrossJoins; apply sumNat_le; intro pr hpr'
        have h := decide_eq_true_iff.mp (hall pr hpr'); omega
      rw [sumNat_const, allPairs_length, List.length_finRange] at hle
      have hch := choose_two_mul_two g.blocks
      rw [Nat.mul_comm] at hle; omega
    · simp only [decide_eq_false_iff_not] at hprf
      exact ⟨pr, hprm, by
        by_cases h1 : 2 ≤ crossDag g d pr.1 pr.2 false
        · exact Or.inl h1
        · exact Or.inr (by
            by_cases h2 : 2 ≤ crossDag g d pr.1 pr.2 true
            · exact h2
            · exact absurd ⟨by omega, by omega⟩ hprf)⟩
  obtain ⟨⟨ra, rb⟩, hpm, hge2⟩ := hex_ge2
  have hlt_ab : ra.val < rb.val := allPairs_lt_of_pairwise (List.finRange g.blocks) (finRange_pairwise g.blocks) hpm
  let f0 : Bool := if 2 ≤ crossDag g d ra rb false then false else true
  have hf0_ge2 : 2 ≤ crossDag g d ra rb f0 := by
    dsimp only [f0]; by_cases h : 2 ≤ crossDag g d ra rb false
    · simp [h]
    · simp only [h, ite_false]; rcases hge2 with h' | h'
      · exact absurd h' h
      · exact h'
  have hsum_ex : sumNat (fun pr => (crossDag g d pr.1 pr.2 false + crossDag g d pr.1 pr.2 true) - 2)
      (allPairs (List.finRange g.blocks)) = 1 := by
    have hsp : sumNat (fun pr => crossDag g d pr.1 pr.2 false + crossDag g d pr.1 pr.2 true)
        (allPairs (List.finRange g.blocks)) =
        sumNat (fun _ => 2) (allPairs (List.finRange g.blocks)) +
        sumNat (fun pr => (crossDag g d pr.1 pr.2 false + crossDag g d pr.1 pr.2 true) - 2)
          (allPairs (List.finRange g.blocks)) := by
      rw [← sumNat_add]; apply sumNat_congr; intro pr hpr'
      have hltp := allPairs_lt_of_pairwise (List.finRange g.blocks) (finRange_pairwise g.blocks) hpr'
      have h1 := lemma_I5_cross_bucket_ge_one g d hd pr.1 pr.2 hltp false
      have h2 := lemma_I5_cross_bucket_ge_one g d hd pr.1 pr.2 hltp true
      omega
    rw [sumNat_const, allPairs_length, List.length_finRange] at hsp
    have hch := choose_two_mul_two g.blocks
    rw [Nat.mul_comm] at hsp; change totalCrossJoins g d = _ at hsp; omega
  have hsingle_ab := single_le_sumNat (fun pr => (crossDag g d pr.1 pr.2 false + crossDag g d pr.1 pr.2 true) - 2)
    (allPairs (List.finRange g.blocks)) hpm
  dsimp only at hsingle_ab
  have hab_f := lemma_I5_cross_bucket_ge_one g d hd ra rb hlt_ab false
  have hab_t := lemma_I5_cross_bucket_ge_one g d hd ra rb hlt_ab true
  have hab_sum : crossDag g d ra rb false + crossDag g d ra rb true = 3 := by
    cases hf : f0 <;> rw [hf] at hf0_ge2 <;> omega
  have hf0_eq2 : crossDag g d ra rb f0 = 2 := by
    dsimp only [f0] at hf0_ge2 ⊢
    by_cases h : 2 ≤ crossDag g d ra rb false <;> simp [h] at hf0_ge2 ⊢ <;> omega
  refine ⟨ra, rb, f0, hlt_ab, hf0_eq2, fun r1 r2 hlt12 flip hne => ?_⟩
  by_cases hpair : (r1, r2) = (ra, rb)
  · injection hpair with h1 h2; subst h1; subst h2
    have hfn : flip ≠ f0 := fun h => hne ⟨rfl, rfl, h⟩
    cases flip <;> cases hf : f0 <;> rw [hf] at hfn hf0_eq2
    · exact absurd rfl hfn
    · omega
    · omega
    · exact absurd rfl hfn
  · have hmem12 : (r1, r2) ∈ allPairs (List.finRange g.blocks) :=
      mem_allPairs_of_lt (List.finRange g.blocks) (finRange_pairwise g.blocks)
        (List.mem_finRange r1) (List.mem_finRange r2) hlt12
    have hnd_ap : (allPairs (List.finRange g.blocks)).Nodup :=
      allPairs_nodup_of_pairwise (List.finRange g.blocks) (finRange_pairwise g.blocks)
    have htwo := sumNat_le
      (fun pr => (if pr = (ra, rb) then (crossDag g d ra rb false + crossDag g d ra rb true) - 2 else 0) +
                 (if pr = (r1, r2) then (crossDag g d r1 r2 false + crossDag g d r1 r2 true) - 2 else 0))
      (fun pr => (crossDag g d pr.1 pr.2 false + crossDag g d pr.1 pr.2 true) - 2)
      (allPairs (List.finRange g.blocks))
      (fun pr _ => by
        by_cases h1 : pr = (ra, rb)
        · subst h1; simp [Ne.symm hpair]
        · by_cases h2 : pr = (r1, r2)
          · subst h2; simp [h1]
          · simp [h1, h2])
    rw [sumNat_add,
        sumNat_ite_eq_of_mem (ra, rb) _ _ hnd_ap hpm,
        sumNat_ite_eq_of_mem (r1, r2) _ _ hnd_ap hmem12] at htwo
    have h1 := lemma_I5_cross_bucket_ge_one g d hd r1 r2 hlt12 false
    have h2 := lemma_I5_cross_bucket_ge_one g d hd r1 r2 hlt12 true
    cases flip <;> (clear hne; omega)

/-- Helper: extract the third-last join `q1 < q2 < q3` when `3 ≤ countJoins d`. -/
theorem exists_third_last_join {N : Nat} {d : Dag N}
    (q2 q3 : Fin d.size) (hjq2 : d.isJoin q2 = true) (hjq3 : d.isJoin q3 = true)
    (hq23 : q2.val < q3.val)
    (hlast2 : ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q2.val ∨ i = q3)
    (hj3 : 3 ≤ countJoins d) :
    ∃ q1 : Fin d.size, d.isJoin q1 = true ∧ q1.val < q2.val ∧
      ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q1.val ∨ i = q2 ∨ i = q3 := by
  have hex_lt : ∃ j : Fin d.size, j.val < q2.val ∧ d.isJoin j = true := by
    rcases all_true_or_false (fun i : Fin d.size => decide (i = q2) || decide (i = q3) || !(d.isJoin i)) (List.finRange d.size) with hall | ⟨j, _, hj⟩
    · exfalso
      have hle2 : countJoins d ≤
          (List.finRange d.size).countP (fun i => decide (i = q2)) +
          (List.finRange d.size).countP (fun i => decide (i = q3)) := by
        unfold countJoins
        rw [countP_eq_sumNat, countP_eq_sumNat, countP_eq_sumNat, ← sumNat_add]
        apply sumNat_le; intro i hi
        by_cases hji : d.isJoin i = true
        · have h := hall i hi; rw [hji] at h; simp only [Bool.not_true, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at h
          rcases h with rfl | rfl <;> simp [hji]
        · have h' := Bool.eq_false_iff.mpr hji; simp [h']
      rw [countP_eq_beq_of_mem q2 _ (List.nodup_finRange _) (List.mem_finRange q2),
          countP_eq_beq_of_mem q3 _ (List.nodup_finRange _) (List.mem_finRange q3)] at hle2
      omega
    · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at hj
      rcases hlast2 j hj.2 with hle | heq
      · have hne : j.val ≠ q2.val := fun h => hj.1.1 (Fin.ext h)
        exact ⟨j, by omega, hj.2⟩
      · exact absurd heq hj.1.2
  obtain ⟨j0, hj0lt, hj0⟩ := hex_lt
  have hmax : ∀ (rem : Nat), (∃ j : Fin d.size, q2.val - 1 - j.val ≤ rem ∧ j.val < q2.val ∧ d.isJoin j = true) →
      ∃ q1 : Fin d.size, d.isJoin q1 = true ∧ q1.val < q2.val ∧
        ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q1.val ∨ i = q2 ∨ i = q3 := by
    intro rem; induction rem with
    | zero =>
        intro ⟨j, hj, hjlt, hjj⟩
        refine ⟨j, hjj, hjlt, fun i hi => ?_⟩
        by_cases h3 : i = q3; exact Or.inr (Or.inr h3)
        by_cases h2 : i = q2; exact Or.inr (Or.inl h2)
        left
        rcases hlast2 i hi with hle | heq
        · have hne : i.val ≠ q2.val := fun h' => h2 (Fin.ext h'); omega
        · exact absurd heq h3
    | succ rem ih =>
        intro ⟨j, hj, hjlt, hjj⟩
        by_cases hex' : (List.finRange d.size).any (fun u => decide (q2.val - 1 - u.val ≤ rem ∧ u.val < q2.val) && d.isJoin u) = true
        · obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hex'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
          exact ih ⟨u, hu.1.1, hu.1.2, hu.2⟩
        · refine ⟨j, hjj, hjlt, fun u hu => ?_⟩
          by_cases h3 : u = q3; exact Or.inr (Or.inr h3)
          by_cases h2 : u = q2; exact Or.inr (Or.inl h2)
          left
          by_cases hle : u.val ≤ j.val
          · exact hle
          · exfalso
            rcases hlast2 u hu with hle2 | heq
            · have hne : u.val ≠ q2.val := fun h' => h2 (Fin.ext h')
              exact hex' (List.any_eq_true.mpr ⟨u, List.mem_finRange u, by
                simp only [hu, Bool.and_true, decide_eq_true_eq]; exact ⟨by omega, by omega⟩⟩)
            · exact absurd heq h3
  exact hmax q2.val ⟨j0, by omega, hj0lt, hj0⟩

/-- Helper: exclude `q1 < q2` being the last two joins under `F_top = 0` when `φ` (`mergeMkMap` or
    `eraseMkMap`) collapses BOTH `q1` and `q2` to the SAME carrier atom `c` while preserving all
    other joins! -/
private theorem exclude_last_two_same_map_atom {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hlp : d.IsLeafP)
    {o : Fin d.size} {fo : Bool} (ho : d.out = .gate o fo)
    (hF0 : excessTopFanout (embed (padNeut p g.rep)) d o = 0)
    (q1 q2 : Fin d.size) (hjq1 : d.isJoin q1 = true) (hjq2 : d.isJoin q2 = true)
    (hq12 : q1.val < q2.val)
    (hlast2 : ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q1.val ∨ i = q2)
    (xw : Word k n) (hbot : evalDag (embed (padNeut p xw)) d = .bot)
    (φ : Mk k → Mk k) (hφ_top : φ .top = .top)
    (hφ_p : ∀ f u, φ (Mk.invPBool f u) = Mk.invPBool f (φ u))
    (hφ_at : ∀ u : Mk k, u.isCarrierAtom → (φ u).isCarrierAtom)
    (hinp : ∀ v : Fin (n + p), embed (padNeut p xw) v = φ (embed (padNeut p g.rep) v))
    (hjoin_lt : ∀ i : Fin d.size, i.val < q2.val → d.isJoin i = true → i ≠ q1 →
      φ (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt i.isLt) (d.lhs i)) ≠
      φ (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt i.isLt) (d.rhs i)))
    (c : Mk k) (hc : c.isCarrierAtom)
    (hq1_l : φ (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q1.isLt) (d.lhs q1)) = c)
    (hq1_r : φ (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q1.isLt) (d.rhs q1)) = c)
    (hq2_in : Mk.inUp c (Mk.join
      (φ (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q2.isLt) (d.lhs q2)))
      (φ (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q2.isLt) (d.rhs q2)))) = true) : False := by
  let x0 := embed (padNeut p g.rep)
  let xw' := embed (padNeut p xw)
  have ⟨_, hout_all⟩ := (lemma_I2_excess_zero_iff hd.pruned ho).mp hF0
  have hmap : ∀ (m : Nat) (hm : m < d.size), m < q2.val → depFromGate d q1 m = false →
      evalDagGate xw' d m hm = φ (evalDagGate x0 d m hm) :=
    eval_eq_map_pruned_of_not_dep hd.pruned φ hφ_top hφ_p hinp q1 q2.val (Nat.le_of_lt q2.isLt)
      (fun i hilt hji hnd => hjoin_lt i hilt hji (fun h => by subst h; rw [depFromGate_self] at hnd; cases hnd))
      hφ_at
  have hql1 : evalDagRef xw' d (Nat.le_of_lt q1.isLt) (d.lhs q1) = c := by
    rw [evalRef_eq_map_of_not_dep φ hφ_p hinp q1 q1.val (Nat.le_of_lt q1.isLt)
      (fun m hm hlt hnd => hmap m hm (Nat.lt_trans hlt hq12) hnd) (d.lhs q1)
      (by cases d.lhs q1 with | inp _ _ => rfl | gate u _ => exact depFromGate_lt_false d q1 u.val u.isLt)]
    exact hq1_l
  have hqr1 : evalDagRef xw' d (Nat.le_of_lt q1.isLt) (d.rhs q1) = c := by
    rw [evalRef_eq_map_of_not_dep φ hφ_p hinp q1 q1.val (Nat.le_of_lt q1.isLt)
      (fun m hm hlt hnd => hmap m hm (Nat.lt_trans hlt hq12) hnd) (d.rhs q1)
      (by cases d.rhs q1 with | inp _ _ => rfl | gate u _ => exact depFromGate_lt_false d q1 u.val u.isLt)]
    exact hq1_r
  have hq1_v : evalDagGate xw' d q1.val q1.isLt = c := by
    rw [evalDagGate_eq xw' d q1, hjq1]; simp only [ite_true]; rw [hql1, hqr1, Mk.join_self]
  have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms q2 hjq2
  exact lemma_B_isolated_penultimate_join (fun v => embedAtom_isCarrierAtom _) hd.pruned hlp
    q1 q2 hjq1 hjq2 hq12 hlast2
    (fun t _ htlt htt _ => hout_all t (fun h => by subst h; have := pruned_gate_le_out hd.pruned ho q2; omega) htt)
    c hc hq1_v
    (fun t htlt htt hnd => by change evalDagGate x0 d t.val t.isLt = .top at htt; rw [hmap t.val t.isLt htlt hnd, htt, hφ_top])
    (fun hnd => by
      rw [evalRef_eq_map_of_not_dep φ hφ_p hinp q1 q2.val (Nat.le_of_lt q2.isLt) hmap (d.lhs q2) hnd]
      exact hφ_at _ ha1)
    (fun hnd => by
      rw [evalRef_eq_map_of_not_dep φ hφ_p hinp q1 q2.val (Nat.le_of_lt q2.isLt) hmap (d.rhs q2) hnd]
      exact hφ_at _ ha2)
    (fun hndl hndr => by
      rw [evalDagGate_eq xw' d q2, hjq2]; simp only [ite_true]
      rw [evalRef_eq_map_of_not_dep φ hφ_p hinp q1 q2.val (Nat.le_of_lt q2.isLt) hmap (d.lhs q2) hndl,
          evalRef_eq_map_of_not_dep φ hφ_p hinp q1 q2.val (Nat.le_of_lt q2.isLt) hmap (d.rhs q2) hndr]
      exact hq2_in)
    hbot

/-- Helper: exclude an isolated third-last join `q1 < q2 < q3` under `F_top = 0` when `q2, q3`
    have disjoint target arm sets AND `q1` is isolated by a map `φ` (`mergeMkMap` or `eraseMkMap`)! -/
private theorem exclude_third_last_isolated_disjoint_pair {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hlp : d.IsLeafP)
    {o : Fin d.size} {fo : Bool} (ho : d.out = .gate o fo)
    (hF0 : excessTopFanout (embed (padNeut p g.rep)) d o = 0)
    (q1 q2 q3 : Fin d.size)
    (hjq1 : d.isJoin q1 = true) (hjq2 : d.isJoin q2 = true) (hjq3 : d.isJoin q3 = true)
    (hq12 : q1.val < q2.val) (hq23 : q2.val < q3.val)
    (hlast3 : ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q1.val ∨ i = q2 ∨ i = q3)
    (hdisj :
      evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q2.isLt) (d.lhs q2) ≠
        evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q3.isLt) (d.lhs q3) ∧
      evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q2.isLt) (d.lhs q2) ≠
        evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q3.isLt) (d.rhs q3) ∧
      evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q2.isLt) (d.rhs q2) ≠
        evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q3.isLt) (d.lhs q3) ∧
      evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q2.isLt) (d.rhs q2) ≠
        evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q3.isLt) (d.rhs q3))
    (xw : Word k n) (hbot : evalDag (embed (padNeut p xw)) d = .bot)
    (φ : Mk k → Mk k) (hφ_top : φ .top = .top)
    (hφ_p : ∀ f u, φ (Mk.invPBool f u) = Mk.invPBool f (φ u))
    (hφ_at : ∀ u : Mk k, u.isCarrierAtom → (φ u).isCarrierAtom)
    (hinp : ∀ v : Fin (n + p), embed (padNeut p xw) v = φ (embed (padNeut p g.rep) v))
    (hjoin_ne : ∀ j : Fin d.size, d.isJoin j = true → j ≠ q1 →
      φ (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt j.isLt) (d.lhs j)) ≠
      φ (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt j.isLt) (d.rhs j)))
    (c : Mk k) (hc : c.isCarrierAtom)
    (hq1_v : evalDagGate (embed (padNeut p xw)) d q1.val q1.isLt = c) : False := by
  let x0 := embed (padNeut p g.rep)
  let xw' := embed (padNeut p xw)
  have ⟨_, hout_all⟩ := (lemma_I2_excess_zero_iff hd.pruned ho).mp hF0
  have hq1_top : evalDagGate x0 d q1.val q1.isLt = .top := by
    have ⟨ha1, ha2, hne⟩ := hd.pruned.join_atoms q1 hjq1
    rw [evalDagGate_eq x0 d q1, hjq1]; simp only [ite_true]; exact Mk.join_ne_atoms _ _ ha1 ha2 hne
  have hlast2 : ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q2.val ∨ i = q3 := by
    intro i hi; rcases hlast3 i hi with h1 | rfl | rfl; exact Or.inl (by omega); exact Or.inl (Nat.le_refl _); exact Or.inr rfl
  have hlast1 : ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ q3.val := by
    intro i hi; rcases hlast2 i hi with hle | rfl <;> omega
  have hmap_all : ∀ (m : Nat) (hm : m < d.size), depFromGate d q1 m = false →
      evalDagGate xw' d m hm = φ (evalDagGate x0 d m hm) := fun m hm hnd =>
    eval_eq_map_pruned_of_not_dep hd.pruned φ hφ_top hφ_p hinp q1 d.size (Nat.le_refl _)
      (fun i _ hji hndi => hjoin_ne i hji (fun h => by subst h; rw [depFromGate_self] at hndi; cases hndi))
      hφ_at m hm hm hnd
  have hno_join12 : ∀ i : Fin d.size, q1.val < i.val → i.val < q2.val →
      d.isJoin i = true → depFromGate d q1 i.val = false := by
    intro i h1 h2 hi; exfalso
    rcases hlast3 i hi with hle | rfl | rfl <;> omega
  have hout1_lt3 : ∀ t : Fin d.size, t.val < q3.val → evalDagGate x0 d t.val t.isLt = .top → outdeg d t = 1 :=
    fun t htlt htt => hout_all t (fun h => by subst h; have := pruned_gate_le_out hd.pruned ho q3; omega) htt
  have hclose_if_q2_ndep : depFromGate d q1 q2.val = false → False := by
    intro hq2_nd
    have hno_join13 : ∀ i : Fin d.size, q1.val < i.val → i.val < q3.val →
        d.isJoin i = true → depFromGate d q1 i.val = false := by
      intro i h1 h2 hi
      rcases hlast3 i hi with hle | rfl | rfl
      · omega
      · exact hq2_nd
      · omega
    rcases local_top_fanout_one_taint hd.pruned hlp q1 hq1_top q3.val (Nat.le_of_lt q3.isLt) (by omega)
        hno_join13 (fun t _ htlt htt _ => hout1_lt3 t htlt htt) with
      ⟨hno_atom3, ⟨_, _⟩⟩ | ⟨hno_esc3, ⟨a0, _, hatom3⟩⟩
    · have hndep_arm3 : ∀ (ref : DagRef (n + p) q3.val),
          (evalDagRef x0 d (Nat.le_of_lt q3.isLt) ref).isCarrierAtom → refDepFrom d q1 ref = false := by
        intro ref hrat; cases ref with
        | inp _ _ => rfl
        | gate u f =>
            dsimp only [refDepFrom]
            exact hno_atom3 ⟨u.val, Nat.lt_trans u.isLt q3.isLt⟩ u.isLt
              (fun ht => by
                have ht' : evalDagGate x0 d u.val (Nat.lt_trans u.isLt q3.isLt) = .top := ht
                simp only [evalDagRef, ht', Mk.invPBool_top] at hrat; exact hrat)
      have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms q3 hjq3
      have hq3_top_w : evalDagGate xw' d q3.val q3.isLt = .top := by
        rw [evalDagGate_eq xw' d q3, hjq3]; simp only [ite_true]
        rw [evalRef_eq_map_of_not_dep φ hφ_p hinp q1 q3.val (Nat.le_of_lt q3.isLt) (fun m hm _ h => hmap_all m hm h) (d.lhs q3) (hndep_arm3 _ ha1),
            evalRef_eq_map_of_not_dep φ hφ_p hinp q1 q3.val (Nat.le_of_lt q3.isLt) (fun m hm _ h => hmap_all m hm h) (d.rhs q3) (hndep_arm3 _ ha2)]
        exact Mk.join_ne_atoms _ _ (hφ_at _ ha1) (hφ_at _ ha2) (hjoin_ne q3 hjq3 (fun h => by subst h; omega))
      have hin : ∀ (m : Nat) (hm : m < d.size), evalDagGate x0 d m hm = .top →
          Mk.inUp c (evalDagGate xw' d m hm) = true := by
        intro m; induction m using Nat.strongRecOn with
        | ind m ih =>
            intro hm hm_top
            by_cases heq1 : m = q1.val; subst heq1; rw [hq1_v]; simp [Mk.inUp]
            by_cases heq2 : m = q2.val
            · subst heq2; rw [hmap_all q2.val q2.isLt hq2_nd, hm_top, hφ_top]; simp [Mk.inUp]
            by_cases heq3 : m = q3.val; subst heq3; rw [hq3_top_w]; simp [Mk.inUp]
            by_cases hlt : m < q1.val
            · rw [hmap_all m hm (depFromGate_lt_false d q1 m hlt), hm_top, hφ_top]; simp [Mk.inUp]
            have hnj : d.isJoin ⟨m, hm⟩ = false := by
              cases h : d.isJoin ⟨m, hm⟩ with
              | false => rfl
              | true =>
                  exfalso; rcases hlast3 ⟨m, hm⟩ h with hle | he | he
                  · dsimp at hle; omega
                  · exact heq2 (congrArg Fin.val he)
                  · exact heq3 (congrArg Fin.val he)
            rcases pruned_gate_cases hd.pruned ⟨m, hm⟩ with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨_, ha⟩ | ⟨_, ha⟩
            · rw [hnj] at hj; cases hj
            · simp only [isMttGate, Bool.and_eq_true, decide_eq_true_eq] at hmtt
              have href_in : ∀ (ref : DagRef (n + p) m), ref.isLeafP →
                  evalDagRef x0 d (Nat.le_of_lt hm) ref = .top →
                  Mk.inUp c (evalDagRef xw' d (Nat.le_of_lt hm) ref) = true := by
                intro ref hrl hrt; cases ref with
                | inp v f =>
                    exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (embedAtom_isCarrierAtom (padNeut p g.rep v))
                    simp only [evalDagRef, x0, embed] at hrt; rw [hrt] at ha; exact ha
                | gate u f =>
                    dsimp only [DagRef.isLeafP] at hrl; subst hrl
                    simp only [evalDagRef, Mk.invPBool] at hrt ⊢
                    exact ih u.val u.isLt (Nat.lt_trans u.isLt hm) hrt
              rw [evalDagGate_eq xw' d ⟨m, hm⟩, hnj]; simp only [Bool.false_eq_true, ite_false]
              rw [Mk.inUp_meet _ _ _ hc, Bool.and_eq_true]
              exact ⟨href_in _ (hlp.1 ⟨m, hm⟩).1 hmtt.1.2, href_in _ (hlp.1 ⟨m, hm⟩).2 hmtt.2⟩
            · rw [hm_top] at ha; cases ha
            · rw [hm_top] at ha; cases ha
      have hfo : fo = false := by have h := hlp.2; rw [ho] at h; exact h
      subst hfo
      have ho_top : evalDagGate x0 d o.val o.isLt = .top := by
        have h := hd.pruned.eval_top; unfold evalDag at h; rw [ho] at h; exact h
      have ho_in := hin o.val o.isLt ho_top
      unfold evalDag at hbot; rw [ho] at hbot; simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hbot
      rw [hbot] at ho_in; cases c <;> simp [Mk.inUp, Mk.isCarrierAtom] at hc ho_in
    · have ⟨ha1, ha2, hne3⟩ := hd.pruned.join_atoms q3 hjq3
      have hndep_of_ne : ∀ (ref : DagRef (n + p) q3.val), ref.isLeafP →
          (evalDagRef x0 d (Nat.le_of_lt q3.isLt) ref).isCarrierAtom →
          evalDagRef x0 d (Nat.le_of_lt q3.isLt) ref ≠ a0 → refDepFrom d q1 ref = false := by
        intro ref hrl hrat hne; cases ref with
        | inp _ _ => rfl
        | gate u f =>
            dsimp only [DagRef.isLeafP] at hrl; subst hrl; dsimp only [refDepFrom]
            simp only [evalDagRef, Mk.invPBool] at hrat hne
            cases hdu : depFromGate d q1 u.val with
            | false => rfl
            | true =>
                exfalso
                exact hne (hatom3 ⟨u.val, Nat.lt_trans u.isLt q3.isLt⟩ u.isLt (fun ht => by rw [ht] at hrat; cases hrat) hdu)
      have hex_arm : ∃ a1 : Mk k, a1.isCarrierAtom ∧ Mk.inUp a1 (evalDagGate xw' d q3.val q3.isLt) = true := by
        by_cases hl_ne : evalDagRef x0 d (Nat.le_of_lt q3.isLt) (d.lhs q3) ≠ a0
        · have hnd := hndep_of_ne (d.lhs q3) (hlp.1 q3).1 ha1 hl_ne
          have hval := evalRef_eq_map_of_not_dep φ hφ_p hinp q1 q3.val (Nat.le_of_lt q3.isLt) (fun m hm _ h => hmap_all m hm h) (d.lhs q3) hnd
          refine ⟨φ (evalDagRef x0 d (Nat.le_of_lt q3.isLt) (d.lhs q3)), hφ_at _ ha1, ?_⟩
          rw [evalDagGate_eq xw' d q3, hjq3]; simp only [ite_true]; rw [hval]
          exact Mk.inUp_join_of_left _ _ _ (hφ_at _ ha1) (by dsimp only [x0]; simp [Mk.inUp])
        · have hr_ne : evalDagRef x0 d (Nat.le_of_lt q3.isLt) (d.rhs q3) ≠ a0 := by
            intro h; apply hne3
            have hl_eq : evalDagRef x0 d (Nat.le_of_lt q3.isLt) (d.lhs q3) = a0 := by
              by_cases h' : evalDagRef x0 d (Nat.le_of_lt q3.isLt) (d.lhs q3) = a0; exact h'; exact absurd h' hl_ne
            exact hl_eq.trans h.symm
          have hnd := hndep_of_ne (d.rhs q3) (hlp.1 q3).2 ha2 hr_ne
          have hval := evalRef_eq_map_of_not_dep φ hφ_p hinp q1 q3.val (Nat.le_of_lt q3.isLt) (fun m hm _ h => hmap_all m hm h) (d.rhs q3) hnd
          refine ⟨φ (evalDagRef x0 d (Nat.le_of_lt q3.isLt) (d.rhs q3)), hφ_at _ ha2, ?_⟩
          rw [evalDagGate_eq xw' d q3, hjq3]; simp only [ite_true]; rw [hval]
          exact Mk.inUp_join_of_right _ _ _ (hφ_at _ ha2) (by dsimp only [x0]; simp [Mk.inUp])
      obtain ⟨a1, ha1_at, hq3_in⟩ := hex_arm
      exact finish_after_last_join_no_dep_escape (fun v => embedAtom_isCarrierAtom _) hd.pruned hlp
        q1 q3 (Nat.lt_trans hq12 hq23) hlast1 hno_esc3
        (fun t _ htt hnd => by change evalDagGate x0 d t.val t.isLt = .top at htt; rw [hmap_all t.val t.isLt hnd, htt, hφ_top])
        a1 ha1_at hq3_in hbot
  rcases local_top_fanout_one_taint hd.pruned hlp q1 hq1_top q2.val (Nat.le_of_lt q2.isLt) hq12
      hno_join12 (fun t _ htlt htt _ => hout1_lt3 t (by omega) htt) with
    ⟨hno_atom2, ⟨_, _⟩⟩ | ⟨hno_esc2, ⟨a0, ha0_at, hatom2⟩⟩
  · apply hclose_if_q2_ndep
    rw [depFromGate_eq d q1 q2]
    have hne : q2.val ≠ q1.val := by omega
    simp only [hne, ite_false]
    have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms q2 hjq2
    have hl : refDepFrom d q1 (d.lhs q2) = false := by
      cases hlu : d.lhs q2 with
      | inp _ _ => rfl
      | gate u f =>
          exact hno_atom2 ⟨u.val, Nat.lt_trans u.isLt q2.isLt⟩ u.isLt (fun ht => by rw [hlu] at ha1; simp only [evalDagRef, ht, Mk.invPBool_top] at ha1; exact ha1)
    have hr : refDepFrom d q1 (d.rhs q2) = false := by
      cases hru : d.rhs q2 with
      | inp _ _ => rfl
      | gate u f =>
          exact hno_atom2 ⟨u.val, Nat.lt_trans u.isLt q2.isLt⟩ u.isLt (fun ht => by rw [hru] at ha2; simp only [evalDagRef, ht, Mk.invPBool_top] at ha2; exact ha2)
    rw [hl, hr]; rfl
  · cases hq2_dep : depFromGate d q1 q2.val with
    | false => exact hclose_if_q2_ndep hq2_dep
    | true =>
        have hq2_has_a0 : evalDagRef x0 d (Nat.le_of_lt q2.isLt) (d.lhs q2) = a0 ∨
                          evalDagRef x0 d (Nat.le_of_lt q2.isLt) (d.rhs q2) = a0 := by
          have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms q2 hjq2
          rw [depFromGate_eq d q1 q2] at hq2_dep
          have hne : q2.val ≠ q1.val := by omega
          simp only [hne, ite_false, Bool.or_eq_true] at hq2_dep
          rcases hq2_dep with hl | hr
          · cases hlu : d.lhs q2 with
            | inp _ _ => rw [hlu] at hl; cases hl
            | gate u f =>
                rw [hlu] at hl; dsimp only [refDepFrom] at hl
                have hf : f = false := by have := (hlp.1 q2).1; rw [hlu] at this; exact this
                subst hf; rw [hlu] at ha1; simp only [evalDagRef, Mk.invPBool] at ha1
                left; simp only [evalDagRef, Mk.invPBool]
                exact hatom2 ⟨u.val, Nat.lt_trans u.isLt q2.isLt⟩ u.isLt (fun ht => by rw [ht] at ha1; exact ha1) hl
          · cases hru : d.rhs q2 with
            | inp _ _ => rw [hru] at hr; cases hr
            | gate u f =>
                rw [hru] at hr; dsimp only [refDepFrom] at hr
                have hf : f = false := by have := (hlp.1 q2).2; rw [hru] at this; exact this
                subst hf; rw [hru] at ha2; simp only [evalDagRef, Mk.invPBool] at ha2
                right; simp only [evalDagRef, Mk.invPBool]
                exact hatom2 ⟨u.val, Nat.lt_trans u.isLt q2.isLt⟩ u.isLt (fun ht => by rw [ht] at ha2; exact ha2) hr
        have hq3_l_ne : evalDagRef x0 d (Nat.le_of_lt q3.isLt) (d.lhs q3) ≠ a0 := by
          intro h; rcases hq2_has_a0 with h2 | h2
          · exact hdisj.1 (h2.trans h.symm)
          · exact hdisj.2.2.1 (h2.trans h.symm)
        have hq3_r_ne : evalDagRef x0 d (Nat.le_of_lt q3.isLt) (d.rhs q3) ≠ a0 := by
          intro h; rcases hq2_has_a0 with h2 | h2
          · exact hdisj.2.1 (h2.trans h.symm)
          · exact hdisj.2.2.2 (h2.trans h.symm)
        have ha0_ntop : Mk.top ≠ a0 := fun h => by rw [← h] at ha0_at; cases ha0_at
        have hnd2_imp_nd1 : ∀ (m : Nat) (hm : m < d.size), m < q3.val →
            depFromGate d q2 m = false →
            evalDagGate x0 d m hm ≠ a0 →
            (evalDagGate x0 d m hm = .top → q2.val ≤ m) →
            depFromGate d q1 m = false := by
          intro m; induction m using Nat.strongRecOn with
          | ind m ih =>
              intro hm hm3 hnd2 hna0 htop_ge
              by_cases hlt2 : m < q2.val
              · have hnt : evalDagGate x0 d m hm ≠ .top := fun ht => by have := htop_ge ht; omega
                cases h1 : depFromGate d q1 m with
                | false => rfl
                | true => exfalso; exact hna0 (hatom2 ⟨m, hm⟩ hlt2 hnt h1)
              · have hgt2 : q2.val < m := by
                  have hne : m ≠ q2.val := fun h => by subst h; rw [depFromGate_self] at hnd2; cases hnd2
                  omega
                have hnj : d.isJoin ⟨m, hm⟩ = false := by
                  cases h : d.isJoin ⟨m, hm⟩ with
                  | false => rfl
                  | true =>
                      exfalso; rcases hlast3 ⟨m, hm⟩ h with hle | he | he
                      · dsimp at hle; omega
                      · have := congrArg Fin.val he; dsimp at this; omega
                      · have := congrArg Fin.val he; dsimp at this; omega
                have hdeq2 := hnd2; rw [depFromGate_eq d q2 ⟨m, hm⟩] at hdeq2
                have hne_m2 : m ≠ q2.val := by omega
                simp only [hne_m2, ite_false, Bool.or_eq_false_iff] at hdeq2
                rw [depFromGate_eq d q1 ⟨m, hm⟩]
                have hne_m1 : m ≠ q1.val := by omega
                simp only [hne_m1, ite_false]
                have href_nd : ∀ (ref : DagRef (n + p) m),
                    (ref = d.lhs ⟨m, hm⟩ ∨ ref = d.rhs ⟨m, hm⟩) → ref.isLeafP →
                    refDepFrom d q2 ref = false →
                    evalDagRef x0 d (Nat.le_of_lt hm) ref ≠ a0 →
                    refDepFrom d q1 ref = false := by
                  intro ref hlr hrl hrf2 hrf_na0; cases ref with
                  | inp _ _ => rfl
                  | gate u f =>
                      dsimp only [DagRef.isLeafP] at hrl; subst hrl
                      dsimp only [refDepFrom] at hrf2 ⊢
                      simp only [evalDagRef, Mk.invPBool] at hrf_na0
                      by_cases hu_top : evalDagGate x0 d u.val (Nat.lt_trans u.isLt hm) = .top
                      · by_cases hu_lt2 : u.val < q2.val
                        · cases h1 : depFromGate d q1 u.val with
                          | false => rfl
                          | true =>
                              exfalso
                              have ⟨hl0, hr0⟩ := (hno_esc2 ⟨u.val, Nat.lt_trans u.isLt hm⟩ hu_lt2 hu_top h1).2 ⟨m, hm⟩ (Nat.le_of_lt hgt2)
                              rcases hlr with hEq | hEq
                              · rw [← hEq] at hl0; simp [refUsesGate] at hl0
                              · rw [← hEq] at hr0; simp [refUsesGate] at hr0
                        · exact ih u.val u.isLt (Nat.lt_trans u.isLt hm) (Nat.lt_trans u.isLt hm3) hrf2 hrf_na0 (fun _ => by omega)
                      · exact ih u.val u.isLt (Nat.lt_trans u.isLt hm) (Nat.lt_trans u.isLt hm3) hrf2 hrf_na0 (fun ht => absurd ht hu_top)
                rcases pruned_gate_cases hd.pruned ⟨m, hm⟩ with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
                · rw [hnj] at hj; cases hj
                · simp only [isMttGate, Bool.and_eq_true, decide_eq_true_eq] at hmtt
                  have h1 := href_nd _ (Or.inl rfl) (hlp.1 ⟨m, hm⟩).1 hdeq2.1 (by rw [hmtt.1.2]; exact ha0_ntop)
                  have h2 := href_nd _ (Or.inr rfl) (hlp.1 ⟨m, hm⟩).2 hdeq2.2 (by rw [hmtt.2]; exact ha0_ntop)
                  rw [h1, h2]; rfl
                · simp only [isMtaGate, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hmta
                  rcases hmta.2 with ⟨hlt, _⟩ | ⟨_, hrt⟩
                  · have hev : evalDagGate x0 d m hm = evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩) := by
                      rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmta.1]; simp only [Bool.false_eq_true, ite_false]; rw [hlt, Mk.meet_top_left]
                    have h1 := href_nd _ (Or.inl rfl) (hlp.1 ⟨m, hm⟩).1 hdeq2.1 (by rw [hlt]; exact ha0_ntop)
                    have h2 := href_nd _ (Or.inr rfl) (hlp.1 ⟨m, hm⟩).2 hdeq2.2 (by rw [← hev]; exact hna0)
                    rw [h1, h2]; rfl
                  · have hev : evalDagGate x0 d m hm = evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) := by
                      rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmta.1]; simp only [Bool.false_eq_true, ite_false]; rw [hrt, Mk.meet_top_right]
                    have h1 := href_nd _ (Or.inl rfl) (hlp.1 ⟨m, hm⟩).1 hdeq2.1 (by rw [← hev]; exact hna0)
                    have h2 := href_nd _ (Or.inr rfl) (hlp.1 ⟨m, hm⟩).2 hdeq2.2 (by rw [hrt]; exact ha0_ntop)
                    rw [h1, h2]; rfl
                · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmaa
                  have hev_r : evalDagGate x0 d m hm = evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩) := by
                    rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmaa.1.1.1]; simp only [Bool.false_eq_true, ite_false]; rw [hmaa.2, Mk.meet_self]
                  have hev_l : evalDagGate x0 d m hm = evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) :=
                    hev_r.trans hmaa.2.symm
                  have h1 := href_nd _ (Or.inl rfl) (hlp.1 ⟨m, hm⟩).1 hdeq2.1 (by rw [← hev_l]; exact hna0)
                  have h2 := href_nd _ (Or.inr rfl) (hlp.1 ⟨m, hm⟩).2 hdeq2.2 (by rw [← hev_r]; exact hna0)
                  rw [h1, h2]; rfl
        have ⟨ha2l, ha2r, hne2⟩ := hd.pruned.join_atoms q2 hjq2
        have hex_q2_in : ∃ a1 : Mk k, a1.isCarrierAtom ∧ Mk.inUp a1 (evalDagGate xw' d q2.val q2.isLt) = true := by
          by_cases hl_ne : evalDagRef x0 d (Nat.le_of_lt q2.isLt) (d.lhs q2) ≠ a0
          · have hnd : refDepFrom d q1 (d.lhs q2) = false := by
              cases hlu : d.lhs q2 with
              | inp _ _ => rfl
              | gate u f =>
                  have hf : f = false := by have := (hlp.1 q2).1; rw [hlu] at this; exact this
                  subst hf; rw [hlu] at ha2l hl_ne; simp only [evalDagRef, Mk.invPBool] at ha2l hl_ne
                  dsimp only [refDepFrom]
                  cases h1 : depFromGate d q1 u.val with
                  | false => rfl
                  | true => exfalso; exact hl_ne (hatom2 ⟨u.val, Nat.lt_trans u.isLt q2.isLt⟩ u.isLt (fun ht => by rw [ht] at ha2l; cases ha2l) h1)
            have hval := evalRef_eq_map_of_not_dep φ hφ_p hinp q1 q2.val (Nat.le_of_lt q2.isLt) (fun m hm _ h => hmap_all m hm h) (d.lhs q2) hnd
            refine ⟨φ (evalDagRef x0 d (Nat.le_of_lt q2.isLt) (d.lhs q2)), hφ_at _ ha2l, ?_⟩
            rw [evalDagGate_eq xw' d q2, hjq2]; simp only [ite_true]; rw [hval]
            exact Mk.inUp_join_of_left _ _ _ (hφ_at _ ha2l) (by dsimp only [x0]; simp [Mk.inUp])
          · have hr_ne : evalDagRef x0 d (Nat.le_of_lt q2.isLt) (d.rhs q2) ≠ a0 := by
              intro h; apply hne2
              have hl_eq : evalDagRef x0 d (Nat.le_of_lt q2.isLt) (d.lhs q2) = a0 := by
                by_cases h' : evalDagRef x0 d (Nat.le_of_lt q2.isLt) (d.lhs q2) = a0; exact h'; exact absurd h' hl_ne
              exact hl_eq.trans h.symm
            have hnd : refDepFrom d q1 (d.rhs q2) = false := by
              cases hru : d.rhs q2 with
              | inp _ _ => rfl
              | gate u f =>
                  have hf : f = false := by have := (hlp.1 q2).2; rw [hru] at this; exact this
                  subst hf; rw [hru] at ha2r hr_ne; simp only [evalDagRef, Mk.invPBool] at ha2r hr_ne
                  dsimp only [refDepFrom]
                  cases h1 : depFromGate d q1 u.val with
                  | false => rfl
                  | true => exfalso; exact hr_ne (hatom2 ⟨u.val, Nat.lt_trans u.isLt q2.isLt⟩ u.isLt (fun ht => by rw [ht] at ha2r; cases ha2r) h1)
            have hval := evalRef_eq_map_of_not_dep φ hφ_p hinp q1 q2.val (Nat.le_of_lt q2.isLt) (fun m hm _ h => hmap_all m hm h) (d.rhs q2) hnd
            refine ⟨φ (evalDagRef x0 d (Nat.le_of_lt q2.isLt) (d.rhs q2)), hφ_at _ ha2r, ?_⟩
            rw [evalDagGate_eq xw' d q2, hjq2]; simp only [ite_true]; rw [hval]
            exact Mk.inUp_join_of_right _ _ _ (hφ_at _ ha2r) (by dsimp only [x0]; simp [Mk.inUp])
        obtain ⟨a1, ha1_at, hq2_in⟩ := hex_q2_in
        have ⟨ha3l, ha3r, hne3⟩ := hd.pruned.join_atoms q3 hjq3
        have hq3_arm_nd1 : ∀ (ref : DagRef (n + p) q3.val), ref.isLeafP →
            (evalDagRef x0 d (Nat.le_of_lt q3.isLt) ref).isCarrierAtom →
            evalDagRef x0 d (Nat.le_of_lt q3.isLt) ref ≠ a0 →
            refDepFrom d q2 ref = false → refDepFrom d q1 ref = false := by
          intro ref hrl hrat hna0 hnd2; cases ref with
          | inp _ _ => rfl
          | gate u f =>
              dsimp only [DagRef.isLeafP] at hrl; subst hrl; dsimp only [refDepFrom] at hnd2 ⊢
              simp only [evalDagRef, Mk.invPBool] at hrat hna0
              have hu_nt : evalDagGate x0 d u.val (Nat.lt_trans u.isLt q3.isLt) ≠ .top := fun ht => by rw [ht] at hrat; cases hrat
              exact hnd2_imp_nd1 u.val (Nat.lt_trans u.isLt q3.isLt) u.isLt hnd2 hna0 (fun ht => absurd ht hu_nt)
        simp only [Mk.inUp, Bool.or_eq_true, decide_eq_true_eq] at hq2_in
        rcases hq2_in with hq2_a1 | hq2_top
        · have hq2_top0 : evalDagGate x0 d q2.val q2.isLt = .top := by
            rw [evalDagGate_eq x0 d q2, hjq2]; simp only [ite_true]; exact Mk.join_ne_atoms _ _ ha2l ha2r hne2
          have hno_join23 : ∀ i : Fin d.size, q2.val < i.val → i.val < q3.val →
              d.isJoin i = true → depFromGate d q2 i.val = false := by
            intro i h1 h2 hi; exfalso; rcases hlast3 i hi with hle | rfl | rfl <;> omega
          have htop_ge2_nd2 : ∀ t : Fin d.size, q2.val ≤ t.val → t.val < q3.val →
              evalDagGate x0 d t.val t.isLt = .top → depFromGate d q2 t.val = false →
              evalDagGate xw' d t.val t.isLt = .top := fun t hge hlt htt hnd2 => by
            rw [hmap_all t.val t.isLt (hnd2_imp_nd1 t.val t.isLt hlt hnd2 (by rw [htt]; exact ha0_ntop) (fun _ => hge)), htt, hφ_top]
          rcases local_top_fanout_one_taint hd.pruned hlp q2 hq2_top0 q3.val (Nat.le_of_lt q3.isLt) hq23
              hno_join23 (fun t _ htlt htt _ => hout1_lt3 t htlt htt) with
            ⟨hno_atom23, ⟨_, _⟩⟩ | ⟨hno_esc23, ⟨a0', _, hatom23⟩⟩
          · have hnd2_arm : ∀ (ref : DagRef (n + p) q3.val),
                (evalDagRef x0 d (Nat.le_of_lt q3.isLt) ref).isCarrierAtom → refDepFrom d q2 ref = false := by
              intro ref hrat; cases ref with
              | inp _ _ => rfl
              | gate u f =>
                  dsimp only [refDepFrom]
                  exact hno_atom23 ⟨u.val, Nat.lt_trans u.isLt q3.isLt⟩ u.isLt
                    (fun ht => by
                      have ht' : evalDagGate x0 d u.val (Nat.lt_trans u.isLt q3.isLt) = .top := ht
                      simp only [evalDagRef, ht', Mk.invPBool_top] at hrat; exact hrat)
            have hnd1_l := hq3_arm_nd1 (d.lhs q3) (hlp.1 q3).1 ha3l hq3_l_ne (hnd2_arm _ ha3l)
            have hnd1_r := hq3_arm_nd1 (d.rhs q3) (hlp.1 q3).2 ha3r hq3_r_ne (hnd2_arm _ ha3r)
            have hq3_top_w : evalDagGate xw' d q3.val q3.isLt = .top := by
              rw [evalDagGate_eq xw' d q3, hjq3]; simp only [ite_true]
              rw [evalRef_eq_map_of_not_dep φ hφ_p hinp q1 q3.val (Nat.le_of_lt q3.isLt) (fun m hm _ h => hmap_all m hm h) (d.lhs q3) hnd1_l,
                  evalRef_eq_map_of_not_dep φ hφ_p hinp q1 q3.val (Nat.le_of_lt q3.isLt) (fun m hm _ h => hmap_all m hm h) (d.rhs q3) hnd1_r]
              exact Mk.join_ne_atoms _ _ (hφ_at _ ha3l) (hφ_at _ ha3r) (hjoin_ne q3 hjq3 (fun h => by subst h; omega))
            have hin : ∀ (m : Nat) (hm : m < d.size), q2.val ≤ m → evalDagGate x0 d m hm = .top →
                Mk.inUp a1 (evalDagGate xw' d m hm) = true := by
              intro m; induction m using Nat.strongRecOn with
              | ind m ih =>
                  intro hm hge hm_top
                  by_cases heq2 : m = q2.val; subst heq2; rw [hq2_a1]; simp [Mk.inUp]
                  by_cases heq3 : m = q3.val; subst heq3; rw [hq3_top_w]; simp [Mk.inUp]
                  have hnj : d.isJoin ⟨m, hm⟩ = false := by
                    cases h : d.isJoin ⟨m, hm⟩ with
                    | false => rfl
                    | true =>
                        exfalso; rcases hlast3 ⟨m, hm⟩ h with hle | he | he
                        · dsimp at hle; omega
                        · exact heq2 (congrArg Fin.val he)
                        · exact heq3 (congrArg Fin.val he)
                  rcases pruned_gate_cases hd.pruned ⟨m, hm⟩ with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨_, ha⟩ | ⟨_, ha⟩
                  · rw [hnj] at hj; cases hj
                  · simp only [isMttGate, Bool.and_eq_true, decide_eq_true_eq] at hmtt
                    have href_in : ∀ (ref : DagRef (n + p) m),
                        (ref = d.lhs ⟨m, hm⟩ ∨ ref = d.rhs ⟨m, hm⟩) → ref.isLeafP →
                        evalDagRef x0 d (Nat.le_of_lt hm) ref = .top →
                        Mk.inUp a1 (evalDagRef xw' d (Nat.le_of_lt hm) ref) = true := by
                      intro ref hlr hrl hrt; cases ref with
                      | inp v f =>
                          exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (embedAtom_isCarrierAtom (padNeut p g.rep v))
                          simp only [evalDagRef, x0, embed] at hrt; rw [hrt] at ha; exact ha
                      | gate u f =>
                          dsimp only [DagRef.isLeafP] at hrl; subst hrl
                          simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hrt ⊢
                          by_cases hu_ge2 : q2.val ≤ u.val
                          · exact ih u.val u.isLt (Nat.lt_trans u.isLt hm) hu_ge2 hrt
                          · have hnd1_u : depFromGate d q1 u.val = false := by
                              cases h1 : depFromGate d q1 u.val with
                              | false => rfl
                              | true =>
                                  exfalso
                                  have ⟨hl0, hr0⟩ := (hno_esc2 ⟨u.val, Nat.lt_trans u.isLt hm⟩ (by dsimp; omega) hrt h1).2 ⟨m, hm⟩ hge
                                  rcases hlr with hEq | hEq
                                  · rw [← hEq] at hl0; simp [refUsesGate] at hl0
                                  · rw [← hEq] at hr0; simp [refUsesGate] at hr0
                            rw [hmap_all u.val (Nat.lt_trans u.isLt hm) hnd1_u, hrt, hφ_top]; simp [Mk.inUp]
                    rw [evalDagGate_eq xw' d ⟨m, hm⟩, hnj]; simp only [Bool.false_eq_true, ite_false]
                    rw [Mk.inUp_meet _ _ _ ha1_at, Bool.and_eq_true]
                    exact ⟨href_in _ (Or.inl rfl) (hlp.1 ⟨m, hm⟩).1 hmtt.1.2,
                           href_in _ (Or.inr rfl) (hlp.1 ⟨m, hm⟩).2 hmtt.2⟩
                  · rw [hm_top] at ha; cases ha
                  · rw [hm_top] at ha; cases ha
            have hfo : fo = false := by have h := hlp.2; rw [ho] at h; exact h
            subst hfo
            have ho_top : evalDagGate x0 d o.val o.isLt = .top := by
              have h := hd.pruned.eval_top; unfold evalDag at h; rw [ho] at h; exact h
            have ho_in := hin o.val o.isLt (pruned_gate_le_out hd.pruned ho q2) ho_top
            unfold evalDag at hbot; rw [ho] at hbot; simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hbot
            rw [hbot] at ho_in; cases a1 <;> simp [Mk.inUp, Mk.isCarrierAtom] at ha1_at ho_in
          · have hnd2_of_ne : ∀ (ref : DagRef (n + p) q3.val), ref.isLeafP →
                (evalDagRef x0 d (Nat.le_of_lt q3.isLt) ref).isCarrierAtom →
                evalDagRef x0 d (Nat.le_of_lt q3.isLt) ref ≠ a0' → refDepFrom d q2 ref = false := by
              intro ref hrl hrat hne; cases ref with
              | inp _ _ => rfl
              | gate u f =>
                  dsimp only [DagRef.isLeafP] at hrl; subst hrl; dsimp only [refDepFrom]
                  simp only [evalDagRef, Mk.invPBool] at hrat hne
                  cases hdu : depFromGate d q2 u.val with
                  | false => rfl
                  | true =>
                      exfalso
                      exact hne (hatom23 ⟨u.val, Nat.lt_trans u.isLt q3.isLt⟩ u.isLt (fun ht => by rw [ht] at hrat; cases hrat) hdu)
            have hex_arm3 : ∃ a2 : Mk k, a2.isCarrierAtom ∧ Mk.inUp a2 (evalDagGate xw' d q3.val q3.isLt) = true := by
              by_cases hl_ne : evalDagRef x0 d (Nat.le_of_lt q3.isLt) (d.lhs q3) ≠ a0'
              · have hnd1 := hq3_arm_nd1 (d.lhs q3) (hlp.1 q3).1 ha3l hq3_l_ne (hnd2_of_ne _ (hlp.1 q3).1 ha3l hl_ne)
                have hval := evalRef_eq_map_of_not_dep φ hφ_p hinp q1 q3.val (Nat.le_of_lt q3.isLt) (fun m hm _ h => hmap_all m hm h) (d.lhs q3) hnd1
                refine ⟨φ (evalDagRef x0 d (Nat.le_of_lt q3.isLt) (d.lhs q3)), hφ_at _ ha3l, ?_⟩
                rw [evalDagGate_eq xw' d q3, hjq3]; simp only [ite_true]; rw [hval]
                exact Mk.inUp_join_of_left _ _ _ (hφ_at _ ha3l) (by dsimp only [x0]; simp [Mk.inUp])
              · have hr_ne : evalDagRef x0 d (Nat.le_of_lt q3.isLt) (d.rhs q3) ≠ a0' := by
                  intro h; apply hne3
                  have hl_eq : evalDagRef x0 d (Nat.le_of_lt q3.isLt) (d.lhs q3) = a0' := by
                    by_cases h' : evalDagRef x0 d (Nat.le_of_lt q3.isLt) (d.lhs q3) = a0'; exact h'; exact absurd h' hl_ne
                  exact hl_eq.trans h.symm
                have hnd1 := hq3_arm_nd1 (d.rhs q3) (hlp.1 q3).2 ha3r hq3_r_ne (hnd2_of_ne _ (hlp.1 q3).2 ha3r hr_ne)
                have hval := evalRef_eq_map_of_not_dep φ hφ_p hinp q1 q3.val (Nat.le_of_lt q3.isLt) (fun m hm _ h => hmap_all m hm h) (d.rhs q3) hnd1
                refine ⟨φ (evalDagRef x0 d (Nat.le_of_lt q3.isLt) (d.rhs q3)), hφ_at _ ha3r, ?_⟩
                rw [evalDagGate_eq xw' d q3, hjq3]; simp only [ite_true]; rw [hval]
                exact Mk.inUp_join_of_right _ _ _ (hφ_at _ ha3r) (by dsimp only [x0]; simp [Mk.inUp])
            obtain ⟨a2, ha2_at, hq3_in⟩ := hex_arm3
            have hin3 : ∀ (m : Nat) (hm : m < d.size), q3.val ≤ m → evalDagGate x0 d m hm = .top →
                Mk.inUp a2 (evalDagGate xw' d m hm) = true := by
              intro m; induction m using Nat.strongRecOn with
              | ind m ih =>
                  intro hm hge hm_top
                  by_cases heq3 : m = q3.val; subst heq3; exact hq3_in
                  have hnj : d.isJoin ⟨m, hm⟩ = false := by
                    cases h : d.isJoin ⟨m, hm⟩ with
                    | false => rfl
                    | true => exfalso; have := hlast1 ⟨m, hm⟩ h; dsimp at this; omega
                  rcases pruned_gate_cases hd.pruned ⟨m, hm⟩ with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨_, ha⟩ | ⟨_, ha⟩
                  · rw [hnj] at hj; cases hj
                  · simp only [isMttGate, Bool.and_eq_true, decide_eq_true_eq] at hmtt
                    have href_in : ∀ (ref : DagRef (n + p) m),
                        (ref = d.lhs ⟨m, hm⟩ ∨ ref = d.rhs ⟨m, hm⟩) → ref.isLeafP →
                        evalDagRef x0 d (Nat.le_of_lt hm) ref = .top →
                        Mk.inUp a2 (evalDagRef xw' d (Nat.le_of_lt hm) ref) = true := by
                      intro ref hlr hrl hrt; cases ref with
                      | inp v f =>
                          exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (embedAtom_isCarrierAtom (padNeut p g.rep v))
                          simp only [evalDagRef, x0, embed] at hrt; rw [hrt] at ha; exact ha
                      | gate u f =>
                          dsimp only [DagRef.isLeafP] at hrl; subst hrl
                          simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hrt ⊢
                          by_cases hu_ge3 : q3.val ≤ u.val
                          · exact ih u.val u.isLt (Nat.lt_trans u.isLt hm) hu_ge3 hrt
                          · by_cases hu_ge2 : q2.val ≤ u.val
                            · have hnd2 : depFromGate d q2 u.val = false := by
                                cases h2 : depFromGate d q2 u.val with
                                | false => rfl
                                | true =>
                                    exfalso
                                    have ⟨hl0, hr0⟩ := (hno_esc23 ⟨u.val, Nat.lt_trans u.isLt hm⟩ (by dsimp; omega) hrt h2).2 ⟨m, hm⟩ hge
                                    rcases hlr with hEq | hEq
                                    · rw [← hEq] at hl0; simp [refUsesGate] at hl0
                                    · rw [← hEq] at hr0; simp [refUsesGate] at hr0
                              rw [htop_ge2_nd2 ⟨u.val, Nat.lt_trans u.isLt hm⟩ hu_ge2 (by dsimp; omega) hrt hnd2]; simp [Mk.inUp]
                            · have hnd1 : depFromGate d q1 u.val = false := by
                                cases h1 : depFromGate d q1 u.val with
                                | false => rfl
                                | true =>
                                    exfalso
                                    have ⟨hl0, hr0⟩ := (hno_esc2 ⟨u.val, Nat.lt_trans u.isLt hm⟩ (by dsimp; omega) hrt h1).2 ⟨m, hm⟩ (by dsimp; omega)
                                    rcases hlr with hEq | hEq
                                    · rw [← hEq] at hl0; simp [refUsesGate] at hl0
                                    · rw [← hEq] at hr0; simp [refUsesGate] at hr0
                              rw [hmap_all u.val (Nat.lt_trans u.isLt hm) hnd1, hrt, hφ_top]; simp [Mk.inUp]
                    rw [evalDagGate_eq xw' d ⟨m, hm⟩, hnj]; simp only [Bool.false_eq_true, ite_false]
                    rw [Mk.inUp_meet _ _ _ ha2_at, Bool.and_eq_true]
                    exact ⟨href_in _ (Or.inl rfl) (hlp.1 ⟨m, hm⟩).1 hmtt.1.2,
                           href_in _ (Or.inr rfl) (hlp.1 ⟨m, hm⟩).2 hmtt.2⟩
                  · rw [hm_top] at ha; cases ha
                  · rw [hm_top] at ha; cases ha
            have hfo : fo = false := by have h := hlp.2; rw [ho] at h; exact h
            subst hfo
            have ho_top : evalDagGate x0 d o.val o.isLt = .top := by
              have h := hd.pruned.eval_top; unfold evalDag at h; rw [ho] at h; exact h
            have ho_in := hin3 o.val o.isLt (pruned_gate_le_out hd.pruned ho q3) ho_top
            unfold evalDag at hbot; rw [ho] at hbot; simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hbot
            rw [hbot] at ho_in; cases a2 <;> simp [Mk.inUp, Mk.isCarrierAtom] at ha2_at ho_in
        · -- `evalDagGate xw' d q2 = .top`: EVERY gate of target `≠ a0` (and not a `< q2` `q1`-dep `.top`-gate) keeps its `φ`-value!
          have heq_na0 : ∀ (m : Nat) (hm : m < d.size),
              evalDagGate x0 d m hm ≠ a0 →
              (evalDagGate x0 d m hm = .top → q2.val ≤ m ∨ depFromGate d q1 m = false) →
              evalDagGate xw' d m hm = φ (evalDagGate x0 d m hm) := by
            intro m; induction m using Nat.strongRecOn with
            | ind m ih =>
                intro hm hna0 htopc
                by_cases hlt2 : m < q2.val
                · by_cases hmt : evalDagGate x0 d m hm = .top
                  · rcases htopc hmt with hge | hnd
                    · omega
                    · exact hmap_all m hm hnd
                  · have hnd : depFromGate d q1 m = false := by
                      cases h1 : depFromGate d q1 m with
                      | false => rfl
                      | true => exfalso; exact hna0 (hatom2 ⟨m, hm⟩ hlt2 hmt h1)
                    exact hmap_all m hm hnd
                · by_cases heq2 : m = q2.val
                  · subst heq2
                    have hq2t : evalDagGate x0 d q2.val q2.isLt = .top := by
                      rw [evalDagGate_eq x0 d q2, hjq2]; simp only [ite_true]; exact Mk.join_ne_atoms _ _ ha2l ha2r hne2
                    rw [hq2_top, hq2t, hφ_top]
                  · have hgt2 : q2.val < m := by omega
                    have href_eq : ∀ (ref : DagRef (n + p) m),
                        (ref = d.lhs ⟨m, hm⟩ ∨ ref = d.rhs ⟨m, hm⟩) → ref.isLeafP →
                        evalDagRef x0 d (Nat.le_of_lt hm) ref ≠ a0 →
                        evalDagRef xw' d (Nat.le_of_lt hm) ref = φ (evalDagRef x0 d (Nat.le_of_lt hm) ref) := by
                      intro ref hlr hrl hna0r; cases ref with
                      | inp v f => simp only [evalDagRef, xw', x0, hinp, hφ_p]
                      | gate u f =>
                          dsimp only [DagRef.isLeafP] at hrl; subst hrl
                          simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hna0r ⊢
                          by_cases hu_top : evalDagGate x0 d u.val (Nat.lt_trans u.isLt hm) = .top
                          · by_cases hu_ge2 : q2.val ≤ u.val
                            · exact ih u.val u.isLt (Nat.lt_trans u.isLt hm) hna0r (fun _ => Or.inl hu_ge2)
                            · have hnd : depFromGate d q1 u.val = false := by
                                cases h1 : depFromGate d q1 u.val with
                                | false => rfl
                                | true =>
                                    exfalso
                                    have ⟨hl0, hr0⟩ := (hno_esc2 ⟨u.val, Nat.lt_trans u.isLt hm⟩ (by dsimp; omega) hu_top h1).2 ⟨m, hm⟩ (by dsimp; omega)
                                    rcases hlr with hEq | hEq
                                    · rw [← hEq] at hl0; simp [refUsesGate] at hl0
                                    · rw [← hEq] at hr0; simp [refUsesGate] at hr0
                              exact hmap_all u.val (Nat.lt_trans u.isLt hm) hnd
                          · exact ih u.val u.isLt (Nat.lt_trans u.isLt hm) hna0r (fun ht => absurd ht hu_top)
                    rcases pruned_gate_cases hd.pruned ⟨m, hm⟩ with ⟨hj, ht⟩ | ⟨hmtt, ht⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
                    · have hmeq : m = q3.val := by
                        rcases hlast3 ⟨m, hm⟩ hj with hle | he | he
                        · dsimp at hle; omega
                        · exact absurd (congrArg Fin.val he) heq2
                        · exact congrArg Fin.val he
                      subst hmeq
                      rw [evalDagGate_eq xw' d q3, hj,
                          href_eq _ (Or.inl rfl) (hlp.1 q3).1 hq3_l_ne,
                          href_eq _ (Or.inr rfl) (hlp.1 q3).2 hq3_r_ne, ht, hφ_top]
                      simp only [ite_true]
                      exact Mk.join_ne_atoms _ _ (hφ_at _ ha3l) (hφ_at _ ha3r) (hjoin_ne q3 hj (fun h => by subst h; omega))
                    · simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmtt
                      rw [evalDagGate_eq xw' d ⟨m, hm⟩, hmtt.1.1,
                          href_eq _ (Or.inl rfl) (hlp.1 ⟨m, hm⟩).1 (by rw [hmtt.1.2]; exact ha0_ntop),
                          href_eq _ (Or.inr rfl) (hlp.1 ⟨m, hm⟩).2 (by rw [hmtt.2]; exact ha0_ntop),
                          hmtt.1.2, hmtt.2, ht, hφ_top]
                      simp [Mk.meet_self]
                    · simp only [isMtaGate, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hmta
                      rcases hmta.2 with ⟨hlt, _⟩ | ⟨_, hrt⟩
                      · have hev : evalDagGate x0 d m hm = evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩) := by
                          rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmta.1]; simp only [Bool.false_eq_true, ite_false]; rw [hlt, Mk.meet_top_left]
                        rw [evalDagGate_eq xw' d ⟨m, hm⟩, hmta.1,
                            href_eq _ (Or.inl rfl) (hlp.1 ⟨m, hm⟩).1 (by rw [hlt]; exact ha0_ntop),
                            href_eq _ (Or.inr rfl) (hlp.1 ⟨m, hm⟩).2 (by rw [← hev]; exact hna0),
                            hlt, hφ_top, ← hev]
                        simp only [Bool.false_eq_true, ite_false, Mk.meet_top_left]
                      · have hev : evalDagGate x0 d m hm = evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) := by
                          rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmta.1]; simp only [Bool.false_eq_true, ite_false]; rw [hrt, Mk.meet_top_right]
                        rw [evalDagGate_eq xw' d ⟨m, hm⟩, hmta.1,
                            href_eq _ (Or.inl rfl) (hlp.1 ⟨m, hm⟩).1 (by rw [← hev]; exact hna0),
                            href_eq _ (Or.inr rfl) (hlp.1 ⟨m, hm⟩).2 (by rw [hrt]; exact ha0_ntop),
                            hrt, hφ_top, ← hev]
                        simp only [Bool.false_eq_true, ite_false, Mk.meet_top_right]
                    · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmaa
                      have hev_r : evalDagGate x0 d m hm = evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩) := by
                        rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmaa.1.1.1]; simp only [Bool.false_eq_true, ite_false]; rw [hmaa.2, Mk.meet_self]
                      have hev_l : evalDagGate x0 d m hm = evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) :=
                        hev_r.trans hmaa.2.symm
                      rw [evalDagGate_eq xw' d ⟨m, hm⟩, hmaa.1.1.1,
                          href_eq _ (Or.inl rfl) (hlp.1 ⟨m, hm⟩).1 (by rw [← hev_l]; exact hna0),
                          href_eq _ (Or.inr rfl) (hlp.1 ⟨m, hm⟩).2 (by rw [← hev_r]; exact hna0),
                          ← hev_l, ← hev_r]
                      simp [Mk.meet_self]
          have hfo : fo = false := by have h := hlp.2; rw [ho] at h; exact h
          subst hfo
          have ho_top : evalDagGate x0 d o.val o.isLt = .top := by
            have h := hd.pruned.eval_top; unfold evalDag at h; rw [ho] at h; exact h
          have heq_o := heq_na0 o.val o.isLt (by rw [ho_top]; exact ha0_ntop) (fun _ => Or.inl (pruned_gate_le_out hd.pruned ho q2))
          unfold evalDag at hbot; rw [ho] at hbot; simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hbot
          rw [heq_o, ho_top, hφ_top] at hbot; cases hbot

/-- **Theorem D (Pruned Core Lower Bound, all `p : Nat`)**:
    Every target-pruned `IsLeafP` guard `d' : Dag (n + p)` for `b ≥ 3, h = 0` satisfies
    `leafPBaseD0 g + 3 - (if g.blocks < g.mLen then 1 else 0) ≤ d'.size`. -/
theorem theorem_D_leafP_even_b_ge3_lower_pruned {k n p : Nat} (g : Cell k n) (d' : Dag (n + p))
    (hpr : IsPrunedGuardPin g d') (hlp'd : d'.IsLeafP)
    (hb : 3 ≤ g.blocks) (hh : g.hLen = 0) :
    leafPBaseD0 g + 3 - (if g.blocks < g.mLen then 1 else 0) ≤ d'.size := by
  let x0 := embed (padNeut p g.rep)
  obtain ⟨o, fo, ho⟩ := hpr.pruned.out_gate
  have hex := leafP_excess_accounting g d' hpr hlp'd (by omega) ho
  dsimp only at hex
  have hD0 : leafPBaseD0 g = 2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) - 1 := by
    unfold leafPBaseD0; simp [hh]
  have hB0_pos : 1 ≤ 2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) := by
    have h1 : 9 ≤ g.blocks * g.blocks := Nat.mul_le_mul hb hb
    have h2 : 2 * g.blocks * g.blocks = 2 * (g.blocks * g.blocks) := Nat.mul_assoc 2 g.blocks g.blocks
    omega
  have hj_ge3 : 3 ≤ countJoins d' := by
    have hj := pruned_J_decomp g d' hpr.pruned
    have hcr := lemma_I5_cross_joins_ge g d' hpr
    have : 6 ≤ g.blocks * (g.blocks - 1) := Nat.mul_le_mul hb (by omega : 2 ≤ g.blocks - 1)
    omega
  obtain ⟨q3, hjq3, hlast⟩ := exists_last_join (fun v => embedAtom_isCarrierAtom _) hpr.pruned
  obtain ⟨q2, hjq2, hq23, hlast2⟩ := exists_penultimate_join q3 hjq3 hlast (by omega)
  obtain ⟨q1, hjq1, hq12, hlast3⟩ := exists_third_last_join q2 q3 hjq2 hjq3 hq23 hlast2 hj_ge3
  -- Reusable contradiction helper 1: `eBDag = 0`, `J_cross = b(b-1)`, and `∀ r, d_r = 1` (any `F_top`).
  have hexcl_all_d1_all_cr1 :
      eBDag g d' = 0 → totalCrossJoins g d' = g.blocks * (g.blocks - 1) →
      (∀ r : Fin g.blocks, dIntDag g d' r = 1) → False := by
    intro heB0 hcr_eq hall_d1
    have hcr1 := all_cross_eq_one_of_total_eq g d' hpr hcr_eq
    have hno_eb : ∀ j : Fin d'.size, d'.isJoin j = true →
        isEBPair (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j))
                 (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = false := fun j hjj => by
      have h0 := (countP_eq_zero_iff _ _).mp heB0 j (List.mem_finRange j)
      simpa [hjj] using h0
    apply not_last_of_isolated g d' hpr hlp'd q3 hjq3 hlast
    rcases classify_join_gate g d' hpr.pruned q3 hjq3 with ⟨r, hr⟩ | heb | ⟨r1, r2, flip, hlt12, hcr⟩
    · exact isolated_of_unique_internal_join g d' hpr (by omega) r q3 hjq3 hr (hall_d1 r)
        (fun j' hjj' hje' => by rw [hno_eb j' hjj'] at hje'; cases hje')
    · rw [hno_eb q3 hjq3] at heb; cases heb
    · exact isolated_of_unique_cross_join g d' hpr r1 r2 hlt12 flip q3 hjq3 hcr (hcr1 r1 r2 hlt12 flip)
  -- Reusable contradiction helper 2: `F_top = 0`, `eBDag = 0`, `J_cross = b(b-1)`, one block `r*`
  -- with `d_{r*} ≤ 2`, and `d_r = 1` for all `r ≠ r*`!
  have hexcl_single_blk_rep :
      excessTopFanout x0 d' o = 0 → eBDag g d' = 0 →
      totalCrossJoins g d' = g.blocks * (g.blocks - 1) →
      (∃ rStar : Fin g.blocks, dIntDag g d' rStar ≤ 2 ∧ ∀ r : Fin g.blocks, r ≠ rStar → dIntDag g d' r = 1) → False := by
    intro hF0 heB0 hcr_eq ⟨rStar, hd_rs, hother_d1⟩
    have hcr1 := all_cross_eq_one_of_total_eq g d' hpr hcr_eq
    have hno_eb : ∀ j : Fin d'.size, d'.isJoin j = true →
        isEBPair (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j))
                 (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = false := fun j hjj => by
      have h0 := (countP_eq_zero_iff _ _).mp heB0 j (List.mem_finRange j)
      simpa [hjj] using h0
    have hiso_other : ∀ j : Fin d'.size, d'.isJoin j = true →
        isDIntPair rStar.val
          (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j))
          (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = false →
        IsIsolatedJoin g d' j := by
      intro j hjj hnr
      rcases classify_join_gate g d' hpr.pruned j hjj with ⟨r, hr⟩ | heb | ⟨r1, r2, flip, hlt12, hcr⟩
      · have hne : r ≠ rStar := fun h => by subst h; rw [hr] at hnr; cases hnr
        exact isolated_of_unique_internal_join g d' hpr (by omega) r j hjj hr (hother_d1 r hne)
          (fun j' hjj' hje' => by rw [hno_eb j' hjj'] at hje'; cases hje')
      · rw [hno_eb j hjj] at heb; cases heb
      · exact isolated_of_unique_cross_join g d' hpr r1 r2 hlt12 flip j hjj hcr (hcr1 r1 r2 hlt12 flip)
    have hq3_rs : isDIntPair rStar.val (evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.lhs q3))
        (evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.rhs q3)) = true := by
      cases h : isDIntPair rStar.val (evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.lhs q3))
          (evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.rhs q3)) with
      | true => rfl
      | false => exfalso; exact not_last_of_isolated g d' hpr hlp'd q3 hjq3 hlast (hiso_other q3 hjq3 h)
    have ⟨_, hout_all⟩ := (lemma_I2_excess_zero_iff hpr.pruned ho).mp hF0
    have hq2_rs : isDIntPair rStar.val (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.lhs q2))
        (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.rhs q2)) = true := by
      cases h : isDIntPair rStar.val (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.lhs q2))
          (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.rhs q2)) with
      | true => rfl
      | false =>
          exfalso; exact not_penultimate_of_isolated g d' hpr hlp'd q2 q3 hjq2 hjq3 hq23 hlast2
            (fun t _ htlt htt _ => hout_all t (fun h' => by subst h'; have := pruned_gate_le_out hpr.pruned ho q3; omega) htt)
            (hiso_other q2 hjq2 h)
    -- Since `dIntDag g d' rStar ≤ 2` and `q2 < q3` are both internal `rStar`-joins, NO join `< q2` is!
    have hlt_q2_nrs : ∀ i : Fin d'.size, i.val < q2.val → d'.isJoin i = true →
        isDIntPair rStar.val (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.lhs i))
          (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i)) = false := by
      intro i hilt hji
      cases h : isDIntPair rStar.val (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.lhs i))
          (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i)) with
      | false => rfl
      | true =>
          exfalso
          have hne12 : i ≠ q2 := fun he => by subst he; omega
          have hne13 : i ≠ q3 := fun he => by subst he; omega
          have hne23 : q2 ≠ q3 := fun he => by subst he; omega
          have h3 : 3 ≤ dIntDag g d' rStar := by
            unfold dIntDag; rw [countP_eq_sumNat]
            have hle := sumNat_le
              (fun j : Fin d'.size => (if j = i then 1 else 0) + (if j = q2 then 1 else 0) + (if j = q3 then 1 else 0))
              (fun j => if d'.isJoin j && isDIntPair rStar.val
                (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j))
                (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) then 1 else 0)
              (List.finRange d'.size)
              (fun j _ => by
                by_cases h1 : j = i
                · subst h1; simp [hne12, hne13, hji, h]
                · by_cases h2 : j = q2
                  · subst h2; simp [h1, hne23, hjq2, hq2_rs]
                  · by_cases h3' : j = q3
                    · subst h3'; simp [h1, h2, hjq3, hq3_rs]
                    · simp [h1, h2, h3'])
            rw [sumNat_add, sumNat_add,
                sumNat_ite_eq_of_mem i 1 _ (List.nodup_finRange _) (List.mem_finRange i),
                sumNat_ite_eq_of_mem q2 1 _ (List.nodup_finRange _) (List.mem_finRange q2),
                sumNat_ite_eq_of_mem q3 1 _ (List.nodup_finRange _) (List.mem_finRange q3)] at hle
            omega
          omega
    -- Erase block `rStar` and invoke `exclude_last_two_same_map_atom`!
    let oi := g.blockOrbit rStar
    let r' : Fin g.blocks := if rStar.val = 0 then ⟨1, by omega⟩ else ⟨0, g.hblocks_pos⟩
    have hne_r : r' ≠ rStar := fun h => by
      have := congrArg Fin.val h; dsimp [r'] at this
      by_cases h0 : rStar.val = 0 <;> simp [h0] at this <;> omega
    have hne_o : g.blockOrbit r' ≠ oi := fun h =>
      hne_r (Fin.ext (by have := congrArg Fin.val h; dsimp [oi, Cell.blockOrbit] at this; exact this))
    let xw : Word k n := fun v => eraseAtomMap oi (g.rep v)
    have hbot : evalDag (embed (padNeut p xw)) d' = .bot := by
      apply hpr.bot_off xw
      · exact not_match_of_support_diff g (i := g.repCoord rStar)
          (Or.inl ⟨by simp [xw, eraseAtomMap, g.repCoord_val rStar, oi, Cell.blockOrbit], by rw [g.repCoord_val rStar]; intro h; cases h⟩)
      · exact not_disjoint_of_supp_some g (g.repCoord_inB_false r')
          (by
            have hne_o' : (⟨r'.val, Nat.lt_of_lt_of_le r'.isLt (nonfixed_block_count_le g)⟩ : Fin k) ≠ oi := hne_o
            simp [xw, eraseAtomMap, g.repCoord_val r', hne_o'])
    have hint_to_neut : ∀ (q : Fin d'.size), d'.isJoin q = true →
        isDIntPair rStar.val (evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.lhs q))
          (evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.rhs q)) = true →
        eraseMkMap oi (evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.lhs q)) = .neut ∧
        eraseMkMap oi (evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.rhs q)) = .neut := by
      intro q hjq hqrs
      have ⟨ha1, ha2, _⟩ := hpr.pruned.join_atoms q hjq
      cases hl : evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.lhs q) with
      | bot | top => rw [hl] at ha1; cases ha1
      | neut => rw [hl] at hqrs; cases hqrs
      | atom o1 s1 =>
          cases hr : evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.rhs q) with
          | bot | top => rw [hr] at ha2; cases ha2
          | neut => rw [hl, hr] at hqrs; cases hqrs
          | atom o2 s2 =>
              rw [hl, hr] at hqrs; simp only [isDIntPair, decide_eq_true_eq] at hqrs
              have ho1 : o1 = oi := Fin.ext (by dsimp [oi, Cell.blockOrbit]; exact hqrs.1)
              have ho2 : o2 = oi := Fin.ext (by dsimp [oi, Cell.blockOrbit]; exact hqrs.2.1)
              exact ⟨by simp [eraseMkMap, ho1], by simp [eraseMkMap, ho2]⟩
    have ⟨h2l, h2r⟩ := hint_to_neut q2 hjq2 hq2_rs
    have ⟨h3l, h3r⟩ := hint_to_neut q3 hjq3 hq3_rs
    exact exclude_last_two_same_map_atom g d' hpr hlp'd ho hF0 q2 q3 hjq2 hjq3 hq23 hlast2
      xw hbot (eraseMkMap oi) rfl (eraseMkMap_invPBool oi) (fun _ hu => eraseMkMap_isCarrierAtom oi hu)
      (fun v => by simp only [embed, padNeut]; split; exact (eraseMkMap_embedAtom oi _).symm; rfl)
      (fun i hilt hji hne => by
        have hlt2 : i.val < q2.val := by
          have hne' : i.val ≠ q2.val := fun h => hne (Fin.ext h)
          rcases hlast2 i hji with hle | he; omega; subst he; omega
        have hnrs := hlt_q2_nrs i hlt2 hji
        have hneb := hno_eb i hji
        have ⟨ha1, ha2, hnej⟩ := hpr.pruned.join_atoms i hji
        cases hl : evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.lhs i) with
        | bot | top => rw [hl] at ha1; cases ha1
        | neut =>
            cases hr : evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i) with
            | bot | top => rw [hr] at ha2; cases ha2
            | neut => rw [hl, hr] at hnej; exact absurd rfl hnej
            | atom _ _ => rw [hl, hr] at hneb; cases hneb
        | atom o1 s1 =>
            cases hr : evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i) with
            | bot | top => rw [hr] at ha2; cases ha2
            | neut => rw [hl, hr] at hneb; cases hneb
            | atom o2 s2 =>
                by_cases h1 : o1 = oi
                · subst h1
                  by_cases h2 : o2 = oi
                  · subst h2; have hsne : s1 ≠ s2 := fun h => hnej (by rw [hl, hr, h])
                    rw [hl, hr] at hnrs; simp [isDIntPair, oi, Cell.blockOrbit, hsne] at hnrs
                  · simp [eraseMkMap, h2]
                · by_cases h2 : o2 = oi
                  · subst h2; simp [eraseMkMap, h1]
                  · simp only [eraseMkMap, h1, h2, ite_false]; intro heq; rw [hl, hr] at hnej; exact hnej heq)
      .neut trivial h2l h2r (by rw [h3l, h3r, Mk.join_self]; simp [Mk.inUp])
  -- Step 1: Prove `D_0 + 2 ≤ d'.size`!
  have hge_D0_2 : leafPBaseD0 g + 2 ≤ d'.size := by
    by_cases hlt : d'.size < leafPBaseD0 g + 2
    · exfalso
      have hcr_ge := lemma_I5_cross_joins_ge g d' hpr
      have hcr_eq : totalCrossJoins g d' = g.blocks * (g.blocks - 1) := by clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
      have heB0 : eBDag g d' = 0 := by clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
      rcases all_true_or_false (fun r : Fin g.blocks => decide (dIntDag g d' r = 1)) (List.finRange g.blocks) with hall | ⟨rStar, _, hrStar⟩
      · exact hexcl_all_d1_all_cr1 heB0 hcr_eq (fun r => decide_eq_true_iff.mp (hall r (List.mem_finRange r)))
      · have hd_pos : 1 ≤ dIntDag g d' rStar := by
          have ⟨ht1, _, hdt⟩ := (lemma_I3_block_contrib g d' hpr rStar (Or.inl (by omega))).1; clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
        have hd_ge2 : 2 ≤ dIntDag g d' rStar := by have := decide_eq_false_iff_not.mp hrStar; clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
        have hlemA := (lemma_A_joint_signed_block_connectivity g d' hpr hlp'd rStar (Or.inl (by omega))).2.1
        have hsing := single_le_sumNat (fun r => aClsDag g d' r + 2 * dIntDag g d' r - 2 * g.blockSize r)
          (List.finRange g.blocks) (List.mem_finRange rStar)
        have hF0 : excessTopFanout x0 d' o = 0 := by dsimp only [x0]; clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
        have hd_le2 : dIntDag g d' rStar ≤ 2 := by clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
        have hother_d1 : ∀ r : Fin g.blocks, r ≠ rStar → dIntDag g d' r = 1 := by
          intro r hne
          have htwo := sumNat_le
            (fun u : Fin g.blocks =>
              (if u = rStar then aClsDag g d' rStar + 2 * dIntDag g d' rStar - 2 * g.blockSize rStar else 0) +
              (if u = r then aClsDag g d' r + 2 * dIntDag g d' r - 2 * g.blockSize r else 0))
            (fun u => aClsDag g d' u + 2 * dIntDag g d' u - 2 * g.blockSize u)
            (List.finRange g.blocks)
            (fun u _ => by
              by_cases h1 : u = rStar
              · subst h1; simp [hne.symm]
              · by_cases h2 : u = r
                · subst h2; simp [h1]
                · simp [h1, h2])
          rw [sumNat_add,
              sumNat_ite_eq_of_mem rStar _ _ (List.nodup_finRange _) (List.mem_finRange rStar),
              sumNat_ite_eq_of_mem r _ _ (List.nodup_finRange _) (List.mem_finRange r)] at htwo
          have hj1 := (lemma_J1_block_contrib_leafP g d' hpr hlp'd r (Or.inl (by omega)))
          have hj1_le := hj1.2.2.1
          exact hj1.2.2.2.1 (by clear hj1 hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega)
        exact hexcl_single_blk_rep hF0 heB0 hcr_eq ⟨rStar, hd_le2, hother_d1⟩
    · clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
  -- Step 2: If `g.blocks < g.mLen`, done; otherwise `g.mLen = g.blocks` (`∀ r, c_r = 1`), prove `D_0 + 3 ≤ d'.size`!
  by_cases hmb : g.blocks < g.mLen
  · simp only [hmb, ite_true]; clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
  · simp only [hmb, ite_false, Nat.sub_zero]
    have hm_eq_b : g.mLen = g.blocks := by have := g.blocks_le_mLen; clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
    have hall_c1 : ∀ r : Fin g.blocks, g.blockSize r = 1 := by
      intro r
      have hpos := g.blockSize_pos r
      have hsum : sumNat (fun u => g.blockSize u - 1) (List.finRange g.blocks) = 0 := by
        have hsp : sumNat g.blockSize (List.finRange g.blocks) =
            sumNat (fun _ => 1) (List.finRange g.blocks) + sumNat (fun u => g.blockSize u - 1) (List.finRange g.blocks) := by
          rw [← sumNat_add]; apply sumNat_congr; intro u _; have := g.blockSize_pos u; clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
        rw [sumNat_const, List.length_finRange, Nat.one_mul] at hsp
        have hsb := g.sum_blockSize; clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
      have hr0 := (sumNat_eq_zero_iff _ _).mp hsum r (List.mem_finRange r)
      clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
    by_cases hlt3 : d'.size < leafPBaseD0 g + 3
    · exfalso
      have hcr_ge := lemma_I5_cross_joins_ge g d' hpr
      -- Case (i): `1 ≤ eBDag g d'` (`E = 1, F_top = 0, J_cross = b(b-1), ∀ r, d_r = 1`)!
      by_cases heB_pos : 1 ≤ eBDag g d'
      · have heB1 : eBDag g d' = 1 := by clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
        have hF0 : excessTopFanout x0 d' o = 0 := by dsimp only [x0]; clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
        have hcr_eq : totalCrossJoins g d' = g.blocks * (g.blocks - 1) := by clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
        have hcr1 := all_cross_eq_one_of_total_eq g d' hpr hcr_eq
        have hall_d1 : ∀ r : Fin g.blocks, dIntDag g d' r = 1 := by
          intro r
          have hsum0 : sumNat (fun u => aClsDag g d' u + 2 * dIntDag g d' u - 2 * g.blockSize u) (List.finRange g.blocks) = 0 := by clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
          have hr0 := (sumNat_eq_zero_iff _ _).mp hsum0 r (List.mem_finRange r)
          have hj1 := lemma_J1_block_contrib_leafP g d' hpr hlp'd r (Or.inl (by omega))
          have hj1_le := hj1.2.2.1
          exact hj1.2.2.2.1 (by clear hj1 hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega)
        obtain ⟨qE, _, hqE⟩ := (countP_pos_iff_exists _ _).mp (by omega : 0 < eBDag g d')
        simp only [Bool.and_eq_true] at hqE
        have hqE_unique : ∀ j : Fin d'.size, d'.isJoin j = true →
            isEBPair (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j))
                     (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = true → j = qE := by
          intro j hjj hje; by_cases h : j = qE; exact h; exfalso
          have h2 : 2 ≤ eBDag g d' := by
            unfold eBDag; rw [countP_eq_sumNat]
            have hle := sumNat_le (fun i : Fin d'.size => (if i = j then 1 else 0) + (if i = qE then 1 else 0))
              (fun i => if d'.isJoin i && isEBPair (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.lhs i))
                (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i)) then 1 else 0)
              (List.finRange d'.size)
              (fun i _ => by
                by_cases h1 : i = j; subst h1; simp [h, hjj, hje]
                by_cases h2 : i = qE; subst h2; dsimp only [x0]; simp [h1, hqE.1, hqE.2]; simp [h1, h2])
            rw [sumNat_add,
                sumNat_ite_eq_of_mem j 1 _ (List.nodup_finRange _) (List.mem_finRange j),
                sumNat_ite_eq_of_mem qE 1 _ (List.nodup_finRange _) (List.mem_finRange qE)] at hle; omega
          omega
        have hex_rE : ∃ rE : Fin g.blocks,
            (eraseMkMap (g.blockOrbit rE) (evalDagRef x0 d' (Nat.le_of_lt qE.isLt) (d'.lhs qE)) = .neut ∧
             eraseMkMap (g.blockOrbit rE) (evalDagRef x0 d' (Nat.le_of_lt qE.isLt) (d'.rhs qE)) = .neut) ∧
            ∀ r : Fin g.blocks, r ≠ rE →
              (∀ s, evalDagRef x0 d' (Nat.le_of_lt qE.isLt) (d'.lhs qE) ≠ .atom (g.blockOrbit r) s) ∧
              (∀ s, evalDagRef x0 d' (Nat.le_of_lt qE.isLt) (d'.rhs qE) ≠ .atom (g.blockOrbit r) s) := by
          have hrg1 := dag_inRgExt_pin g d' (Nat.le_of_lt qE.isLt) (d'.lhs qE)
          have hrg2 := dag_inRgExt_pin g d' (Nat.le_of_lt qE.isLt) (d'.rhs qE)
          have hqeb := hqE.2
          cases hl : evalDagRef x0 d' (Nat.le_of_lt qE.isLt) (d'.lhs qE) with
          | bot | top => rw [hl] at hqeb; cases hqeb
          | neut =>
              cases hr : evalDagRef x0 d' (Nat.le_of_lt qE.isLt) (d'.rhs qE) with
              | bot | top | neut => rw [hl, hr] at hqeb; cases hqeb
              | atom o s =>
                  rw [hr] at hrg2; dsimp only [InRgExt] at hrg2
                  refine ⟨⟨o.val, hrg2⟩, ⟨rfl, by simp [eraseMkMap, Cell.blockOrbit]⟩, fun r hne => ⟨(fun _ h => by cases h), fun s' h => ?_⟩⟩
                  injection h with ho'; apply hne; apply Fin.ext
                  have hv := congrArg Fin.val ho'; dsimp [Cell.blockOrbit] at hv; exact hv.symm
          | atom o s =>
              cases hr : evalDagRef x0 d' (Nat.le_of_lt qE.isLt) (d'.rhs qE) with
              | bot | top | atom _ _ => rw [hl, hr] at hqeb; cases hqeb
              | neut =>
                  rw [hl] at hrg1; dsimp only [InRgExt] at hrg1
                  refine ⟨⟨o.val, hrg1⟩, ⟨by simp [eraseMkMap, Cell.blockOrbit], rfl⟩, fun r hne => ⟨fun s' h => ?_, (fun _ h => by cases h)⟩⟩
                  injection h with ho'; apply hne; apply Fin.ext
                  have hv := congrArg Fin.val ho'; dsimp [Cell.blockOrbit] at hv; exact hv.symm
        obtain ⟨rE, ⟨hqEl, hqEr⟩, hrE_other⟩ := hex_rE
        have hiso_other : ∀ j : Fin d'.size, d'.isJoin j = true →
            j ≠ qE →
            isDIntPair rE.val (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j))
              (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = false →
            IsIsolatedJoin g d' j := by
          intro j hjj hneq hnr
          rcases classify_join_gate g d' hpr.pruned j hjj with ⟨r, hr⟩ | heb | ⟨r1, r2, flip, hlt12, hcr⟩
          · have hne : r ≠ rE := fun h => by subst h; rw [hr] at hnr; cases hnr
            exact isolated_of_unique_internal_join g d' hpr (by omega) r j hjj hr (hall_d1 r)
              (fun j' hjj' hje' => by rw [hqE_unique j' hjj' hje']; exact hrE_other r hne)
          · exact absurd (hqE_unique j hjj heb) hneq
          · exact isolated_of_unique_cross_join g d' hpr r1 r2 hlt12 flip j hjj hcr (hcr1 r1 r2 hlt12 flip)
        -- Both `q2` and `q3` must lie in `{qE, qInt(rE)}`!
        have hq3_mem : q3 = qE ∨ isDIntPair rE.val (evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.lhs q3))
            (evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.rhs q3)) = true := by
          by_cases h : q3 = qE; exact Or.inl h
          cases hi : isDIntPair rE.val (evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.lhs q3))
              (evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.rhs q3)) with
          | true => exact Or.inr rfl
          | false => exfalso; exact not_last_of_isolated g d' hpr hlp'd q3 hjq3 hlast (hiso_other q3 hjq3 h hi)
        have ⟨_, hout_all⟩ := (lemma_I2_excess_zero_iff hpr.pruned ho).mp hF0
        have hq2_mem : q2 = qE ∨ isDIntPair rE.val (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.lhs q2))
            (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.rhs q2)) = true := by
          by_cases h : q2 = qE; exact Or.inl h
          cases hi : isDIntPair rE.val (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.lhs q2))
              (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.rhs q2)) with
          | true => exact Or.inr rfl
          | false =>
              exfalso; exact not_penultimate_of_isolated g d' hpr hlp'd q2 q3 hjq2 hjq3 hq23 hlast2
                (fun t _ htlt htt _ => hout_all t (fun h' => by subst h'; have := pruned_gate_le_out hpr.pruned ho q3; omega) htt)
                (hiso_other q2 hjq2 h hi)
        -- Since `dIntDag g d' rE = 1`, `{q2, q3}` contains `qE` AND the unique internal `rE`-join!
        have hlt_q2_neither : ∀ i : Fin d'.size, i.val < q2.val → d'.isJoin i = true →
            i ≠ qE ∧ isDIntPair rE.val (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.lhs i))
              (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i)) = false := by
          intro i hilt hji
          have hqint_one : ∀ a b : Fin d'.size, d'.isJoin a = true → d'.isJoin b = true →
              isDIntPair rE.val (evalDagRef x0 d' (Nat.le_of_lt a.isLt) (d'.lhs a))
                (evalDagRef x0 d' (Nat.le_of_lt a.isLt) (d'.rhs a)) = true →
              isDIntPair rE.val (evalDagRef x0 d' (Nat.le_of_lt b.isLt) (d'.lhs b))
                (evalDagRef x0 d' (Nat.le_of_lt b.isLt) (d'.rhs b)) = true → a = b := by
            intro a b ha hb hia hib; by_cases h : a = b; exact h; exfalso
            have h2 : 2 ≤ dIntDag g d' rE := by
              unfold dIntDag; rw [countP_eq_sumNat]
              have hle := sumNat_le (fun u : Fin d'.size => (if u = a then 1 else 0) + (if u = b then 1 else 0))
                (fun u => if d'.isJoin u && isDIntPair rE.val
                  (evalDagRef x0 d' (Nat.le_of_lt u.isLt) (d'.lhs u))
                  (evalDagRef x0 d' (Nat.le_of_lt u.isLt) (d'.rhs u)) then 1 else 0)
                (List.finRange d'.size)
                (fun u _ => by
                  by_cases h1 : u = a; subst h1; simp [h, ha, hia]
                  by_cases h2 : u = b; subst h2; simp [h1, hb, hib]; simp [h1, h2])
              rw [sumNat_add,
                  sumNat_ite_eq_of_mem a 1 _ (List.nodup_finRange _) (List.mem_finRange a),
                  sumNat_ite_eq_of_mem b 1 _ (List.nodup_finRange _) (List.mem_finRange b)] at hle; omega
            have := hall_d1 rE; omega
          have hpair_cases : (q2 = qE ∧ isDIntPair rE.val (evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.lhs q3))
                (evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.rhs q3)) = true) ∨
              (q3 = qE ∧ isDIntPair rE.val (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.lhs q2))
                (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.rhs q2)) = true) := by
            rcases hq2_mem with h2 | h2 <;> rcases hq3_mem with h3 | h3
            · exfalso; rw [h2] at hq23; rw [h3] at hq23; omega
            · exact Or.inl ⟨h2, h3⟩
            · exact Or.inr ⟨h3, h2⟩
            · exfalso; have := hqint_one q2 q3 hjq2 hjq3 h2 h3; subst this; omega
          rcases hpair_cases with ⟨rfl, h3int⟩ | ⟨rfl, h2int⟩
          · refine ⟨fun h => by subst h; omega, ?_⟩
            cases hi : isDIntPair rE.val (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.lhs i))
                (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i)) with
            | false => rfl
            | true => exfalso; have := hqint_one i q3 hji hjq3 hi h3int; subst this; omega
          · refine ⟨fun h => by subst h; omega, ?_⟩
            cases hi : isDIntPair rE.val (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.lhs i))
                (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i)) with
            | false => rfl
            | true => exfalso; have := hqint_one i q2 hji hjq2 hi h2int; subst this; omega
        -- Erase block `rE`! Both `q2` and `q3` collapse to `.neut`, and NO join `< q2` collapses!
        let oi := g.blockOrbit rE
        let r' : Fin g.blocks := if rE.val = 0 then ⟨1, by omega⟩ else ⟨0, g.hblocks_pos⟩
        have hne_r : r' ≠ rE := fun h => by
          have := congrArg Fin.val h; dsimp [r'] at this
          by_cases h0 : rE.val = 0 <;> simp [h0] at this <;> omega
        have hne_o : g.blockOrbit r' ≠ oi := fun h =>
          hne_r (Fin.ext (by have := congrArg Fin.val h; dsimp [oi, Cell.blockOrbit] at this; exact this))
        let xw : Word k n := fun v => eraseAtomMap oi (g.rep v)
        have hbot : evalDag (embed (padNeut p xw)) d' = .bot := by
          apply hpr.bot_off xw
          · exact not_match_of_support_diff g (i := g.repCoord rE)
              (Or.inl ⟨by simp [xw, eraseAtomMap, g.repCoord_val rE, oi, Cell.blockOrbit], by rw [g.repCoord_val rE]; intro h; cases h⟩)
          · exact not_disjoint_of_supp_some g (g.repCoord_inB_false r')
              (by
                have hne_o' : (⟨r'.val, Nat.lt_of_lt_of_le r'.isLt (nonfixed_block_count_le g)⟩ : Fin k) ≠ oi := hne_o
                simp [xw, eraseAtomMap, g.repCoord_val r', hne_o'])
        have hmem_to_neut : ∀ (q : Fin d'.size), d'.isJoin q = true →
            (q = qE ∨ isDIntPair rE.val (evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.lhs q))
              (evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.rhs q)) = true) →
            eraseMkMap oi (evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.lhs q)) = .neut ∧
            eraseMkMap oi (evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.rhs q)) = .neut := by
          intro q hjq hm; rcases hm with rfl | hqi
          · exact ⟨hqEl, hqEr⟩
          · have ⟨ha1, ha2, _⟩ := hpr.pruned.join_atoms q hjq
            cases hl : evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.lhs q) with
            | bot | top => rw [hl] at ha1; cases ha1
            | neut => rw [hl] at hqi; cases hqi
            | atom o1 s1 =>
                cases hr : evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.rhs q) with
                | bot | top => rw [hr] at ha2; cases ha2
                | neut => rw [hl, hr] at hqi; cases hqi
                | atom o2 s2 =>
                    rw [hl, hr] at hqi; simp only [isDIntPair, decide_eq_true_eq] at hqi
                    have ho1 : o1 = oi := Fin.ext hqi.1; have ho2 : o2 = oi := Fin.ext hqi.2.1
                    exact ⟨by simp [eraseMkMap, ho1], by simp [eraseMkMap, ho2]⟩
        have ⟨h2l, h2r⟩ := hmem_to_neut q2 hjq2 hq2_mem
        have ⟨h3l, h3r⟩ := hmem_to_neut q3 hjq3 hq3_mem
        exact exclude_last_two_same_map_atom g d' hpr hlp'd ho hF0 q2 q3 hjq2 hjq3 hq23 hlast2
          xw hbot (eraseMkMap oi) rfl (eraseMkMap_invPBool oi) (fun _ hu => eraseMkMap_isCarrierAtom oi hu)
          (fun v => by simp only [embed, padNeut]; split; exact (eraseMkMap_embedAtom oi _).symm; rfl)
          (fun i hilt hji hne => by
            have hlt2 : i.val < q2.val := by
              have hne' : i.val ≠ q2.val := fun h => hne (Fin.ext h)
              rcases hlast2 i hji with hle | he; omega; subst he; omega
            have ⟨hneE, hni⟩ := hlt_q2_neither i hlt2 hji
            have ⟨ha1, ha2, hnej⟩ := hpr.pruned.join_atoms i hji
            cases hl : evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.lhs i) with
            | bot | top => rw [hl] at ha1; cases ha1
            | neut =>
                cases hr : evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i) with
                | bot | top => rw [hr] at ha2; cases ha2
                | neut => rw [hl, hr] at hnej; exact absurd rfl hnej
                | atom _ _ => exact absurd (hqE_unique i hji (by rw [hl, hr]; rfl)) hneE
            | atom o1 s1 =>
                cases hr : evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i) with
                | bot | top => rw [hr] at ha2; cases ha2
                | neut => exact absurd (hqE_unique i hji (by rw [hl, hr]; rfl)) hneE
                | atom o2 s2 =>
                    by_cases h1 : o1 = oi
                    · subst h1; by_cases h2 : o2 = oi
                      · subst h2; have hsne : s1 ≠ s2 := fun h => hnej (by rw [hl, hr, h])
                        rw [hl, hr] at hni; simp [isDIntPair, oi, Cell.blockOrbit, hsne] at hni
                      · simp [eraseMkMap, h2]
                    · by_cases h2 : o2 = oi
                      · subst h2; simp [eraseMkMap, h1]
                      · simp only [eraseMkMap, h1, h2, ite_false]; intro heq; rw [hl, hr] at hnej; exact hnej heq)
          .neut trivial h2l h2r (by rw [h3l, h3r, Mk.join_self]; simp [Mk.inUp])
      · -- Case (ii) & (iii): `eBDag g d' = 0`!
        have heB0 : eBDag g d' = 0 := by omega
        rcases all_true_or_false (fun r : Fin g.blocks => decide (dIntDag g d' r = 1)) (List.finRange g.blocks) with hall_d | ⟨rStar, _, hrStar⟩
        · -- `∀ r, d_r = 1`!
          have hall_d1 : ∀ r : Fin g.blocks, dIntDag g d' r = 1 := fun r => decide_eq_true_iff.mp (hall_d r (List.mem_finRange r))
          by_cases hcr_eq : totalCrossJoins g d' = g.blocks * (g.blocks - 1)
          · exact hexcl_all_d1_all_cr1 heB0 hcr_eq hall_d1
          · -- `totalCrossJoins = b(b-1) + 1` and `F_top = 0`!
            have hcr_p1 : totalCrossJoins g d' = g.blocks * (g.blocks - 1) + 1 := by clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
            have hF0 : excessTopFanout x0 d' o = 0 := by dsimp only [x0]; clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
            obtain ⟨ra, rb, f0, hlt_ab, hab2, hother_cr1⟩ := unique_doubled_cross_bucket g d' hpr hcr_p1
            have hno_eb : ∀ j : Fin d'.size, d'.isJoin j = true →
                isEBPair (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j))
                         (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = false := fun j hjj => by
              have h0 := (countP_eq_zero_iff _ _).mp heB0 j (List.mem_finRange j); simpa [hjj] using h0
            have hiso_outside : ∀ j : Fin d'.size, d'.isJoin j = true →
                isDCrossPair ra.val rb.val f0
                  (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j))
                  (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = false →
                IsIsolatedJoin g d' j := by
              intro j hjj hnab
              rcases classify_join_gate g d' hpr.pruned j hjj with ⟨r, hr⟩ | heb | ⟨r1, r2, flip, hlt12, hcr⟩
              · exact isolated_of_unique_internal_join g d' hpr (by omega) r j hjj hr (hall_d1 r)
                  (fun j' hjj' hje' => by rw [hno_eb j' hjj'] at hje'; cases hje')
              · rw [hno_eb j hjj] at heb; cases heb
              · have hne : ¬ (r1 = ra ∧ r2 = rb ∧ flip = f0) := fun ⟨h1, h2, h3⟩ => by
                  subst h1; subst h2; subst h3; rw [hcr] at hnab; cases hnab
                exact isolated_of_unique_cross_join g d' hpr r1 r2 hlt12 flip j hjj hcr (hother_cr1 r1 r2 hlt12 flip hne)
            have hq3_ab : isDCrossPair ra.val rb.val f0 (evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.lhs q3))
                (evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.rhs q3)) = true := by
              cases h : isDCrossPair ra.val rb.val f0 (evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.lhs q3))
                  (evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.rhs q3)) with
              | true => rfl
              | false => exfalso; exact not_last_of_isolated g d' hpr hlp'd q3 hjq3 hlast (hiso_outside q3 hjq3 h)
            have ⟨_, hout_all⟩ := (lemma_I2_excess_zero_iff hpr.pruned ho).mp hF0
            have hq2_ab : isDCrossPair ra.val rb.val f0 (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.lhs q2))
                (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.rhs q2)) = true := by
              cases h : isDCrossPair ra.val rb.val f0 (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.lhs q2))
                  (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.rhs q2)) with
              | true => rfl
              | false =>
                  exfalso; exact not_penultimate_of_isolated g d' hpr hlp'd q2 q3 hjq2 hjq3 hq23 hlast2
                    (fun t _ htlt htt _ => hout_all t (fun h' => by subst h'; have := pruned_gate_le_out hpr.pruned ho q3; omega) htt)
                    (hiso_outside q2 hjq2 h)
            -- No join `< q2` lies in bucket `(ra, rb, f0)`!
            have hlt_q2_nab : ∀ i : Fin d'.size, i.val < q2.val → d'.isJoin i = true →
                isDCrossPair ra.val rb.val f0 (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.lhs i))
                  (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i)) = false := by
              intro i hilt hji
              cases h : isDCrossPair ra.val rb.val f0 (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.lhs i))
                  (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i)) with
              | false => rfl
              | true =>
                  exfalso
                  have hne12 : i ≠ q2 := fun he => by subst he; omega
                  have hne13 : i ≠ q3 := fun he => by subst he; omega
                  have hne23 : q2 ≠ q3 := fun he => by subst he; omega
                  have h3 : 3 ≤ crossDag g d' ra rb f0 := by
                    unfold crossDag; rw [countP_eq_sumNat]
                    have hle := sumNat_le
                      (fun j : Fin d'.size => (if j = i then 1 else 0) + (if j = q2 then 1 else 0) + (if j = q3 then 1 else 0))
                      (fun j => if d'.isJoin j && isDCrossPair ra.val rb.val f0
                        (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j))
                        (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) then 1 else 0)
                      (List.finRange d'.size)
                      (fun j _ => by
                        by_cases h1 : j = i; subst h1; simp [hne12, hne13, hji, h]
                        by_cases h2 : j = q2; subst h2; simp [h1, hne23, hjq2, hq2_ab]
                        by_cases h3' : j = q3; subst h3'; simp [h1, h2, hjq3, hq3_ab]; simp [h1, h2, h3'])
                    rw [sumNat_add, sumNat_add,
                        sumNat_ite_eq_of_mem i 1 _ (List.nodup_finRange _) (List.mem_finRange i),
                        sumNat_ite_eq_of_mem q2 1 _ (List.nodup_finRange _) (List.mem_finRange q2),
                        sumNat_ite_eq_of_mem q3 1 _ (List.nodup_finRange _) (List.mem_finRange q3)] at hle
                    omega
                  omega
            let oi := g.blockOrbit ra
            let oj := g.blockOrbit rb
            have hne_o : oi ≠ oj := fun h => by have := congrArg Fin.val h; dsimp [oi, oj, Cell.blockOrbit] at this; omega
            let φ := mergeMkMap oi oj f0
            have hmap_pair : ∀ (q : Fin d'.size), d'.isJoin q = true →
                isDCrossPair ra.val rb.val f0 (evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.lhs q))
                  (evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.rhs q)) = true →
                φ (evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.lhs q)) =
                  φ (evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.rhs q)) := by
              intro q hjq hqab
              have ⟨ha1, ha2, _⟩ := hpr.pruned.join_atoms q hjq
              cases hl : evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.lhs q) with
              | bot | top => rw [hl] at ha1; cases ha1
              | neut => rw [hl] at hqab; cases hqab
              | atom o1 s1 =>
                  cases hr : evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.rhs q) with
                  | bot | top => rw [hr] at ha2; cases ha2
                  | neut => rw [hl, hr] at hqab; cases hqab
                  | atom o2 s2 =>
                      rw [hl, hr] at hqab; simp only [isDCrossPair, decide_eq_true_eq] at hqab
                      rcases hqab.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · have ho1 : o1 = oi := Fin.ext h1; have ho2 : o2 = oj := Fin.ext h2; subst ho1; subst ho2
                        simp only [φ, mergeMkMap, ite_true, hne_o.symm, ite_false]; congr 1
                        cases s1 <;> cases s2 <;> cases f0 <;> simp at hqab <;> rfl
                      · have ho1 : o1 = oj := Fin.ext h1; have ho2 : o2 = oi := Fin.ext h2; subst ho1; subst ho2
                        simp only [φ, mergeMkMap, ite_true, hne_o.symm, ite_false]; congr 1
                        cases s1 <;> cases s2 <;> cases f0 <;> simp at hqab <;> rfl
            have hq2_eq := hmap_pair q2 hjq2 hq2_ab
            have hq3_eq := hmap_pair q3 hjq3 hq3_ab
            by_cases hsame_map : φ (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.lhs q2)) =
                                 φ (evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.lhs q3))
            · -- Same mapped atom `c`: excluded by `exclude_last_two_same_map_atom`!
              let xw : Word k n := fun v => mergeAtomMap oi oj f0 (g.rep v)
              have hbot : evalDag (embed (padNeut p xw)) d' = .bot := by
                apply hpr.bot_off xw
                have hne_rab : ra ≠ rb := fun h => by subst h; omega
                · exact not_match_of_orbit_merge g hne_rab (g.repCoord_inBlock ra) (g.repCoord_inBlock rb) (o := oj) (s1 := f0) (s2 := false)
                    (by
                      have h1 : (⟨ra.val, Nat.lt_of_lt_of_le ra.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oi := rfl
                      simp [xw, mergeAtomMap, g.repCoord_val ra, h1])
                    (by
                      have h2 : (⟨rb.val, Nat.lt_of_lt_of_le rb.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oj := rfl
                      simp [xw, mergeAtomMap, g.repCoord_val rb, h2, hne_o.symm])
                · exact not_disjoint_of_supp_some g (g.repCoord_inB_false rb)
                    (by
                      have h2 : (⟨rb.val, Nat.lt_of_lt_of_le rb.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oj := rfl
                      simp [xw, mergeAtomMap, g.repCoord_val rb, h2, hne_o.symm])
              exact exclude_last_two_same_map_atom g d' hpr hlp'd ho hF0 q2 q3 hjq2 hjq3 hq23 hlast2
                xw hbot φ rfl (mergeMkMap_invPBool oi oj f0) (fun _ hu => mergeMkMap_isCarrierAtom oi oj f0 hu)
                (fun v => by simp only [embed, padNeut]; split; exact (mergeMkMap_embedAtom oi oj f0 _).symm; rfl)
                (fun i hilt hji hne => by
                  have hlt2 : i.val < q2.val := by
                    have hne' : i.val ≠ q2.val := fun h => hne (Fin.ext h)
                    rcases hlast2 i hji with hle | he; omega; subst he; omega
                  have hnc : isDCrossPair oi.val oj.val f0 (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.lhs i))
                      (evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i)) = false := hlt_q2_nab i hlt2 hji
                  have ⟨ha1, ha2, hnej⟩ := hpr.pruned.join_atoms i hji
                  intro heq; dsimp only [φ] at heq
                  have hj' := (mergeMkMap_eq_of_not_cross hne_o f0 _ _ hnc).2
                  rw [heq, Mk.join_self, Mk.join_ne_atoms _ _ ha1 ha2 hnej] at hj'
                  have hat := mergeMkMap_isCarrierAtom oi oj f0 ha1; rw [heq, ← hj'] at hat; cases hat)
                (φ (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.lhs q2)))
                (mergeMkMap_isCarrierAtom oi oj f0 (hpr.pruned.join_atoms q2 hjq2).1)
                rfl hq2_eq.symm (by rw [← hq3_eq, ← hsame_map, Mk.join_self]; simp [Mk.inUp])
            · -- Different mapped atoms ⇒ DISJOINT target arm sets for `q2` and `q3`!
              have hdisj :
                  evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.lhs q2) ≠ evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.lhs q3) ∧
                  evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.lhs q2) ≠ evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.rhs q3) ∧
                  evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.rhs q2) ≠ evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.lhs q3) ∧
                  evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.rhs q2) ≠ evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.rhs q3) :=
                ⟨fun h => hsame_map (congrArg φ h),
                 fun h => hsame_map ((congrArg φ h).trans hq3_eq.symm),
                 fun h => hsame_map (hq2_eq.trans (congrArg φ h)),
                 fun h => hsame_map (hq2_eq.trans ((congrArg φ h).trans hq3_eq.symm))⟩
              -- Now classify the third-last join `q1`: NOT in `(ra, rb, f0)`, so isolated by a merge or erasure map!
              have hq1_nab := hlt_q2_nab q1 hq12 hjq1
              rcases classify_join_gate g d' hpr.pruned q1 hjq1 with ⟨r, hr⟩ | heb | ⟨r1, r2, flip, hlt12, hcr⟩
              · -- `q1` is the unique internal join of block `r`: erase block `r`!
                let oi1 := g.blockOrbit r
                let r' : Fin g.blocks := if r.val = 0 then ⟨1, by omega⟩ else ⟨0, g.hblocks_pos⟩
                have hne_r : r' ≠ r := fun h => by
                  have := congrArg Fin.val h; dsimp [r'] at this
                  by_cases h0 : r.val = 0 <;> simp [h0] at this <;> omega
                have hne_o1 : g.blockOrbit r' ≠ oi1 := fun h =>
                  hne_r (Fin.ext (by have := congrArg Fin.val h; dsimp [oi1, Cell.blockOrbit] at this; exact this))
                let xw1 : Word k n := fun v => eraseAtomMap oi1 (g.rep v)
                have hbot1 : evalDag (embed (padNeut p xw1)) d' = .bot := by
                  apply hpr.bot_off xw1
                  · exact not_match_of_support_diff g (i := g.repCoord r)
                      (Or.inl ⟨by simp [xw1, eraseAtomMap, g.repCoord_val r, oi1, Cell.blockOrbit], by rw [g.repCoord_val r]; intro h; cases h⟩)
                  · exact not_disjoint_of_supp_some g (g.repCoord_inB_false r')
                      (by
                        have hne_o1' : (⟨r'.val, Nat.lt_of_lt_of_le r'.isLt (nonfixed_block_count_le g)⟩ : Fin k) ≠ oi1 := hne_o1
                        simp [xw1, eraseAtomMap, g.repCoord_val r', hne_o1'])
                have hjoin_ne1 : ∀ j : Fin d'.size, d'.isJoin j = true → j ≠ q1 →
                    eraseMkMap oi1 (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j)) ≠
                    eraseMkMap oi1 (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) := by
                  intro j hjj hne
                  have hni : isDIntPair r.val (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j))
                      (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = false := by
                    cases h : isDIntPair r.val (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j))
                        (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) with
                    | false => rfl
                    | true =>
                        exfalso
                        have h2 : 2 ≤ dIntDag g d' r := by
                          unfold dIntDag; rw [countP_eq_sumNat]
                          have hle := sumNat_le (fun u : Fin d'.size => (if u = j then 1 else 0) + (if u = q1 then 1 else 0))
                            (fun u => if d'.isJoin u && isDIntPair r.val
                              (evalDagRef x0 d' (Nat.le_of_lt u.isLt) (d'.lhs u))
                              (evalDagRef x0 d' (Nat.le_of_lt u.isLt) (d'.rhs u)) then 1 else 0)
                            (List.finRange d'.size)
                            (fun u _ => by
                              by_cases h1 : u = j
                              · subst h1; simp [hne, hjj, h]
                              · by_cases h2 : u = q1
                                · subst h2; dsimp only [x0]; simp [h1, hjq1, hr]
                                · simp [h1, h2])
                          rw [sumNat_add,
                              sumNat_ite_eq_of_mem j 1 _ (List.nodup_finRange _) (List.mem_finRange j),
                              sumNat_ite_eq_of_mem q1 1 _ (List.nodup_finRange _) (List.mem_finRange q1)] at hle; omega
                        have := hall_d1 r; omega
                  have hneb := hno_eb j hjj
                  have ⟨ha1, ha2, hnej⟩ := hpr.pruned.join_atoms j hjj
                  cases hl : evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j) with
                  | bot | top => rw [hl] at ha1; cases ha1
                  | neut =>
                      cases hr' : evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j) with
                      | bot | top => rw [hr'] at ha2; cases ha2
                      | neut => rw [hl, hr'] at hnej; exact absurd rfl hnej
                      | atom _ _ => rw [hl, hr'] at hneb; cases hneb
                  | atom o1 s1 =>
                      cases hr' : evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j) with
                      | bot | top => rw [hr'] at ha2; cases ha2
                      | neut => rw [hl, hr'] at hneb; cases hneb
                      | atom o2 s2 =>
                          by_cases h1 : o1 = oi1
                          · subst h1; by_cases h2 : o2 = oi1
                            · subst h2; have hsne : s1 ≠ s2 := fun h => hnej (by rw [hl, hr', h])
                              rw [hl, hr'] at hni; simp [isDIntPair, oi1, Cell.blockOrbit, hsne] at hni
                            · simp [eraseMkMap, h2]
                          · by_cases h2 : o2 = oi1
                            · subst h2; simp [eraseMkMap, h1]
                            · simp only [eraseMkMap, h1, h2, ite_false]; intro heq; rw [hl, hr'] at hnej; exact hnej heq
                have hmap1 := eval_eq_map_pruned_of_not_dep (xw := embed (padNeut p xw1)) hpr.pruned (eraseMkMap oi1) rfl (eraseMkMap_invPBool oi1)
                  (fun v => by simp only [embed, padNeut]; split; exact (eraseMkMap_embedAtom oi1 _).symm; rfl)
                  q1 d'.size (Nat.le_refl _)
                  (fun i _ hji hnd => hjoin_ne1 i hji (fun h => by subst h; rw [depFromGate_self] at hnd; cases hnd))
                  (fun _ hu => eraseMkMap_isCarrierAtom oi1 hu)
                have hq1_val : evalDagGate (embed (padNeut p xw1)) d' q1.val q1.isLt = .neut := by
                  rw [evalDagGate_eq _ d' q1, hjq1]; simp only [ite_true]
                  rw [evalRef_eq_map_of_not_dep (eraseMkMap oi1) (eraseMkMap_invPBool oi1)
                        (fun v => by simp only [embed, padNeut]; split; exact (eraseMkMap_embedAtom oi1 _).symm; rfl)
                        q1 q1.val (Nat.le_of_lt q1.isLt) (fun m hm _ h => hmap1 m hm hm h) (d'.lhs q1)
                        (by cases d'.lhs q1 with | inp _ _ => rfl | gate u _ => exact depFromGate_lt_false d' q1 u.val u.isLt),
                      evalRef_eq_map_of_not_dep (eraseMkMap oi1) (eraseMkMap_invPBool oi1)
                        (fun v => by simp only [embed, padNeut]; split; exact (eraseMkMap_embedAtom oi1 _).symm; rfl)
                        q1 q1.val (Nat.le_of_lt q1.isLt) (fun m hm _ h => hmap1 m hm hm h) (d'.rhs q1)
                        (by cases d'.rhs q1 with | inp _ _ => rfl | gate u _ => exact depFromGate_lt_false d' q1 u.val u.isLt)]
                  have ⟨ha1, ha2, _⟩ := hpr.pruned.join_atoms q1 hjq1
                  cases hl : evalDagRef x0 d' (Nat.le_of_lt q1.isLt) (d'.lhs q1) with
                  | bot | top => rw [hl] at ha1; cases ha1
                  | neut => rw [hl] at hr; cases hr
                  | atom o1 s1 =>
                      cases hr' : evalDagRef x0 d' (Nat.le_of_lt q1.isLt) (d'.rhs q1) with
                      | bot | top => rw [hr'] at ha2; cases ha2
                      | neut => rw [hl, hr'] at hr; cases hr
                      | atom o2 s2 =>
                          rw [hl, hr'] at hr; simp only [isDIntPair, decide_eq_true_eq] at hr
                          have ho1 : o1 = oi1 := Fin.ext (by dsimp [oi1, Cell.blockOrbit]; exact hr.1)
                          have ho2 : o2 = oi1 := Fin.ext (by dsimp [oi1, Cell.blockOrbit]; exact hr.2.1)
                          simp [eraseMkMap, ho1, ho2, Mk.join_self]
                exact exclude_third_last_isolated_disjoint_pair g d' hpr hlp'd ho hF0 q1 q2 q3
                  hjq1 hjq2 hjq3 hq12 hq23 hlast3 hdisj xw1 hbot1 (eraseMkMap oi1) rfl
                  (eraseMkMap_invPBool oi1) (fun _ hu => eraseMkMap_isCarrierAtom oi1 hu)
                  (fun v => by simp only [embed, padNeut]; split; exact (eraseMkMap_embedAtom oi1 _).symm; rfl)
                  hjoin_ne1 .neut trivial hq1_val
              · rw [hno_eb q1 hjq1] at heb; cases heb
              · -- `q1` is the unique cross join in bucket `(r1, r2, flip) ≠ (ra, rb, f0)`: merge `(r1, r2, flip)`!
                have hne_b : ¬ (r1 = ra ∧ r2 = rb ∧ flip = f0) := fun ⟨h1, h2, h3⟩ => by
                  subst h1; subst h2; subst h3; rw [hcr] at hq1_nab; cases hq1_nab
                have hcr_u := hother_cr1 r1 r2 hlt12 flip hne_b
                let oi1 := g.blockOrbit r1
                let oj1 := g.blockOrbit r2
                have hne_o1 : oi1 ≠ oj1 := fun h => by have := congrArg Fin.val h; dsimp [oi1, oj1, Cell.blockOrbit] at this; omega
                let xw1 : Word k n := fun v => mergeAtomMap oi1 oj1 flip (g.rep v)
                let φ1 := mergeMkMap oi1 oj1 flip
                have hbot1 : evalDag (embed (padNeut p xw1)) d' = .bot := by
                  apply hpr.bot_off xw1
                  have hne_r12 : r1 ≠ r2 := fun h => by subst h; omega
                  · exact not_match_of_orbit_merge g hne_r12 (g.repCoord_inBlock r1) (g.repCoord_inBlock r2) (o := oj1) (s1 := flip) (s2 := false)
                      (by
                        have h1 : (⟨r1.val, Nat.lt_of_lt_of_le r1.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oi1 := rfl
                        simp [xw1, mergeAtomMap, g.repCoord_val r1, h1])
                      (by
                        have h2 : (⟨r2.val, Nat.lt_of_lt_of_le r2.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oj1 := rfl
                        simp [xw1, mergeAtomMap, g.repCoord_val r2, h2, hne_o1.symm])
                  · exact not_disjoint_of_supp_some g (g.repCoord_inB_false r2)
                      (by
                        have h2 : (⟨r2.val, Nat.lt_of_lt_of_le r2.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oj1 := rfl
                        simp [xw1, mergeAtomMap, g.repCoord_val r2, h2, hne_o1.symm])
                have hjoin_ne1 : ∀ j : Fin d'.size, d'.isJoin j = true → j ≠ q1 →
                    φ1 (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j)) ≠
                    φ1 (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) := by
                  intro j hjj hne
                  have hnc : isDCrossPair oi1.val oj1.val flip (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j))
                      (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = false := by
                    cases h : isDCrossPair oi1.val oj1.val flip (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j))
                        (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) with
                    | false => rfl
                    | true =>
                        exfalso
                        have h2 : 2 ≤ crossDag g d' r1 r2 flip := by
                          unfold crossDag; rw [countP_eq_sumNat]
                          have hle := sumNat_le (fun u : Fin d'.size => (if u = j then 1 else 0) + (if u = q1 then 1 else 0))
                            (fun u => if d'.isJoin u && isDCrossPair r1.val r2.val flip
                              (evalDagRef x0 d' (Nat.le_of_lt u.isLt) (d'.lhs u))
                              (evalDagRef x0 d' (Nat.le_of_lt u.isLt) (d'.rhs u)) then 1 else 0)
                            (List.finRange d'.size)
                            (fun u _ => by
                              by_cases h1 : u = j
                              · subst h1; dsimp only [oi1, oj1, Cell.blockOrbit] at h; simp [hne, hjj, h]
                              · by_cases h2 : u = q1
                                · subst h2; dsimp only [x0]; simp [h1, hjq1, hcr]
                                · simp [h1, h2])
                          rw [sumNat_add,
                              sumNat_ite_eq_of_mem j 1 _ (List.nodup_finRange _) (List.mem_finRange j),
                              sumNat_ite_eq_of_mem q1 1 _ (List.nodup_finRange _) (List.mem_finRange q1)] at hle; omega
                        omega
                  have ⟨ha1, ha2, hnej⟩ := hpr.pruned.join_atoms j hjj
                  intro heq; dsimp only [φ1] at heq
                  have hj' := (mergeMkMap_eq_of_not_cross hne_o1 flip _ _ hnc).2
                  rw [heq, Mk.join_self, Mk.join_ne_atoms _ _ ha1 ha2 hnej] at hj'
                  have hat := mergeMkMap_isCarrierAtom oi1 oj1 flip ha1; rw [heq, ← hj'] at hat; cases hat
                have hmap1 := eval_eq_map_pruned_of_not_dep (xw := embed (padNeut p xw1)) hpr.pruned φ1 rfl (mergeMkMap_invPBool oi1 oj1 flip)
                  (fun v => by simp only [embed, padNeut]; split; exact (mergeMkMap_embedAtom oi1 oj1 flip _).symm; rfl)
                  q1 d'.size (Nat.le_refl _)
                  (fun i _ hji hnd => hjoin_ne1 i hji (fun h => by subst h; rw [depFromGate_self] at hnd; cases hnd))
                  (fun _ hu => mergeMkMap_isCarrierAtom oi1 oj1 flip hu)
                have hq1_arms : φ1 (evalDagRef x0 d' (Nat.le_of_lt q1.isLt) (d'.lhs q1)) =
                                φ1 (evalDagRef x0 d' (Nat.le_of_lt q1.isLt) (d'.rhs q1)) := by
                  have ⟨ha1, ha2, _⟩ := hpr.pruned.join_atoms q1 hjq1
                  cases hl : evalDagRef x0 d' (Nat.le_of_lt q1.isLt) (d'.lhs q1) with
                  | bot | top => rw [hl] at ha1; cases ha1
                  | neut => rw [hl] at hcr; cases hcr
                  | atom o1 s1 =>
                      cases hr' : evalDagRef x0 d' (Nat.le_of_lt q1.isLt) (d'.rhs q1) with
                      | bot | top => rw [hr'] at ha2; cases ha2
                      | neut => rw [hl, hr'] at hcr; cases hcr
                      | atom o2 s2 =>
                          rw [hl, hr'] at hcr; simp only [isDCrossPair, decide_eq_true_eq] at hcr
                          rcases hcr.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                          · have ho1 : o1 = oi1 := Fin.ext (by dsimp [oi1, Cell.blockOrbit]; exact h1)
                            have ho2 : o2 = oj1 := Fin.ext (by dsimp [oj1, Cell.blockOrbit]; exact h2)
                            subst ho1; subst ho2
                            simp only [φ1, mergeMkMap, ite_true, hne_o1.symm, ite_false]; congr 1
                            cases s1 <;> cases s2 <;> cases flip <;> simp at hcr <;> rfl
                          · have ho1 : o1 = oj1 := Fin.ext (by dsimp [oj1, Cell.blockOrbit]; exact h1)
                            have ho2 : o2 = oi1 := Fin.ext (by dsimp [oi1, Cell.blockOrbit]; exact h2)
                            subst ho1; subst ho2
                            simp only [φ1, mergeMkMap, ite_true, hne_o1.symm, ite_false]; congr 1
                            cases s1 <;> cases s2 <;> cases flip <;> simp at hcr <;> rfl
                have hq1_val : evalDagGate (embed (padNeut p xw1)) d' q1.val q1.isLt =
                    φ1 (evalDagRef x0 d' (Nat.le_of_lt q1.isLt) (d'.lhs q1)) := by
                  rw [evalDagGate_eq _ d' q1, hjq1]; simp only [ite_true]
                  rw [evalRef_eq_map_of_not_dep φ1 (mergeMkMap_invPBool oi1 oj1 flip)
                        (fun v => by simp only [embed, padNeut]; split; exact (mergeMkMap_embedAtom oi1 oj1 flip _).symm; rfl)
                        q1 q1.val (Nat.le_of_lt q1.isLt) (fun m hm _ h => hmap1 m hm hm h) (d'.lhs q1)
                        (by cases d'.lhs q1 with | inp _ _ => rfl | gate u _ => exact depFromGate_lt_false d' q1 u.val u.isLt),
                      evalRef_eq_map_of_not_dep φ1 (mergeMkMap_invPBool oi1 oj1 flip)
                        (fun v => by simp only [embed, padNeut]; split; exact (mergeMkMap_embedAtom oi1 oj1 flip _).symm; rfl)
                        q1 q1.val (Nat.le_of_lt q1.isLt) (fun m hm _ h => hmap1 m hm hm h) (d'.rhs q1)
                        (by cases d'.rhs q1 with | inp _ _ => rfl | gate u _ => exact depFromGate_lt_false d' q1 u.val u.isLt),
                      ← hq1_arms, Mk.join_self]
                exact exclude_third_last_isolated_disjoint_pair g d' hpr hlp'd ho hF0 q1 q2 q3
                  hjq1 hjq2 hjq3 hq12 hq23 hlast3 hdisj xw1 hbot1 φ1 rfl
                  (mergeMkMap_invPBool oi1 oj1 flip) (fun _ hu => mergeMkMap_isCarrierAtom oi1 oj1 flip hu)
                  (fun v => by simp only [embed, padNeut]; split; exact (mergeMkMap_embedAtom oi1 oj1 flip _).symm; rfl)
                  hjoin_ne1 _ (mergeMkMap_isCarrierAtom oi1 oj1 flip (hpr.pruned.join_atoms q1 hjq1).1) hq1_val
        · -- Case (ii): `eBDag = 0` and some `rStar` has `2 ≤ dIntDag g d' rStar` (with `c_{rStar} = 1`)!
          have hd_pos : 1 ≤ dIntDag g d' rStar := by
            have ⟨ht1, _, hdt⟩ := (lemma_I3_block_contrib g d' hpr rStar (Or.inl (by omega))).1; omega
          have hd_ge2 : 2 ≤ dIntDag g d' rStar := by have := decide_eq_false_iff_not.mp hrStar; omega
          have hc1 : g.blockSize rStar = 1 := hall_c1 rStar
          have hlemA1 := (lemma_A_joint_signed_block_connectivity g d' hpr hlp'd rStar (Or.inl (by omega))).2.2 hc1
          have hsing := single_le_sumNat (fun r => aClsDag g d' r + 2 * dIntDag g d' r - 2 * g.blockSize r)
            (List.finRange g.blocks) (List.mem_finRange rStar)
          have hF0 : excessTopFanout x0 d' o = 0 := by dsimp only [x0]; clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
          have hcr_eq : totalCrossJoins g d' = g.blocks * (g.blocks - 1) := by clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
          have hd_le2 : dIntDag g d' rStar ≤ 2 := by clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega
          have hother_d1 : ∀ r : Fin g.blocks, r ≠ rStar → dIntDag g d' r = 1 := by
            intro r hne
            have htwo := sumNat_le
              (fun u : Fin g.blocks =>
                (if u = rStar then aClsDag g d' rStar + 2 * dIntDag g d' rStar - 2 * g.blockSize rStar else 0) +
                (if u = r then aClsDag g d' r + 2 * dIntDag g d' r - 2 * g.blockSize r else 0))
              (fun u => aClsDag g d' u + 2 * dIntDag g d' u - 2 * g.blockSize u)
              (List.finRange g.blocks)
              (fun u _ => by
                by_cases h1 : u = rStar; subst h1; simp [hne.symm]
                by_cases h2 : u = r; subst h2; simp [h1]; simp [h1, h2])
            rw [sumNat_add,
                sumNat_ite_eq_of_mem rStar _ _ (List.nodup_finRange _) (List.mem_finRange rStar),
                sumNat_ite_eq_of_mem r _ _ (List.nodup_finRange _) (List.mem_finRange r)] at htwo
            have hj1 := lemma_J1_block_contrib_leafP g d' hpr hlp'd r (Or.inl (by omega))
            have hj1_le := hj1.2.2.1
            exact hj1.2.2.2.1 (by clear hj1 hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega)
          exact hexcl_single_blk_rep hF0 heB0 hcr_eq ⟨rStar, hd_le2, hother_d1⟩
    · clear hexcl_all_d1_all_cr1 hexcl_single_blk_rep; omega

/-- **Theorem D (Exact No-Neutral Lower Bound for `b ≥ 3, h = 0`, arbitrary pinned `e` wires)**:
    Every `IsLeafP` exact-guard `d : Dag (n + p)` satisfies
    `leafPBaseD0 g + 3 - (if g.blocks < g.mLen then 1 else 0) ≤ d.size`. -/
theorem theorem_D_leafP_even_b_ge3_lower_pin {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsExactGuardDagPin g p d) (hlp : d.IsLeafP)
    (hb : 3 ≤ g.blocks) (hh : g.hLen = 0) :
    leafPBaseD0 g + 3 - (if g.blocks < g.mLen then 1 else 0) ≤ d.size := by
  obtain ⟨d', hsz, hlp', hpr⟩ := prune_exact_guard_pin g d hd
  exact Nat.le_trans (theorem_D_leafP_even_b_ge3_lower_pruned g d' hpr (hlp' hlp) hb hh) hsz

/-- **Theorem D (Constant-Free Corollary)**:
    `b ≥ 3, h = 0 → leafPBaseD0 g + 3 - (if g.blocks < g.mLen then 1 else 0) ≤ d.size`. -/
theorem theorem_D_leafP_even_b_ge3_lower {k n : Nat} (g : Cell k n) (d : Dag n)
    (hd : IsExactGuardDag g d) (hlp : d.IsLeafP)
    (hb : 3 ≤ g.blocks) (hh : g.hLen = 0) :
    leafPBaseD0 g + 3 - (if g.blocks < g.mLen then 1 else 0) ≤ d.size :=
  theorem_D_leafP_even_b_ge3_lower_pin (p := 0) g d ((isExactGuardDagPin_zero_iff g d).mpr hd) hlp hb hh

/-! ### 6. Target-Pruning Certificate for `compileDag`, Construction C2 (`b = 2, h ≥ 1`), and Theorem E -/

/-- General `IsTargetPruned` certificate for a `compileDag` output at the last gate (`L04`). -/
theorem isTargetPruned_compileDag {k n : Nat} (x0 : Fin n → Mk k)
    (gs : List (WGate n)) (hwf : wfWList gs) (hne : 0 < gs.length)
    (htop : evalWList x0 gs (gs.length - 1) = .top)
    (hnobot : ∀ i (_hi : i < gs.length), evalWList x0 gs i ≠ .bot)
    (hjatoms : ∀ i (hi : i < gs.length), (gs[i]'hi).isJoin = true →
      (evalWRef x0 gs (gs[i]'hi).l).isCarrierAtom ∧
      (evalWRef x0 gs (gs[i]'hi).r).isCarrierAtom ∧
      evalWRef x0 gs (gs[i]'hi).l ≠ evalWRef x0 gs (gs[i]'hi).r)
    (hused : ∀ i (_hi : i < gs.length - 1),
      ∃ j, ∃ hj : j < gs.length,
        (gs[j]'hj).l.1 = .inr i ∨ (gs[j]'hj).r.1 = .inr i) :
    IsTargetPruned x0 (compileDag gs hwf (.inr (gs.length - 1), false) (by simp [WRef.wf]; omega)) := by
  let outRef : WRef n := (.inr (gs.length - 1), false)
  have hout : outRef.wf gs.length := by simp [outRef, WRef.wf]; omega
  let d := compileDag gs hwf outRef hout
  have href_eq : ∀ (m : Nat) (hm : m ≤ gs.length) (r : WRef n) (hr : r.wf m),
      evalDagRef x0 d hm (r.toDagRef hr) = evalWRef x0 gs r := by
    intro m hm r hr
    rcases r with ⟨v | j, f⟩
    · rfl
    · simp only [WRef.toDagRef, evalDagRef, evalWRef, d]
      rw [eval_compileDag_gate x0 gs hwf outRef hout j (Nat.lt_of_lt_of_le hr hm)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change evalDag x0 (compileDag gs hwf outRef hout) = .top
    rw [eval_compileDag]; simp only [outRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]; exact htop
  · refine ⟨⟨gs.length - 1, Nat.sub_lt hne Nat.zero_lt_one⟩, false, rfl⟩
  · intro i
    have hev := eval_compileDag_gate x0 gs hwf outRef hout i.val i.isLt
    rw [hev]; exact hnobot i.val i.isLt
  · intro i hji
    have hl := href_eq i.val (Nat.le_of_lt i.isLt) (gs[i.val]'i.isLt).l (hwf i.val i.isLt).1
    have hr := href_eq i.val (Nat.le_of_lt i.isLt) (gs[i.val]'i.isLt).r (hwf i.val i.isLt).2
    have hja := hjatoms i.val i.isLt hji
    dsimp only
    change (evalDagRef x0 d (Nat.le_of_lt i.isLt) ((gs[i.val]'i.isLt).l.toDagRef (hwf i.val i.isLt).1)).isCarrierAtom ∧
           (evalDagRef x0 d (Nat.le_of_lt i.isLt) ((gs[i.val]'i.isLt).r.toDagRef (hwf i.val i.isLt).2)).isCarrierAtom ∧
           evalDagRef x0 d (Nat.le_of_lt i.isLt) ((gs[i.val]'i.isLt).l.toDagRef (hwf i.val i.isLt).1) ≠
           evalDagRef x0 d (Nat.le_of_lt i.isLt) ((gs[i.val]'i.isLt).r.toDagRef (hwf i.val i.isLt).2)
    rw [hl, hr]; exact hja
  · intro o fo ho i hne_io
    have ho_val : o.val = gs.length - 1 := by
      change (DagRef.gate ⟨gs.length - 1, Nat.sub_lt hne Nat.zero_lt_one⟩ false) = DagRef.gate o fo at ho
      injection ho with ho' _
      exact (congrArg Fin.val ho').symm
    have hi_lt : i.val < gs.length - 1 := by
      have hne' : i.val ≠ o.val := fun h => hne_io (Fin.ext h)
      have hi1 : i.val < gs.length := i.isLt
      omega
    obtain ⟨j, hj, hju⟩ := hused i.val hi_lt
    have hge := outdeg_ge_of_consumer d i ⟨j, hj⟩
    have hto : ∀ (r : WRef n) (hr : r.wf j) (he : r.1 = .inr i.val),
        refUsesGate i.val (r.toDagRef hr) = 1 := by
      intro r hr he; rcases r with ⟨s, f⟩; dsimp only at he; subst he; simp [WRef.toDagRef, refUsesGate]
    have h1 : 1 ≤ refUsesGate i.val (d.lhs ⟨j, hj⟩) + refUsesGate i.val (d.rhs ⟨j, hj⟩) := by
      rcases hju with hl | hr
      · have := hto (gs[j]'hj).l (hwf j hj).1 hl; change 1 ≤ refUsesGate i.val ((gs[j]'hj).l.toDagRef (hwf j hj).1) + _; omega
      · have := hto (gs[j]'hj).r (hwf j hj).2 hr; change 1 ≤ _ + refUsesGate i.val ((gs[j]'hj).r.toDagRef (hwf j hj).2); omega
    change 1 ≤ outdeg d i
    omega

/-- Detailed target-value and consumer-chain info for `pushMeetW` (used in `IsTargetPruned` proofs). -/
theorem pushMeetW_pruned_info {k n : Nat} (x0 : Fin n → Mk k) (c : Mk k) :
    (tl : List (WRef n)) → (gs : List (WGate n)) → (hd : WRef n) →
    wfWList gs → hd.wf gs.length → (∀ r ∈ tl, r.wf gs.length) →
    evalWRef x0 gs hd = c → (∀ r ∈ tl, evalWRef x0 gs r = c) →
    let res := pushMeetW gs hd tl
    (∀ i (hi : i < res.1.length), gs.length ≤ i → (res.1[i]'hi).isJoin = false ∧ evalWList x0 res.1 i = c) ∧
    (∀ i (hi : i + 1 < res.1.length), gs.length ≤ i → (res.1[i + 1]'hi).l.1 = .inr i) ∧
    (∀ (_ : 0 < tl.length), res.2 = (.inr (res.1.length - 1), false)) ∧
    (∀ (_ : 0 < tl.length) (h0 : gs.length < res.1.length), (res.1[gs.length]'h0).l = hd) ∧
    (∀ (t : Nat) (ht : t < tl.length) (hgt : gs.length + t < res.1.length), (res.1[gs.length + t]'hgt).r = tl[t]'ht)
  | [], gs, hd, _, _, _, _, _ => by
      simp only [pushMeetW]
      refine ⟨fun i hi hge => by omega, fun i hi hge => by omega, fun h => by simp at h, fun h => by simp at h, fun t ht => by simp at ht⟩
  | r :: rs, gs, hd, hwf, hhd, htl, hev_hd, hev_tl => by
      have hr := htl r (List.Mem.head _)
      let g0 : WGate n := ⟨false, hd, r⟩
      let gs' := gs ++ [g0]
      have hwf' : wfWList gs' := wfWList_snoc hwf hhd hr
      have hlen' : gs'.length = gs.length + 1 := List.length_append
      have hnew_wf : WRef.wf gs'.length ((.inr gs.length, false) : WRef n) := hlen'.symm ▸ Nat.lt_succ_self gs.length
      have hrs_wf : ∀ u ∈ rs, u.wf gs'.length := fun u hu => WRef.wf_mono (hlen'.symm ▸ Nat.le_succ gs.length) (htl u (List.Mem.tail _ hu))
      have hnew_ev : evalWRef x0 gs' (.inr gs.length, false) = c := by
        simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
        rw [evalWList_snoc_last x0 gs g0 hhd hr]
        simp only [g0, Bool.false_eq_true, ite_false, hev_hd, hev_tl r (List.Mem.head _), Mk.meet_self]
      have hrs_ev : ∀ u ∈ rs, evalWRef x0 gs' u = c := fun u hu => by
        rw [evalWRef_append_left x0 gs [g0] (htl u (List.Mem.tail _ hu))]
        exact hev_tl u (List.Mem.tail _ hu)
      obtain ⟨⟨suf, hsuf, hsufl⟩, _, _, _, _⟩ := pushMeetW_spec rs gs' (.inr gs.length, false) hwf' hnew_wf hrs_wf
      have ih := pushMeetW_pruned_info x0 c rs gs' (.inr gs.length, false) hwf' hnew_wf hrs_wf hnew_ev hrs_ev
      have hres_eq : (pushMeetW gs hd (r :: rs)).1 = gs' ++ suf := hsuf
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i hi hge
        by_cases heq : i = gs.length
        · subst heq
          have hget : (pushMeetW gs hd (r :: rs)).1[gs.length]'hi = g0 := by
            have h1 : (gs' ++ suf)[gs.length]'(by rw [← hres_eq]; exact hi) = g0 := by
              rw [List.getElem_append_left (by omega : gs.length < gs'.length)]
              simp [gs']
            simpa [hres_eq] using h1
          have hev_i : evalWList x0 (pushMeetW gs hd (r :: rs)).1 gs.length = c := by
            have h1 : evalWList x0 (gs' ++ suf) gs.length = evalWList x0 gs' gs.length :=
              evalWList_append_left x0 gs' suf gs.length (by omega)
            have h2 : evalWList x0 gs' gs.length = c := by
              rw [evalWList_snoc_last x0 gs g0 hhd hr]
              simp only [g0, Bool.false_eq_true, ite_false, hev_hd, hev_tl r (List.Mem.head _), Mk.meet_self]
            simpa [hres_eq] using h1.trans h2
          exact ⟨by rw [hget], hev_i⟩
        · exact ih.1 i hi (by rw [hlen']; omega)
      · intro i hi hge
        by_cases heq : i = gs.length
        · subst heq
          have hrs_pos : 0 < rs.length := by
            have : (pushMeetW gs hd (r :: rs)).1.length = gs.length + 1 + rs.length := by
              rw [hres_eq, List.length_append, hlen', hsufl]
            omega
          have h4 := ih.2.2.2.1 hrs_pos (by change gs'.length < (pushMeetW gs hd (r :: rs)).1.length; rw [hlen']; omega)
          have h4' : ((pushMeetW gs hd (r :: rs)).1[gs.length + 1]'hi).l = (.inr gs.length, false) := by
            have hidx : gs.length + 1 = gs'.length := hlen'.symm
            have hget_eq : (pushMeetW gs hd (r :: rs)).1[gs.length + 1]'hi =
                (pushMeetW gs' (.inr gs.length, false) rs).1[gs'.length]'(by change gs'.length < (pushMeetW gs hd (r :: rs)).1.length; omega) := by
              congr 1
            rw [hget_eq]; exact h4
          exact congrArg Prod.fst h4'
        · exact ih.2.1 i hi (by rw [hlen']; omega)
      · intro _
        cases rs with
        | nil => simp [pushMeetW]
        | cons r2 rs2 => exact ih.2.2.1 (by simp)
      · intro _ h0
        have h1 : (gs' ++ suf)[gs.length]'(by rw [← hres_eq]; exact h0) = g0 := by
          rw [List.getElem_append_left (by omega : gs.length < gs'.length)]
          simp [gs']
        have h2 : (pushMeetW gs hd (r :: rs)).1[gs.length]'h0 = g0 := by simpa [hres_eq] using h1
        rw [h2]
      · intro t ht hgt
        cases t with
        | zero =>
            have h1 : (gs' ++ suf)[gs.length]'(by rw [← hres_eq]; simpa using hgt) = g0 := by
              rw [List.getElem_append_left (by omega : gs.length < gs'.length)]
              simp [gs']
            have h2 : (pushMeetW gs hd (r :: rs)).1[gs.length + 0]'hgt = g0 := by simpa [hres_eq] using h1
            rw [h2]; rfl
        | succ t' =>
            have h5 := ih.2.2.2.2 t' (by simp at ht; omega) (by change gs'.length + t' < (pushMeetW gs hd (r :: rs)).1.length; rw [hlen']; omega)
            have hget_eq : (pushMeetW gs hd (r :: rs)).1[gs.length + (t' + 1)]'hgt =
                (pushMeetW gs' (.inr gs.length, false) rs).1[gs'.length + t']'(by change gs'.length + t' < (pushMeetW gs hd (r :: rs)).1.length; rw [hlen']; omega) := by
              congr 1; rw [hlen']; omega
            rw [hget_eq]; exact h5

/-- **Construction C2 (`b = 2, h ≥ 1`)**: Explicit 11-gate core `WGate` list of exact size
    `2m + h + 7` (when `g.neutralList = v0 :: vs`), `IsLeafP`, target-pruned at `g.rep`, with BOTH signed cross buckets of size `1`. -/
def buildC2Gates {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) (v0 : Fin n) (vs : List (Fin n)) :
    List (WGate n) :=
  let r0 : Fin g.blocks := ⟨0, by omega⟩
  let r1 : Fin g.blocks := ⟨1, by omega⟩
  let pZ0 := pushMeetW [] (blockLitRefs g false r0).1 (blockLitRefs g false r0).2
  let pN0 := pushMeetW pZ0.1 (blockLitRefs g true r0).1 (blockLitRefs g true r0).2
  let pZ1 := pushMeetW pN0.1 (blockLitRefs g false r1).1 (blockLitRefs g false r1).2
  let pN1 := pushMeetW pZ1.1 (blockLitRefs g true r1).1 (blockLitRefs g true r1).2
  let pE  := pushNeutGuard pN1.1 v0 vs
  let b0 := pE.1.length
  let u0 : WRef n := (.inl (g.repCoord r0), false)
  let u1 : WRef n := (.inl (g.repCoord r1), false)
  let pu1 : WRef n := (.inl (g.repCoord r1), true)
  pE.1 ++ [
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

/-- **Construction C2 Exact Upper Bound (`b = 2, h ≥ 1`)**:
    For every cell `g : Cell k n` with `b = 2` and `h ≥ 1`, `buildC2Gates` compiles to an
    exact `IsLeafP`, target-pruned (`L04`) guard DAG of size `2m + h + 7` in which BOTH
    signed cross buckets have multiplicity `1`. -/
theorem theorem_C2_leafP_b2_mixed_upper {k n : Nat} (g : Cell k n)
    (hb : g.blocks = 2) (hh : 1 ≤ g.hLen) :
    ∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ IsTargetPruned (embed g.rep) d ∧
      d.size = 2 * g.mLen + g.hLen + 7 ∧
      ∀ r1 r2 : Fin g.blocks, r1.val < r2.val → ∀ flip : Bool, crossDag (p := 0) g d r1 r2 flip = 1 := by
  let r0 : Fin g.blocks := ⟨0, by omega⟩
  let r1 : Fin g.blocks := ⟨1, by omega⟩
  have hne01 : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
  have hr_all : ∀ r : Fin g.blocks, r = r0 ∨ r = r1 := fun r => by
    by_cases h0 : r.val = 0; exact Or.inl (Fin.ext h0); exact Or.inr (Fin.ext (by have := r.isLt; dsimp [r1]; omega))
  have hfr : List.finRange g.blocks = [r0, r1] := by
    have hlen : (List.finRange g.blocks).length = 2 := by simp [hb]
    refine List.ext_getElem (by simp [hlen]) fun j h1 h2 => ?_
    have hj : j = 0 ∨ j = 1 := by simp at h2; omega
    rcases hj with rfl | rfl <;> apply Fin.ext <;> simp [r0, r1]
  have hm_eq : g.mLen = g.blockSize r0 + g.blockSize r1 := by rw [← g.sum_blockSize, hfr]; simp [sumNat]
  have hc0 : 1 ≤ g.blockSize r0 := g.blockSize_pos r0
  have hc1 : 1 ≤ g.blockSize r1 := g.blockSize_pos r1
  cases hnl : g.neutralList with
  | nil => unfold Cell.hLen at hh; rw [hnl] at hh; simp at hh
  | cons v0 vs =>
      have hh_eq : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
      have hnl_iff : ∀ v : Fin n, g.inB v = true ↔ v ∈ v0 :: vs := fun v => by
        rw [← hnl]; exact ⟨fun h => List.mem_filter.mpr ⟨List.mem_finRange v, h⟩, fun h => (List.mem_filter.mp h).2⟩
      obtain ⟨⟨sZ0, hsZ0, hsZ0l⟩, hwfZ0, hz0w, hlpZ0, hevZ0⟩ := push_blockConj_spec g false r0 [] wfWList_nil
      let pZ0 := pushMeetW [] (blockLitRefs g false r0).1 (blockLitRefs g false r0).2
      obtain ⟨⟨sN0, hsN0, hsN0l⟩, hwfN0, hn0w, hlpN0, hevN0⟩ := push_blockConj_spec g true r0 pZ0.1 hwfZ0
      let pN0 := pushMeetW pZ0.1 (blockLitRefs g true r0).1 (blockLitRefs g true r0).2
      obtain ⟨⟨sZ1, hsZ1, hsZ1l⟩, hwfZ1, hz1w, hlpZ1, hevZ1⟩ := push_blockConj_spec g false r1 pN0.1 hwfN0
      let pZ1 := pushMeetW pN0.1 (blockLitRefs g false r1).1 (blockLitRefs g false r1).2
      obtain ⟨⟨sN1, hsN1, hsN1l⟩, hwfN1, hn1w, hlpN1, hevN1⟩ := push_blockConj_spec g true r1 pZ1.1 hwfZ1
      let pN1 := pushMeetW pZ1.1 (blockLitRefs g true r1).1 (blockLitRefs g true r1).2
      obtain ⟨⟨sE, hsE, hsEl⟩, hwfE, hew, hlpE, hevE⟩ := pushNeutGuard_spec pN1.1 v0 vs hwfN1
      let pE := pushNeutGuard pN1.1 v0 vs
      have ⟨hlpZ0l, hlpZ0r⟩ := hlpZ0 lpWList_nil
      have ⟨hlpN0l, hlpN0r⟩ := hlpN0 hlpZ0l
      have ⟨hlpZ1l, hlpZ1r⟩ := hlpZ1 hlpN0l
      have ⟨hlpN1l, hlpN1r⟩ := hlpN1 hlpZ1l
      have ⟨hlpEl, hlpEr⟩ := hlpE hlpN1l
      have hle0 : pZ0.1.length ≤ pN0.1.length := by rw [show pN0.1 = pZ0.1 ++ sN0 from hsN0, List.length_append]; omega
      have hle1 : pN0.1.length ≤ pZ1.1.length := by rw [show pZ1.1 = pN0.1 ++ sZ1 from hsZ1, List.length_append]; omega
      have hle2 : pZ1.1.length ≤ pN1.1.length := by rw [show pN1.1 = pZ1.1 ++ sN1 from hsN1, List.length_append]; omega
      have hle3 : pN1.1.length ≤ pE.1.length := by rw [show pE.1 = pN1.1 ++ sE from hsE, List.length_append]; omega
      have hz0wE : pZ0.2.wf pE.1.length := WRef.wf_mono (Nat.le_trans hle0 (Nat.le_trans hle1 (Nat.le_trans hle2 hle3))) hz0w
      have hn0wE : pN0.2.wf pE.1.length := WRef.wf_mono (Nat.le_trans hle1 (Nat.le_trans hle2 hle3)) hn0w
      have hz1wE : pZ1.2.wf pE.1.length := WRef.wf_mono (Nat.le_trans hle2 hle3) hz1w
      have hn1wE : pN1.2.wf pE.1.length := WRef.wf_mono hle3 hn1w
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
      let gs := buildC2Gates g hb v0 vs
      have hgs_eq : gs = pE.1 ++ tail := rfl
      have hgs_len : gs.length = b0 + 11 := by rw [hgs_eq, List.length_append]; rfl
      have hwf : wfWList gs := by
        intro j hj
        by_cases hlt : j < b0
        · have hget : gs[j]'hj = pE.1[j]'hlt := by
            have h1 : (pE.1 ++ tail)[j]'(by rw [← hgs_eq]; exact hj) = pE.1[j]'hlt := List.getElem_append_left hlt
            simpa [hgs_eq] using h1
          rw [hget]; exact hwfE j hlt
        · have hd : j - b0 < 11 := by omega
          have hget : gs[j]'hj = tail[j - b0]'hd := by
            have h1 : (pE.1 ++ tail)[j]'(by rw [← hgs_eq]; exact hj) = tail[j - b0]'hd :=
              List.getElem_append_right (by omega)
            simpa [hgs_eq] using h1
          rw [hget]
          have hjb : ∀ d_idx (hd' : d_idx < 11), j = b0 + d_idx → (tail[d_idx]'hd').l.wf j ∧ (tail[d_idx]'hd').r.wf j := by
            intro d_idx hd' hdj
            have hcases' : d_idx = 0 ∨ d_idx = 1 ∨ d_idx = 2 ∨ d_idx = 3 ∨ d_idx = 4 ∨ d_idx = 5 ∨
                d_idx = 6 ∨ d_idx = 7 ∨ d_idx = 8 ∨ d_idx = 9 ∨ d_idx = 10 := by omega
            rcases hcases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨trivial, trivial⟩
            · exact ⟨trivial, trivial⟩
            · exact ⟨by dsimp [tail, WRef.wf]; omega, by dsimp [tail, WRef.wf]; omega⟩
            · exact ⟨WRef.wf_mono (by dsimp [b0] at hdj; omega) hn0wE, by dsimp [tail, WRef.wf]; omega⟩
            · exact ⟨WRef.wf_mono (by dsimp [b0, pE] at hdj ⊢; omega) hew, by dsimp [tail, WRef.wf]; omega⟩
            · exact ⟨WRef.wf_mono (by dsimp [b0] at hdj; omega) hn1wE, by dsimp [tail, WRef.wf]; omega⟩
            · exact ⟨WRef.wf_mono (by dsimp [b0] at hdj; omega) hz1wE, by dsimp [tail, WRef.wf]; omega⟩
            · exact ⟨by dsimp [tail, WRef.wf]; omega, by dsimp [tail, WRef.wf]; omega⟩
            · exact ⟨WRef.wf_mono (by dsimp [b0] at hdj; omega) hz0wE, by dsimp [tail, WRef.wf]; omega⟩
            · exact ⟨WRef.wf_mono (by dsimp [b0] at hdj; omega) hn0wE, by dsimp [tail, WRef.wf]; omega⟩
            · exact ⟨by dsimp [tail, WRef.wf]; omega, by dsimp [tail, WRef.wf]; omega⟩
          exact hjb (j - b0) hd (by omega)
      have hlp : lpWList gs := by
        intro j hj
        by_cases hlt : j < b0
        · have hget : gs[j]'hj = pE.1[j]'hlt := by
            have h1 : (pE.1 ++ tail)[j]'(by rw [← hgs_eq]; exact hj) = pE.1[j]'hlt := List.getElem_append_left hlt
            simpa [hgs_eq] using h1
          rw [hget]; exact hlpEl j hlt
        · have hd : j - b0 < 11 := by omega
          have hget : gs[j]'hj = tail[j - b0]'hd := by
            have h1 : (pE.1 ++ tail)[j]'(by rw [← hgs_eq]; exact hj) = tail[j - b0]'hd :=
              List.getElem_append_right (by omega)
            simpa [hgs_eq] using h1
          rw [hget]
          have hjb : ∀ d_idx (hd' : d_idx < 11), (tail[d_idx]'hd').l.lp ∧ (tail[d_idx]'hd').r.lp := by
            intro d_idx hd'
            have hcases' : d_idx = 0 ∨ d_idx = 1 ∨ d_idx = 2 ∨ d_idx = 3 ∨ d_idx = 4 ∨ d_idx = 5 ∨
                d_idx = 6 ∨ d_idx = 7 ∨ d_idx = 8 ∨ d_idx = 9 ∨ d_idx = 10 := by omega
            rcases hcases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨trivial, trivial⟩
            · exact ⟨trivial, trivial⟩
            · exact ⟨rfl, rfl⟩
            · exact ⟨hlpN0r, rfl⟩
            · exact ⟨hlpEr, rfl⟩
            · exact ⟨hlpN1r, rfl⟩
            · exact ⟨hlpZ1r, rfl⟩
            · exact ⟨rfl, rfl⟩
            · exact ⟨hlpZ0r, rfl⟩
            · exact ⟨hlpN0r, rfl⟩
            · exact ⟨rfl, rfl⟩
          exact hjb (j - b0) hd
      let outRef : WRef n := (.inr (gs.length - 1), false)
      have hout : outRef.wf gs.length := by simp [outRef, WRef.wf, hgs_len]
      let d : Dag n := compileDag gs hwf outRef hout
      -- Helper evaluations of preprocessing refs inside `gs`:
      have hev_pre : ∀ (x : Word k n),
          evalWRef (embed x) gs pZ0.2 = blockVal g x r0 ∧
          evalWRef (embed x) gs pN0.2 = Mk.invP (blockVal g x r0) ∧
          evalWRef (embed x) gs pZ1.2 = blockVal g x r1 ∧
          evalWRef (embed x) gs pN1.2 = Mk.invP (blockVal g x r1) ∧
          evalWRef (embed x) gs pE.2 = neutVal x v0 vs := fun x => by
        have hE : evalWRef (embed x) gs pE.2 = neutVal x v0 vs := by
          rw [hgs_eq, evalWRef_append_left _ pE.1 tail hew]; exact hevE k x
        have hN1 : evalWRef (embed x) gs pN1.2 = Mk.invP (blockVal g x r1) := by
          rw [hgs_eq, evalWRef_append_left _ pE.1 tail hn1wE, show pE.1 = pN1.1 ++ sE from hsE,
              evalWRef_append_left _ pN1.1 sE hn1w]; exact hevN1 x
        have hZ1 : evalWRef (embed x) gs pZ1.2 = blockVal g x r1 := by
          rw [hgs_eq, evalWRef_append_left _ pE.1 tail hz1wE, show pE.1 = pN1.1 ++ sE from hsE,
              evalWRef_append_left _ pN1.1 sE (WRef.wf_mono hle2 hz1w),
              show pN1.1 = pZ1.1 ++ sN1 from hsN1, evalWRef_append_left _ pZ1.1 sN1 hz1w]; exact hevZ1 x
        have hN0 : evalWRef (embed x) gs pN0.2 = Mk.invP (blockVal g x r0) := by
          rw [hgs_eq, evalWRef_append_left _ pE.1 tail hn0wE, show pE.1 = pN1.1 ++ sE from hsE,
              evalWRef_append_left _ pN1.1 sE (WRef.wf_mono (Nat.le_trans hle1 hle2) hn0w),
              show pN1.1 = pZ1.1 ++ sN1 from hsN1, evalWRef_append_left _ pZ1.1 sN1 (WRef.wf_mono hle1 hn0w),
              show pZ1.1 = pN0.1 ++ sZ1 from hsZ1, evalWRef_append_left _ pN0.1 sZ1 hn0w]; exact hevN0 x
        have hZ0 : evalWRef (embed x) gs pZ0.2 = blockVal g x r0 := by
          rw [hgs_eq, evalWRef_append_left _ pE.1 tail hz0wE, show pE.1 = pN1.1 ++ sE from hsE,
              evalWRef_append_left _ pN1.1 sE (WRef.wf_mono (Nat.le_trans hle0 (Nat.le_trans hle1 hle2)) hz0w),
              show pN1.1 = pZ1.1 ++ sN1 from hsN1, evalWRef_append_left _ pZ1.1 sN1 (WRef.wf_mono (Nat.le_trans hle0 hle1) hz0w),
              show pZ1.1 = pN0.1 ++ sZ1 from hsZ1, evalWRef_append_left _ pN0.1 sZ1 (WRef.wf_mono hle0 hz0w),
              show pN0.1 = pZ0.1 ++ sN0 from hsN0, evalWRef_append_left _ pZ0.1 sN0 hz0w]; exact hevZ0 x
        exact ⟨hZ0, hN0, hZ1, hN1, hE⟩
      -- Helper: `evalWList` on each of the 11 core gates `b0 + 0 .. b0 + 10`:
      have hcore_step : ∀ (x : Word k n) (idx : Nat) (hidx : idx < 11),
          evalWList (embed x) gs (b0 + idx) =
            let gt := tail[idx]'hidx
            if gt.isJoin then Mk.join (evalWRef (embed x) gs gt.l) (evalWRef (embed x) gs gt.r)
            else Mk.meet (evalWRef (embed x) gs gt.l) (evalWRef (embed x) gs gt.r) := by
        intro x idx hidx
        have hj : b0 + idx < gs.length := by rw [hgs_len]; omega
        have hget : gs[b0 + idx]'hj = tail[idx]'hidx := by
          have hsub : b0 + idx - pE.1.length = idx := by dsimp [b0]; omega
          have h1 : (pE.1 ++ tail)[b0 + idx]'(by rw [← hgs_eq]; exact hj) = tail[b0 + idx - pE.1.length]'(by rw [hsub]; exact hidx) :=
            List.getElem_append_right (by dsimp [b0]; omega)
          have h2 : tail[b0 + idx - pE.1.length]'(by rw [hsub]; exact hidx) = tail[idx]'hidx := by congr 1
          have h1' : gs[b0 + idx]'hj = tail[b0 + idx - pE.1.length]'(by rw [hsub]; exact hidx) := by simpa [hgs_eq] using h1
          exact h1'.trans h2
        have hstep := eval_compileDag_gate (embed x) gs hwf outRef hout (b0 + idx) hj
        rw [← hstep, evalDagGate_eq (embed x) (compileDag gs hwf outRef hout) ⟨b0 + idx, hj⟩]
        have href : ∀ (r : WRef n) (hr : r.wf (b0 + idx)),
            evalDagRef (embed x) (compileDag gs hwf outRef hout) (Nat.le_of_lt hj) (r.toDagRef hr) = evalWRef (embed x) gs r := by
          intro r hr; rcases r with ⟨v | m, f⟩
          · rfl
          · simp only [WRef.toDagRef, evalDagRef, evalWRef]
            rw [eval_compileDag_gate (embed x) gs hwf outRef hout m (Nat.lt_trans hr hj)]
        change (if (gs[b0 + idx]'hj).isJoin then
                  Mk.join (evalDagRef (embed x) (compileDag gs hwf outRef hout) (Nat.le_of_lt hj) ((gs[b0 + idx]'hj).l.toDagRef (hwf (b0 + idx) hj).1))
                          (evalDagRef (embed x) (compileDag gs hwf outRef hout) (Nat.le_of_lt hj) ((gs[b0 + idx]'hj).r.toDagRef (hwf (b0 + idx) hj).2))
                else
                  Mk.meet (evalDagRef (embed x) (compileDag gs hwf outRef hout) (Nat.le_of_lt hj) ((gs[b0 + idx]'hj).l.toDagRef (hwf (b0 + idx) hj).1))
                          (evalDagRef (embed x) (compileDag gs hwf outRef hout) (Nat.le_of_lt hj) ((gs[b0 + idx]'hj).r.toDagRef (hwf (b0 + idx) hj).2))) = _
        rw [href _ (hwf (b0 + idx) hj).1, href _ (hwf (b0 + idx) hj).2, hget]
      have hev_core : ∀ x : Word k n,
          let z0 := blockVal g x r0; let n0 := Mk.invP z0
          let z1 := blockVal g x r1; let n1 := Mk.invP z1
          let eV := neutVal x v0 vs
          let cP := Mk.join (embed x (g.repCoord r0)) (embed x (g.repCoord r1))
          let cM := Mk.join (embed x (g.repCoord r0)) (Mk.invP (embed x (g.repCoord r1)))
          let c := Mk.meet cP cM
          let q := Mk.meet n0 c
          let h := Mk.join eV q
          let v := Mk.meet n1 h
          let t := Mk.join z1 v
          let m := Mk.meet h t
          let a := Mk.meet z0 m
          let a' := Mk.meet n0 m
          evalWList (embed x) gs (b0 + 0) = cP ∧
          evalWList (embed x) gs (b0 + 1) = cM ∧
          evalWList (embed x) gs (b0 + 2) = c ∧
          evalWList (embed x) gs (b0 + 3) = q ∧
          evalWList (embed x) gs (b0 + 4) = h ∧
          evalWList (embed x) gs (b0 + 5) = v ∧
          evalWList (embed x) gs (b0 + 6) = t ∧
          evalWList (embed x) gs (b0 + 7) = m ∧
          evalWList (embed x) gs (b0 + 8) = a ∧
          evalWList (embed x) gs (b0 + 9) = a' ∧
          evalWList (embed x) gs (b0 + 10) = Mk.join a a' := fun x => by
        have ⟨hz0, hn0, hz1, hn1, hev⟩ := hev_pre x
        have g0 : evalWList (embed x) gs (b0 + 0) = Mk.join (embed x (g.repCoord r0)) (embed x (g.repCoord r1)) := by
          rw [hcore_step x 0 (by omega)]; rfl
        have g1 : evalWList (embed x) gs (b0 + 1) = Mk.join (embed x (g.repCoord r0)) (Mk.invP (embed x (g.repCoord r1))) := by
          rw [hcore_step x 1 (by omega)]; rfl
        have g2 : evalWList (embed x) gs (b0 + 2) = Mk.meet (evalWList (embed x) gs (b0 + 0)) (evalWList (embed x) gs (b0 + 1)) := by
          rw [hcore_step x 2 (by omega)]; rfl
        have g3 : evalWList (embed x) gs (b0 + 3) = Mk.meet (Mk.invP (blockVal g x r0)) (evalWList (embed x) gs (b0 + 2)) := by
          rw [hcore_step x 3 (by omega)]; dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; simp only [Bool.false_eq_true, ite_false, hn0]; rfl
        have g4 : evalWList (embed x) gs (b0 + 4) = Mk.join (neutVal x v0 vs) (evalWList (embed x) gs (b0 + 3)) := by
          rw [hcore_step x 4 (by omega)]; dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; simp only [ite_true, hev]; rfl
        have g5 : evalWList (embed x) gs (b0 + 5) = Mk.meet (Mk.invP (blockVal g x r1)) (evalWList (embed x) gs (b0 + 4)) := by
          rw [hcore_step x 5 (by omega)]; dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; simp only [Bool.false_eq_true, ite_false, hn1]; rfl
        have g6 : evalWList (embed x) gs (b0 + 6) = Mk.join (blockVal g x r1) (evalWList (embed x) gs (b0 + 5)) := by
          rw [hcore_step x 6 (by omega)]; dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; simp only [ite_true, hz1]; rfl
        have g7 : evalWList (embed x) gs (b0 + 7) = Mk.meet (evalWList (embed x) gs (b0 + 4)) (evalWList (embed x) gs (b0 + 6)) := by
          rw [hcore_step x 7 (by omega)]; rfl
        have g8 : evalWList (embed x) gs (b0 + 8) = Mk.meet (blockVal g x r0) (evalWList (embed x) gs (b0 + 7)) := by
          rw [hcore_step x 8 (by omega)]; dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; simp only [Bool.false_eq_true, ite_false, hz0]; rfl
        have g9 : evalWList (embed x) gs (b0 + 9) = Mk.meet (Mk.invP (blockVal g x r0)) (evalWList (embed x) gs (b0 + 7)) := by
          rw [hcore_step x 9 (by omega)]; dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; simp only [Bool.false_eq_true, ite_false, hn0]; rfl
        have g10 : evalWList (embed x) gs (b0 + 10) = Mk.join (evalWList (embed x) gs (b0 + 8)) (evalWList (embed x) gs (b0 + 9)) := by
          rw [hcore_step x 10 (by omega)]; rfl
        rw [g0, g1] at g2; rw [g2] at g3; rw [g3] at g4; rw [g4] at g5; rw [g5] at g6
        rw [g4, g6] at g7; rw [g7] at g8 g9; rw [g8, g9] at g10
        exact ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
      have hev_out : ∀ x : Word k n, evalDag (embed x) d = evalWList (embed x) gs (b0 + 10) := fun x => by
        dsimp only [d]; rw [eval_compileDag]; simp only [outRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
        have hsub : gs.length - 1 = b0 + 10 := by rw [hgs_len]; omega
        rw [hsub]
      -- Assemble all 5 required properties of C2!
      refine ⟨d, ?_, compileDag_isLeafP gs hwf hlp outRef hout rfl, ?_, ?_, ?_⟩
      · -- (1) Exactness of C2 (`IsExactGuardDag g d`):
        apply isExactGuardDag_of_cases
        · intro x hsc; rw [hev_out, (hev_core x).2.2.2.2.2.2.2.2.2.2]
          have ⟨hB, hcls, hnf, hdiff⟩ := (sameCell_iff_normVal g x).mp hsc
          have hbv : ∀ r : Fin g.blocks, blockVal g x r = embed x (g.repCoord r) := fun r => by
            unfold blockVal; cases hbl : g.blockList r with
            | nil => exact absurd hbl (g.blockList_ne_nil r)
            | cons j js =>
                apply meetList_eq_const (embed x (g.repCoord r))
                · exact hcls r j (by rw [hbl]; exact List.Mem.head _)
                · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
                  exact hcls r u (by rw [hbl]; exact List.Mem.tail _ hu)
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
                  simp only [hbv, hE, embed, hx0, hx1, embedAtom, Mk.invP]
                  rw [Mk.join_ne_atoms (.atom ob0.1 ob0.2) (.atom ob1.1 ob1.2) trivial trivial h01a,
                      Mk.join_ne_atoms (.atom ob0.1 ob0.2) (.atom ob1.1 (!ob1.2)) trivial trivial h01b,
                      Mk.meet_self, Mk.meet_top_right,
                      Mk.join_ne_atoms .neut (.atom ob0.1 (!ob0.2)) trivial trivial (fun h => nomatch h),
                      Mk.meet_top_right, Mk.join_ne_atoms (.atom ob1.1 ob1.2) (.atom ob1.1 (!ob1.2)) trivial trivial h11,
                      Mk.meet_self, Mk.meet_top_right, Mk.meet_top_right,
                      Mk.join_ne_atoms (.atom ob0.1 ob0.2) (.atom ob0.1 (!ob0.2)) trivial trivial h00]
        · intro x hdisj; rw [hev_out, (hev_core x).2.2.2.2.2.2.2.2.2.2]
          have hu : ∀ r : Fin g.blocks, embed x (g.repCoord r) = .neut := fun r => by
            simp [embed, hdisj _ (g.repCoord_inB_false r), embedAtom]
          have hbv : ∀ r : Fin g.blocks, blockVal g x r = .neut := fun r => by
            unfold blockVal; cases hbl : g.blockList r with
            | nil => exact absurd hbl (g.blockList_ne_nil r)
            | cons j js =>
                have hm : ∀ u ∈ g.blockList r, normVal g x u = .neut := fun u hu' =>
                  (normVal_eq_neut_iff g x u).mpr (hdisj u (g.inBlock_inB_false (List.mem_filter.mp hu').2))
                apply meetList_eq_const .neut
                · exact hm j (by rw [hbl]; exact List.Mem.head _)
                · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu', rfl⟩
                  exact hm u (by rw [hbl]; exact List.Mem.tail _ hu')
          have hE : neutVal x v0 vs = .neut ∨ neutVal x v0 vs = .bot := by
            rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
            · exact Or.inl ((eval_neutVal x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (hall w hw)))
            · exact Or.inr ((eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩)
          simp only [hbv, hu, Mk.invP]
          rcases hE with h | h <;> simp [h, Mk.join_self, Mk.meet_self, Mk.join_bot_left]
        · intro x hns hnd; rw [hev_out, (hev_core x).2.2.2.2.2.2.2.2.2.2]
          rcases classify_word_blocks g x hnd with ⟨r, hbot⟩ | ⟨hall_ok, hcases⟩
          · rcases hr_all r with rfl | rfl
            · simp [hbot, Mk.invP, Mk.meet_bot_left, Mk.join_self]
            · simp [hbot, Mk.invP, Mk.meet_bot_left, Mk.join_self, Mk.meet_bot_right]
          · have hbv : ∀ r : Fin g.blocks, blockVal g x r = embed x (g.repCoord r) := fun r => (hall_ok r).2
            have hE_cases : neutVal x v0 vs = .neut ∨ neutVal x v0 vs = .bot := by
              rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hxv⟩
              · exact Or.inl ((eval_neutVal x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (hall w hw)))
              · exact Or.inr ((eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩)
            simp only [hbv]
            rcases hcases with ⟨ra, rb, hne_ab, o', s0, s1, ha, hb'⟩ | ⟨hdiff, ⟨r_occ, hocc⟩, ⟨r_mis, hmis⟩ | hall_occ⟩
            · -- Non-fixed merge between `r0` and `r1`!
              have hpair : (ra = r0 ∧ rb = r1) ∨ (ra = r1 ∧ rb = r0) := by
                rcases hr_all ra with rfl | rfl <;> rcases hr_all rb with rfl | rfl
                · exact absurd rfl hne_ab
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩
                · exact absurd rfl hne_ab
              have h01_eq : ∃ s0' s1', x (g.repCoord r0) = some (o', s0') ∧ x (g.repCoord r1) = some (o', s1') := by
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨s0, s1, ha, hb'⟩
                · exact ⟨s1, s0, hb', ha⟩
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
            · -- Missing block (`r0` or `r1` is `none`, the other is `some`)!
              have hmiss : (x (g.repCoord r0) = none ∧ x (g.repCoord r1) ≠ none) ∨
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
            · -- All occupied, distinct orbits ⇒ `E = .bot`!
              cases h0v : x (g.repCoord r0) with
              | none => exact absurd h0v (hall_occ r0)
              | some ob0 =>
                  cases h1v : x (g.repCoord r1) with
                  | none => exact absurd h1v (hall_occ r1)
                  | some ob1 =>
                      have hne_o : ob0.1 ≠ ob1.1 := hdiff r0 r1 hne01 ob0.1 ob0.2 ob1.1 ob1.2 h0v h1v
                      have hE_bot : neutVal x v0 vs = .bot := by
                        rcases all_true_or_false (fun v : Fin n => (x v).isNone) (v0 :: vs) with halln | ⟨v, hvm, hvn⟩
                        · exfalso; apply hns
                          apply (sameCell_iff_normVal g x).mpr
                          refine ⟨fun v hv => Option.isNone_iff_eq_none.mp (halln v ((hnl_iff v).mp hv)),
                                  fun r => (hall_ok r).1,
                                  fun r => by cases hx : x (g.repCoord r) with | none => exact absurd hx (hall_occ r) | some _ => simp [embed, hx, embedAtom, Mk.isNonFixed],
                                  fun ra rb hne oa sa ob sb h1 h2 => ?_⟩
                          cases hxa : x (g.repCoord ra) with
                          | none => simp [embed, hxa, embedAtom] at h1
                          | some oba =>
                              cases hxb : x (g.repCoord rb) with
                              | none => simp [embed, hxb, embedAtom] at h2
                              | some obb =>
                                  simp [embed, hxa, hxb, embedAtom] at h1 h2
                                  exact hdiff ra rb hne oa sa ob sb (by rw [hxa]; exact congrArg some (Prod.ext h1.1 h1.2))
                                    (by rw [hxb]; exact congrArg some (Prod.ext h2.1 h2.2))
                        · exact (eval_neutVal x v0 vs).2 ⟨v, hvm, fun h => by simp [h] at hvn⟩
                      have h01a : Mk.atom ob0.1 ob0.2 ≠ .atom ob1.1 ob1.2 := by intro h; injection h with ho _; exact hne_o ho
                      have h01b : Mk.atom ob0.1 ob0.2 ≠ .atom ob1.1 (!ob1.2) := by intro h; injection h with ho _; exact hne_o ho
                      have h10 : Mk.atom ob1.1 (!ob1.2) ≠ .atom ob0.1 (!ob0.2) := by intro h; injection h with ho _; exact hne_o.symm ho
                      have h01c : Mk.atom ob0.1 (!ob0.2) ≠ .atom ob1.1 ob1.2 := by intro h; injection h with ho _; exact hne_o ho
                      simp only [hE_bot, embed, h0v, h1v, embedAtom, Mk.invP]
                      rw [Mk.join_ne_atoms (.atom ob0.1 ob0.2) (.atom ob1.1 ob1.2) trivial trivial h01a,
                          Mk.join_ne_atoms (.atom ob0.1 ob0.2) (.atom ob1.1 (!ob1.2)) trivial trivial h01b,
                          Mk.meet_self, Mk.meet_top_right, Mk.join_bot_left,
                          Mk.meet_ne_atoms (.atom ob1.1 (!ob1.2)) (.atom ob0.1 (!ob0.2)) trivial trivial h10, Mk.join_bot_right,
                          Mk.meet_ne_atoms (.atom ob0.1 (!ob0.2)) (.atom ob1.1 ob1.2) trivial trivial h01c,
                          Mk.meet_bot_right, Mk.meet_bot_right, Mk.join_self]
      · -- (2) `IsTargetPruned (embed g.rep) d` (`L04`)!
        have hbv0 : ∀ r : Fin g.blocks, blockVal g g.rep r = .atom (g.blockOrbit r) false := fun r => by
          have hsc : SameCell g.rep g.rep := (word_matches_unique_cell g.rep g).mp (cellOfRepresentative g)
          have ⟨_, hcls, _, _⟩ := (sameCell_iff_normVal g g.rep).mp hsc
          unfold blockVal; cases hbl : g.blockList r with
          | nil => exact absurd hbl (g.blockList_ne_nil r)
          | cons j js =>
              have hrep_eq : embed g.rep (g.repCoord r) = .atom (g.blockOrbit r) false := by
                simp [embed, g.repCoord_val r, embedAtom, Cell.blockOrbit]
              rw [← hrep_eq]
              apply meetList_eq_const (embed g.rep (g.repCoord r))
              · exact hcls r j (by rw [hbl]; exact List.Mem.head _)
              · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
                exact hcls r u (by rw [hbl]; exact List.Mem.tail _ hu)
        have hE0 : neutVal g.rep v0 vs = .neut := (eval_neutVal g.rep v0 vs).1 (fun v hv => g.embed_inB_true ((hnl_iff v).mpr hv))
        have hrep_at : ∀ r : Fin g.blocks, embed g.rep (g.repCoord r) = .atom (g.blockOrbit r) false := fun r => by
          simp [embed, g.repCoord_val r, embedAtom, Cell.blockOrbit]
        have ho_ne : g.blockOrbit r0 ≠ g.blockOrbit r1 := fun h =>
          hne01 (Fin.ext (by have := congrArg Fin.val h; dsimp [Cell.blockOrbit] at this; exact this))
        have hc_ev := hev_core g.rep
        dsimp only at hc_ev
        simp only [hbv0, hE0, hrep_at, Mk.invP] at hc_ev
        have h01a : Mk.atom (g.blockOrbit r0) false ≠ .atom (g.blockOrbit r1) false := fun h => ho_ne (by injection h)
        have h01b : Mk.atom (g.blockOrbit r0) false ≠ .atom (g.blockOrbit r1) true := fun h => ho_ne (by injection h)
        have h00 : Mk.atom (g.blockOrbit r0) false ≠ .atom (g.blockOrbit r0) true := fun h => by injection h with _ hs; cases hs
        have h11 : Mk.atom (g.blockOrbit r1) false ≠ .atom (g.blockOrbit r1) true := fun h => by injection h with _ hs; cases hs
        have hne_ne : (Mk.neut : Mk k) ≠ .atom (g.blockOrbit r0) true := fun h => nomatch h
        have hj01a := Mk.join_ne_atoms (.atom (g.blockOrbit r0) false) (.atom (g.blockOrbit r1) false) trivial trivial h01a
        have hj01b := Mk.join_ne_atoms (.atom (g.blockOrbit r0) false) (.atom (g.blockOrbit r1) true) trivial trivial h01b
        have hjne  := Mk.join_ne_atoms .neut (.atom (g.blockOrbit r0) true) trivial trivial hne_ne
        have hj11  := Mk.join_ne_atoms (.atom (g.blockOrbit r1) false) (.atom (g.blockOrbit r1) true) trivial trivial h11
        have hj00  := Mk.join_ne_atoms (.atom (g.blockOrbit r0) false) (.atom (g.blockOrbit r0) true) trivial trivial h00
        simp only [hj01a] at hc_ev
        -- `pushMeetW_pruned_info` for each of the 5 preprocessing stages!
        have hlit_ev : ∀ (neg : Bool) (r : Fin g.blocks),
            evalWRef (embed g.rep) [] (blockLitRefs g neg r).1 = .atom (g.blockOrbit r) neg ∧
            ∀ u ∈ (blockLitRefs g neg r).2, evalWRef (embed g.rep) [] u = .atom (g.blockOrbit r) neg := by
          intro neg r
          have hsc : SameCell g.rep g.rep := (word_matches_unique_cell g.rep g).mp (cellOfRepresentative g)
          have ⟨_, hcls, _, _⟩ := (sameCell_iff_normVal g g.rep).mp hsc
          unfold blockLitRefs
          cases hbl : g.blockList r with
          | nil => exact absurd hbl (g.blockList_ne_nil r)
          | cons j js =>
              have hnorm : ∀ v ∈ j :: js, Mk.invPBool (xor neg (g.coordSign v)) (embed g.rep v) = .atom (g.blockOrbit r) neg := fun v hv => by
                have hc := hcls r v (by rw [hbl]; exact hv)
                have h1 : Mk.invPBool (xor neg (g.coordSign v)) (embed g.rep v) = Mk.invPBool neg (normVal g g.rep v) := by
                  simp [normVal, Mk.invPBool_invPBool]
                rw [h1, hc, hrep_at r]; cases neg <;> rfl
              exact ⟨hnorm j (List.Mem.head _), fun u hu => by rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩; exact hnorm v (List.Mem.tail _ hv)⟩
        have hinfoZ0 := pushMeetW_pruned_info (embed g.rep) (.atom (g.blockOrbit r0) false)
          (blockLitRefs g false r0).2 [] (blockLitRefs g false r0).1 wfWList_nil
          (by unfold blockLitRefs; cases g.blockList r0 <;> trivial)
          (fun r hr => by unfold blockLitRefs at hr; cases hbl : g.blockList r0 with | nil => rw [hbl] at hr; cases hr | cons _ _ => rw [hbl] at hr; rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; trivial)
          (hlit_ev false r0).1 (hlit_ev false r0).2
        have hinfoN0 := pushMeetW_pruned_info (embed g.rep) (.atom (g.blockOrbit r0) true)
          (blockLitRefs g true r0).2 pZ0.1 (blockLitRefs g true r0).1 hwfZ0
          (by unfold blockLitRefs; cases g.blockList r0 <;> trivial)
          (fun r hr => by unfold blockLitRefs at hr; cases hbl : g.blockList r0 with | nil => rw [hbl] at hr; cases hr | cons _ _ => rw [hbl] at hr; rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; trivial)
          (by rw [show pZ0.1 = [] ++ sZ0 from hsZ0, evalWRef_append_left _ [] sZ0 (by unfold blockLitRefs; cases g.blockList r0 <;> trivial)]; exact (hlit_ev true r0).1)
          (fun u hu => by
            have huw : u.wf 0 := by unfold blockLitRefs at hu; cases hbl : g.blockList r0 with | nil => rw [hbl] at hu; cases hu | cons _ _ => rw [hbl] at hu; rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; trivial
            rw [show pZ0.1 = [] ++ sZ0 from hsZ0, evalWRef_append_left _ [] sZ0 huw]; exact (hlit_ev true r0).2 u hu)
        have hinfoZ1 := pushMeetW_pruned_info (embed g.rep) (.atom (g.blockOrbit r1) false)
          (blockLitRefs g false r1).2 pN0.1 (blockLitRefs g false r1).1 hwfN0
          (by unfold blockLitRefs; cases g.blockList r1 <;> trivial)
          (fun r hr => by unfold blockLitRefs at hr; cases hbl : g.blockList r1 with | nil => rw [hbl] at hr; cases hr | cons _ _ => rw [hbl] at hr; rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; trivial)
          (by rw [show pN0.1 = [] ++ (sZ0 ++ sN0) from by rw [hsN0, hsZ0, List.append_assoc], evalWRef_append_left _ [] _ (by unfold blockLitRefs; cases g.blockList r1 <;> trivial)]; exact (hlit_ev false r1).1)
          (fun u hu => by
            have huw : u.wf 0 := by unfold blockLitRefs at hu; cases hbl : g.blockList r1 with | nil => rw [hbl] at hu; cases hu | cons _ _ => rw [hbl] at hu; rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; trivial
            rw [show pN0.1 = [] ++ (sZ0 ++ sN0) from by rw [hsN0, hsZ0, List.append_assoc], evalWRef_append_left _ [] _ huw]; exact (hlit_ev false r1).2 u hu)
        have hinfoN1 := pushMeetW_pruned_info (embed g.rep) (.atom (g.blockOrbit r1) true)
          (blockLitRefs g true r1).2 pZ1.1 (blockLitRefs g true r1).1 hwfZ1
          (by unfold blockLitRefs; cases g.blockList r1 <;> trivial)
          (fun r hr => by unfold blockLitRefs at hr; cases hbl : g.blockList r1 with | nil => rw [hbl] at hr; cases hr | cons _ _ => rw [hbl] at hr; rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; trivial)
          (by rw [show pZ1.1 = [] ++ (sZ0 ++ sN0 ++ sZ1) from by rw [hsZ1, hsN0, hsZ0]; simp [List.append_assoc], evalWRef_append_left _ [] _ (by unfold blockLitRefs; cases g.blockList r1 <;> trivial)]; exact (hlit_ev true r1).1)
          (fun u hu => by
            have huw : u.wf 0 := by unfold blockLitRefs at hu; cases hbl : g.blockList r1 with | nil => rw [hbl] at hu; cases hu | cons _ _ => rw [hbl] at hu; rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; trivial
            rw [show pZ1.1 = [] ++ (sZ0 ++ sN0 ++ sZ1) from by rw [hsZ1, hsN0, hsZ0]; simp [List.append_assoc], evalWRef_append_left _ [] _ huw]; exact (hlit_ev true r1).2 u hu)
        have hinfoE := pushMeetW_pruned_info (embed g.rep) .neut
          ((.inl v0, false) :: vs.map (fun v => (.inl v, false))) pN1.1 (.inl v0, true) hwfN1 trivial
          (fun r hr => by cases hr with | head => trivial | tail _ hm => rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; trivial)
          (by simp [evalWRef, embed, g.embed_inB_true ((hnl_iff v0).mpr (List.Mem.head _)), embedAtom, Mk.invPBool, Mk.invP])
          (fun u hu => by
            cases hu with
            | head => simp [evalWRef, embed, g.embed_inB_true ((hnl_iff v0).mpr (List.Mem.head _)), embedAtom, Mk.invPBool]
            | tail _ hm =>
                rcases List.mem_map.mp hm with ⟨v, hv, rfl⟩
                simp [evalWRef, embed, g.embed_inB_true ((hnl_iff v).mpr (List.Mem.tail _ hv)), embedAtom, Mk.invPBool])
        have hpre_gate : ∀ i (hi : i < b0), (pE.1[i]'hi).isJoin = false ∧ evalWList (embed g.rep) pE.1 i ≠ .bot := by
          intro i hi
          by_cases h1 : i < pZ0.1.length
          · have h := hinfoZ0.1 i h1 (Nat.zero_le _)
            have heq : pE.1 = pZ0.1 ++ (sN0 ++ sZ1 ++ sN1 ++ sE) := by rw [hsE, hsN1, hsZ1, hsN0]; simp [List.append_assoc]
            have hget : pE.1[i]'hi = pZ0.1[i]'h1 := by
              have h' : (pZ0.1 ++ (sN0 ++ sZ1 ++ sN1 ++ sE))[i]'(by rw [← heq]; exact hi) = pZ0.1[i]'h1 := List.getElem_append_left h1
              simpa [heq] using h'
            have hev : evalWList (embed g.rep) pE.1 i = evalWList (embed g.rep) pZ0.1 i := by simpa [heq] using evalWList_append_left (embed g.rep) pZ0.1 _ i h1
            rw [hget, hev, h.2]; exact ⟨h.1, fun hc => nomatch hc⟩
          · by_cases h2 : i < pN0.1.length
            · have h := hinfoN0.1 i h2 (by omega)
              have heq : pE.1 = pN0.1 ++ (sZ1 ++ sN1 ++ sE) := by rw [hsE, hsN1, hsZ1]; simp [List.append_assoc]
              have hget : pE.1[i]'hi = pN0.1[i]'h2 := by
                have h' : (pN0.1 ++ (sZ1 ++ sN1 ++ sE))[i]'(by rw [← heq]; exact hi) = pN0.1[i]'h2 := List.getElem_append_left h2
                simpa [heq] using h'
              have hev : evalWList (embed g.rep) pE.1 i = evalWList (embed g.rep) pN0.1 i := by simpa [heq] using evalWList_append_left (embed g.rep) pN0.1 _ i h2
              rw [hget, hev, h.2]; exact ⟨h.1, fun hc => nomatch hc⟩
            · by_cases h3 : i < pZ1.1.length
              · have h := hinfoZ1.1 i h3 (by omega)
                have heq : pE.1 = pZ1.1 ++ (sN1 ++ sE) := by rw [hsE, hsN1, List.append_assoc]
                have hget : pE.1[i]'hi = pZ1.1[i]'h3 := by
                  have h' : (pZ1.1 ++ (sN1 ++ sE))[i]'(by rw [← heq]; exact hi) = pZ1.1[i]'h3 := List.getElem_append_left h3
                  simpa [heq] using h'
                have hev : evalWList (embed g.rep) pE.1 i = evalWList (embed g.rep) pZ1.1 i := by simpa [heq] using evalWList_append_left (embed g.rep) pZ1.1 _ i h3
                rw [hget, hev, h.2]; exact ⟨h.1, fun hc => nomatch hc⟩
              · by_cases h4 : i < pN1.1.length
                · have h := hinfoN1.1 i h4 (by omega)
                  have heq : pE.1 = pN1.1 ++ sE := hsE
                  have hget : pE.1[i]'hi = pN1.1[i]'h4 := by
                    have h' : (pN1.1 ++ sE)[i]'(by rw [← heq]; exact hi) = pN1.1[i]'h4 := List.getElem_append_left h4
                    simpa [heq] using h'
                  have hev : evalWList (embed g.rep) pE.1 i = evalWList (embed g.rep) pN1.1 i := by simpa [heq] using evalWList_append_left (embed g.rep) pN1.1 _ i h4
                  rw [hget, hev, h.2]; exact ⟨h.1, fun hc => nomatch hc⟩
                · have h := hinfoE.1 i hi (by omega)
                  dsimp only [pE, pushNeutGuard] at h ⊢
                  rw [h.2]; exact ⟨h.1, fun hc => nomatch hc⟩
        apply isTargetPruned_compileDag (embed g.rep) gs hwf (by rw [hgs_len]; omega)
        · have hsub : gs.length - 1 = b0 + 10 := by rw [hgs_len]; omega
          rw [hsub]; exact hc_ev.2.2.2.2.2.2.2.2.2.2
        · intro i hi
          by_cases hlt : i < b0
          · rw [hgs_eq, evalWList_append_left _ pE.1 tail i hlt]; exact (hpre_gate i hlt).2
          · have hcases : i = b0 + 0 ∨ i = b0 + 1 ∨ i = b0 + 2 ∨ i = b0 + 3 ∨ i = b0 + 4 ∨ i = b0 + 5 ∨
                i = b0 + 6 ∨ i = b0 + 7 ∨ i = b0 + 8 ∨ i = b0 + 9 ∨ i = b0 + 10 := by rw [hgs_len] at hi; omega
            rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hc_ev.1]; intro h; cases h
            · rw [hc_ev.2.1]; intro h; cases h
            · rw [hc_ev.2.2.1]; intro h; cases h
            · rw [hc_ev.2.2.2.1]; intro h; cases h
            · rw [hc_ev.2.2.2.2.1]; intro h; cases h
            · rw [hc_ev.2.2.2.2.2.1]; intro h; cases h
            · rw [hc_ev.2.2.2.2.2.2.1]; intro h; cases h
            · rw [hc_ev.2.2.2.2.2.2.2.1]; intro h; cases h
            · rw [hc_ev.2.2.2.2.2.2.2.2.1]; intro h; cases h
            · rw [hc_ev.2.2.2.2.2.2.2.2.2.1]; intro h; cases h
            · rw [hc_ev.2.2.2.2.2.2.2.2.2.2]; intro h; cases h
        · intro i hi hji
          by_cases hlt : i < b0
          · have hget : gs[i]'hi = pE.1[i]'hlt := by
              have h' : (pE.1 ++ tail)[i]'(by rw [← hgs_eq]; exact hi) = pE.1[i]'hlt := List.getElem_append_left hlt
              simpa [hgs_eq] using h'
            rw [hget, (hpre_gate i hlt).1] at hji; cases hji
          · have hcases : i = b0 + 0 ∨ i = b0 + 1 ∨ i = b0 + 2 ∨ i = b0 + 3 ∨ i = b0 + 4 ∨ i = b0 + 5 ∨
                i = b0 + 6 ∨ i = b0 + 7 ∨ i = b0 + 8 ∨ i = b0 + 9 ∨ i = b0 + 10 := by rw [hgs_len] at hi; omega
            have hget_c : ∀ k (hk : k < 11), gs[b0 + k]'(by rw [hgs_len]; omega) = tail[k]'hk := fun k hk => by
              have hsub : b0 + k - pE.1.length = k := by dsimp [b0]; omega
              have h1 : (pE.1 ++ tail)[b0 + k]'(by rw [← hgs_eq, hgs_len]; omega) = tail[b0 + k - pE.1.length]'(by rw [hsub]; exact hk) := List.getElem_append_right (by dsimp [b0]; omega)
              have h2 : tail[b0 + k - pE.1.length]'(by rw [hsub]; exact hk) = tail[k]'hk := by congr 1
              have h1' : gs[b0 + k]'(by rw [hgs_len]; omega) = tail[b0 + k - pE.1.length]'(by rw [hsub]; exact hk) := by simpa [hgs_eq] using h1
              exact h1'.trans h2
            have ⟨hz0, hn0, hz1, hn1, hev⟩ := hev_pre g.rep
            simp only [hbv0, hE0, Mk.invP] at hz0 hn0 hz1 hn1 hev
            rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hget_c 0 (by omega)]; simp only [tail, List.getElem_cons_zero, evalWRef, Mk.invPBool, u0, u1, hrep_at]; exact ⟨trivial, trivial, h01a⟩
            · rw [hget_c 1 (by omega)]; simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, evalWRef, Mk.invPBool, u0, pu1, hrep_at, Mk.invP]; exact ⟨trivial, trivial, h01b⟩
            · rw [hget_c 2 (by omega)] at hji; cases hji
            · rw [hget_c 3 (by omega)] at hji; cases hji
            · rw [hget_c 4 (by omega)]; dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; rw [hev]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hc_ev.2.2.2.1]; exact ⟨trivial, trivial, hne_ne⟩
            · rw [hget_c 5 (by omega)] at hji; cases hji
            · rw [hget_c 6 (by omega)]; dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; rw [hz1]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hc_ev.2.2.2.2.2.1]; exact ⟨trivial, trivial, h11⟩
            · rw [hget_c 7 (by omega)] at hji; cases hji
            · rw [hget_c 8 (by omega)] at hji; cases hji
            · rw [hget_c 9 (by omega)] at hji; cases hji
            · rw [hget_c 10 (by omega)]; dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hc_ev.2.2.2.2.2.2.2.2.1, hc_ev.2.2.2.2.2.2.2.2.2.1]; exact ⟨trivial, trivial, h00⟩
        · intro i hi
          have hget_c : ∀ k (hk : k < 11), gs[b0 + k]'(by rw [hgs_len]; omega) = tail[k]'hk := fun k hk => by
            have hsub : b0 + k - pE.1.length = k := by dsimp [b0]; omega
            have h1 : (pE.1 ++ tail)[b0 + k]'(by rw [← hgs_eq, hgs_len]; omega) = tail[b0 + k - pE.1.length]'(by rw [hsub]; exact hk) := List.getElem_append_right (by dsimp [b0]; omega)
            have h2 : tail[b0 + k - pE.1.length]'(by rw [hsub]; exact hk) = tail[k]'hk := by congr 1
            have h1' : gs[b0 + k]'(by rw [hgs_len]; omega) = tail[b0 + k - pE.1.length]'(by rw [hsub]; exact hk) := by simpa [hgs_eq] using h1
            exact h1'.trans h2
          have hget_pre : ∀ (j : Nat) (hj : j < b0), gs[j]'(by rw [hgs_len]; omega) = pE.1[j]'hj := fun j hj => by
            have h' : (pE.1 ++ tail)[j]'(by rw [← hgs_eq, hgs_len]; omega) = pE.1[j]'hj := List.getElem_append_left hj
            simpa [hgs_eq] using h'
          by_cases h1 : i < pZ0.1.length
          · by_cases h1last : i + 1 < pZ0.1.length
            · refine ⟨i + 1, by rw [hgs_len]; omega, Or.inl ?_⟩
              have heq : pE.1 = pZ0.1 ++ (sN0 ++ sZ1 ++ sN1 ++ sE) := by rw [hsE, hsN1, hsZ1, hsN0]; simp [List.append_assoc]
              rw [hget_pre (i + 1) (by omega)]
              have hget : pE.1[i + 1]'(by omega) = pZ0.1[i + 1]'h1last := by
                have h' : (pZ0.1 ++ (sN0 ++ sZ1 ++ sN1 ++ sE))[i + 1]'(by rw [← heq]; omega) = pZ0.1[i + 1]'h1last := List.getElem_append_left h1last
                simpa [heq] using h'
              rw [hget]; exact hinfoZ0.2.1 i h1last (Nat.zero_le _)
            · have hi_eq : i = pZ0.1.length - 1 := by omega
              have htl_pos : 0 < (blockLitRefs g false r0).2.length := by
                have hlen : pZ0.1.length = (blockLitRefs g false r0).2.length := by
                  have h' := (pushMeetW_spec (blockLitRefs g false r0).2 [] (blockLitRefs g false r0).1 wfWList_nil (by unfold blockLitRefs; cases g.blockList r0 <;> trivial) (fun r hr => by unfold blockLitRefs at hr; cases hbl : g.blockList r0 with | nil => rw [hbl] at hr; cases hr | cons _ _ => rw [hbl] at hr; rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; trivial)).1
                  obtain ⟨s, hs, hsl⟩ := h'; rw [show pZ0.1 = [] ++ s from hs]; simp [hsl]
                omega
              have hp2 := hinfoZ0.2.2.1 htl_pos
              refine ⟨b0 + 8, by rw [hgs_len]; omega, Or.inl ?_⟩
              rw [hget_c 8 (by omega)]; dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; rw [hp2, hi_eq]
          · by_cases h2 : i < pN0.1.length
            · by_cases h2last : i + 1 < pN0.1.length
              · refine ⟨i + 1, by rw [hgs_len]; omega, Or.inl ?_⟩
                have heq : pE.1 = pN0.1 ++ (sZ1 ++ sN1 ++ sE) := by rw [hsE, hsN1, hsZ1]; simp [List.append_assoc]
                rw [hget_pre (i + 1) (by omega)]
                have hget : pE.1[i + 1]'(by omega) = pN0.1[i + 1]'h2last := by
                  have h' : (pN0.1 ++ (sZ1 ++ sN1 ++ sE))[i + 1]'(by rw [← heq]; omega) = pN0.1[i + 1]'h2last := List.getElem_append_left h2last
                  simpa [heq] using h'
                rw [hget]; exact hinfoN0.2.1 i h2last (by omega)
              · have hi_eq : i = pN0.1.length - 1 := by omega
                have htl_pos : 0 < (blockLitRefs g true r0).2.length := by
                  have : pN0.1.length = pZ0.1.length + (blockLitRefs g true r0).2.length := by
                    obtain ⟨s, hs, hsl⟩ := (pushMeetW_spec (blockLitRefs g true r0).2 pZ0.1 (blockLitRefs g true r0).1 hwfZ0 (by unfold blockLitRefs; cases g.blockList r0 <;> trivial) (fun r hr => by unfold blockLitRefs at hr; cases hbl : g.blockList r0 with | nil => rw [hbl] at hr; cases hr | cons _ _ => rw [hbl] at hr; rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; trivial)).1
                    rw [show pN0.1 = pZ0.1 ++ s from hs, List.length_append, hsl]
                  omega
                have hp2 := hinfoN0.2.2.1 htl_pos
                refine ⟨b0 + 3, by rw [hgs_len]; omega, Or.inl ?_⟩
                rw [hget_c 3 (by omega)]; dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; rw [hp2, hi_eq]
            · by_cases h3 : i < pZ1.1.length
              · by_cases h3last : i + 1 < pZ1.1.length
                · refine ⟨i + 1, by rw [hgs_len]; omega, Or.inl ?_⟩
                  have heq : pE.1 = pZ1.1 ++ (sN1 ++ sE) := by rw [hsE, hsN1, List.append_assoc]
                  rw [hget_pre (i + 1) (by omega)]
                  have hget : pE.1[i + 1]'(by omega) = pZ1.1[i + 1]'h3last := by
                    have h' : (pZ1.1 ++ (sN1 ++ sE))[i + 1]'(by rw [← heq]; omega) = pZ1.1[i + 1]'h3last := List.getElem_append_left h3last
                    simpa [heq] using h'
                  rw [hget]; exact hinfoZ1.2.1 i h3last (by omega)
                · have hi_eq : i = pZ1.1.length - 1 := by omega
                  have htl_pos : 0 < (blockLitRefs g false r1).2.length := by
                    have : pZ1.1.length = pN0.1.length + (blockLitRefs g false r1).2.length := by
                      obtain ⟨s, hs, hsl⟩ := (pushMeetW_spec (blockLitRefs g false r1).2 pN0.1 (blockLitRefs g false r1).1 hwfN0 (by unfold blockLitRefs; cases g.blockList r1 <;> trivial) (fun r hr => by unfold blockLitRefs at hr; cases hbl : g.blockList r1 with | nil => rw [hbl] at hr; cases hr | cons _ _ => rw [hbl] at hr; rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; trivial)).1
                      rw [show pZ1.1 = pN0.1 ++ s from hs, List.length_append, hsl]
                    omega
                  have hp2 := hinfoZ1.2.2.1 htl_pos
                  refine ⟨b0 + 6, by rw [hgs_len]; omega, Or.inl ?_⟩
                  rw [hget_c 6 (by omega)]; dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; rw [hp2, hi_eq]
              · by_cases h4 : i < pN1.1.length
                · by_cases h4last : i + 1 < pN1.1.length
                  · refine ⟨i + 1, by rw [hgs_len]; omega, Or.inl ?_⟩
                    rw [hget_pre (i + 1) (by omega)]
                    have hget : pE.1[i + 1]'(by omega) = pN1.1[i + 1]'h4last := by
                      have heq : pE.1 = pN1.1 ++ sE := hsE
                      have h' : (pN1.1 ++ sE)[i + 1]'(by rw [← heq]; omega) = pN1.1[i + 1]'h4last := List.getElem_append_left h4last
                      simpa [heq] using h'
                    rw [hget]; exact hinfoN1.2.1 i h4last (by omega)
                  · have hi_eq : i = pN1.1.length - 1 := by omega
                    have htl_pos : 0 < (blockLitRefs g true r1).2.length := by
                      have : pN1.1.length = pZ1.1.length + (blockLitRefs g true r1).2.length := by
                        obtain ⟨s, hs, hsl⟩ := (pushMeetW_spec (blockLitRefs g true r1).2 pZ1.1 (blockLitRefs g true r1).1 hwfZ1 (by unfold blockLitRefs; cases g.blockList r1 <;> trivial) (fun r hr => by unfold blockLitRefs at hr; cases hbl : g.blockList r1 with | nil => rw [hbl] at hr; cases hr | cons _ _ => rw [hbl] at hr; rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; trivial)).1
                        rw [show pN1.1 = pZ1.1 ++ s from hs, List.length_append, hsl]
                      omega
                    have hp2 := hinfoN1.2.2.1 htl_pos
                    refine ⟨b0 + 5, by rw [hgs_len]; omega, Or.inl ?_⟩
                    rw [hget_c 5 (by omega)]; dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]; rw [hp2, hi_eq]
                · by_cases h5 : i < b0
                  · by_cases h5last : i + 1 < b0
                    · refine ⟨i + 1, by rw [hgs_len]; omega, Or.inl ?_⟩
                      rw [hget_pre (i + 1) h5last]; exact hinfoE.2.1 i h5last (by dsimp [b0] at h5; omega)
                    · have hi_eq : i = b0 - 1 := by omega
                      have hp2 := hinfoE.2.2.1 (by simp)
                      refine ⟨b0 + 4, by rw [hgs_len]; omega, Or.inl ?_⟩
                      rw [hget_c 4 (by omega)]; dsimp only [tail, List.getElem_cons_succ, List.getElem_cons_zero]
                      have hp2' : pE.2 = (.inr (b0 - 1), false) := hp2
                      rw [hp2', hi_eq]
                  · have hcases : i = b0 + 0 ∨ i = b0 + 1 ∨ i = b0 + 2 ∨ i = b0 + 3 ∨ i = b0 + 4 ∨ i = b0 + 5 ∨
                        i = b0 + 6 ∨ i = b0 + 7 ∨ i = b0 + 8 ∨ i = b0 + 9 := by rw [hgs_len] at hi; omega
                    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨b0 + 2, by rw [hgs_len]; omega, Or.inl (by rw [hget_c 2 (by omega)]; rfl)⟩
                    · exact ⟨b0 + 2, by rw [hgs_len]; omega, Or.inr (by rw [hget_c 2 (by omega)]; rfl)⟩
                    · exact ⟨b0 + 3, by rw [hgs_len]; omega, Or.inr (by rw [hget_c 3 (by omega)]; rfl)⟩
                    · exact ⟨b0 + 4, by rw [hgs_len]; omega, Or.inr (by rw [hget_c 4 (by omega)]; rfl)⟩
                    · exact ⟨b0 + 5, by rw [hgs_len]; omega, Or.inr (by rw [hget_c 5 (by omega)]; rfl)⟩
                    · exact ⟨b0 + 6, by rw [hgs_len]; omega, Or.inr (by rw [hget_c 6 (by omega)]; rfl)⟩
                    · exact ⟨b0 + 7, by rw [hgs_len]; omega, Or.inr (by rw [hget_c 7 (by omega)]; rfl)⟩
                    · exact ⟨b0 + 8, by rw [hgs_len]; omega, Or.inr (by rw [hget_c 8 (by omega)]; rfl)⟩
                    · exact ⟨b0 + 10, by rw [hgs_len]; omega, Or.inl (by rw [hget_c 10 (by omega)]; rfl)⟩
                    · exact ⟨b0 + 10, by rw [hgs_len]; omega, Or.inr (by rw [hget_c 10 (by omega)]; rfl)⟩
      · -- (3) Exact size `2m + h + 7`:
        show gs.length = _
        rw [hgs_len]
        have hlE : b0 = pN1.1.length + (vs.length + 1) := by dsimp [b0]; rw [show pE.1 = pN1.1 ++ sE from hsE, List.length_append, hsEl]
        have hlN1 : pN1.1.length = pZ1.1.length + (g.blockSize r1 - 1) := by rw [show pN1.1 = pZ1.1 ++ sN1 from hsN1, List.length_append, hsN1l]
        have hlZ1 : pZ1.1.length = pN0.1.length + (g.blockSize r1 - 1) := by rw [show pZ1.1 = pN0.1 ++ sZ1 from hsZ1, List.length_append, hsZ1l]
        have hlN0 : pN0.1.length = pZ0.1.length + (g.blockSize r0 - 1) := by rw [show pN0.1 = pZ0.1 ++ sN0 from hsN0, List.length_append, hsN0l]
        have hlZ0 : pZ0.1.length = g.blockSize r0 - 1 := by rw [show pZ0.1 = [] ++ sZ0 from hsZ0, List.nil_append, hsZ0l]
        omega
      · -- (4) Both signed cross buckets have multiplicity `1`:
        intro ra rb hlt flip
        have hra : ra = r0 := Fin.ext (by have := rb.isLt; dsimp [r0]; omega)
        have hrb : rb = r1 := Fin.ext (by have := rb.isLt; dsimp [r1]; omega)
        subst hra; subst hrb
        rw [crossDag_compileDag_eq g gs hwf outRef hout r0 r1 flip]
        rw [countCrossWRange_split g gs r0 r1 flip (Nat.zero_le b0) (by rw [hgs_len]; omega)]
        have hpre0 : countCrossWRange g gs r0 r1 flip 0 b0 = 0 := by
          apply countCrossWRange_zero_of_no_joins
          intro j hjlen hj0 hjb
          have hget : gs[j]'hjlen = pE.1[j]'hjb := by
            have h' : (pE.1 ++ tail)[j]'(by rw [← hgs_eq]; exact hjlen) = pE.1[j]'hjb := List.getElem_append_left hjb
            simpa [hgs_eq] using h'
          rw [hget]
          by_cases h1 : j < pZ0.1.length
          · have heq : pE.1 = pZ0.1 ++ (sN0 ++ sZ1 ++ sN1 ++ sE) := by rw [hsE, hsN1, hsZ1, hsN0]; simp [List.append_assoc]
            have hget' : pE.1[j]'hjb = pZ0.1[j]'h1 := by
              have h' : (pZ0.1 ++ (sN0 ++ sZ1 ++ sN1 ++ sE))[j]'(by rw [← heq]; exact hjb) = pZ0.1[j]'h1 := List.getElem_append_left h1
              simpa [heq] using h'
            rw [hget']
            have h := pushMeetW_pruned_info (fun _ => (Mk.bot : Mk k)) (.bot : Mk k) (blockLitRefs g false r0).2 [] (blockLitRefs g false r0).1 wfWList_nil (by unfold blockLitRefs; cases g.blockList r0 <;> trivial) (fun r hr => by unfold blockLitRefs at hr; cases hbl : g.blockList r0 with | nil => rw [hbl] at hr; cases hr | cons _ _ => rw [hbl] at hr; rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; trivial) (by unfold blockLitRefs; cases g.blockList r0 <;> simp [evalWRef, Mk.invPBool, Mk.invP]) (fun u hu => by unfold blockLitRefs at hu; cases hbl : g.blockList r0 with | nil => rw [hbl] at hu; cases hu | cons _ _ => rw [hbl] at hu; rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; simp [evalWRef, Mk.invPBool, Mk.invP])
            exact (h.1 j h1 (Nat.zero_le _)).1
          · by_cases h2 : j < pN0.1.length
            · have heq : pE.1 = pN0.1 ++ (sZ1 ++ sN1 ++ sE) := by rw [hsE, hsN1, hsZ1]; simp [List.append_assoc]
              have hget' : pE.1[j]'hjb = pN0.1[j]'h2 := by
                have h' : (pN0.1 ++ (sZ1 ++ sN1 ++ sE))[j]'(by rw [← heq]; exact hjb) = pN0.1[j]'h2 := List.getElem_append_left h2
                simpa [heq] using h'
              rw [hget']
              have h := (pushMeetW_pruned_info (fun _ => (Mk.bot : Mk k)) (.bot : Mk k) (blockLitRefs g true r0).2 pZ0.1 (blockLitRefs g true r0).1 hwfZ0 (by unfold blockLitRefs; cases g.blockList r0 <;> trivial) (fun r hr => by unfold blockLitRefs at hr; cases hbl : g.blockList r0 with | nil => rw [hbl] at hr; cases hr | cons _ _ => rw [hbl] at hr; rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; trivial) (by unfold blockLitRefs; cases g.blockList r0 <;> simp [evalWRef, Mk.invPBool, Mk.invP]) (fun u hu => by unfold blockLitRefs at hu; cases hbl : g.blockList r0 with | nil => rw [hbl] at hu; cases hu | cons _ _ => rw [hbl] at hu; rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; simp [evalWRef, Mk.invPBool, Mk.invP])).1 j h2 (by omega)
              exact h.1
            · by_cases h3 : j < pZ1.1.length
              · have heq : pE.1 = pZ1.1 ++ (sN1 ++ sE) := by rw [hsE, hsN1, List.append_assoc]
                have hget' : pE.1[j]'hjb = pZ1.1[j]'h3 := by
                  have h' : (pZ1.1 ++ (sN1 ++ sE))[j]'(by rw [← heq]; exact hjb) = pZ1.1[j]'h3 := List.getElem_append_left h3
                  simpa [heq] using h'
                rw [hget']
                have h := (pushMeetW_pruned_info (fun _ => (Mk.bot : Mk k)) (.bot : Mk k) (blockLitRefs g false r1).2 pN0.1 (blockLitRefs g false r1).1 hwfN0 (by unfold blockLitRefs; cases g.blockList r1 <;> trivial) (fun r hr => by unfold blockLitRefs at hr; cases hbl : g.blockList r1 with | nil => rw [hbl] at hr; cases hr | cons _ _ => rw [hbl] at hr; rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; trivial) (by unfold blockLitRefs; cases g.blockList r1 <;> simp [evalWRef, Mk.invPBool, Mk.invP]) (fun u hu => by unfold blockLitRefs at hu; cases hbl : g.blockList r1 with | nil => rw [hbl] at hu; cases hu | cons _ _ => rw [hbl] at hu; rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; simp [evalWRef, Mk.invPBool, Mk.invP])).1 j h3 (by omega)
                exact h.1
              · by_cases h4 : j < pN1.1.length
                · have hget' : pE.1[j]'hjb = pN1.1[j]'h4 := by
                    have heq : pE.1 = pN1.1 ++ sE := hsE
                    have h' : (pN1.1 ++ sE)[j]'(by rw [← heq]; exact hjb) = pN1.1[j]'h4 := List.getElem_append_left h4
                    simpa [heq] using h'
                  rw [hget']
                  have h := (pushMeetW_pruned_info (fun _ => (Mk.bot : Mk k)) (.bot : Mk k) (blockLitRefs g true r1).2 pZ1.1 (blockLitRefs g true r1).1 hwfZ1 (by unfold blockLitRefs; cases g.blockList r1 <;> trivial) (fun r hr => by unfold blockLitRefs at hr; cases hbl : g.blockList r1 with | nil => rw [hbl] at hr; cases hr | cons _ _ => rw [hbl] at hr; rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; trivial) (by unfold blockLitRefs; cases g.blockList r1 <;> simp [evalWRef, Mk.invPBool, Mk.invP]) (fun u hu => by unfold blockLitRefs at hu; cases hbl : g.blockList r1 with | nil => rw [hbl] at hu; cases hu | cons _ _ => rw [hbl] at hu; rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; simp [evalWRef, Mk.invPBool, Mk.invP])).1 j h4 (by omega)
                  exact h.1
                · have h := (pushMeetW_pruned_info (fun _ => (Mk.bot : Mk k)) (.bot : Mk k) ((.inl v0, false) :: vs.map (fun v => (.inl v, false))) pN1.1 (.inl v0, true) hwfN1 trivial (fun r hr => by cases hr with | head => trivial | tail _ hm => rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; trivial) (by simp [evalWRef, Mk.invPBool, Mk.invP]) (fun u hu => by cases hu with | head => simp [evalWRef, Mk.invPBool] | tail _ hm => rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; simp [evalWRef, Mk.invPBool])).1 j hjb (by omega)
                  exact h.1
        rw [hpre0, Nat.zero_add, hgs_len]
        -- Expand the 11 core gates one by one via `countCrossWRange_split` + `countCrossWRange_single`!
        have hstep1 : ∀ t (ht : t < 11),
            countCrossWRange g gs r0 r1 flip (b0 + t) (b0 + (t + 1)) =
              if (tail[t]'ht).isJoin && isDCrossPair r0.val r1.val flip
                (evalWRef (embed g.rep) gs (tail[t]'ht).l)
                (evalWRef (embed g.rep) gs (tail[t]'ht).r) then 1 else 0 := fun t ht => by
          have hj : b0 + t < gs.length := by rw [hgs_len]; omega
          have hget : gs[b0 + t]'hj = tail[t]'ht := by
            have hsub : b0 + t - pE.1.length = t := by dsimp [b0]; omega
            have h1 : (pE.1 ++ tail)[b0 + t]'(by rw [← hgs_eq]; exact hj) = tail[b0 + t - pE.1.length]'(by rw [hsub]; exact ht) := List.getElem_append_right (by dsimp [b0]; omega)
            have h2 : tail[b0 + t - pE.1.length]'(by rw [hsub]; exact ht) = tail[t]'ht := by congr 1
            have h1' : gs[b0 + t]'hj = tail[b0 + t - pE.1.length]'(by rw [hsub]; exact ht) := by simpa [hgs_eq] using h1
            exact h1'.trans h2
          rw [show b0 + (t + 1) = (b0 + t) + 1 by omega, countCrossWRange_single g gs r0 r1 flip (b0 + t) hj, hget]
        have hsum11 : countCrossWRange g gs r0 r1 flip b0 (b0 + 11) =
            sumNat (fun t : Fin 11 => countCrossWRange g gs r0 r1 flip (b0 + t.val) (b0 + (t.val + 1))) (List.finRange 11) := by
          have haux : ∀ m (hm : m ≤ 11),
              countCrossWRange g gs r0 r1 flip b0 (b0 + m) =
              sumNat (fun t : Fin m => countCrossWRange g gs r0 r1 flip (b0 + t.val) (b0 + (t.val + 1))) (List.finRange m) := by
            intro m; induction m with
            | zero => intro _; unfold countCrossWRange; simp only [Nat.add_zero, Nat.sub_self, List.range_zero, List.finRange_zero, List.countP_nil, sumNat]
            | succ m ih =>
                intro hm
                have hsp := countCrossWRange_split g gs r0 r1 flip (a := b0) (b := b0 + m) (c := b0 + (m + 1)) (by omega) (by omega)
                have hrhs : sumNat (fun t : Fin (m + 1) => countCrossWRange g gs r0 r1 flip (b0 + t.val) (b0 + (t.val + 1))) (List.finRange (m + 1)) =
                    sumNat (fun t : Fin m => countCrossWRange g gs r0 r1 flip (b0 + t.val) (b0 + (t.val + 1))) (List.finRange m) +
                    countCrossWRange g gs r0 r1 flip (b0 + m) (b0 + (m + 1)) := by
                  simp only [List.finRange_succ_last, sumNat_append, sumNat_cons, sumNat_nil, Nat.add_zero, Fin.val_last]
                  congr 1
                  have hmap : ∀ (l : List (Fin m)),
                      sumNat (fun t : Fin (m + 1) => countCrossWRange g gs r0 r1 flip (b0 + t.val) (b0 + (t.val + 1))) (l.map Fin.castSucc) =
                      sumNat (fun t : Fin m => countCrossWRange g gs r0 r1 flip (b0 + t.val) (b0 + (t.val + 1))) l := fun l => by
                    induction l with | nil => rfl | cons a tl ih' => simp [sumNat, ih']
                  exact hmap (List.finRange m)
                rw [hsp, ih (by omega), hrhs]
          exact haux 11 (Nat.le_refl _)
        rw [hsum11]
        have hbv0 : ∀ r : Fin g.blocks, blockVal g g.rep r = .atom (g.blockOrbit r) false := fun r => by
          have hsc : SameCell g.rep g.rep := (word_matches_unique_cell g.rep g).mp (cellOfRepresentative g)
          have ⟨_, hcls, _, _⟩ := (sameCell_iff_normVal g g.rep).mp hsc
          unfold blockVal; cases hbl : g.blockList r with
          | nil => exact absurd hbl (g.blockList_ne_nil r)
          | cons j js =>
              have hrep_eq : embed g.rep (g.repCoord r) = .atom (g.blockOrbit r) false := by simp [embed, g.repCoord_val r, embedAtom, Cell.blockOrbit]
              rw [← hrep_eq]
              apply meetList_eq_const (embed g.rep (g.repCoord r))
              · exact hcls r j (by rw [hbl]; exact List.Mem.head _)
              · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
                exact hcls r u (by rw [hbl]; exact List.Mem.tail _ hu)
        have hE0 : neutVal g.rep v0 vs = .neut := (eval_neutVal g.rep v0 vs).1 (fun v hv => g.embed_inB_true ((hnl_iff v).mpr hv))
        have hrep_at : ∀ r : Fin g.blocks, embed g.rep (g.repCoord r) = .atom (g.blockOrbit r) false := fun r => by
          simp [embed, g.repCoord_val r, embedAtom, Cell.blockOrbit]
        have ho_ne : g.blockOrbit r0 ≠ g.blockOrbit r1 := fun h => hne01 (Fin.ext (by have := congrArg Fin.val h; dsimp [Cell.blockOrbit] at this; exact this))
        have hc_ev := hev_core g.rep
        dsimp only at hc_ev
        simp only [hbv0, hE0, hrep_at, Mk.invP] at hc_ev
        have h01a : Mk.atom (g.blockOrbit r0) false ≠ .atom (g.blockOrbit r1) false := fun h => ho_ne (by injection h)
        have h01b : Mk.atom (g.blockOrbit r0) false ≠ .atom (g.blockOrbit r1) true := fun h => ho_ne (by injection h)
        have h00 : Mk.atom (g.blockOrbit r0) false ≠ .atom (g.blockOrbit r0) true := fun h => by injection h with _ hs; cases hs
        have h11 : Mk.atom (g.blockOrbit r1) false ≠ .atom (g.blockOrbit r1) true := fun h => by injection h with _ hs; cases hs
        have hne_ne : (Mk.neut : Mk k) ≠ .atom (g.blockOrbit r0) true := fun h => nomatch h
        have hj01a := Mk.join_ne_atoms (.atom (g.blockOrbit r0) false) (.atom (g.blockOrbit r1) false) trivial trivial h01a
        have hj01b := Mk.join_ne_atoms (.atom (g.blockOrbit r0) false) (.atom (g.blockOrbit r1) true) trivial trivial h01b
        have hjne  := Mk.join_ne_atoms .neut (.atom (g.blockOrbit r0) true) trivial trivial hne_ne
        have hj11  := Mk.join_ne_atoms (.atom (g.blockOrbit r1) false) (.atom (g.blockOrbit r1) true) trivial trivial h11
        have hj00  := Mk.join_ne_atoms (.atom (g.blockOrbit r0) false) (.atom (g.blockOrbit r0) true) trivial trivial h00
        simp only [hj01a] at hc_ev
        have ⟨hz0, hn0, hz1, hn1, hev⟩ := hev_pre g.rep
        simp only [hbv0, hE0, Mk.invP] at hz0 hn0 hz1 hn1 hev
        -- Evaluate each of the 11 terms!
        have hterm : ∀ t : Fin 11, countCrossWRange g gs r0 r1 flip (b0 + t.val) (b0 + (t.val + 1)) =
            if (t.val = 0 ∧ flip = false) ∨ (t.val = 1 ∧ flip = true) then 1 else 0 := fun t => by
          rw [hstep1 t.val t.isLt]
          rcases t with ⟨tv, htv⟩
          have hcases : tv = 0 ∨ tv = 1 ∨ tv = 2 ∨ tv = 3 ∨ tv = 4 ∨ tv = 5 ∨
              tv = 6 ∨ tv = 7 ∨ tv = 8 ∨ tv = 9 ∨ tv = 10 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp only [tail, List.getElem_cons_zero, evalWRef, Mk.invPBool, u0, u1, hrep_at, isDCrossPair, r0, r1, Cell.blockOrbit]
            cases flip <;> simp
          · simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, evalWRef, Mk.invPBool, u0, pu1, hrep_at, Mk.invP, isDCrossPair, r0, r1, Cell.blockOrbit]
            cases flip <;> simp
          · simp [tail]
          · simp [tail]
          · have hev4 : evalWRef (embed g.rep) gs (tail[4]'(by omega)).l = .neut := hev
            have hev4r : evalWRef (embed g.rep) gs (tail[4]'(by omega)).r = .atom (g.blockOrbit r0) true := hc_ev.2.2.2.1
            rw [hev4, hev4r]; simp [tail, isDCrossPair]
          · simp [tail]
          · have hev6 : evalWRef (embed g.rep) gs (tail[6]'(by omega)).l = .atom (g.blockOrbit r1) false := hz1
            have hev6r : evalWRef (embed g.rep) gs (tail[6]'(by omega)).r = .atom (g.blockOrbit r1) true := hc_ev.2.2.2.2.2.1
            rw [hev6, hev6r]; simp [tail, isDCrossPair, r0, r1, Cell.blockOrbit]
          · simp [tail]
          · simp [tail]
          · simp [tail]
          · have hev10l : evalWRef (embed g.rep) gs (tail[10]'(by omega)).l = .atom (g.blockOrbit r0) false := hc_ev.2.2.2.2.2.2.2.2.1
            have hev10r : evalWRef (embed g.rep) gs (tail[10]'(by omega)).r = .atom (g.blockOrbit r0) true := hc_ev.2.2.2.2.2.2.2.2.2.1
            rw [hev10l, hev10r]; simp [tail, isDCrossPair, r0, r1, Cell.blockOrbit]
        rw [sumNat_congr _ _ _ (fun t _ => hterm t)]
        cases flip <;> decide

/-! ### 7. Theorem E: Exact Two-Block Mixed Lower Bound (`2m + h + 7`) & Reusable Steps 1–2 -/

private theorem bool_other_eq {s1 s2 c : Bool} (hne : s1 ≠ s2) (h1 : s1 ≠ c) : s2 = c := by
  cases s1 <;> cases s2 <;> cases c <;> simp_all

private theorem bool_xor_other_eq {s1 s2 fl c : Bool} (hne : s1 ≠ s2) (h1 : xor s1 fl ≠ c) : xor s2 fl = c := by
  cases s1 <;> cases s2 <;> cases fl <;> cases c <;> simp_all

private theorem bool_cross_flip_eq {s1 s2 sX sb fl flip fl' : Bool}
    (hfl : fl = xor sb sX) (h1 : s1 ≠ sX) (h2 : xor s2 fl ≠ sX)
    (hj : xor sX sb = flip ∨ xor sb sX = flip) (hu : xor s1 s2 = fl') : fl' = flip := by
  subst hfl; subst hu
  cases s1 <;> cases s2 <;> cases sX <;> cases sb <;> cases flip <;> simp_all

private theorem bool_cross_flip_eq_sym {s1 s2 sX sb fl flip fl' : Bool}
    (hfl : fl = xor sb sX) (h1 : xor s1 fl ≠ sX) (h2 : s2 ≠ sX)
    (hj : xor sX sb = flip ∨ xor sb sX = flip) (hu : xor s1 s2 = fl') : fl' = flip := by
  subst hfl; subst hu
  cases s1 <;> cases s2 <;> cases sX <;> cases sb <;> cases flip <;> simp_all

/-- Reusable upward-filter contradiction for `IsLeafP` target-pruned DAGs under any `P`-equivariant
    carrier map `φ`: if `evalDag xw' d = .bot`, `xw' v = φ (x0 v)`, and every join gate either
    evaluates to `.top` at `xw'` or has a target arm mapping under `φ` to carrier atom `c`, then `False`. -/
private theorem leafP_inUp_contra_of_map {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsTargetPruned (embed (padNeut p g.rep)) d) (hlp : d.IsLeafP)
    (xw' : Fin (n + p) → Mk k) (hbot : evalDag xw' d = .bot)
    (φ : Mk k → Mk k) (hφP : ∀ f u, φ (Mk.invPBool f u) = Mk.invPBool f (φ u))
    (hinp : ∀ v : Fin (n + p), xw' v = φ (embed (padNeut p g.rep) v))
    (c : Mk k) (hc : c.isCarrierAtom)
    (hj_ok : ∀ j : Fin d.size, d.isJoin j = true →
      evalDagGate xw' d j.val j.isLt = .top ∨
      φ (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt j.isLt) (d.lhs j)) = c ∨
      φ (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt j.isLt) (d.rhs j)) = c) : False := by
  let x0 := embed (padNeut p g.rep)
  have hin : ∀ (m : Nat) (hm : m < d.size),
      (evalDagGate x0 d m hm = .top ∨ φ (evalDagGate x0 d m hm) = c) →
      Mk.inUp c (evalDagGate xw' d m hm) = true := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm hcond
        have href_in : ∀ (ref : DagRef (n + p) m), ref.isLeafP →
            (evalDagRef x0 d (Nat.le_of_lt hm) ref = .top ∨ φ (evalDagRef x0 d (Nat.le_of_lt hm) ref) = c) →
            Mk.inUp c (evalDagRef xw' d (Nat.le_of_lt hm) ref) = true := by
          intro ref hrl hrc; cases ref with
          | inp v f =>
              rcases hrc with ht | heq
              · exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (embedAtom_isCarrierAtom (padNeut p g.rep v))
                simp only [evalDagRef, x0, embed] at ht; rw [ht] at ha; exact ha
              · simp only [evalDagRef, hinp] at heq ⊢
                rw [← hφP f (x0 v), heq]; simp [Mk.inUp]
          | gate u f =>
              dsimp only [DagRef.isLeafP] at hrl; subst hrl
              simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hrc ⊢
              exact ih u.val u.isLt (Nat.lt_trans u.isLt hm) hrc
        rcases pruned_gate_cases hd ⟨m, hm⟩ with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
        · rcases hj_ok ⟨m, hm⟩ hj with htop | hl | hr
          · rw [htop]; simp [Mk.inUp]
          · rw [evalDagGate_eq xw' d ⟨m, hm⟩, hj]; simp only [ite_true]
            exact Mk.inUp_join_of_left c _ _ hc (href_in _ (hlp.1 ⟨m, hm⟩).1 (Or.inr hl))
          · rw [evalDagGate_eq xw' d ⟨m, hm⟩, hj]; simp only [ite_true]
            exact Mk.inUp_join_of_right c _ _ hc (href_in _ (hlp.1 ⟨m, hm⟩).2 (Or.inr hr))
        · simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmtt
          rw [evalDagGate_eq xw' d ⟨m, hm⟩, hmtt.1.1]; simp only [Bool.false_eq_true, ite_false]
          rw [Mk.inUp_meet c _ _ hc, Bool.and_eq_true]
          exact ⟨href_in _ (hlp.1 ⟨m, hm⟩).1 (Or.inl hmtt.1.2), href_in _ (hlp.1 ⟨m, hm⟩).2 (Or.inl hmtt.2)⟩
        · simp only [isMtaGate, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hmta
          rcases hcond with ht | hφc
          · exfalso; rcases hmta.2 with ⟨hlt, hrat⟩ | ⟨hlat, hrt⟩
            · rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmta.1] at ht; simp only [Bool.false_eq_true, ite_false] at ht
              rw [hlt, Mk.meet_top_left] at ht; rw [ht] at hrat; cases hrat
            · rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmta.1] at ht; simp only [Bool.false_eq_true, ite_false] at ht
              rw [hrt, Mk.meet_top_right] at ht; rw [ht] at hlat; cases hlat
          · rw [evalDagGate_eq xw' d ⟨m, hm⟩, hmta.1]; simp only [Bool.false_eq_true, ite_false]
            rw [Mk.inUp_meet c _ _ hc, Bool.and_eq_true]
            rcases hmta.2 with ⟨hlt, _⟩ | ⟨_, hrt⟩
            · have hev : evalDagGate x0 d m hm = evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩) := by
                rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmta.1]; simp only [Bool.false_eq_true, ite_false]; rw [hlt, Mk.meet_top_left]
              exact ⟨href_in _ (hlp.1 ⟨m, hm⟩).1 (Or.inl hlt), href_in _ (hlp.1 ⟨m, hm⟩).2 (Or.inr (by rw [← hev]; exact hφc))⟩
            · have hev : evalDagGate x0 d m hm = evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) := by
                rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmta.1]; simp only [Bool.false_eq_true, ite_false]; rw [hrt, Mk.meet_top_right]
              exact ⟨href_in _ (hlp.1 ⟨m, hm⟩).1 (Or.inr (by rw [← hev]; exact hφc)), href_in _ (hlp.1 ⟨m, hm⟩).2 (Or.inl hrt)⟩
        · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmaa
          have hev_r : evalDagGate x0 d m hm = evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩) := by
            rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmaa.1.1.1]; simp only [Bool.false_eq_true, ite_false]; rw [hmaa.2, Mk.meet_self]
          have hev_l : evalDagGate x0 d m hm = evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) := hev_r.trans hmaa.2.symm
          rcases hcond with ht | hφc
          · exfalso; rw [hev_l] at ht; have := hmaa.1.1.2; rw [ht] at this; cases this
          · rw [evalDagGate_eq xw' d ⟨m, hm⟩, hmaa.1.1.1]; simp only [Bool.false_eq_true, ite_false]
            rw [Mk.inUp_meet c _ _ hc, Bool.and_eq_true]
            exact ⟨href_in _ (hlp.1 ⟨m, hm⟩).1 (Or.inr (by rw [← hev_l]; exact hφc)),
                   href_in _ (hlp.1 ⟨m, hm⟩).2 (Or.inr (by rw [← hev_r]; exact hφc))⟩
  obtain ⟨o, fo, ho⟩ := hd.out_gate
  have hfo : fo = false := by have h := hlp.2; rw [ho] at h; exact h
  subst hfo
  have ho_top : evalDagGate x0 d o.val o.isLt = .top := by
    have h := hd.eval_top; unfold evalDag at h; rw [ho] at h; exact h
  have ho_in := hin o.val o.isLt (Or.inl ho_top)
  unfold evalDag at hbot; rw [ho] at hbot; simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hbot
  rw [hbot] at ho_in; cases c <;> simp [Mk.inUp, Mk.isCarrierAtom] at hc ho_in

/-- Reusable single-color capture upward-filter contradiction: if `qE < qCut`, no `.top`-target
    gate `< qCut` depending on `qE` escapes to `≥ qCut`, every non-`.top` gate `< qCut` depending
    on `qE` has target `a0` with `φ a0 ≠ c`, and every join `j ≠ qE` has a target arm mapping under
    `φ` to `c`, then `False`. -/
private theorem leafP_inUp_contra_of_map_cap {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsTargetPruned (embed (padNeut p g.rep)) d) (hlp : d.IsLeafP)
    {o : Fin d.size} {fo : Bool} (ho : d.out = .gate o fo)
    (qE qCut : Fin d.size) (hqE_lt : qE.val < qCut.val)
    (a0 : Mk k)
    (hno_esc : ∀ t : Fin d.size, t.val < qCut.val →
      evalDagGate (embed (padNeut p g.rep)) d t.val t.isLt = .top →
      depFromGate d qE t.val = true →
      refUsesGate t.val d.out = 0 ∧
      ∀ g2 : Fin d.size, qCut.val ≤ g2.val → refUsesGate t.val (d.lhs g2) = 0 ∧ refUsesGate t.val (d.rhs g2) = 0)
    (hatom_col : ∀ i : Fin d.size, i.val < qCut.val →
      evalDagGate (embed (padNeut p g.rep)) d i.val i.isLt ≠ .top →
      depFromGate d qE i.val = true → evalDagGate (embed (padNeut p g.rep)) d i.val i.isLt = a0)
    (xw' : Fin (n + p) → Mk k) (hbot : evalDag xw' d = .bot)
    (φ : Mk k → Mk k) (hφP : ∀ f u, φ (Mk.invPBool f u) = Mk.invPBool f (φ u))
    (hφ_top : φ .top = .top)
    (hinp : ∀ v : Fin (n + p), xw' v = φ (embed (padNeut p g.rep) v))
    (c : Mk k) (hc : c.isCarrierAtom) (ha0_ne : φ a0 ≠ c)
    (hj_ok : ∀ j : Fin d.size, d.isJoin j = true → j ≠ qE →
      φ (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt j.isLt) (d.lhs j)) = c ∨
      φ (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt j.isLt) (d.rhs j)) = c) : False := by
  let x0 := embed (padNeut p g.rep)
  have hc_ne_top : c ≠ .top := by cases c <;> simp [Mk.isCarrierAtom] at hc ⊢
  have hin : ∀ (m : Nat) (hm : m < d.size),
      (m < qCut.val → depFromGate d qE m = false) →
      (evalDagGate x0 d m hm = .top ∨ φ (evalDagGate x0 d m hm) = c) →
      Mk.inUp c (evalDagGate xw' d m hm) = true := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm hnd_if_lt hcond
        have href_in : ∀ (ref : DagRef (n + p) m),
            (ref = d.lhs ⟨m, hm⟩ ∨ ref = d.rhs ⟨m, hm⟩) → ref.isLeafP →
            (evalDagRef x0 d (Nat.le_of_lt hm) ref = .top ∨ φ (evalDagRef x0 d (Nat.le_of_lt hm) ref) = c) →
            Mk.inUp c (evalDagRef xw' d (Nat.le_of_lt hm) ref) = true := by
          intro ref hlr hrl hrc; cases ref with
          | inp v f =>
              rcases hrc with ht | heq
              · exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (embedAtom_isCarrierAtom (padNeut p g.rep v))
                simp only [evalDagRef, x0, embed] at ht; rw [ht] at ha; exact ha
              · simp only [evalDagRef, hinp] at heq ⊢
                rw [← hφP f (x0 v), heq]; simp [Mk.inUp]
          | gate u f =>
              dsimp only [DagRef.isLeafP] at hrl; subst hrl
              simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hrc ⊢
              apply ih u.val u.isLt (Nat.lt_trans u.isLt hm) _ hrc
              intro hu_lt
              by_cases hm_lt : m < qCut.val
              · have hdeq := hnd_if_lt hm_lt; rw [depFromGate_eq d qE ⟨m, hm⟩] at hdeq
                have hne_mq : m ≠ qE.val := by intro h; subst h; simp at hdeq
                simp only [hne_mq, ite_false, Bool.or_eq_false_iff] at hdeq
                rcases hlr with hEq | hEq
                · have h := hdeq.1; rw [← hEq] at h; exact h
                · have h := hdeq.2; rw [← hEq] at h; exact h
              · rcases hrc with ht | hφc
                · cases h1 : depFromGate d qE u.val with
                  | false => rfl
                  | true =>
                      exfalso
                      have ⟨hl0, hr0⟩ := (hno_esc ⟨u.val, Nat.lt_trans u.isLt hm⟩ hu_lt ht h1).2 ⟨m, hm⟩ (by dsimp only; omega)
                      rcases hlr with hEq | hEq
                      · rw [← hEq] at hl0; simp [refUsesGate] at hl0
                      · rw [← hEq] at hr0; simp [refUsesGate] at hr0
                · cases h1 : depFromGate d qE u.val with
                  | false => rfl
                  | true =>
                      exfalso
                      have hnt : evalDagGate x0 d u.val (Nat.lt_trans u.isLt hm) ≠ .top := fun ht => by
                        rw [ht, hφ_top] at hφc; exact hc_ne_top hφc.symm
                      have heq := hatom_col ⟨u.val, Nat.lt_trans u.isLt hm⟩ hu_lt hnt h1
                      rw [heq] at hφc; exact ha0_ne hφc
        rcases pruned_gate_cases hd ⟨m, hm⟩ with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
        · have hne_mE : (⟨m, hm⟩ : Fin d.size) ≠ qE := fun h => by
            have h' : m = qE.val := congrArg Fin.val h; subst h'
            have := hnd_if_lt hqE_lt; rw [depFromGate_self] at this; cases this
          rw [evalDagGate_eq xw' d ⟨m, hm⟩, hj]; simp only [ite_true]
          rcases hj_ok ⟨m, hm⟩ hj hne_mE with hl | hr
          · exact Mk.inUp_join_of_left c _ _ hc (href_in _ (Or.inl rfl) (hlp.1 ⟨m, hm⟩).1 (Or.inr hl))
          · exact Mk.inUp_join_of_right c _ _ hc (href_in _ (Or.inr rfl) (hlp.1 ⟨m, hm⟩).2 (Or.inr hr))
        · simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmtt
          rw [evalDagGate_eq xw' d ⟨m, hm⟩, hmtt.1.1]; simp only [Bool.false_eq_true, ite_false]
          rw [Mk.inUp_meet c _ _ hc, Bool.and_eq_true]
          exact ⟨href_in _ (Or.inl rfl) (hlp.1 ⟨m, hm⟩).1 (Or.inl hmtt.1.2), href_in _ (Or.inr rfl) (hlp.1 ⟨m, hm⟩).2 (Or.inl hmtt.2)⟩
        · simp only [isMtaGate, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hmta
          rcases hcond with ht | hφc
          · exfalso; rcases hmta.2 with ⟨hlt, hrat⟩ | ⟨hlat, hrt⟩
            · rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmta.1] at ht; simp only [Bool.false_eq_true, ite_false] at ht
              rw [hlt, Mk.meet_top_left] at ht; rw [ht] at hrat; cases hrat
            · rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmta.1] at ht; simp only [Bool.false_eq_true, ite_false] at ht
              rw [hrt, Mk.meet_top_right] at ht; rw [ht] at hlat; cases hlat
          · rw [evalDagGate_eq xw' d ⟨m, hm⟩, hmta.1]; simp only [Bool.false_eq_true, ite_false]
            rw [Mk.inUp_meet c _ _ hc, Bool.and_eq_true]
            rcases hmta.2 with ⟨hlt, _⟩ | ⟨_, hrt⟩
            · have hev : evalDagGate x0 d m hm = evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩) := by
                rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmta.1]; simp only [Bool.false_eq_true, ite_false]; rw [hlt, Mk.meet_top_left]
              exact ⟨href_in _ (Or.inl rfl) (hlp.1 ⟨m, hm⟩).1 (Or.inl hlt), href_in _ (Or.inr rfl) (hlp.1 ⟨m, hm⟩).2 (Or.inr (by rw [← hev]; exact hφc))⟩
            · have hev : evalDagGate x0 d m hm = evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) := by
                rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmta.1]; simp only [Bool.false_eq_true, ite_false]; rw [hrt, Mk.meet_top_right]
              exact ⟨href_in _ (Or.inl rfl) (hlp.1 ⟨m, hm⟩).1 (Or.inr (by rw [← hev]; exact hφc)), href_in _ (Or.inr rfl) (hlp.1 ⟨m, hm⟩).2 (Or.inl hrt)⟩
        · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmaa
          have hev_r : evalDagGate x0 d m hm = evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩) := by
            rw [evalDagGate_eq x0 d ⟨m, hm⟩, hmaa.1.1.1]; simp only [Bool.false_eq_true, ite_false]; rw [hmaa.2, Mk.meet_self]
          have hev_l : evalDagGate x0 d m hm = evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) := hev_r.trans hmaa.2.symm
          rcases hcond with ht | hφc
          · exfalso; rw [hev_l] at ht; have := hmaa.1.1.2; rw [ht] at this; cases this
          · rw [evalDagGate_eq xw' d ⟨m, hm⟩, hmaa.1.1.1]; simp only [Bool.false_eq_true, ite_false]
            rw [Mk.inUp_meet c _ _ hc, Bool.and_eq_true]
            exact ⟨href_in _ (Or.inl rfl) (hlp.1 ⟨m, hm⟩).1 (Or.inr (by rw [← hev_l]; exact hφc)),
                   href_in _ (Or.inr rfl) (hlp.1 ⟨m, hm⟩).2 (Or.inr (by rw [← hev_r]; exact hφc))⟩
  have hfo : fo = false := by have h := hlp.2; rw [ho] at h; exact h
  subst hfo
  have ho_top : evalDagGate x0 d o.val o.isLt = .top := by
    have h := hd.eval_top; unfold evalDag at h; rw [ho] at h; exact h
  have ho_in := hin o.val o.isLt (fun holt => by have := pruned_gate_le_out hd ho qCut; omega) (Or.inl ho_top)
  unfold evalDag at hbot; rw [ho] at hbot; simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hbot
  rw [hbot] at ho_in; cases c <;> simp [Mk.inUp, Mk.isCarrierAtom] at hc ho_in

/-- **Theorem E Step 1 (Reusable across `h ≥ 0` and any pinned `p`)**:
    In any target-pruned `IsLeafP` guard `d : Dag (n + p)` with `b = 2`, `eBDag g d = 1`,
    and `totalCrossJoins g d = 2`:
    let `qE` be the unique neutral join with non-neutral target arm `Px = .atom (g.blockOrbit rX) sX`
    (so `x = .atom (g.blockOrbit rX) (!sX)` and the other block is `rY`). Then BOTH cross joins
    have target arm sets `{x, y}` and `{x, Py}` AND BOTH strictly precede `qE`! -/
theorem theorem_E_step1_cross_before_neutral {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hlp : d.IsLeafP) (hb : g.blocks = 2)
    (heB1 : eBDag g d = 1) (hcr2 : totalCrossJoins g d = 2) :
    let x0 := embed (padNeut p g.rep)
    ∃ (qE : Fin d.size) (rX rY : Fin g.blocks) (sX : Bool),
      rX ≠ rY ∧
      d.isJoin qE = true ∧
      isEBPair (evalDagRef x0 d (Nat.le_of_lt qE.isLt) (d.lhs qE))
               (evalDagRef x0 d (Nat.le_of_lt qE.isLt) (d.rhs qE)) = true ∧
      ((evalDagRef x0 d (Nat.le_of_lt qE.isLt) (d.lhs qE) = .neut ∧
        evalDagRef x0 d (Nat.le_of_lt qE.isLt) (d.rhs qE) = .atom (g.blockOrbit rX) sX) ∨
       (evalDagRef x0 d (Nat.le_of_lt qE.isLt) (d.lhs qE) = .atom (g.blockOrbit rX) sX ∧
        evalDagRef x0 d (Nat.le_of_lt qE.isLt) (d.rhs qE) = .neut)) ∧
      (∀ j : Fin d.size, d.isJoin j = true →
        isEBPair (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j))
                 (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) = true → j = qE) ∧
      (∀ j : Fin d.size, d.isJoin j = true → ∀ flip : Bool,
        isDCrossPair 0 1 flip
          (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j))
          (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) = true →
        j.val < qE.val ∧
        (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j) = .atom (g.blockOrbit rX) (!sX) ∨
         evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j) = .atom (g.blockOrbit rX) (!sX))) := by
  intro x0
  let r0 : Fin g.blocks := ⟨0, by omega⟩
  let r1 : Fin g.blocks := ⟨1, by omega⟩
  have hcr1 := all_cross_eq_one_of_total_eq g d hd (by rw [hb]; exact hcr2)
  obtain ⟨qE, _, hqE⟩ := (countP_pos_iff_exists _ _).mp (by omega : 0 < eBDag g d)
  simp only [Bool.and_eq_true] at hqE
  have hqE_uniq : ∀ j : Fin d.size, d.isJoin j = true →
      isEBPair (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j))
               (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) = true → j = qE := by
    intro j hjj hje; by_cases h : j = qE; exact h; exfalso
    have h2 : 2 ≤ eBDag g d := by
      unfold eBDag; rw [countP_eq_sumNat]
      have hle := sumNat_le (fun i : Fin d.size => (if i = j then 1 else 0) + (if i = qE then 1 else 0))
        (fun i => if d.isJoin i && isEBPair (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
          (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) then 1 else 0)
        (List.finRange d.size)
        (fun i _ => by
          by_cases h1 : i = j; subst h1; simp [h, hjj, hje]
          by_cases h2 : i = qE; subst h2; dsimp only [x0]; simp [h1, hqE.1, hqE.2]; simp [h1, h2])
      rw [sumNat_add,
          sumNat_ite_eq_of_mem j 1 _ (List.nodup_finRange _) (List.mem_finRange j),
          sumNat_ite_eq_of_mem qE 1 _ (List.nodup_finRange _) (List.mem_finRange qE)] at hle; omega
    omega
  -- Extract `(rX, sX)` from `qE`!
  have hex_rX : ∃ (rX : Fin g.blocks) (sX : Bool),
      (evalDagRef x0 d (Nat.le_of_lt qE.isLt) (d.lhs qE) = .neut ∧
       evalDagRef x0 d (Nat.le_of_lt qE.isLt) (d.rhs qE) = .atom (g.blockOrbit rX) sX) ∨
      (evalDagRef x0 d (Nat.le_of_lt qE.isLt) (d.lhs qE) = .atom (g.blockOrbit rX) sX ∧
       evalDagRef x0 d (Nat.le_of_lt qE.isLt) (d.rhs qE) = .neut) := by
    have hrg1 := dag_inRgExt_pin g d (Nat.le_of_lt qE.isLt) (d.lhs qE)
    have hrg2 := dag_inRgExt_pin g d (Nat.le_of_lt qE.isLt) (d.rhs qE)
    have hqeb := hqE.2
    cases hl : evalDagRef x0 d (Nat.le_of_lt qE.isLt) (d.lhs qE) with
    | bot | top => rw [hl] at hqeb; cases hqeb
    | neut =>
        cases hr : evalDagRef x0 d (Nat.le_of_lt qE.isLt) (d.rhs qE) with
        | bot | top | neut => rw [hl, hr] at hqeb; cases hqeb
        | atom o s =>
            rw [hr] at hrg2; dsimp only [InRgExt] at hrg2
            exact ⟨⟨o.val, hrg2⟩, s, Or.inl ⟨rfl, by congr 1⟩⟩
    | atom o s =>
        cases hr : evalDagRef x0 d (Nat.le_of_lt qE.isLt) (d.rhs qE) with
        | bot | top | atom _ _ => rw [hl, hr] at hqeb; cases hqeb
        | neut =>
            rw [hl] at hrg1; dsimp only [InRgExt] at hrg1
            exact ⟨⟨o.val, hrg1⟩, s, Or.inr ⟨by congr 1, rfl⟩⟩
  obtain ⟨rX, sX, hqE_arms⟩ := hex_rX
  let rY : Fin g.blocks := if rX.val = 0 then r1 else r0
  have hneXY : rX ≠ rY := fun h => by
    have := congrArg Fin.val h; dsimp [rY, r0, r1] at this
    by_cases h0 : rX.val = 0 <;> simp [h0] at this <;> omega
  have hr_all : ∀ r : Fin g.blocks, r = rX ∨ r = rY := fun r => by
    by_cases h1 : r = rX; exact Or.inl h1
    right; apply Fin.ext; dsimp [rY, r0, r1]
    have hne' : r.val ≠ rX.val := fun h => h1 (Fin.ext h)
    by_cases h0 : rX.val = 0 <;> simp [h0] <;> omega
  let oX := g.blockOrbit rX
  let oY := g.blockOrbit rY
  have hne_oXY : oX ≠ oY := fun h => hneXY (Fin.ext (by have := congrArg Fin.val h; dsimp [oX, oY, Cell.blockOrbit] at this; exact this))
  have hlt01 : r0.val < r1.val := by dsimp [r0, r1]; omega
  -- Reusable upward-filter contradiction under a merge `φ = mergeMkMap oY oX fl` (`oY ↦ oX`):
  -- if `c ∈ {.atom oX false, .atom oX true}` and every join `j` either `< q_cut` (where `< q_cut`
  -- has no collapsed join) or has an arm with `φ(arm) = c`, then `evalDag (φ x0) d ∈ ↑c` -> `False`!
  have hmerge_inUp_contra : ∀ (fl : Bool) (c : Mk k), c.isCarrierAtom →
      (∀ (j : Fin d.size), d.isJoin j = true →
        evalDagGate (embed (padNeut p (fun v => mergeAtomMap oY oX fl (g.rep v)))) d j.val j.isLt = .top ∨
        mergeMkMap oY oX fl (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j)) = c ∨
        mergeMkMap oY oX fl (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) = c) → False := by
    intro fl c hc hj_ok
    let xw : Word k n := fun v => mergeAtomMap oY oX fl (g.rep v)
    let xw' := embed (padNeut p xw)
    let φ := mergeMkMap oY oX fl
    have hbot : evalDag xw' d = .bot := by
      apply hd.bot_off xw
      · exact not_match_of_orbit_merge g hneXY.symm (g.repCoord_inBlock rY) (g.repCoord_inBlock rX) (o := oX) (s1 := fl) (s2 := false)
          (by have h1 : (⟨rY.val, Nat.lt_of_lt_of_le rY.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oY := rfl
              simp [xw, mergeAtomMap, g.repCoord_val rY, h1])
          (by have h2 : (⟨rX.val, Nat.lt_of_lt_of_le rX.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oX := rfl
              simp [xw, mergeAtomMap, g.repCoord_val rX, h2, hne_oXY])
      · exact not_disjoint_of_supp_some g (g.repCoord_inB_false rX)
          (by have h2 : (⟨rX.val, Nat.lt_of_lt_of_le rX.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oX := rfl
              simp [xw, mergeAtomMap, g.repCoord_val rX, h2, hne_oXY])
    exact leafP_inUp_contra_of_map g d hd.pruned hlp xw' hbot φ (mergeMkMap_invPBool oY oX fl)
      (fun v => by simp only [xw', embed, padNeut]; split; exact (mergeMkMap_embedAtom oY oX fl _).symm; rfl)
      c hc hj_ok
  -- Now prove BOTH orientation and `j.val < qE.val` for every cross join `j`!
  refine ⟨qE, rX, rY, sX, hneXY, hqE.1, hqE.2, hqE_arms, hqE_uniq, fun j hjj flip hcr_j => ?_⟩
  -- Extract the exact arms of `j` (one in `oX`, one in `oY`):
  have hj_arms : ∃ (sa sb : Bool),
      (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j) = .atom oX sa ∧
       evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j) = .atom oY sb) ∨
      (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j) = .atom oY sb ∧
       evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j) = .atom oX sa) := by
    have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms j hjj
    cases hl : evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j) with
    | bot | top => rw [hl] at ha1; cases ha1
    | neut => rw [hl] at hcr_j; cases hcr_j
    | atom o1 s1 =>
        cases hr : evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j) with
        | bot | top => rw [hr] at ha2; cases ha2
        | neut => rw [hl, hr] at hcr_j; cases hcr_j
        | atom o2 s2 =>
            rw [hl, hr] at hcr_j; simp only [isDCrossPair, decide_eq_true_eq] at hcr_j
            by_cases h1x : o1.val = rX.val
            · have ho1 : o1 = oX := Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact h1x)
              have ho2 : o2 = oY := Fin.ext (by dsimp [oY, Cell.blockOrbit, rY, r0, r1]; rcases hcr_j.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> by_cases h0 : rX.val = 0 <;> simp [h0] <;> omega)
              exact ⟨s1, s2, Or.inl ⟨by rw [ho1], by rw [ho2]⟩⟩
            · have ho1 : o1 = oY := Fin.ext (by dsimp [oY, Cell.blockOrbit, rY, r0, r1]; rcases hcr_j.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> by_cases h0 : rX.val = 0 <;> simp [h0] <;> omega)
              have ho2 : o2 = oX := Fin.ext (by dsimp [oX, Cell.blockOrbit]; rcases hcr_j.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> by_cases h0 : rX.val = 0 <;> omega)
              exact ⟨s2, s1, Or.inr ⟨by rw [ho1], by rw [ho2]⟩⟩
  obtain ⟨sa, sb, hj_ab⟩ := hj_arms
  -- First prove `sa = !sX`!
  have hsa : sa = !sX := by
    by_cases h : sa = !sX; exact h
    exfalso
    have hsa_eq : sa = sX := by cases sa <;> cases sX <;> first | rfl | exact absurd rfl h
    subst sa
    -- Merge `oY` into `oX` with `fl = xor sb sX` so `φ(.atom oY sb) = .atom oX sX`!
    let fl := xor sb sX
    apply hmerge_inUp_contra fl (.atom oX sX) trivial
    intro u hju
    rcases classify_join_gate g d hd.pruned u hju with ⟨r, hr⟩ | heb | ⟨ra, rb, fl', hlt', hcru⟩
    · -- Internal join of block `rX` or `rY`: has BOTH signs, so one arm maps to `.atom oX sX`!
      have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms u hju
      cases hl : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.lhs u) with
      | bot | top => rw [hl] at ha1; cases ha1
      | neut => rw [hl] at hr; cases hr
      | atom o1 s1 =>
          cases hr' : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.rhs u) with
          | bot | top => rw [hr'] at ha2; cases ha2
          | neut => rw [hl, hr'] at hr; cases hr
          | atom o2 s2 =>
              rw [hl, hr'] at hr; simp only [isDIntPair, decide_eq_true_eq] at hr
              rcases hr_all r with hrr | hrr
              · subst r
                have ho1 : o1 = oX := Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact hr.1)
                have ho2 : o2 = oX := Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact hr.2.1)
                subst ho1; subst ho2
                by_cases hs1 : s1 = sX
                · subst s1; right; left; dsimp only [mergeMkMap]; rw [ite_eq_right hne_oXY]
                · have hs2 : s2 = sX := bool_other_eq hr.2.2 hs1
                  subst s2; right; right; dsimp only [mergeMkMap]; rw [ite_eq_right hne_oXY]
              · subst r
                have ho1 : o1 = oY := Fin.ext (by dsimp [oY, Cell.blockOrbit]; exact hr.1)
                have ho2 : o2 = oY := Fin.ext (by dsimp [oY, Cell.blockOrbit]; exact hr.2.1)
                subst ho1; subst ho2
                by_cases hs1 : xor s1 fl = sX
                · right; left; dsimp only [mergeMkMap]; rw [ite_eq_left rfl, hs1]
                · have hs2 : xor s2 fl = sX := bool_xor_other_eq hr.2.2 hs1
                  right; right; dsimp only [mergeMkMap]; rw [ite_eq_left rfl, hs2]
    · -- Neutral join `u = qE`: has arm `.atom oX sX`!
      have huq := hqE_uniq u hju heb; subst u
      rcases hqE_arms with ⟨_, hr⟩ | ⟨hl, _⟩
      · right; right; rw [hr]; change mergeMkMap oY oX fl (.atom oX sX) = _; dsimp only [mergeMkMap]; rw [ite_eq_right hne_oXY]
      · right; left; rw [hl]; change mergeMkMap oY oX fl (.atom oX sX) = _; dsimp only [mergeMkMap]; rw [ite_eq_right hne_oXY]
    · -- Cross join `u`: either `u = j` (both arms map to `.atom oX sX`), or other bucket (`xor` flips one arm to `.atom oX sX`)!
      have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms u hju
      cases hl : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.lhs u) with
      | bot | top => rw [hl] at ha1; cases ha1
      | neut => rw [hl] at hcru; cases hcru
      | atom o1 s1 =>
          cases hr' : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.rhs u) with
          | bot | top => rw [hr'] at ha2; cases ha2
          | neut => rw [hl, hr'] at hcru; cases hcru
          | atom o2 s2 =>
              rw [hl, hr'] at hcru; simp only [isDCrossPair, decide_eq_true_eq] at hcru
              by_cases h1x : o1 = oX
              · subst o1
                have h2y : o2 = oY := Fin.ext (by dsimp [oX, oY, Cell.blockOrbit, rY, r0, r1] at *; rcases hcru.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> by_cases h0 : rX.val = 0 <;> simp [h0] <;> omega)
                subst o2
                by_cases hs1 : s1 = sX
                · subst s1; right; left; dsimp only [mergeMkMap]; rw [ite_eq_right hne_oXY]
                · by_cases hs2 : xor s2 fl = sX
                  · right; right; dsimp only [mergeMkMap]; rw [ite_eq_left rfl, hs2]
                  · exfalso
                    have hsame_fl : fl' = flip := by
                      have hjx : xor sX sb = flip ∨ xor sb sX = flip := by
                        rcases hj_ab with ⟨hjl, hjr⟩ | ⟨hjl, hjr⟩
                        · rw [hjl, hjr] at hcr_j; simp only [isDCrossPair, decide_eq_true_eq] at hcr_j; exact Or.inl hcr_j.2
                        · rw [hjl, hjr] at hcr_j; simp only [isDCrossPair, decide_eq_true_eq] at hcr_j; exact Or.inr hcr_j.2
                      exact bool_cross_flip_eq rfl hs1 hs2 hjx hcru.2
                    have hra0 : ra = r0 := Fin.ext (by have := rb.isLt; dsimp [r0]; omega)
                    have hrb1 : rb = r1 := Fin.ext (by have := rb.isLt; dsimp [r1]; omega)
                    subst ra; subst rb; subst fl'
                    have hne_uj : u ≠ j := fun h => by
                      subst u; rcases hj_ab with ⟨hjl, _⟩ | ⟨hjl, _⟩
                      · rw [hl] at hjl; injection hjl with _ hss; exact hs1 hss
                      · rw [hl] at hjl; injection hjl with ho _; exact hne_oXY ho
                    have h2 : 2 ≤ crossDag g d r0 r1 flip := by
                      unfold crossDag; rw [countP_eq_sumNat]
                      have hle := sumNat_le (fun z : Fin d.size => (if z = u then 1 else 0) + (if z = j then 1 else 0))
                        (fun z => if d.isJoin z && isDCrossPair r0.val r1.val flip (evalDagRef x0 d (Nat.le_of_lt z.isLt) (d.lhs z))
                          (evalDagRef x0 d (Nat.le_of_lt z.isLt) (d.rhs z)) then 1 else 0)
                        (List.finRange d.size)
                        (fun z _ => by
                          by_cases hz1 : z = u
                          · subst hz1; simp [hne_uj, hju, hl, hr', isDCrossPair, hcru.1, hcru.2]
                          · by_cases hz2 : z = j
                            · subst hz2; dsimp only [r0, r1]; simp [hz1, hjj, hcr_j]
                            · simp [hz1, hz2])
                      rw [sumNat_add, sumNat_ite_eq_of_mem u 1 _ (List.nodup_finRange _) (List.mem_finRange u),
                          sumNat_ite_eq_of_mem j 1 _ (List.nodup_finRange _) (List.mem_finRange j)] at hle; omega
                    have := hcr1 r0 r1 hlt01 flip; omega
              · have h1y : o1 = oY := Fin.ext (by
                  have h1x' : o1.val ≠ rX.val := fun h => h1x (Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact h))
                  dsimp [oY, Cell.blockOrbit, rY, r0, r1]; rcases hcru.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> by_cases h0 : rX.val = 0 <;> simp [h0] <;> omega)
                have h2x : o2 = oX := Fin.ext (by
                  have h1x' : o1.val ≠ rX.val := fun h => h1x (Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact h))
                  dsimp [oX, Cell.blockOrbit]; rcases hcru.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> by_cases h0 : rX.val = 0 <;> omega)
                subst o1; subst o2
                by_cases hs2 : s2 = sX
                · subst s2; right; right; dsimp only [mergeMkMap]; rw [ite_eq_right hne_oXY]
                · by_cases hs1 : xor s1 fl = sX
                  · right; left; dsimp only [mergeMkMap]; rw [ite_eq_left rfl, hs1]
                  · exfalso
                    have hsame_fl : fl' = flip := by
                      have hjx : xor sX sb = flip ∨ xor sb sX = flip := by
                        rcases hj_ab with ⟨hjl, hjr⟩ | ⟨hjl, hjr⟩
                        · rw [hjl, hjr] at hcr_j; simp only [isDCrossPair, decide_eq_true_eq] at hcr_j; exact Or.inl hcr_j.2
                        · rw [hjl, hjr] at hcr_j; simp only [isDCrossPair, decide_eq_true_eq] at hcr_j; exact Or.inr hcr_j.2
                      exact bool_cross_flip_eq_sym rfl hs1 hs2 hjx hcru.2
                    have hra0 : ra = r0 := Fin.ext (by have := rb.isLt; dsimp [r0]; omega)
                    have hrb1 : rb = r1 := Fin.ext (by have := rb.isLt; dsimp [r1]; omega)
                    subst ra; subst rb; subst fl'
                    have hne_uj : u ≠ j := fun h => by
                      subst u; rcases hj_ab with ⟨_, hjr⟩ | ⟨_, hjr⟩
                      · rw [hr'] at hjr; injection hjr with ho _; exact hne_oXY ho
                      · rw [hr'] at hjr; injection hjr with _ hss; exact hs2 hss
                    have h2 : 2 ≤ crossDag g d r0 r1 flip := by
                      unfold crossDag; rw [countP_eq_sumNat]
                      have hle := sumNat_le (fun z : Fin d.size => (if z = u then 1 else 0) + (if z = j then 1 else 0))
                        (fun z => if d.isJoin z && isDCrossPair r0.val r1.val flip (evalDagRef x0 d (Nat.le_of_lt z.isLt) (d.lhs z))
                          (evalDagRef x0 d (Nat.le_of_lt z.isLt) (d.rhs z)) then 1 else 0)
                        (List.finRange d.size)
                        (fun z _ => by
                          by_cases hz1 : z = u
                          · subst hz1; simp [hne_uj, hju, hl, hr', isDCrossPair, hcru.1, hcru.2]
                          · by_cases hz2 : z = j
                            · subst hz2; dsimp only [r0, r1]; simp [hz1, hjj, hcr_j]
                            · simp [hz1, hz2])
                      rw [sumNat_add, sumNat_ite_eq_of_mem u 1 _ (List.nodup_finRange _) (List.mem_finRange u),
                          sumNat_ite_eq_of_mem j 1 _ (List.nodup_finRange _) (List.mem_finRange j)] at hle; omega
                    have := hcr1 r0 r1 hlt01 flip; omega
  subst hsa
  -- Now prove `j.val < qE.val`!
  have hj_lt : j.val < qE.val := by
    by_cases hlt : j.val < qE.val; exact hlt
    exfalso
    have hqE_lt : qE.val < j.val := by
      have hne : j ≠ qE := fun h => by
        subst h; rcases hqE_arms with ⟨hl, _⟩ | ⟨_, hr⟩ <;> rcases hj_ab with ⟨hjl, hjr⟩ | ⟨hjl, hjr⟩
        · rw [hl] at hjl; cases hjl
        · rw [hl] at hjl; cases hjl
        · rw [hr] at hjr; cases hjr
        · rw [hr] at hjr; cases hjr
      have hne' : j.val ≠ qE.val := fun h => hne (Fin.ext h)
      omega
    -- Merge `oY` into `oX` with `fl = xor sb (!sX)` so `j` is the UNIQUE collapsed join,
    -- hence `qE < j` evaluates to `.top` and every other join has an arm mapping to `x = .atom oX (!sX)`!
    let fl := xor sb (!sX)
    let xw : Word k n := fun v => mergeAtomMap oY oX fl (g.rep v)
    let φ := mergeMkMap oY oX fl
    have hfl_eq_flip : fl = flip := by
      rcases hj_ab with ⟨hjl, hjr⟩ | ⟨hjl, hjr⟩
      · rw [hjl, hjr] at hcr_j; simp only [isDCrossPair, decide_eq_true_eq] at hcr_j
        have h2 := hcr_j.2; dsimp only [fl]; revert h2; cases sb <;> cases sX <;> cases flip <;> decide
      · rw [hjl, hjr] at hcr_j; simp only [isDCrossPair, decide_eq_true_eq] at hcr_j
        have h2 := hcr_j.2; dsimp only [fl]; revert h2; cases sb <;> cases sX <;> cases flip <;> decide
    have hqE_top : evalDagGate (embed (padNeut p xw)) d qE.val qE.isLt = .top := by
      have hmap := eval_eq_map_pruned_of_not_dep (xw := embed (padNeut p xw)) hd.pruned φ rfl (mergeMkMap_invPBool oY oX fl)
        (fun v => by simp only [embed, padNeut]; split; exact (mergeMkMap_embedAtom oY oX fl _).symm; rfl)
        j j.val (Nat.le_of_lt j.isLt)
        (fun i hilt hji _ => by
          have hne_ij : i ≠ j := fun h => by subst h; omega
          have hnc : isDCrossPair oY.val oX.val fl (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
              (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) = false := by
            cases h : isDCrossPair oY.val oX.val fl (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
                (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) with
            | false => rfl
            | true =>
                exfalso
                have hcr_i : isDCrossPair r0.val r1.val flip (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
                    (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) = true := by
                  rw [← hfl_eq_flip]; unfold isDCrossPair at h ⊢
                  cases hl : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) <;> cases hr : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) <;>
                    rw [hl, hr] at h <;> try exact h
                  simp only [decide_eq_true_eq] at h ⊢
                  refine ⟨?_, h.2⟩
                  dsimp [oY, oX, Cell.blockOrbit, rY, r0, r1] at h ⊢
                  by_cases h0 : rX.val = 0 <;> simp only [h0, ite_true, ite_false] at h ⊢ <;>
                    rcases h.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> first | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr ⟨by omega, by omega⟩
                have h2 : 2 ≤ crossDag g d r0 r1 flip := by
                  unfold crossDag; rw [countP_eq_sumNat]
                  have hle := sumNat_le (fun z : Fin d.size => (if z = i then 1 else 0) + (if z = j then 1 else 0))
                    (fun z => if d.isJoin z && isDCrossPair r0.val r1.val flip (evalDagRef x0 d (Nat.le_of_lt z.isLt) (d.lhs z))
                      (evalDagRef x0 d (Nat.le_of_lt z.isLt) (d.rhs z)) then 1 else 0)
                    (List.finRange d.size)
                    (fun z _ => by
                      by_cases hz1 : z = i; subst hz1; simp [hne_ij, hji, hcr_i]
                      by_cases hz2 : z = j; subst hz2; dsimp only [r0, r1]; simp [hz1, hjj, hcr_j]; simp [hz1, hz2])
                  rw [sumNat_add, sumNat_ite_eq_of_mem i 1 _ (List.nodup_finRange _) (List.mem_finRange i),
                      sumNat_ite_eq_of_mem j 1 _ (List.nodup_finRange _) (List.mem_finRange j)] at hle; omega
                have := hcr1 r0 r1 hlt01 flip; omega
          have ⟨ha1, ha2, hnej⟩ := hd.pruned.join_atoms i hji
          intro heq; dsimp only [φ] at heq
          have hjm := (mergeMkMap_eq_of_not_cross hne_oXY.symm fl _ _ hnc).2
          rw [heq, Mk.join_self, Mk.join_ne_atoms _ _ ha1 ha2 hnej] at hjm
          have hat := mergeMkMap_isCarrierAtom oY oX fl ha1; rw [heq, ← hjm] at hat; cases hat)
        (fun _ hu => mergeMkMap_isCarrierAtom oY oX fl hu)
        qE.val qE.isLt hqE_lt (depFromGate_lt_false d j qE.val hqE_lt)
      have hqE0 : evalDagGate x0 d qE.val qE.isLt = .top := by
        have ⟨ha1, ha2, hne⟩ := hd.pruned.join_atoms qE hqE.1
        rw [evalDagGate_eq x0 d qE, hqE.1]; simp only [ite_true]; exact Mk.join_ne_atoms _ _ ha1 ha2 hne
      rw [hmap, hqE0]; rfl
    apply hmerge_inUp_contra fl (.atom oX (!sX)) trivial
    intro u hju
    rcases classify_join_gate g d hd.pruned u hju with ⟨r, hr⟩ | heb | ⟨ra, rb, fl', hlt', hcru⟩
    · have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms u hju
      cases hl : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.lhs u) with
      | bot | top => rw [hl] at ha1; cases ha1
      | neut => rw [hl] at hr; cases hr
      | atom o1 s1 =>
          cases hr' : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.rhs u) with
          | bot | top => rw [hr'] at ha2; cases ha2
          | neut => rw [hl, hr'] at hr; cases hr
          | atom o2 s2 =>
              rw [hl, hr'] at hr; simp only [isDIntPair, decide_eq_true_eq] at hr
              rcases hr_all r with hrr | hrr
              · subst r
                have ho1 : o1 = oX := Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact hr.1)
                have ho2 : o2 = oX := Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact hr.2.1)
                subst ho1; subst ho2
                by_cases hs1 : s1 = !sX
                · subst s1; right; left; dsimp only [mergeMkMap]; rw [ite_eq_right hne_oXY]
                · have hs2 : s2 = !sX := bool_other_eq hr.2.2 hs1
                  subst s2; right; right; dsimp only [mergeMkMap]; rw [ite_eq_right hne_oXY]
              · subst r
                have ho1 : o1 = oY := Fin.ext (by dsimp [oY, Cell.blockOrbit]; exact hr.1)
                have ho2 : o2 = oY := Fin.ext (by dsimp [oY, Cell.blockOrbit]; exact hr.2.1)
                subst ho1; subst ho2
                by_cases hs1 : xor s1 fl = !sX
                · right; left; dsimp only [mergeMkMap]; rw [ite_eq_left rfl, hs1]
                · have hs2 : xor s2 fl = !sX := bool_xor_other_eq hr.2.2 hs1
                  right; right; dsimp only [mergeMkMap]; rw [ite_eq_left rfl, hs2]
    · have huq := hqE_uniq u hju heb; subst u; exact Or.inl hqE_top
    · have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms u hju
      cases hl : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.lhs u) with
      | bot | top => rw [hl] at ha1; cases ha1
      | neut => rw [hl] at hcru; cases hcru
      | atom o1 s1 =>
          cases hr' : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.rhs u) with
          | bot | top => rw [hr'] at ha2; cases ha2
          | neut => rw [hl, hr'] at hcru; cases hcru
          | atom o2 s2 =>
              rw [hl, hr'] at hcru; simp only [isDCrossPair, decide_eq_true_eq] at hcru
              by_cases h1x : o1 = oX
              · subst o1
                have h2y : o2 = oY := Fin.ext (by dsimp [oX, oY, Cell.blockOrbit, rY, r0, r1] at *; rcases hcru.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> by_cases h0 : rX.val = 0 <;> simp [h0] <;> omega)
                subst o2
                by_cases hs1 : s1 = !sX
                · subst s1; right; left; dsimp only [mergeMkMap]; rw [ite_eq_right hne_oXY]
                · by_cases hs2 : xor s2 fl = !sX
                  · right; right; dsimp only [mergeMkMap]; rw [ite_eq_left rfl, hs2]
                  · exfalso
                    have hsame_fl : fl' = flip := by
                      have hjx : xor (!sX) sb = flip ∨ xor sb (!sX) = flip := by
                        rcases hj_ab with ⟨hjl, hjr⟩ | ⟨hjl, hjr⟩
                        · rw [hjl, hjr] at hcr_j; simp only [isDCrossPair, decide_eq_true_eq] at hcr_j; exact Or.inl hcr_j.2
                        · rw [hjl, hjr] at hcr_j; simp only [isDCrossPair, decide_eq_true_eq] at hcr_j; exact Or.inr hcr_j.2
                      exact bool_cross_flip_eq rfl hs1 hs2 hjx hcru.2
                    have hra0 : ra = r0 := Fin.ext (by have := rb.isLt; dsimp [r0]; omega)
                    have hrb1 : rb = r1 := Fin.ext (by have := rb.isLt; dsimp [r1]; omega)
                    subst ra; subst rb; subst fl'
                    have hne_uj : u ≠ j := fun h => by
                      subst u; rcases hj_ab with ⟨hjl, _⟩ | ⟨hjl, _⟩
                      · rw [hl] at hjl; injection hjl with _ hss; exact hs1 hss
                      · rw [hl] at hjl; injection hjl with ho _; exact hne_oXY ho
                    have h2 : 2 ≤ crossDag g d r0 r1 flip := by
                      unfold crossDag; rw [countP_eq_sumNat]
                      have hle := sumNat_le (fun z : Fin d.size => (if z = u then 1 else 0) + (if z = j then 1 else 0))
                        (fun z => if d.isJoin z && isDCrossPair r0.val r1.val flip (evalDagRef x0 d (Nat.le_of_lt z.isLt) (d.lhs z))
                          (evalDagRef x0 d (Nat.le_of_lt z.isLt) (d.rhs z)) then 1 else 0)
                        (List.finRange d.size)
                        (fun z _ => by
                          by_cases hz1 : z = u
                          · subst hz1; simp [hne_uj, hju, hl, hr', isDCrossPair, hcru.1, hcru.2]
                          · by_cases hz2 : z = j
                            · subst hz2; dsimp only [r0, r1]; simp [hz1, hjj, hcr_j]
                            · simp [hz1, hz2])
                      rw [sumNat_add, sumNat_ite_eq_of_mem u 1 _ (List.nodup_finRange _) (List.mem_finRange u),
                          sumNat_ite_eq_of_mem j 1 _ (List.nodup_finRange _) (List.mem_finRange j)] at hle; omega
                    have := hcr1 r0 r1 hlt01 flip; omega
              · have h1y : o1 = oY := Fin.ext (by
                  have h1x' : o1.val ≠ rX.val := fun h => h1x (Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact h))
                  dsimp [oY, Cell.blockOrbit, rY, r0, r1]; rcases hcru.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> by_cases h0 : rX.val = 0 <;> simp [h0] <;> omega)
                have h2x : o2 = oX := Fin.ext (by
                  have h1x' : o1.val ≠ rX.val := fun h => h1x (Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact h))
                  dsimp [oX, Cell.blockOrbit]; rcases hcru.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> by_cases h0 : rX.val = 0 <;> omega)
                subst o1; subst o2
                by_cases hs2 : s2 = !sX
                · subst s2; right; right; dsimp only [mergeMkMap]; rw [ite_eq_right hne_oXY]
                · by_cases hs1 : xor s1 fl = !sX
                  · right; left; dsimp only [mergeMkMap]; rw [ite_eq_left rfl, hs1]
                  · exfalso
                    have hsame_fl : fl' = flip := by
                      have hjx : xor (!sX) sb = flip ∨ xor sb (!sX) = flip := by
                        rcases hj_ab with ⟨hjl, hjr⟩ | ⟨hjl, hjr⟩
                        · rw [hjl, hjr] at hcr_j; simp only [isDCrossPair, decide_eq_true_eq] at hcr_j; exact Or.inl hcr_j.2
                        · rw [hjl, hjr] at hcr_j; simp only [isDCrossPair, decide_eq_true_eq] at hcr_j; exact Or.inr hcr_j.2
                      exact bool_cross_flip_eq_sym rfl hs1 hs2 hjx hcru.2
                    have hra0 : ra = r0 := Fin.ext (by have := rb.isLt; dsimp [r0]; omega)
                    have hrb1 : rb = r1 := Fin.ext (by have := rb.isLt; dsimp [r1]; omega)
                    subst ra; subst rb; subst fl'
                    have hne_uj : u ≠ j := fun h => by
                      subst u; rcases hj_ab with ⟨_, hjr⟩ | ⟨_, hjr⟩
                      · rw [hr'] at hjr; injection hjr with ho _; exact hne_oXY ho
                      · rw [hr'] at hjr; injection hjr with _ hss; exact hs2 hss
                    have h2 : 2 ≤ crossDag g d r0 r1 flip := by
                      unfold crossDag; rw [countP_eq_sumNat]
                      have hle := sumNat_le (fun z : Fin d.size => (if z = u then 1 else 0) + (if z = j then 1 else 0))
                        (fun z => if d.isJoin z && isDCrossPair r0.val r1.val flip (evalDagRef x0 d (Nat.le_of_lt z.isLt) (d.lhs z))
                          (evalDagRef x0 d (Nat.le_of_lt z.isLt) (d.rhs z)) then 1 else 0)
                        (List.finRange d.size)
                        (fun z _ => by
                          by_cases hz1 : z = u
                          · subst hz1; simp [hne_uj, hju, hl, hr', isDCrossPair, hcru.1, hcru.2]
                          · by_cases hz2 : z = j
                            · subst hz2; dsimp only [r0, r1]; simp [hz1, hjj, hcr_j]
                            · simp [hz1, hz2])
                      rw [sumNat_add, sumNat_ite_eq_of_mem u 1 _ (List.nodup_finRange _) (List.mem_finRange u),
                          sumNat_ite_eq_of_mem j 1 _ (List.nodup_finRange _) (List.mem_finRange j)] at hle; omega
                    have := hcr1 r0 r1 hlt01 flip; omega
  exact ⟨hj_lt, by rcases hj_ab with ⟨h, _⟩ | ⟨_, h⟩; exact Or.inl h; exact Or.inr h⟩

/-- **Theorem E Steps 1–2 (Reusable for BOTH `b = 2, h ≥ 1` AND Theorem F `b = 2, h = 0` with constant `e`)**:
    In ANY target-pruned `IsLeafP` guard `d : Dag (n + p)` with `b = 2`, it is IMPOSSIBLE to have
    `eBDag g d = 1`, `totalCrossJoins g d = 2`, `dIntDag = 1` in both blocks, and `excessTopFanout ≤ 1`! -/
theorem theorem_E_steps12_no_one_each {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hlp : d.IsLeafP) (hb : g.blocks = 2)
    {o : Fin d.size} {fo : Bool} (ho : d.out = .gate o fo)
    (heB1 : eBDag g d = 1) (hcr2 : totalCrossJoins g d = 2)
    (hd0 : dIntDag g d ⟨0, by omega⟩ = 1) (hd1 : dIntDag g d ⟨1, by omega⟩ = 1)
    (hFle1 : excessTopFanout (embed (padNeut p g.rep)) d o ≤ 1) : False := by
  let x0 := embed (padNeut p g.rep)
  obtain ⟨qE, rX, rY, sX, hneXY, hqEj, hqE_eb, hqE_arms, hqE_uniq, hcr_spec⟩ :=
    theorem_E_step1_cross_before_neutral g d hd hlp hb heB1 hcr2
  have hr_all : ∀ r : Fin g.blocks, r = rX ∨ r = rY := fun r => by
    by_cases h : r = rX; exact Or.inl h
    right; apply Fin.ext
    have h1 : r.val ≠ rX.val := fun h' => h (Fin.ext h')
    have h2 : rX.val ≠ rY.val := fun h' => hneXY (Fin.ext h')
    have := r.isLt; have := rX.isLt; have := rY.isLt; omega
  have hd_eq1 : ∀ r : Fin g.blocks, dIntDag g d r = 1 := fun r => by
    by_cases h0 : r.val = 0
    · have : r = ⟨0, by omega⟩ := Fin.ext h0; rw [this]; exact hd0
    · have : r = ⟨1, by omega⟩ := Fin.ext (by have := r.isLt; dsimp only; omega); rw [this]; exact hd1
  let oX := g.blockOrbit rX
  let oY := g.blockOrbit rY
  have hneXY_val : rX.val ≠ rY.val := fun h => hneXY (Fin.ext h)
  have hne_oXY : oX ≠ oY := fun h => hneXY (Fin.ext (by have := congrArg Fin.val h; dsimp [oX, oY, Cell.blockOrbit] at this; exact this))
  obtain ⟨qX, _, hqX⟩ := (countP_pos_iff_exists _ _).mp (by rw [hd_eq1 rX]; omega : 0 < dIntDag g d rX)
  obtain ⟨qY, _, hqY⟩ := (countP_pos_iff_exists _ _).mp (by rw [hd_eq1 rY]; omega : 0 < dIntDag g d rY)
  simp only [Bool.and_eq_true] at hqX hqY
  have hint_uniq : ∀ (r : Fin g.blocks) (q j : Fin d.size), d.isJoin q = true → d.isJoin j = true →
      isDIntPair r.val (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q)) (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q)) = true →
      isDIntPair r.val (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j)) (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) = true →
      j = q := by
    intro r q j hqq hjj hiq hij; by_cases h : j = q; exact h; exfalso
    have h2 : 2 ≤ dIntDag g d r := by
      unfold dIntDag; rw [countP_eq_sumNat]
      have hle := sumNat_le (fun i : Fin d.size => (if i = j then 1 else 0) + (if i = q then 1 else 0))
        (fun i => if d.isJoin i && isDIntPair r.val (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
          (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) then 1 else 0)
        (List.finRange d.size)
        (fun i _ => by
          by_cases h1 : i = j
          · subst h1; simp [h, hjj, hij]
          · by_cases h2 : i = q
            · subst h2; dsimp only [x0] at hiq; simp only [h1, ite_false, ite_true, hqq, Bool.true_and, Nat.zero_add]; rw [hiq]; simp
            · simp [h1, h2])
      rw [sumNat_add, sumNat_ite_eq_of_mem j 1 _ (List.nodup_finRange _) (List.mem_finRange j),
          sumNat_ite_eq_of_mem q 1 _ (List.nodup_finRange _) (List.mem_finRange q)] at hle; omega
    have := hd_eq1 r; omega
  have hcr_norm : ∀ (j : Fin d.size), d.isJoin j = true → ∀ r1 r2 : Fin g.blocks, r1.val < r2.val → ∀ flip : Bool,
      isDCrossPair r1.val r2.val flip (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j)) (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) = true →
      j.val < qE.val ∧
      (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j) = .atom oX (!sX) ∨
       evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j) = .atom oX (!sX)) := by
    intro j hjj r1 r2 hlt12 flip hcr
    have h1 : r1.val = 0 := by have := r2.isLt; omega
    have h2 : r2.val = 1 := by have := r2.isLt; omega
    rw [h1, h2] at hcr; exact hcr_spec j hjj flip hcr
  -- Helper: `Mk.inUp .neut` contradiction under `eraseMkMap (g.blockOrbit r_er)`!
  have herase_inUp_contra : ∀ (r_er r_kp : Fin g.blocks), r_er ≠ r_kp →
      (∀ (j : Fin d.size), d.isJoin j = true →
        evalDagGate (embed (padNeut p (fun v => eraseAtomMap (g.blockOrbit r_er) (g.rep v)))) d j.val j.isLt = .top ∨
        eraseMkMap (g.blockOrbit r_er) (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j)) = .neut ∨
        eraseMkMap (g.blockOrbit r_er) (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) = .neut) → False := by
    intro r_er r_kp hne_ek hj_ok
    let oi := g.blockOrbit r_er
    have hne_ok : g.blockOrbit r_kp ≠ oi := fun h => hne_ek (Fin.ext (by have := congrArg Fin.val h; dsimp [oi, Cell.blockOrbit] at this; exact this.symm))
    let xw : Word k n := fun v => eraseAtomMap oi (g.rep v)
    let xw' := embed (padNeut p xw)
    let φ := eraseMkMap oi
    have hbot : evalDag xw' d = .bot := by
      apply hd.bot_off xw
      · exact not_match_of_support_diff g (i := g.repCoord r_er)
          (Or.inl ⟨by simp [xw, eraseAtomMap, g.repCoord_val r_er, oi, Cell.blockOrbit], by rw [g.repCoord_val r_er]; intro h; cases h⟩)
      · exact not_disjoint_of_supp_some g (g.repCoord_inB_false r_kp)
          (by have hne' : (⟨r_kp.val, Nat.lt_of_lt_of_le r_kp.isLt (nonfixed_block_count_le g)⟩ : Fin k) ≠ oi := hne_ok
              simp [xw, eraseAtomMap, g.repCoord_val r_kp, hne'])
    exact leafP_inUp_contra_of_map g d hd.pruned hlp xw' hbot φ (eraseMkMap_invPBool oi)
      (fun v => by simp only [xw', embed, padNeut]; split; exact (eraseMkMap_embedAtom oi _).symm; rfl)
      .neut trivial hj_ok
  -- (a) Prove `qY.val < qX.val` via erasing `Y`!
  have hqY_iso : IsIsolatedJoin g d qY :=
    isolated_of_unique_internal_join g d hd (by omega) rY qY hqY.1 hqY.2 (hd_eq1 rY) (fun j hjj hje => by
      rw [hqE_uniq j hjj hje]
      rcases hqE_arms with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact ⟨(fun _ h => by rw [hl] at h; cases h), (fun _ h => by rw [hr] at h; injection h with ho'; exact hne_oXY ho')⟩
      · exact ⟨(fun _ h => by rw [hl] at h; injection h with ho'; exact hne_oXY ho'), (fun _ h => by rw [hr] at h; cases h)⟩)
  have hqY_lt_qX : qY.val < qX.val := by
    by_cases hlt : qY.val < qX.val; exact hlt
    exfalso
    have hqX_lt : qX.val < qY.val := by
      have hne : qX ≠ qY := fun h => by
        subst h; have h1 := hqX.2; have h2 := hqY.2
        cases hl : evalDagRef x0 d (Nat.le_of_lt qX.isLt) (d.lhs qX) <;> cases hr : evalDagRef x0 d (Nat.le_of_lt qX.isLt) (d.rhs qX) <;>
          rw [hl, hr] at h1 h2 <;> simp [isDIntPair] at h1 h2
        exact hneXY (Fin.ext (h1.1.symm.trans h2.1))
      have hne' : qX.val ≠ qY.val := fun h => hne (Fin.ext h)
      omega
    -- Erase `Y`: `qY` is the ONLY join collapsed by `eraseMkMap oY`, so `qX < qY` evaluates to `.top`!
    obtain ⟨xw, c, _, _, _, hpres, _⟩ := hqY_iso
    -- Directly evaluate `qX` under `eraseMkMap oY` (no join `< qY` collapses!):
    let xwY : Word k n := fun v => eraseAtomMap oY (g.rep v)
    have hqX_top : evalDagGate (embed (padNeut p xwY)) d qX.val qX.isLt = .top := by
      have hmap := eval_eq_map_pruned_of_not_dep (xw := embed (padNeut p xwY)) hd.pruned (eraseMkMap oY) rfl (eraseMkMap_invPBool oY)
        (fun v => by simp only [embed, padNeut]; split; exact (eraseMkMap_embedAtom oY _).symm; rfl)
        qY qY.val (Nat.le_of_lt qY.isLt)
        (fun i hilt hji _ => by
          have hne_iy : i ≠ qY := fun h => by subst h; omega
          have ⟨ha1, ha2, hnej⟩ := hd.pruned.join_atoms i hji
          rcases classify_join_gate g d hd.pruned i hji with ⟨r, hr⟩ | heb | ⟨ra, rb, fl', hlt', hcru⟩
          · rcases hr_all r with hrr | hrr
            · subst r
              cases hl : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) <;> cases hr' : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) <;>
                try (rw [hl] at ha1; cases ha1) <;> try (rw [hr'] at ha2; cases ha2) <;> try (rw [hl, hr'] at hr; cases hr)
              rw [hl, hr'] at hr; simp only [isDIntPair, decide_eq_true_eq] at hr
              rename_i o1 s1 o2 s2
              have h1 : o1 ≠ oY := fun h => hne_oXY (Fin.ext (by have hv := congrArg Fin.val h; dsimp [oX, oY, Cell.blockOrbit] at hv ⊢; omega))
              have h2 : o2 ≠ oY := fun h => hne_oXY (Fin.ext (by have hv := congrArg Fin.val h; dsimp [oX, oY, Cell.blockOrbit] at hv ⊢; omega))
              dsimp only [eraseMkMap]; rw [ite_eq_right h1, ite_eq_right h2]; intro he; rw [hl, hr'] at hnej; exact hnej he
            · subst r; exact absurd (hint_uniq rY qY i hqY.1 hji hqY.2 hr) hne_iy
          · rw [hqE_uniq i hji heb]
            rcases hqE_arms with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr] <;> (dsimp only [eraseMkMap]; rw [ite_eq_right hne_oXY]; intro h; cases h)
          · cases hl : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) <;> cases hr' : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) <;>
              try (rw [hl] at ha1; cases ha1) <;> try (rw [hr'] at ha2; cases ha2) <;> try (rw [hl, hr'] at hcru; cases hcru)
            rw [hl, hr'] at hcru; simp only [isDCrossPair, decide_eq_true_eq] at hcru
            rename_i o1 s1 o2 s2
            by_cases h1 : o1 = oY
            · subst h1
              have h2 : o2 ≠ oY := fun h => by subst h; rcases hcru.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
              dsimp only [eraseMkMap]; rw [ite_eq_left rfl, ite_eq_right h2]; intro h; cases h
            · have h2 : o2 = oY := by
                apply Fin.ext; dsimp [oY, Cell.blockOrbit] at *
                have h1' : o1.val ≠ rY.val := fun h => h1 (Fin.ext h)
                have := rY.isLt; have := ra.isLt; have := rb.isLt
                rcases hcru.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
              subst h2; dsimp only [eraseMkMap]; rw [ite_eq_right h1, ite_eq_left rfl]; intro h; cases h)
        (fun _ hu => eraseMkMap_isCarrierAtom oY hu)
        qX.val qX.isLt hqX_lt (depFromGate_lt_false d qY qX.val hqX_lt)
      have hqX0 : evalDagGate x0 d qX.val qX.isLt = .top := by
        have ⟨ha1, ha2, hne⟩ := hd.pruned.join_atoms qX hqX.1
        rw [evalDagGate_eq x0 d qX, hqX.1]; simp only [ite_true]; exact Mk.join_ne_atoms _ _ ha1 ha2 hne
      rw [hmap, hqX0]; rfl
    apply herase_inUp_contra rY rX hneXY.symm
    intro u hju
    rcases classify_join_gate g d hd.pruned u hju with ⟨r, hr⟩ | heb | ⟨ra, rb, fl', hlt', hcru⟩
    · rcases hr_all r with hrr | hrr
      · subst r; rw [hint_uniq rX qX u hqX.1 hju hqX.2 hr]; exact Or.inl hqX_top
      · subst r
        have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms u hju
        cases hl : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.lhs u) <;> cases hr' : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.rhs u) <;>
          try (rw [hl] at ha1; cases ha1) <;> try (rw [hr'] at ha2; cases ha2) <;> try (rw [hl, hr'] at hr; cases hr)
        rw [hl, hr'] at hr; simp only [isDIntPair, decide_eq_true_eq] at hr
        rename_i o1 s1 o2 s2
        have h1 : o1 = oY := Fin.ext (by dsimp [oY, Cell.blockOrbit]; exact hr.1)
        right; left; dsimp only [eraseMkMap]; rw [ite_eq_left h1]
    · rw [hqE_uniq u hju heb]
      rcases hqE_arms with ⟨hl, _⟩ | ⟨_, hr⟩
      · right; left; rw [hl]; rfl
      · right; right; rw [hr]; rfl
    · have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms u hju
      cases hl : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.lhs u) <;> cases hr' : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.rhs u) <;>
        try (rw [hl] at ha1; cases ha1) <;> try (rw [hr'] at ha2; cases ha2) <;> try (rw [hl, hr'] at hcru; cases hcru)
      rw [hl, hr'] at hcru; simp only [isDCrossPair, decide_eq_true_eq] at hcru
      rename_i o1 s1 o2 s2
      by_cases h1 : o1 = oY
      · subst h1; right; left; dsimp only [eraseMkMap]; rw [ite_eq_left rfl]
      · have h2 : o2 = oY := by
          apply Fin.ext; dsimp [oY, Cell.blockOrbit] at *
          have h1' : o1.val ≠ rY.val := fun h => h1 (Fin.ext h)
          rcases hcru.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> (have := rY.isLt; have := ra.isLt; have := rb.isLt; omega)
        subst h2; right; right; dsimp only [eraseMkMap]; rw [ite_eq_left rfl]
  -- (b) Prove `qE.val < qY.val` via erasing `X`!
  have hqE_lt_qY : qE.val < qY.val := by
    by_cases hlt : qE.val < qY.val; exact hlt
    exfalso
    have hqY_lt : qY.val < qE.val := by
      have hne : qY ≠ qE := fun h => by
        subst qY; rcases hqE_arms with ⟨hl, _⟩ | ⟨_, hr⟩
        · rw [hl] at hqY; cases hqY.2
        · have h2 := hqY.2; rw [hr] at h2
          cases h_l : evalDagRef x0 d (Nat.le_of_lt qE.isLt) (d.lhs qE) <;> rw [h_l] at h2 <;> cases h2
      have hne' : qY.val ≠ qE.val := fun h => hne (Fin.ext h)
      omega
    -- Erase `X`: NO join `< qY` collapses (since `qY < qX` AND `qY < qE`), so `qY` evaluates to `.top`!
    -- Meanwhile EVERY other join (`qX`, `qE`, and every cross join) has an `X`-arm mapping to `.neut`!
    let xwX : Word k n := fun v => eraseAtomMap oX (g.rep v)
    have hqY_top : evalDagGate (embed (padNeut p xwX)) d qY.val qY.isLt = .top := by
      have hmap := eval_eq_map_pruned_of_not_dep (xw := embed (padNeut p xwX)) hd.pruned (eraseMkMap oX) rfl (eraseMkMap_invPBool oX)
        (fun v => by simp only [embed, padNeut]; split; exact (eraseMkMap_embedAtom oX _).symm; rfl)
        qY qY.val (Nat.le_of_lt qY.isLt)
        (fun i hilt hji _ => by
          have hne_iE : i ≠ qE := fun h => by subst i; omega
          have hne_iX : i ≠ qX := fun h => by subst i; omega
          have hne_iY : i ≠ qY := fun h => by subst i; omega
          have ⟨ha1, ha2, hnej⟩ := hd.pruned.join_atoms i hji
          rcases classify_join_gate g d hd.pruned i hji with ⟨r, hr⟩ | heb | ⟨ra, rb, fl', hlt', hcru⟩
          · rcases hr_all r with hrr | hrr
            · subst r; exact absurd (hint_uniq rX qX i hqX.1 hji hqX.2 hr) hne_iX
            · subst r; exact absurd (hint_uniq rY qY i hqY.1 hji hqY.2 hr) hne_iY
          · exact absurd (hqE_uniq i hji heb) hne_iE
          · cases hl : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) <;> cases hr' : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) <;>
              try (rw [hl] at ha1; cases ha1) <;> try (rw [hr'] at ha2; cases ha2) <;> try (rw [hl, hr'] at hcru; cases hcru)
            rw [hl, hr'] at hcru; simp only [isDCrossPair, decide_eq_true_eq] at hcru
            rename_i o1 s1 o2 s2
            by_cases h1 : o1 = oX
            · subst h1
              have h2 : o2 ≠ oX := fun h => by subst h; rcases hcru.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
              dsimp only [eraseMkMap]; rw [ite_eq_left rfl, ite_eq_right h2]; intro h; cases h
            · have h2 : o2 = oX := by
                apply Fin.ext; dsimp [oX, Cell.blockOrbit] at *
                have h1' : o1.val ≠ rX.val := fun h => h1 (Fin.ext h)
                rcases hcru.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> (have := rX.isLt; have := ra.isLt; have := rb.isLt; omega)
              subst h2; dsimp only [eraseMkMap]; rw [ite_eq_right h1, ite_eq_left rfl]; intro h; cases h)
        (fun _ hu => eraseMkMap_isCarrierAtom oX hu)
      have hnd_ref : ∀ (ref : DagRef (n + p) qY.val), refDepFrom d qY ref = false := fun ref => by
        cases ref with | inp _ _ => rfl | gate u _ => exact depFromGate_lt_false d qY u.val u.isLt
      rw [evalDagGate_eq _ d qY, hqY.1]; simp only [ite_true]
      rw [evalRef_eq_map_of_not_dep (eraseMkMap oX) (eraseMkMap_invPBool oX)
            (fun v => by simp only [embed, padNeut]; split; exact (eraseMkMap_embedAtom oX _).symm; rfl) qY qY.val (Nat.le_of_lt qY.isLt) hmap (d.lhs qY) (hnd_ref _),
          evalRef_eq_map_of_not_dep (eraseMkMap oX) (eraseMkMap_invPBool oX)
            (fun v => by simp only [embed, padNeut]; split; exact (eraseMkMap_embedAtom oX _).symm; rfl) qY qY.val (Nat.le_of_lt qY.isLt) hmap (d.rhs qY) (hnd_ref _)]
      have ⟨ha1, ha2, hne⟩ := hd.pruned.join_atoms qY hqY.1
      have hqy := hqY.2
      cases hl : evalDagRef x0 d (Nat.le_of_lt qY.isLt) (d.lhs qY) <;> cases hr' : evalDagRef x0 d (Nat.le_of_lt qY.isLt) (d.rhs qY) <;>
        try (rw [hl] at ha1; cases ha1) <;> try (rw [hr'] at ha2; cases ha2) <;> try (rw [hl, hr'] at hqy; cases hqy)
      rw [hl, hr'] at hqy; simp only [isDIntPair, decide_eq_true_eq] at hqy
      rename_i o1 s1 o2 s2
      have h1 : o1 ≠ oX := fun h => hne_oXY (Fin.ext (by have hv := congrArg Fin.val h; dsimp [oX, oY, Cell.blockOrbit] at hv ⊢; omega))
      have h2 : o2 ≠ oX := fun h => hne_oXY (Fin.ext (by have hv := congrArg Fin.val h; dsimp [oX, oY, Cell.blockOrbit] at hv ⊢; omega))
      dsimp only [eraseMkMap]; rw [ite_eq_right h1, ite_eq_right h2]
      exact Mk.join_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial (by intro he; rw [hl, hr'] at hne; exact hne he)
    apply herase_inUp_contra rX rY hneXY
    intro u hju
    rcases classify_join_gate g d hd.pruned u hju with ⟨r, hr⟩ | heb | ⟨ra, rb, fl', hlt', hcru⟩
    · rcases hr_all r with hrr | hrr
      · subst r
        have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms u hju
        cases hl : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.lhs u) <;> cases hr' : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.rhs u) <;>
          try (rw [hl] at ha1; cases ha1) <;> try (rw [hr'] at ha2; cases ha2) <;> try (rw [hl, hr'] at hr; cases hr)
        rw [hl, hr'] at hr; simp only [isDIntPair, decide_eq_true_eq] at hr
        rename_i o1 s1 o2 s2
        have h1 : o1 = oX := Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact hr.1)
        right; left; dsimp only [eraseMkMap]; rw [ite_eq_left h1]
      · subst r; rw [hint_uniq rY qY u hqY.1 hju hqY.2 hr]; exact Or.inl hqY_top
    · rw [hqE_uniq u hju heb]
      rcases hqE_arms with ⟨hl, _⟩ | ⟨_, hr⟩
      · right; left; rw [hl]; rfl
      · right; right; rw [hr]; rfl
    · have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms u hju
      cases hl : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.lhs u) <;> cases hr' : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.rhs u) <;>
        try (rw [hl] at ha1; cases ha1) <;> try (rw [hr'] at ha2; cases ha2) <;> try (rw [hl, hr'] at hcru; cases hcru)
      rw [hl, hr'] at hcru; simp only [isDCrossPair, decide_eq_true_eq] at hcru
      rename_i o1 s1 o2 s2
      by_cases h1 : o1 = oX
      · subst h1; right; left; dsimp only [eraseMkMap]; rw [ite_eq_left rfl]
      · have h2 : o2 = oX := by
          apply Fin.ext; dsimp [oX, Cell.blockOrbit] at *
          have h1' : o1.val ≠ rX.val := fun h => h1 (Fin.ext h)
          rcases hcru.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> (have := rX.isLt; have := ra.isLt; have := rb.isLt; omega)
        subst h2; right; right; dsimp only [eraseMkMap]; rw [ite_eq_left rfl]
  -- Now we have exact join order: `qC0, qC1 < qE < qY < qX`!
  -- Thus `qY` is PENULTIMATE and `qX` is LAST!
  have hlast2 : ∀ i : Fin d.size, d.isJoin i = true → i.val ≤ qY.val ∨ i = qX := by
    intro i hji
    rcases classify_join_gate g d hd.pruned i hji with ⟨r, hr⟩ | heb | ⟨ra, rb, fl', hlt', hcru⟩
    · rcases hr_all r with hrr | hrr
      · subst r; right; exact hint_uniq rX qX i hqX.1 hji hqX.2 hr
      · subst r; left; rw [hint_uniq rY qY i hqY.1 hji hqY.2 hr]; exact Nat.le_refl _
    · left; rw [hqE_uniq i hji heb]; omega
    · left; have := (hcr_norm i hji ra rb hlt' fl' hcru).1; omega
  -- By `not_penultimate_of_isolated` on `qY`, SOME `.top`-target gate `t0 ∈ [qY, qX)` has `outdeg d t0 ≥ 2`!
  have hex_t0 : ∃ t0 : Fin d.size, qY.val ≤ t0.val ∧ t0.val < qX.val ∧
      evalDagGate x0 d t0.val t0.isLt = .top ∧ 2 ≤ outdeg d t0 := by
    rcases all_true_or_false (fun t : Fin d.size =>
        decide (¬ (qY.val ≤ t.val ∧ t.val < qX.val ∧ evalDagGate x0 d t.val t.isLt = .top ∧ 2 ≤ outdeg d t)))
        (List.finRange d.size) with hall | ⟨t0, _, ht0⟩
    · exfalso
      apply not_penultimate_of_isolated g d hd hlp qY qX hqY.1 hqX.1 hqY_lt_qX hlast2 _ hqY_iso
      intro t h1 h2 htt _
      have hnot := decide_eq_true_iff.mp (hall t (List.mem_finRange t))
      have hne_to : t ≠ o := fun h => by subst h; have := pruned_gate_le_out hd.pruned ho qX; omega
      have hpos := hd.pruned.outdeg_pos o fo ho t hne_to
      by_cases hge2 : 2 ≤ outdeg d t
      · exact absurd ⟨h1, h2, htt, hge2⟩ hnot
      · omega
    · simp only [decide_eq_false_iff_not] at ht0
      have hdec : qY.val ≤ t0.val ∧ t0.val < qX.val ∧ evalDagGate x0 d t0.val t0.isLt = .top ∧ 2 ≤ outdeg d t0 := by
        by_cases h1 : qY.val ≤ t0.val
        · by_cases h2 : t0.val < qX.val
          · by_cases h3 : evalDagGate x0 d t0.val t0.isLt = .top
            · by_cases h4 : 2 ≤ outdeg d t0
              · exact ⟨h1, h2, h3, h4⟩
              · exfalso; exact ht0 (fun h => h4 h.2.2.2)
            · exfalso; exact ht0 (fun h => h3 h.2.2.1)
          · exfalso; exact ht0 (fun h => h2 h.2.1)
        · exfalso; exact ht0 (fun h => h1 h.1)
      exact ⟨t0, hdec⟩
  obtain ⟨t0, ht0_ge, ht0_lt, ht0_top, ht0_od⟩ := hex_t0
  -- Since `excessTopFanout ≤ 1`, EVERY `.top`-target gate `t < qY` has `outdeg d t = 1`!
  have hout1_lt_qY : ∀ t : Fin d.size, t.val < qY.val → evalDagGate x0 d t.val t.isLt = .top → outdeg d t = 1 := by
    intro t htlt htt
    have hne_to : t ≠ o := fun h => by subst h; have := pruned_gate_le_out hd.pruned ho qX; omega
    have hne_t0 : t ≠ t0 := fun h => by subst h; omega
    have hne_t0o : t0 ≠ o := fun h => by subst h; have := pruned_gate_le_out hd.pruned ho qX; omega
    have hpos := hd.pruned.outdeg_pos o fo ho t hne_to
    by_cases hge2 : 2 ≤ outdeg d t
    · exfalso
      have htwo := sumNat_le
        (fun i : Fin d.size =>
          (if i = t then outdeg d t - 1 else 0) + (if i = t0 then outdeg d t0 - 1 else 0))
        (fun i => if i ≠ o ∧ evalDagGate x0 d i.val i.isLt = .top then outdeg d i - 1 else 0)
        (List.finRange d.size)
        (fun i _ => by
          by_cases h1 : i = t
          · subst h1; simp [hne_t0, hne_to, htt]
          · by_cases h2 : i = t0
            · subst h2; simp [h1, hne_t0o, ht0_top]
            · simp [h1, h2])
      rw [sumNat_add, sumNat_ite_eq_of_mem t _ _ (List.nodup_finRange _) (List.mem_finRange t),
          sumNat_ite_eq_of_mem t0 _ _ (List.nodup_finRange _) (List.mem_finRange t0)] at htwo
      unfold excessTopFanout at hFle1
      dsimp only [x0] at htwo; omega
    · omega
  -- Apply `local_top_fanout_one_taint` to `qE` on `[qE, qY)`!
  have hqE_top : evalDagGate x0 d qE.val qE.isLt = .top := by
    have ⟨ha1, ha2, hne⟩ := hd.pruned.join_atoms qE hqEj
    rw [evalDagGate_eq x0 d qE, hqEj]; simp only [ite_true]; exact Mk.join_ne_atoms _ _ ha1 ha2 hne
  have hno_join_EY : ∀ i : Fin d.size, qE.val < i.val → i.val < qY.val → d.isJoin i = true → depFromGate d qE i.val = false := by
    intro i h1 h2 hji; exfalso
    rcases classify_join_gate g d hd.pruned i hji with ⟨r, hr⟩ | heb | ⟨ra, rb, fl', hlt', hcru⟩
    · rcases hr_all r with hrr | hrr
      · subst r; have := hint_uniq rX qX i hqX.1 hji hqX.2 hr; subst i; omega
      · subst r; have := hint_uniq rY qY i hqY.1 hji hqY.2 hr; subst i; omega
    · have := hqE_uniq i hji heb; subst i; omega
    · have := (hcr_norm i hji ra rb hlt' fl' hcru).1; omega
  -- Helper: if BOTH arms of `qY` have `refDepFrom d qE = false`, then erasing `X` makes `qY = .top` -> contradiction!
  have hcontra_qY_indep : refDepFrom d qE (d.lhs qY) = false → refDepFrom d qE (d.rhs qY) = false → False := by
    intro hndl hndr
    let xwX : Word k n := fun v => eraseAtomMap oX (g.rep v)
    have hmap := eval_eq_map_pruned_of_not_dep (xw := embed (padNeut p xwX)) hd.pruned (eraseMkMap oX) rfl (eraseMkMap_invPBool oX)
      (fun v => by simp only [embed, padNeut]; split; exact (eraseMkMap_embedAtom oX _).symm; rfl)
      qE qY.val (Nat.le_of_lt qY.isLt)
      (fun i hilt hji hnd => by
        have hne_iE : i ≠ qE := fun h => by subst h; rw [depFromGate_self] at hnd; cases hnd
        have hne_iX : i ≠ qX := fun h => by subst h; omega
        have ⟨ha1, ha2, hnej⟩ := hd.pruned.join_atoms i hji
        rcases classify_join_gate g d hd.pruned i hji with ⟨r, hr⟩ | heb | ⟨ra, rb, fl', hlt', hcru⟩
        · rcases hr_all r with hrr | hrr
          · subst r; exact absurd (hint_uniq rX qX i hqX.1 hji hqX.2 hr) hne_iX
          · subst r; have := hint_uniq rY qY i hqY.1 hji hqY.2 hr; subst i; omega
        · exact absurd (hqE_uniq i hji heb) hne_iE
        · cases hl : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) <;> cases hr' : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) <;>
            try (rw [hl] at ha1; cases ha1) <;> try (rw [hr'] at ha2; cases ha2) <;> try (rw [hl, hr'] at hcru; cases hcru)
          rw [hl, hr'] at hcru; simp only [isDCrossPair, decide_eq_true_eq] at hcru
          rename_i o1 s1 o2 s2
          by_cases h1 : o1 = oX
          · subst h1; have h2 : o2 ≠ oX := fun h => by subst h; rcases hcru.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
            dsimp only [eraseMkMap]; rw [ite_eq_left rfl, ite_eq_right h2]; intro h; cases h
          · have h2 : o2 = oX := by
              apply Fin.ext; dsimp [oX, Cell.blockOrbit] at *; have h1' : o1.val ≠ rX.val := fun h => h1 (Fin.ext h)
              rcases hcru.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> (have := rX.isLt; have := ra.isLt; have := rb.isLt; omega)
            subst h2; dsimp only [eraseMkMap]; rw [ite_eq_right h1, ite_eq_left rfl]; intro h; cases h)
      (fun _ hu => eraseMkMap_isCarrierAtom oX hu)
    have hqY_top : evalDagGate (embed (padNeut p xwX)) d qY.val qY.isLt = .top := by
      rw [evalDagGate_eq _ d qY, hqY.1]; simp only [ite_true]
      rw [evalRef_eq_map_of_not_dep (eraseMkMap oX) (eraseMkMap_invPBool oX)
            (fun v => by simp only [embed, padNeut]; split; exact (eraseMkMap_embedAtom oX _).symm; rfl) qE qY.val (Nat.le_of_lt qY.isLt) hmap (d.lhs qY) hndl,
          evalRef_eq_map_of_not_dep (eraseMkMap oX) (eraseMkMap_invPBool oX)
            (fun v => by simp only [embed, padNeut]; split; exact (eraseMkMap_embedAtom oX _).symm; rfl) qE qY.val (Nat.le_of_lt qY.isLt) hmap (d.rhs qY) hndr]
      have ⟨ha1, ha2, hne⟩ := hd.pruned.join_atoms qY hqY.1
      have hqy := hqY.2
      cases hl : evalDagRef x0 d (Nat.le_of_lt qY.isLt) (d.lhs qY) <;> cases hr' : evalDagRef x0 d (Nat.le_of_lt qY.isLt) (d.rhs qY) <;>
        try (rw [hl] at ha1; cases ha1) <;> try (rw [hr'] at ha2; cases ha2) <;> try (rw [hl, hr'] at hqy; cases hqy)
      rw [hl, hr'] at hqy; simp only [isDIntPair, decide_eq_true_eq] at hqy
      rename_i o1 s1 o2 s2
      have h1 : o1 ≠ oX := fun h => hne_oXY (Fin.ext (by have hv := congrArg Fin.val h; dsimp [oX, oY, Cell.blockOrbit] at hv ⊢; omega))
      have h2 : o2 ≠ oX := fun h => hne_oXY (Fin.ext (by have hv := congrArg Fin.val h; dsimp [oX, oY, Cell.blockOrbit] at hv ⊢; omega))
      dsimp only [eraseMkMap]; rw [ite_eq_right h1, ite_eq_right h2]
      exact Mk.join_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial (by intro he; rw [hl, hr'] at hne; exact hne he)
    apply herase_inUp_contra rX rY hneXY
    intro u hju
    rcases classify_join_gate g d hd.pruned u hju with ⟨r, hr⟩ | heb | ⟨ra, rb, fl', hlt', hcru⟩
    · rcases hr_all r with hrr | hrr
      · subst r
        have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms u hju
        cases hl : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.lhs u) <;> cases hr' : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.rhs u) <;>
          try (rw [hl] at ha1; cases ha1) <;> try (rw [hr'] at ha2; cases ha2) <;> try (rw [hl, hr'] at hr; cases hr)
        rw [hl, hr'] at hr; simp only [isDIntPair, decide_eq_true_eq] at hr
        rename_i o1 s1 o2 s2
        have h1 : o1 = oX := Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact hr.1)
        right; left; dsimp only [eraseMkMap]; rw [ite_eq_left h1]
      · subst r; rw [hint_uniq rY qY u hqY.1 hju hqY.2 hr]; exact Or.inl hqY_top
    · rw [hqE_uniq u hju heb]
      rcases hqE_arms with ⟨hl, _⟩ | ⟨_, hr⟩
      · right; left; rw [hl]; rfl
      · right; right; rw [hr]; rfl
    · have hlt_u := (hcr_norm u hju ra rb hlt' fl' hcru).1
      have hu0 : evalDagGate x0 d u.val u.isLt = .top := by
        have ⟨ha1, ha2, hne⟩ := hd.pruned.join_atoms u hju
        rw [evalDagGate_eq x0 d u, hju]; simp only [ite_true]; exact Mk.join_ne_atoms _ _ ha1 ha2 hne
      left; rw [hmap u.val u.isLt (by omega) (depFromGate_lt_false d qE u.val hlt_u), hu0]; rfl
  rcases local_top_fanout_one_taint hd.pruned hlp qE hqE_top qY.val (Nat.le_of_lt qY.isLt) hqE_lt_qY
      hno_join_EY (fun t _ htlt htt _ => hout1_lt_qY t htlt htt) with
    ⟨hno_atom, ⟨_, _⟩⟩ | ⟨hno_esc, ⟨a0, ha0_at, hatom_col⟩⟩
  · -- Case (a): NO atom-target gate `< qY` depends on `qE` ⇒ BOTH arms of `qY` are independent of `qE`!
    have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms qY hqY.1
    have hnd : ∀ (ref : DagRef (n + p) qY.val), (evalDagRef x0 d (Nat.le_of_lt qY.isLt) ref).isCarrierAtom → refDepFrom d qE ref = false := by
      intro ref hrat; cases ref with
      | inp _ _ => rfl
      | gate u f =>
          dsimp only [refDepFrom]
          exact hno_atom ⟨u.val, Nat.lt_trans u.isLt qY.isLt⟩ u.isLt
            (fun ht => by have ht' : evalDagGate x0 d u.val (Nat.lt_trans u.isLt qY.isLt) = .top := ht; simp only [evalDagRef, ht', Mk.invPBool_top] at hrat; exact hrat)
    exact hcontra_qY_indep (hnd _ ha1) (hnd _ ha2)
  · -- Case (b): single-color capture `a0`!
    -- Choose merge `fl : Bool` of `oY` into `oX` so that `φ(a0) ≠ .atom oX (!sX)`!
    let fl : Bool :=
      match a0 with
      | .atom _ s => xor s sX
      | _ => false
    let φ := mergeMkMap oY oX fl
    have ha0_ne_x : φ a0 ≠ .atom oX (!sX) := by
      cases a0 with
      | bot | top => cases ha0_at
      | neut => simp [φ, mergeMkMap]
      | atom o' s' =>
          by_cases ho' : o' = oY
          · subst ho'; simp only [φ, fl, mergeMkMap, ite_true]
            intro h; injection h with _ hs; cases s' <;> cases sX <;> simp at hs
          · by_cases hx : o' = oX ∧ s' = !sX
            · -- Wait: if `a0 = .atom oX (!sX)`, then `a0 ∉ {y, Py}`, so BOTH arms of `qY` are independent of `qE`!
              exfalso
              have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms qY hqY.1
              have hqy := hqY.2
              have hnd_ne : ∀ (ref : DagRef (n + p) qY.val), ref.isLeafP →
                  (evalDagRef x0 d (Nat.le_of_lt qY.isLt) ref).isCarrierAtom →
                  evalDagRef x0 d (Nat.le_of_lt qY.isLt) ref ≠ .atom oX (!sX) → refDepFrom d qE ref = false := by
                intro ref hrl hrat hne'; cases ref with
                | inp _ _ => rfl
                | gate u f =>
                    dsimp only [DagRef.isLeafP] at hrl; subst hrl; dsimp only [refDepFrom]
                    simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hrat hne'
                    cases h1 : depFromGate d qE u.val with
                    | false => rfl
                    | true =>
                        exfalso
                        have heq := hatom_col ⟨u.val, Nat.lt_trans u.isLt qY.isLt⟩ u.isLt (fun ht => by rw [ht] at hrat; cases hrat) h1
                        exact hne' (by rw [heq, hx.1, hx.2])
              have hne_arms : evalDagRef x0 d (Nat.le_of_lt qY.isLt) (d.lhs qY) ≠ .atom oX (!sX) ∧
                  evalDagRef x0 d (Nat.le_of_lt qY.isLt) (d.rhs qY) ≠ .atom oX (!sX) := by
                cases hl : evalDagRef x0 d (Nat.le_of_lt qY.isLt) (d.lhs qY) <;> cases hr : evalDagRef x0 d (Nat.le_of_lt qY.isLt) (d.rhs qY) <;>
                  try (rw [hl, hr] at hqy; cases hqy)
                rw [hl, hr] at hqy; simp only [isDIntPair, decide_eq_true_eq] at hqy
                exact ⟨(fun h => by injection h with ho'' _; exact hne_oXY (Fin.ext (by have hv := congrArg Fin.val ho''; dsimp [oX, oY, Cell.blockOrbit] at hv ⊢; omega))),
                       (fun h => by injection h with ho'' _; exact hne_oXY (Fin.ext (by have hv := congrArg Fin.val ho''; dsimp [oX, oY, Cell.blockOrbit] at hv ⊢; omega)))⟩
              exact hcontra_qY_indep (hnd_ne _ (hlp.1 qY).1 ha1 hne_arms.1) (hnd_ne _ (hlp.1 qY).2 ha2 hne_arms.2)
            · simp only [φ, mergeMkMap, ho', ite_false]
              intro h; injection h with h1 h2; exact hx ⟨h1, h2⟩
    -- Now run `leafP_inUp_contra_of_map_cap` with `xAtom = .atom oX (!sX)` under `φ = mergeMkMap oY oX fl`!
    let xAtom : Mk k := .atom oX (!sX)
    let xw : Word k n := fun v => mergeAtomMap oY oX fl (g.rep v)
    let xw' := embed (padNeut p xw)
    have hbot : evalDag xw' d = .bot := by
      apply hd.bot_off xw
      · exact not_match_of_orbit_merge g hneXY.symm (g.repCoord_inBlock rY) (g.repCoord_inBlock rX) (o := oX) (s1 := fl) (s2 := false)
          (by have h1 : (⟨rY.val, Nat.lt_of_lt_of_le rY.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oY := rfl
              simp [xw, mergeAtomMap, g.repCoord_val rY, h1])
          (by have h2 : (⟨rX.val, Nat.lt_of_lt_of_le rX.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oX := rfl
              simp [xw, mergeAtomMap, g.repCoord_val rX, h2, hne_oXY])
      · exact not_disjoint_of_supp_some g (g.repCoord_inB_false rX)
          (by have h2 : (⟨rX.val, Nat.lt_of_lt_of_le rX.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oX := rfl
              simp [xw, mergeAtomMap, g.repCoord_val rX, h2, hne_oXY])
    refine leafP_inUp_contra_of_map_cap g d hd.pruned hlp ho qE qY hqE_lt_qY a0 hno_esc hatom_col
      xw' hbot φ (mergeMkMap_invPBool oY oX fl) rfl
      (fun v => by simp only [xw', embed, padNeut]; split; exact (mergeMkMap_embedAtom oY oX fl _).symm; rfl)
      xAtom trivial ha0_ne_x (fun j hjj hne_jE => ?_)
    rcases classify_join_gate g d hd.pruned j hjj with ⟨r, hr⟩ | heb | ⟨ra, rb, fl', hlt', hcru⟩
    · have ⟨ha1, ha2, _⟩ := hd.pruned.join_atoms j hjj
      cases hl : evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j) with
      | bot | top => rw [hl] at ha1; cases ha1
      | neut => rw [hl] at hr; cases hr
      | atom o1 s1 =>
          cases hr' : evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j) with
          | bot | top => rw [hr'] at ha2; cases ha2
          | neut => rw [hl, hr'] at hr; cases hr
          | atom o2 s2 =>
              rw [hl, hr'] at hr; simp only [isDIntPair, decide_eq_true_eq] at hr
              rcases hr_all r with hrr | hrr
              · subst r
                have ho1 : o1 = oX := Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact hr.1)
                have ho2 : o2 = oX := Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact hr.2.1)
                subst ho1; subst ho2
                by_cases hs1 : s1 = !sX
                · subst s1; left; dsimp only [φ, xAtom, mergeMkMap]; rw [ite_eq_right hne_oXY]
                · have hs2 : s2 = !sX := bool_other_eq hr.2.2 hs1
                  subst s2; right; dsimp only [φ, xAtom, mergeMkMap]; rw [ite_eq_right hne_oXY]
              · subst r
                have ho1 : o1 = oY := Fin.ext (by dsimp [oY, Cell.blockOrbit]; exact hr.1)
                have ho2 : o2 = oY := Fin.ext (by dsimp [oY, Cell.blockOrbit]; exact hr.2.1)
                subst ho1; subst ho2
                by_cases hs1 : xor s1 fl = !sX
                · left; dsimp only [φ, xAtom, mergeMkMap]; rw [ite_eq_left rfl, hs1]
                · have hs2 : xor s2 fl = !sX := bool_xor_other_eq hr.2.2 hs1
                  right; dsimp only [φ, xAtom, mergeMkMap]; rw [ite_eq_left rfl, hs2]
    · exact absurd (hqE_uniq j hjj heb) hne_jE
    · rcases (hcr_norm j hjj ra rb hlt' fl' hcru).2 with hl | hr
      · left; rw [hl]; dsimp only [φ, xAtom, mergeMkMap]; rw [ite_eq_right hne_oXY]
      · right; rw [hr]; dsimp only [φ, xAtom, mergeMkMap]; rw [ite_eq_right hne_oXY]

/-- **Theorem E (Pruned Core Lower Bound, all `p : Nat`)**:
    Every target-pruned `IsLeafP` guard `d' : Dag (n + p)` for `b = 2, h ≥ 1` satisfies
    `2 * g.mLen + g.hLen + 7 ≤ d'.size`. -/
theorem theorem_E_leafP_b2_mixed_lower_pruned {k n p : Nat} (g : Cell k n) (d' : Dag (n + p))
    (hpr : IsPrunedGuardPin g d') (hlp'd : d'.IsLeafP)
    (hb : g.blocks = 2) (hh : 1 ≤ g.hLen) :
    2 * g.mLen + g.hLen + 7 ≤ d'.size := by
  let x0 := embed (padNeut p g.rep)
  obtain ⟨o, fo, ho⟩ := hpr.pruned.out_gate
  have hex := leafP_excess_accounting g d' hpr hlp'd (by omega) ho
  dsimp only at hex
  have hI4 := lemma_I4_neutral_contrib g d' hpr hh
  have hcr := lemma_I5_cross_joins_ge g d' hpr
  rw [hb] at hcr
  let r0 : Fin g.blocks := ⟨0, by omega⟩
  let r1 : Fin g.blocks := ⟨1, by omega⟩
  have hfr : List.finRange g.blocks = [r0, r1] := by
    have hlen : (List.finRange g.blocks).length = 2 := by simp [hb]
    refine List.ext_getElem (by simp [hlen]) fun j h1 h2 => ?_
    have hj : j = 0 ∨ j = 1 := by simp at h2; omega
    rcases hj with rfl | rfl <;> apply Fin.ext <;> simp [r0, r1]
  have hd0_pos : 1 ≤ dIntDag g d' r0 := by have ⟨ht, _, hdt⟩ := (lemma_I3_block_contrib g d' hpr r0 (Or.inl (by omega))).1; omega
  have hd1_pos : 1 ≤ dIntDag g d' r1 := by have ⟨ht, _, hdt⟩ := (lemma_I3_block_contrib g d' hpr r1 (Or.inl (by omega))).1; omega
  have hlemA0 := (lemma_A_joint_signed_block_connectivity g d' hpr hlp'd r0 (Or.inl (by omega))).2.1
  have hlemA1 := (lemma_A_joint_signed_block_connectivity g d' hpr hlp'd r1 (Or.inl (by omega))).2.1
  have hbm := g.blocks_le_mLen
  have hD0_eq : 2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) = 2 * g.mLen + 4 := by rw [hb]; omega
  have hbb_eq : g.blocks * (g.blocks - 1) = 2 := by rw [hb]
  by_cases hlt : d'.size < 2 * g.mLen + g.hLen + 7
  · exfalso
    have hE_pos := eBDag_pos_of_hLen_pos g d' hpr hh
    have ⟨hng1, hng2, _, _⟩ := neutral_graph_decomp g d' hpr
    have hr0_nt : neutralTreeComponentCount g d' = 0 := by
      by_cases hr0' : neutralTreeComponentCount g d' = 0; exact hr0'
      exfalso
      have hr1' : 1 ≤ neutralTreeComponentCount g d' := by omega
      have h4 : 4 * neutralTreeComponentCount g d' ≤ eBDag g d' := by rw [hb] at hng2; omega
      omega
    have haB_ge : g.hLen ≤ aBDag g d' := by rw [hr0_nt, Nat.zero_add] at hng1; exact hng1
    have hE1 : eBDag g d' = 1 := by clear hI4; omega
    have hcr_eq : totalCrossJoins g d' = 2 := by clear hI4; omega
    have hsum_blk : sumNat (fun r => aClsDag g d' r + 2 * dIntDag g d' r - 2 * g.blockSize r) (List.finRange g.blocks) ≤ 1 := by clear hI4; omega
    have hF_le1 : excessTopFanout x0 d' o ≤ 1 := by dsimp only [x0]; clear hI4; omega
    have hblk_exp :
        sumNat (fun r => aClsDag g d' r + 2 * dIntDag g d' r - 2 * g.blockSize r) (List.finRange g.blocks) =
        (aClsDag g d' r0 + 2 * dIntDag g d' r0 - 2 * g.blockSize r0) +
        (aClsDag g d' r1 + 2 * dIntDag g d' r1 - 2 * g.blockSize r1) := by
      rw [hfr]; simp [sumNat]
    by_cases hboth1 : dIntDag g d' r0 = 1 ∧ dIntDag g d' r1 = 1
    · exact theorem_E_steps12_no_one_each g d' hpr hlp'd hb ho hE1 hcr_eq hboth1.1 hboth1.2 hF_le1
    · -- Step 3: `d_0 + d_1 = 3` and `F_top = 0`!
      have hd_sum3 : dIntDag g d' r0 + dIntDag g d' r1 = 3 := by
        by_cases hd0 : dIntDag g d' r0 = 1
        · have hd1_ne : dIntDag g d' r1 ≠ 1 := fun h => hboth1 ⟨hd0, h⟩
          clear hboth1 hI4; omega
        · clear hboth1 hI4; omega
      have hF0 : excessTopFanout x0 d' o = 0 := by dsimp only [x0]; clear hboth1 hI4; omega
      clear hboth1 hI4
      have ⟨_, hout_all⟩ := (lemma_I2_excess_zero_iff hpr.pruned ho).mp hF0
      obtain ⟨qE, rX, rY, sX, hneXY, hqEj, hqE_eb, hqE_arms, hqE_uniq, hcr_spec⟩ :=
        theorem_E_step1_cross_before_neutral g d' hpr hlp'd hb hE1 hcr_eq
      have hr_all : ∀ r : Fin g.blocks, r = rX ∨ r = rY := fun r => by
        by_cases h : r = rX; exact Or.inl h
        right; apply Fin.ext
        have h1 : r.val ≠ rX.val := fun h' => h (Fin.ext h')
        have h2 : rX.val ≠ rY.val := fun h' => hneXY (Fin.ext h')
        have := r.isLt; have := rX.isLt; have := rY.isLt; omega
      have hdXY_sum : dIntDag g d' rX + dIntDag g d' rY = 3 := by
        by_cases hx0 : rX.val = 0
        · have hx' : rX = r0 := Fin.ext hx0
          have hy' : rY = r1 := Fin.ext (by have := rY.isLt; have : rY.val ≠ rX.val := fun h => hneXY (Fin.ext h.symm); dsimp [r1]; omega)
          rw [hx', hy']; exact hd_sum3
        · have hx' : rX = r1 := Fin.ext (by have := rX.isLt; dsimp [r1]; omega)
          have hy' : rY = r0 := Fin.ext (by have := rY.isLt; have : rY.val ≠ rX.val := fun h => hneXY (Fin.ext h.symm); dsimp [r0]; omega)
          rw [hx', hy']; omega
      have hdX_pos : 1 ≤ dIntDag g d' rX := by have ⟨ht, _, hdt⟩ := (lemma_I3_block_contrib g d' hpr rX (Or.inl (by omega))).1; omega
      have hdY_pos : 1 ≤ dIntDag g d' rY := by have ⟨ht, _, hdt⟩ := (lemma_I3_block_contrib g d' hpr rY (Or.inl (by omega))).1; omega
      let oX := g.blockOrbit rX
      let oY := g.blockOrbit rY
      have hne_oXY : oX ≠ oY := fun h => hneXY (Fin.ext (by have := congrArg Fin.val h; dsimp [oX, oY, Cell.blockOrbit] at this; exact this))
      let xAtom : Mk k := .atom oX (!sX)
      let pxAtom : Mk k := .atom oX sX
      have hcr_norm : ∀ (j : Fin d'.size), d'.isJoin j = true → ∀ ra rb : Fin g.blocks, ra.val < rb.val → ∀ flip : Bool,
          isDCrossPair ra.val rb.val flip (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j)) (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = true →
          j.val < qE.val ∧
          (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j) = xAtom ∨
           evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j) = xAtom) := by
        intro j hjj ra rb hlt' flip hcr'
        have h1 : ra.val = 0 := by have := rb.isLt; omega
        have h2 : rb.val = 1 := by have := rb.isLt; omega
        rw [h1, h2] at hcr'; exact hcr_spec j hjj flip hcr'
      -- Bad neutral word `xw_n` isolating `qE` (sets all neutral coords to `.atom oX false`)!
      obtain ⟨v0, hv0⟩ := g.exists_neutral_of_hLen_pos hh
      let xw_n : Word k n := fun v => if g.inB v then some (oX, false) else g.rep v
      let xw_n' := embed (padNeut p xw_n)
      have hbot_n : evalDag xw_n' d' = .bot := by
        apply hpr.bot_off xw_n
        · exact not_match_of_support_diff g (i := v0) (Or.inr ⟨by simp [xw_n, hv0], g.embed_inB_true hv0⟩)
        · exact not_disjoint_of_supp_some g g.hj0 (by simp only [xw_n, g.hj0, Bool.false_eq_true, ite_false]; rw [Cell.j0, g.repCoord_val]; intro h; cases h)
      have hother_neb : ∀ j : Fin d'.size, d'.isJoin j = true → j ≠ qE →
          isEBPair (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j)) (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = false := by
        intro j hjj hne
        cases h : isEBPair (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j)) (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) with
        | false => rfl
        | true => exact absurd (hqE_uniq j hjj h) hne
      -- Every gate independent of `qE` with target `≠ .neut` keeps its EXACT target value at `xw_n'`!
      have hpres_n : ∀ (m : Nat) (hm : m < d'.size), depFromGate d' qE m = false →
          evalDagGate x0 d' m hm ≠ .neut → evalDagGate xw_n' d' m hm = evalDagGate x0 d' m hm := by
        intro m; induction m using Nat.strongRecOn with
        | ind m ih =>
            intro hm hnd hnn
            have hdeq := hnd; rw [depFromGate_eq d' qE ⟨m, hm⟩] at hdeq
            have hne_mq : m ≠ qE.val := by intro h; subst h; simp at hdeq
            simp only [hne_mq, ite_false, Bool.or_eq_false_iff] at hdeq
            have href : ∀ (ref : DagRef (n + p) m), refDepFrom d' qE ref = false →
                evalDagRef x0 d' (Nat.le_of_lt hm) ref ≠ .neut →
                evalDagRef xw_n' d' (Nat.le_of_lt hm) ref = evalDagRef x0 d' (Nat.le_of_lt hm) ref := by
              intro ref hrf hnnr; cases ref with
              | inp v f =>
                  simp only [evalDagRef, x0, xw_n', embed, padNeut] at hnnr ⊢
                  by_cases hv : v.val < n
                  · simp only [hv, dite_true] at hnnr ⊢
                    have hnb : g.inB ⟨v.val, hv⟩ = false := by
                      cases hb' : g.inB ⟨v.val, hv⟩; rfl
                      exfalso; exact hnnr (by rw [g.embed_inB_true hb', embedAtom, Mk.invPBool_neut])
                    simp [xw_n, hnb]
                  · exfalso; simp only [hv, dite_false, embedAtom, Mk.invPBool_neut] at hnnr; exact hnnr rfl
              | gate u f =>
                  simp only [evalDagRef] at hnnr ⊢
                  rw [ih u.val u.isLt (Nat.lt_trans u.isLt hm) hrf (fun h' => hnnr (by rw [h', Mk.invPBool_neut]))]
            rcases pruned_gate_cases hpr.pruned ⟨m, hm⟩ with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
            · have ⟨ha1, ha2, hnej⟩ := hpr.pruned.join_atoms ⟨m, hm⟩ hj
              have hneb := hother_neb ⟨m, hm⟩ hj (fun h => hne_mq (congrArg Fin.val h))
              have hln : evalDagRef x0 d' (Nat.le_of_lt hm) (d'.lhs ⟨m, hm⟩) ≠ .neut := fun hl => by
                cases hr : evalDagRef x0 d' (Nat.le_of_lt hm) (d'.rhs ⟨m, hm⟩) with
                | bot | top => rw [hr] at ha2; cases ha2
                | neut => rw [hl, hr] at hnej; exact hnej rfl
                | atom _ _ => rw [hl, hr] at hneb; cases hneb
              have hrn : evalDagRef x0 d' (Nat.le_of_lt hm) (d'.rhs ⟨m, hm⟩) ≠ .neut := fun hr => by
                cases hl : evalDagRef x0 d' (Nat.le_of_lt hm) (d'.lhs ⟨m, hm⟩) with
                | bot | top => rw [hl] at ha1; cases ha1
                | neut => rw [hl, hr] at hnej; exact hnej rfl
                | atom _ _ => rw [hl, hr] at hneb; cases hneb
              rw [evalDagGate_eq xw_n' d' ⟨m, hm⟩, evalDagGate_eq x0 d' ⟨m, hm⟩, hj, href _ hdeq.1 hln, href _ hdeq.2 hrn]
            · simp only [isMttGate, Bool.and_eq_true, decide_eq_true_eq] at hmtt
              rw [evalDagGate_eq xw_n' d' ⟨m, hm⟩, evalDagGate_eq x0 d' ⟨m, hm⟩,
                  href _ hdeq.1 (by rw [hmtt.1.2]; intro h; cases h), href _ hdeq.2 (by rw [hmtt.2]; intro h; cases h)]
            · simp only [isMtaGate, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hmta
              have hln : evalDagRef x0 d' (Nat.le_of_lt hm) (d'.lhs ⟨m, hm⟩) ≠ .neut := by
                rcases hmta.2 with ⟨hlt', _⟩ | ⟨_, hrt⟩
                · rw [hlt']; intro h; cases h
                · intro hl; apply hnn; rw [evalDagGate_eq x0 d' ⟨m, hm⟩, hmta.1]; simp only [Bool.false_eq_true, ite_false]; rw [hl, hrt, Mk.meet_top_right]
              have hrn : evalDagRef x0 d' (Nat.le_of_lt hm) (d'.rhs ⟨m, hm⟩) ≠ .neut := by
                rcases hmta.2 with ⟨hlt', _⟩ | ⟨_, hrt⟩
                · intro hr; apply hnn; rw [evalDagGate_eq x0 d' ⟨m, hm⟩, hmta.1]; simp only [Bool.false_eq_true, ite_false]; rw [hlt', hr, Mk.meet_top_left]
                · rw [hrt]; intro h; cases h
              rw [evalDagGate_eq xw_n' d' ⟨m, hm⟩, evalDagGate_eq x0 d' ⟨m, hm⟩, href _ hdeq.1 hln, href _ hdeq.2 hrn]
            · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmaa
              have hln : evalDagRef x0 d' (Nat.le_of_lt hm) (d'.lhs ⟨m, hm⟩) ≠ .neut := fun hl => by
                apply hnn; rw [evalDagGate_eq x0 d' ⟨m, hm⟩, hmaa.1.1.1]; simp only [Bool.false_eq_true, ite_false]; rw [hmaa.2, Mk.meet_self, ← hmaa.2, hl]
              rw [evalDagGate_eq xw_n' d' ⟨m, hm⟩, evalDagGate_eq x0 d' ⟨m, hm⟩, href _ hdeq.1 hln, href _ hdeq.2 (by rw [← hmaa.2]; exact hln)]
      have href_n : ∀ (m : Nat) (hm : m ≤ d'.size) (ref : DagRef (n + p) m), refDepFrom d' qE ref = false →
          evalDagRef x0 d' hm ref ≠ .neut → evalDagRef xw_n' d' hm ref = evalDagRef x0 d' hm ref := by
        intro m hm ref hrf hnnr; cases ref with
        | inp v f =>
            simp only [evalDagRef, x0, xw_n', embed, padNeut] at hnnr ⊢
            by_cases hv : v.val < n
            · simp only [hv, dite_true] at hnnr ⊢
              have hnb : g.inB ⟨v.val, hv⟩ = false := by
                cases hb' : g.inB ⟨v.val, hv⟩; rfl
                exfalso; exact hnnr (by rw [g.embed_inB_true hb', embedAtom, Mk.invPBool_neut])
              simp [xw_n, hnb]
            · exfalso; simp only [hv, dite_false, embedAtom, Mk.invPBool_neut] at hnnr; exact hnnr rfl
        | gate u f =>
            simp only [evalDagRef] at hnnr ⊢
            rw [hpres_n u.val (Nat.lt_of_lt_of_le u.isLt hm) hrf (fun h' => hnnr (by rw [h', Mk.invPBool_neut]))]
      have hqE_top : evalDagGate x0 d' qE.val qE.isLt = .top := by
        have ⟨ha1, ha2, hne⟩ := hpr.pruned.join_atoms qE hqEj
        rw [evalDagGate_eq x0 d' qE, hqEj]; simp only [ite_true]; exact Mk.join_ne_atoms _ _ ha1 ha2 hne
      have hqE_in_px : Mk.inUp pxAtom (evalDagGate xw_n' d' qE.val qE.isLt) = true := by
        rw [evalDagGate_eq xw_n' d' qE, hqEj]; simp only [ite_true]
        rcases hqE_arms with ⟨_, hr⟩ | ⟨hl, _⟩
        · have hreq := href_n qE.val (Nat.le_of_lt qE.isLt) (d'.rhs qE)
            (by cases d'.rhs qE with | inp _ _ => rfl | gate u _ => exact depFromGate_lt_false d' qE u.val u.isLt)
            (by rw [hr]; intro h; cases h)
          rw [hreq, hr]; exact Mk.inUp_join_of_right pxAtom _ _ trivial (by simp [Mk.inUp, pxAtom, oX])
        · have hleq := href_n qE.val (Nat.le_of_lt qE.isLt) (d'.lhs qE)
            (by cases d'.lhs qE with | inp _ _ => rfl | gate u _ => exact depFromGate_lt_false d' qE u.val u.isLt)
            (by rw [hl]; intro h; cases h)
          rw [hleq, hl]; exact Mk.inUp_join_of_left pxAtom _ _ trivial (by simp [Mk.inUp, pxAtom, oX])
      -- Step 3a: There MUST be a join strictly after `qE` depending on `qE`!
      have hex_qA : ∃ qA : Fin d'.size, qE.val < qA.val ∧ d'.isJoin qA = true ∧ depFromGate d' qE qA.val = true ∧
          ∀ i : Fin d'.size, qE.val < i.val → i.val < qA.val → d'.isJoin i = true → depFromGate d' qE i.val = false := by
        have hex_any : ∃ j : Fin d'.size, qE.val < j.val ∧ d'.isJoin j = true ∧ depFromGate d' qE j.val = true := by
          rcases all_true_or_false (fun j : Fin d'.size => decide (¬ (qE.val < j.val ∧ d'.isJoin j = true ∧ depFromGate d' qE j.val = true)))
              (List.finRange d'.size) with hall | ⟨j, _, hj⟩
          · exfalso
            have hno_j : ∀ i : Fin d'.size, qE.val < i.val → i.val < d'.size → d'.isJoin i = true → depFromGate d' qE i.val = false := by
              intro i h1 _ hji
              cases hd' : depFromGate d' qE i.val with
              | false => rfl
              | true => exfalso; exact (decide_eq_true_iff.mp (hall i (List.mem_finRange i))) ⟨h1, hji, hd'⟩
            -- Apply `local_top_fanout_one_taint` on `[qE, d'.size)`:Wait — `outdeg d' o = 0`, so apply on `[qE, o.val)`!
            have hqE_ne_o : qE ≠ o := fun h => by
              subst h
              have hlastE : ∀ i : Fin d'.size, d'.isJoin i = true → i.val ≤ qE.val := fun i _ => pruned_gate_le_out hpr.pruned ho i
              exact not_last_of_isolated g d' hpr hlp'd qE hqEj hlastE (isolated_of_unique_neutral_join g d' hpr hh qE hqEj hqE_eb hE1)
            have hqE_lt_o : qE.val < o.val := by have := pruned_gate_le_out hpr.pruned ho qE; have hne' : qE.val ≠ o.val := fun h => hqE_ne_o (Fin.ext h); omega
            rcases local_top_fanout_one_taint hpr.pruned hlp'd qE hqE_top o.val (Nat.le_of_lt o.isLt) hqE_lt_o
                (fun i h1 h2 hji => hno_j i h1 (Nat.lt_trans h2 o.isLt) hji)
                (fun t _ htlt htt _ => hout_all t (fun h => by subst h; omega) htt) with
              ⟨hno_atom, ⟨_, _⟩⟩ | ⟨hno_esc, ⟨_, _, _⟩⟩
            · -- No atom-target gate `< o` depends on `qE` ⇒ every join `≠ qE` (all `< o`, or if `= o` both arms `< o`) evaluates to `.top` at `xw_n'`!
              -- Thus EVERY `.top`-target gate in `d'` stays in `↑pxAtom` at `xw_n'`, contradiction!
              have hin_px : ∀ (m : Nat) (hm : m < d'.size), evalDagGate x0 d' m hm = .top →
                  Mk.inUp pxAtom (evalDagGate xw_n' d' m hm) = true := by
                intro m; induction m using Nat.strongRecOn with
                | ind m ih =>
                    intro hm hm_top
                    by_cases hmq : m = qE.val
                    · subst hmq; exact hqE_in_px
                    · rcases pruned_gate_cases hpr.pruned ⟨m, hm⟩ with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨_, ha⟩ | ⟨_, ha⟩
                      · -- Join `m ≠ qE`: since `m ≤ o`, both arms are `< m ≤ o`, hence independent of `qE`, hence non-`.neut`, hence keep target value -> `.top`!
                        have hle_o : m ≤ o.val := pruned_gate_le_out hpr.pruned ho ⟨m, hm⟩
                        have hnd_arm : ∀ (ref : DagRef (n + p) m), (evalDagRef x0 d' (Nat.le_of_lt hm) ref).isCarrierAtom → refDepFrom d' qE ref = false := by
                          intro ref hrat; cases ref with
                          | inp _ _ => rfl
                          | gate u f =>
                              dsimp only [refDepFrom]
                              exact hno_atom ⟨u.val, Nat.lt_trans u.isLt hm⟩ (by dsimp only; have := u.isLt; omega)
                                (fun ht => by have ht' : evalDagGate x0 d' u.val (Nat.lt_trans u.isLt hm) = .top := ht; simp only [evalDagRef, ht', Mk.invPBool_top] at hrat; exact hrat)
                        have ⟨ha1, ha2, hnej⟩ := hpr.pruned.join_atoms ⟨m, hm⟩ hj
                        have hneb := hother_neb ⟨m, hm⟩ hj (fun h => hmq (congrArg Fin.val h))
                        have hln : evalDagRef x0 d' (Nat.le_of_lt hm) (d'.lhs ⟨m, hm⟩) ≠ .neut := fun hl => by
                          cases hr : evalDagRef x0 d' (Nat.le_of_lt hm) (d'.rhs ⟨m, hm⟩) with
                          | bot | top => rw [hr] at ha2; cases ha2 | neut => rw [hl, hr] at hnej; exact hnej rfl | atom _ _ => rw [hl, hr] at hneb; cases hneb
                        have hrn : evalDagRef x0 d' (Nat.le_of_lt hm) (d'.rhs ⟨m, hm⟩) ≠ .neut := fun hr => by
                          cases hl : evalDagRef x0 d' (Nat.le_of_lt hm) (d'.lhs ⟨m, hm⟩) with
                          | bot | top => rw [hl] at ha1; cases ha1 | neut => rw [hl, hr] at hnej; exact hnej rfl | atom _ _ => rw [hl, hr] at hneb; cases hneb
                        rw [evalDagGate_eq xw_n' d' ⟨m, hm⟩, hj]; simp only [ite_true]
                        rw [href_n m (Nat.le_of_lt hm) _ (hnd_arm _ ha1) hln, href_n m (Nat.le_of_lt hm) _ (hnd_arm _ ha2) hrn,
                            Mk.join_ne_atoms _ _ ha1 ha2 hnej]; simp [Mk.inUp]
                      · simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmtt
                        have href_in : ∀ (ref : DagRef (n + p) m), ref.isLeafP → evalDagRef x0 d' (Nat.le_of_lt hm) ref = .top →
                            Mk.inUp pxAtom (evalDagRef xw_n' d' (Nat.le_of_lt hm) ref) = true := by
                          intro ref hrl hrt; cases ref with
                          | inp v f => exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (embedAtom_isCarrierAtom (padNeut p g.rep v)); simp only [evalDagRef, x0, embed] at hrt; rw [hrt] at ha; exact ha
                          | gate u f => dsimp only [DagRef.isLeafP] at hrl; subst hrl; simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hrt ⊢; exact ih u.val u.isLt (Nat.lt_trans u.isLt hm) hrt
                        rw [evalDagGate_eq xw_n' d' ⟨m, hm⟩, hmtt.1.1]; simp only [Bool.false_eq_true, ite_false]
                        rw [Mk.inUp_meet pxAtom _ _ trivial, Bool.and_eq_true]
                        exact ⟨href_in _ (hlp'd.1 ⟨m, hm⟩).1 hmtt.1.2, href_in _ (hlp'd.1 ⟨m, hm⟩).2 hmtt.2⟩
                      · rw [hm_top] at ha; cases ha
                      · rw [hm_top] at ha; cases ha
              have hfo : fo = false := by have h := hlp'd.2; rw [ho] at h; exact h
              subst hfo
              have ho_top : evalDagGate x0 d' o.val o.isLt = .top := by have h := hpr.pruned.eval_top; unfold evalDag at h; rw [ho] at h; exact h
              have ho_in := hin_px o.val o.isLt ho_top
              unfold evalDag at hbot_n; rw [ho] at hbot_n; simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hbot_n
              rw [hbot_n] at ho_in; simp [Mk.inUp, pxAtom] at ho_in
            · -- Case (b) on `[qE, o)`: no `.top`-target gate `< o` depending on `qE` can be referenced at `o`!
              -- And `o` is NOT a join depending on `qE` (by `hno_j`!), so `depFromGate d' qE o = false` ⇒ `evalDag xw_n' d' = .top`!
              have ho_ndep : depFromGate d' qE o.val = false := by
                rcases pruned_gate_cases hpr.pruned o with ⟨hjo, _⟩ | ⟨hmtt, _⟩ | ⟨_, ha⟩ | ⟨_, ha⟩
                · exact hno_j o hqE_lt_o o.isLt hjo
                · rw [depFromGate_eq d' qE o]; simp only [show o.val ≠ qE.val by omega, ite_false]
                  simp only [isMttGate, Bool.and_eq_true, decide_eq_true_eq] at hmtt
                  have href0 : ∀ (ref : DagRef (n + p) o.val), (ref = d'.lhs o ∨ ref = d'.rhs o) →
                      evalDagRef x0 d' (Nat.le_of_lt o.isLt) ref = .top → refDepFrom d' qE ref = false := by
                    intro ref hlr hrt; cases ref with
                    | inp _ _ => rfl
                    | gate u f =>
                        dsimp only [refDepFrom]
                        cases h1 : depFromGate d' qE u.val with
                        | false => rfl
                        | true =>
                            exfalso
                            have htu : evalDagGate x0 d' u.val (Nat.lt_trans u.isLt o.isLt) = .top := (Mk.invPBool_eq_top_iff f _).mp hrt
                            have ⟨hl0, hr0⟩ := (hno_esc ⟨u.val, Nat.lt_trans u.isLt o.isLt⟩ u.isLt htu h1).2 o (Nat.le_refl _)
                            rcases hlr with hEq | hEq
                            · rw [← hEq] at hl0; simp [refUsesGate] at hl0
                            · rw [← hEq] at hr0; simp [refUsesGate] at hr0
                  rw [href0 _ (Or.inl rfl) hmtt.1.2, href0 _ (Or.inr rfl) hmtt.2]; rfl
                · have ho_top : evalDagGate x0 d' o.val o.isLt = .top := by have h := hpr.pruned.eval_top; unfold evalDag at h; rw [ho] at h; exact (Mk.invPBool_eq_top_iff fo _).mp h
                  rw [ho_top] at ha; cases ha
                · have ho_top : evalDagGate x0 d' o.val o.isLt = .top := by have h := hpr.pruned.eval_top; unfold evalDag at h; rw [ho] at h; exact (Mk.invPBool_eq_top_iff fo _).mp h
                  rw [ho_top] at ha; cases ha
              have hfo : fo = false := by have h := hlp'd.2; rw [ho] at h; exact h
              subst hfo
              have ho_top : evalDagGate x0 d' o.val o.isLt = .top := by have h := hpr.pruned.eval_top; unfold evalDag at h; rw [ho] at h; exact h
              have heqo := hpres_n o.val o.isLt ho_ndep (by rw [ho_top]; intro h; cases h)
              unfold evalDag at hbot_n; rw [ho] at hbot_n; simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hbot_n
              rw [heqo, ho_top] at hbot_n; cases hbot_n
          · simp only [decide_eq_false_iff_not] at hj
            by_cases h1 : qE.val < j.val
            · by_cases h2 : d'.isJoin j = true
              · by_cases h3 : depFromGate d' qE j.val = true
                · exact ⟨j, h1, h2, h3⟩
                · exfalso; exact hj (fun h => h3 h.2.2)
              · exfalso; exact hj (fun h => h2 h.2.1)
            · exfalso; exact hj (fun h => h1 h.1)
        -- Extract the MINIMUM such join `qA`!
        obtain ⟨j0, hj0gt, hj0j, hj0d⟩ := hex_any
        have hmin : ∀ (k : Nat), (∃ j : Fin d'.size, j.val ≤ k ∧ qE.val < j.val ∧ d'.isJoin j = true ∧ depFromGate d' qE j.val = true) →
            ∃ qA : Fin d'.size, qE.val < qA.val ∧ d'.isJoin qA = true ∧ depFromGate d' qE qA.val = true ∧
              ∀ i : Fin d'.size, qE.val < i.val → i.val < qA.val → d'.isJoin i = true → depFromGate d' qE i.val = false := by
          intro bound; induction bound with
          | zero => intro ⟨j, hle, hgt, _, _⟩; exfalso; omega
          | succ bound ih =>
              intro ⟨j, hle, hgt, hjj, hjd⟩
              by_cases hex' : (List.finRange d'.size).any (fun u => decide (u.val ≤ bound ∧ qE.val < u.val) && d'.isJoin u && depFromGate d' qE u.val) = true
              · obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hex'
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
                exact ih ⟨u, hu.1.1.1, hu.1.1.2, hu.1.2, hu.2⟩
              · refine ⟨j, hgt, hjj, hjd, fun i hi1 hi2 hij => ?_⟩
                cases hd' : depFromGate d' qE i.val with
                | false => rfl
                | true =>
                    exfalso; apply hex'
                    exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp only [hij, hd', Bool.and_true, decide_eq_true_eq]; exact ⟨by omega, hi1⟩⟩
        exact hmin d'.size ⟨j0, Nat.le_of_lt j0.isLt, hj0gt, hj0j, hj0d⟩
      obtain ⟨qA, hqE_lt_qA, hqAj, hqA_dep, hno_join_EA⟩ := hex_qA
      -- Step 3b: Apply `local_top_fanout_one_taint` to `qE` on `[qE, qA)` -> MUST capture into `a0 = xAtom`!
      have hcap_x :
          (∀ t : Fin d'.size, t.val < qA.val → evalDagGate x0 d' t.val t.isLt = .top →
            depFromGate d' qE t.val = true →
            refUsesGate t.val d'.out = 0 ∧
            ∀ g2 : Fin d'.size, qA.val ≤ g2.val → refUsesGate t.val (d'.lhs g2) = 0 ∧ refUsesGate t.val (d'.rhs g2) = 0) ∧
          (∀ i : Fin d'.size, i.val < qA.val → evalDagGate x0 d' i.val i.isLt ≠ .top →
            depFromGate d' qE i.val = true → evalDagGate x0 d' i.val i.isLt = xAtom) := by
        rcases local_top_fanout_one_taint hpr.pruned hlp'd qE hqE_top qA.val (Nat.le_of_lt qA.isLt) hqE_lt_qA
            hno_join_EA (fun t _ htlt htt _ => hout_all t (fun h => by subst h; have := pruned_gate_le_out hpr.pruned ho qA; omega) htt) with
          ⟨hno_atom, ⟨_, _⟩⟩ | ⟨hno_esc, ⟨a0, ha0_at, hatom_col⟩⟩
        · exfalso
          have ⟨ha1, ha2, _⟩ := hpr.pruned.join_atoms qA hqAj
          rw [depFromGate_eq d' qE qA] at hqA_dep; simp only [show qA.val ≠ qE.val by omega, ite_false, Bool.or_eq_true] at hqA_dep
          have hnd : ∀ (ref : DagRef (n + p) qA.val), (evalDagRef x0 d' (Nat.le_of_lt qA.isLt) ref).isCarrierAtom → refDepFrom d' qE ref = false := by
            intro ref hrat; cases ref with
            | inp _ _ => rfl
            | gate u f =>
                dsimp only [refDepFrom]
                exact hno_atom ⟨u.val, Nat.lt_trans u.isLt qA.isLt⟩ u.isLt
                  (fun ht => by have ht' : evalDagGate x0 d' u.val (Nat.lt_trans u.isLt qA.isLt) = .top := ht; simp only [evalDagRef, ht', Mk.invPBool_top] at hrat; exact hrat)
          rcases hqA_dep with h | h
          · rw [hnd _ ha1] at h; cases h
          · rw [hnd _ ha2] at h; cases h
        · have ha0_eq_x : a0 = xAtom := by
            by_cases he : a0 = xAtom; exact he
            exfalso
            let fl : Bool := match a0 with | .atom _ s => xor s sX | _ => false
            let φ := mergeMkMap oY oX fl
            have ha0_ne_x : φ a0 ≠ xAtom := by
              cases a0 with
              | bot | top => cases ha0_at
              | neut => simp [φ, mergeMkMap, xAtom]
              | atom o' s' =>
                  by_cases ho' : o' = oY
                  · subst ho'; simp only [φ, fl, mergeMkMap, ite_true, xAtom]
                    intro h; injection h with _ hs; cases s' <;> cases sX <;> simp at hs
                  · simp only [φ, mergeMkMap, ho', ite_false, xAtom]; exact he
            let xw : Word k n := fun v => mergeAtomMap oY oX fl (g.rep v)
            let xw' := embed (padNeut p xw)
            have hbot : evalDag xw' d' = .bot := by
              apply hpr.bot_off xw
              · exact not_match_of_orbit_merge g hneXY.symm (g.repCoord_inBlock rY) (g.repCoord_inBlock rX) (o := oX) (s1 := fl) (s2 := false)
                  (by have h1 : (⟨rY.val, Nat.lt_of_lt_of_le rY.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oY := rfl
                      simp [xw, mergeAtomMap, g.repCoord_val rY, h1])
                  (by have h2 : (⟨rX.val, Nat.lt_of_lt_of_le rX.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oX := rfl
                      simp [xw, mergeAtomMap, g.repCoord_val rX, h2, hne_oXY])
              · exact not_disjoint_of_supp_some g (g.repCoord_inB_false rX)
                  (by have h2 : (⟨rX.val, Nat.lt_of_lt_of_le rX.isLt (nonfixed_block_count_le g)⟩ : Fin k) = oX := rfl
                      simp [xw, mergeAtomMap, g.repCoord_val rX, h2, hne_oXY])
            refine leafP_inUp_contra_of_map_cap g d' hpr.pruned hlp'd ho qE qA hqE_lt_qA a0 hno_esc hatom_col
              xw' hbot φ (mergeMkMap_invPBool oY oX fl) rfl
              (fun v => by simp only [xw', embed, padNeut]; split; exact (mergeMkMap_embedAtom oY oX fl _).symm; rfl)
              xAtom trivial ha0_ne_x (fun j hjj hne_jE => ?_)
            rcases classify_join_gate g d' hpr.pruned j hjj with ⟨r, hr⟩ | heb | ⟨ra, rb, fl', hlt', hcru⟩
            · have ⟨ha1, ha2, _⟩ := hpr.pruned.join_atoms j hjj
              cases hl : evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j) with
              | bot | top => rw [hl] at ha1; cases ha1
              | neut => rw [hl] at hr; cases hr
              | atom o1 s1 =>
                  cases hr' : evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j) with
                  | bot | top => rw [hr'] at ha2; cases ha2
                  | neut => rw [hl, hr'] at hr; cases hr
                  | atom o2 s2 =>
                      rw [hl, hr'] at hr; simp only [isDIntPair, decide_eq_true_eq] at hr
                      rcases hr_all r with hrr | hrr
                      · subst r
                        have ho1 : o1 = oX := Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact hr.1)
                        have ho2 : o2 = oX := Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact hr.2.1)
                        subst ho1; subst ho2
                        by_cases hs1 : s1 = !sX
                        · subst s1; left; dsimp only [φ, xAtom, mergeMkMap]; rw [ite_eq_right hne_oXY]
                        · have hs2 : s2 = !sX := bool_other_eq hr.2.2 hs1
                          subst s2; right; dsimp only [φ, xAtom, mergeMkMap]; rw [ite_eq_right hne_oXY]
                      · subst r
                        have ho1 : o1 = oY := Fin.ext (by dsimp [oY, Cell.blockOrbit]; exact hr.1)
                        have ho2 : o2 = oY := Fin.ext (by dsimp [oY, Cell.blockOrbit]; exact hr.2.1)
                        subst ho1; subst ho2
                        by_cases hs1 : xor s1 fl = !sX
                        · left; dsimp only [φ, xAtom, mergeMkMap]; rw [ite_eq_left rfl, hs1]
                        · have hs2 : xor s2 fl = !sX := bool_xor_other_eq hr.2.2 hs1
                          right; dsimp only [φ, xAtom, mergeMkMap]; rw [ite_eq_left rfl, hs2]
            · exact absurd (hqE_uniq j hjj heb) hne_jE
            · rcases (hcr_norm j hjj ra rb hlt' fl' hcru).2 with hl | hr
              · left; rw [hl]; dsimp only [φ, xAtom, mergeMkMap]; rw [ite_eq_right hne_oXY]
              · right; rw [hr]; dsimp only [φ, xAtom, mergeMkMap]; rw [ite_eq_right hne_oXY]
          subst ha0_eq_x; exact ⟨hno_esc, hatom_col⟩
      obtain ⟨hno_esc_E, hatom_E⟩ := hcap_x
      -- Therefore `qA` is an internal `X`-join!
      have hqA_intX : isDIntPair rX.val (evalDagRef x0 d' (Nat.le_of_lt qA.isLt) (d'.lhs qA))
          (evalDagRef x0 d' (Nat.le_of_lt qA.isLt) (d'.rhs qA)) = true := by
        have hqA_has_x : evalDagRef x0 d' (Nat.le_of_lt qA.isLt) (d'.lhs qA) = xAtom ∨
            evalDagRef x0 d' (Nat.le_of_lt qA.isLt) (d'.rhs qA) = xAtom := by
          have ⟨ha1, ha2, _⟩ := hpr.pruned.join_atoms qA hqAj
          rw [depFromGate_eq d' qE qA] at hqA_dep; simp only [show qA.val ≠ qE.val by omega, ite_false, Bool.or_eq_true] at hqA_dep
          rcases hqA_dep with h | h
          · cases hlu : d'.lhs qA with
            | inp _ _ => rw [hlu] at h; cases h
            | gate u f =>
                rw [hlu] at h; dsimp only [refDepFrom] at h
                have hf : f = false := by have := (hlp'd.1 qA).1; rw [hlu] at this; exact this
                subst hf; rw [hlu] at ha1; simp only [evalDagRef, Mk.invPBool] at ha1
                left; simp only [evalDagRef, Mk.invPBool]
                exact hatom_E ⟨u.val, Nat.lt_trans u.isLt qA.isLt⟩ u.isLt (fun ht => by rw [ht] at ha1; exact ha1) h
          · cases hru : d'.rhs qA with
            | inp _ _ => rw [hru] at h; cases h
            | gate u f =>
                rw [hru] at h; dsimp only [refDepFrom] at h
                have hf : f = false := by have := (hlp'd.1 qA).2; rw [hru] at this; exact this
                subst hf; rw [hru] at ha2; simp only [evalDagRef, Mk.invPBool] at ha2
                right; simp only [evalDagRef, Mk.invPBool]
                exact hatom_E ⟨u.val, Nat.lt_trans u.isLt qA.isLt⟩ u.isLt (fun ht => by rw [ht] at ha2; exact ha2) h
        rcases classify_join_gate g d' hpr.pruned qA hqAj with ⟨r, hr⟩ | heb | ⟨ra, rb, fl', hlt', hcru⟩
        · rcases hr_all r with hrr | hrr
          · subst r; exact hr
          · subst r; exfalso
            have ⟨ha1, ha2, _⟩ := hpr.pruned.join_atoms qA hqAj
            cases hl : evalDagRef x0 d' (Nat.le_of_lt qA.isLt) (d'.lhs qA) <;> cases hr' : evalDagRef x0 d' (Nat.le_of_lt qA.isLt) (d'.rhs qA) <;>
              try (rw [hl, hr'] at hr; cases hr)
            rw [hl, hr'] at hr; simp only [isDIntPair, decide_eq_true_eq] at hr
            rcases hqA_has_x with h | h
            · rw [hl] at h; injection h with ho' _
              exact hne_oXY (Fin.ext (by have hv := congrArg Fin.val ho'; dsimp [oX, oY, Cell.blockOrbit] at hv ⊢; omega))
            · rw [hr'] at h; injection h with ho' _
              exact hne_oXY (Fin.ext (by have hv := congrArg Fin.val ho'; dsimp [oX, oY, Cell.blockOrbit] at hv ⊢; omega))
        · have := hqE_uniq qA hqAj heb; subst qA; omega
        · have := (hcr_norm qA hqAj ra rb hlt' fl' hcru).1; omega
      -- Helper: `evalDagGate xw_n' d' qA ∈ ↑pxAtom`!
      have hqA_in_px : Mk.inUp pxAtom (evalDagGate xw_n' d' qA.val qA.isLt) = true := by
        have hpx_ne_x : pxAtom ≠ xAtom := by intro h; injection h with _ hs; cases sX <;> cases hs
        have hnd_of_px : ∀ (ref : DagRef (n + p) qA.val), ref.isLeafP →
            evalDagRef x0 d' (Nat.le_of_lt qA.isLt) ref = pxAtom → refDepFrom d' qE ref = false := by
          intro ref hrl hpx; cases ref with
          | inp _ _ => rfl
          | gate u f =>
              dsimp only [DagRef.isLeafP] at hrl; subst hrl; dsimp only [refDepFrom]
              simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hpx
              cases h1 : depFromGate d' qE u.val with
              | false => rfl
              | true =>
                  exfalso
                  have heq := hatom_E ⟨u.val, Nat.lt_trans u.isLt qA.isLt⟩ u.isLt (fun ht => by rw [ht] at hpx; dsimp only [pxAtom] at hpx; cases hpx) h1
                  rw [hpx] at heq; exact hpx_ne_x heq
        have hqA_has_px : evalDagRef x0 d' (Nat.le_of_lt qA.isLt) (d'.lhs qA) = pxAtom ∨
            evalDagRef x0 d' (Nat.le_of_lt qA.isLt) (d'.rhs qA) = pxAtom := by
          have ⟨ha1, ha2, _⟩ := hpr.pruned.join_atoms qA hqAj
          cases hl : evalDagRef x0 d' (Nat.le_of_lt qA.isLt) (d'.lhs qA) <;> cases hr' : evalDagRef x0 d' (Nat.le_of_lt qA.isLt) (d'.rhs qA) <;>
            try (rw [hl, hr'] at hqA_intX; cases hqA_intX)
          rw [hl, hr'] at hqA_intX; simp only [isDIntPair, decide_eq_true_eq] at hqA_intX
          have ho1 : _ = oX := Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact hqA_intX.1)
          have ho2 : _ = oX := Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact hqA_intX.2.1)
          subst ho1; subst ho2
          rename_i s1 s2
          by_cases hs1 : s1 = sX
          · subst hs1; exact Or.inl rfl
          · have hs2 : s2 = sX := bool_other_eq hqA_intX.2.2 hs1
            subst hs2; exact Or.inr rfl
        rw [evalDagGate_eq xw_n' d' qA, hqAj]; simp only [ite_true]
        rcases hqA_has_px with hl | hr
        · have heq := href_n qA.val (Nat.le_of_lt qA.isLt) (d'.lhs qA) (hnd_of_px _ (hlp'd.1 qA).1 hl) (by rw [hl]; intro h; dsimp only [pxAtom] at h; cases h)
          rw [heq, hl]; exact Mk.inUp_join_of_left _ _ _ trivial (by simp [Mk.inUp, pxAtom])
        · have heq := href_n qA.val (Nat.le_of_lt qA.isLt) (d'.rhs qA) (hnd_of_px _ (hlp'd.1 qA).2 hr) (by rw [hr]; intro h; dsimp only [pxAtom] at h; cases h)
          rw [heq, hr]; exact Mk.inUp_join_of_right _ _ _ trivial (by simp [Mk.inUp, pxAtom])
      -- Step 3c: Every join `j > qA` is internal (`X` or `Y`), AND there MUST be a `Y`-join `> qA`!
      have hgt_qA_int : ∀ j : Fin d'.size, qA.val < j.val → d'.isJoin j = true →
          isDIntPair rX.val (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j)) (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = true ∨
          isDIntPair rY.val (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j)) (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = true := by
        intro j hgt hjj
        rcases classify_join_gate g d' hpr.pruned j hjj with ⟨r, hr⟩ | heb | ⟨ra, rb, fl', hlt', hcru⟩
        · rcases hr_all r with hrr | hrr
          · subst r; exact Or.inl hr
          · subst r; exact Or.inr hr
        · have := hqE_uniq j hjj heb; subst j; omega
        · have := (hcr_norm j hjj ra rb hlt' fl' hcru).1; omega
      have hex_qY_after : ∃ qY' : Fin d'.size, qA.val < qY'.val ∧ d'.isJoin qY' = true ∧
          isDIntPair rY.val (evalDagRef x0 d' (Nat.le_of_lt qY'.isLt) (d'.lhs qY')) (evalDagRef x0 d' (Nat.le_of_lt qY'.isLt) (d'.rhs qY')) = true := by
        rcases all_true_or_false (fun j : Fin d'.size => decide (¬ (qA.val < j.val ∧ d'.isJoin j = true ∧
            isDIntPair rY.val (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j)) (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = true)))
            (List.finRange d'.size) with hall | ⟨j, _, hj⟩
        · exfalso
          -- No `Y`-join `> qA` ⇒ every join `> qA` is an `X`-join (has `pxAtom`-arm)!
          -- `Mk.inUp pxAtom` induction over all gates (`m < qA`: if `dep qE = false`, exact; `m ≥ qA`: if `.top` or `pxAtom`, `∈ ↑pxAtom`)!
          have hpx_ne_x : pxAtom ≠ xAtom := by intro h; injection h with _ hs; cases sX <;> cases hs
          have hin : ∀ (m : Nat) (hm : m < d'.size), qA.val ≤ m →
              (evalDagGate x0 d' m hm = .top ∨ evalDagGate x0 d' m hm = pxAtom) →
              Mk.inUp pxAtom (evalDagGate xw_n' d' m hm) = true := by
            intro m; induction m using Nat.strongRecOn with
            | ind m ih =>
                intro hm hge hcond
                by_cases hmqA : m = qA.val
                · subst hmqA; exact hqA_in_px
                · have hgt : qA.val < m := by omega
                  have href_in : ∀ (ref : DagRef (n + p) m),
                      (ref = d'.lhs ⟨m, hm⟩ ∨ ref = d'.rhs ⟨m, hm⟩) → ref.isLeafP →
                      (evalDagRef x0 d' (Nat.le_of_lt hm) ref = .top ∨ evalDagRef x0 d' (Nat.le_of_lt hm) ref = pxAtom) →
                      Mk.inUp pxAtom (evalDagRef xw_n' d' (Nat.le_of_lt hm) ref) = true := by
                    intro ref hlr hrl hrc; cases ref with
                    | inp v f =>
                        rcases hrc with ht | hpx
                        · exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (embedAtom_isCarrierAtom (padNeut p g.rep v)); simp only [evalDagRef, x0, embed] at ht; rw [ht] at ha; exact ha
                        · rw [href_n m (Nat.le_of_lt hm) (.inp v f) rfl (by rw [hpx]; intro h; dsimp only [pxAtom] at h; cases h), hpx]; simp [Mk.inUp]
                    | gate u f =>
                        dsimp only [DagRef.isLeafP] at hrl; subst hrl
                        simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hrc ⊢
                        by_cases hu_ge : qA.val ≤ u.val
                        · exact ih u.val u.isLt (Nat.lt_trans u.isLt hm) hu_ge hrc
                        · have hu_lt : u.val < qA.val := by omega
                          have hnd : depFromGate d' qE u.val = false := by
                            rcases hrc with ht | hpx
                            · cases h1 : depFromGate d' qE u.val with
                              | false => rfl
                              | true =>
                                  exfalso
                                  have ⟨hl0, hr0⟩ := (hno_esc_E ⟨u.val, Nat.lt_trans u.isLt hm⟩ hu_lt ht h1).2 ⟨m, hm⟩ hge
                                  rcases hlr with hEq | hEq
                                  · rw [← hEq] at hl0; simp [refUsesGate] at hl0
                                  · rw [← hEq] at hr0; simp [refUsesGate] at hr0
                            · cases h1 : depFromGate d' qE u.val with
                              | false => rfl
                              | true =>
                                  exfalso
                                  have heq := hatom_E ⟨u.val, Nat.lt_trans u.isLt hm⟩ hu_lt (fun ht => by rw [ht] at hpx; dsimp only [pxAtom] at hpx; cases hpx) h1
                                  rw [hpx] at heq; exact hpx_ne_x heq
                          rcases hrc with ht | hpx
                          · rw [hpres_n u.val (Nat.lt_trans u.isLt hm) hnd (by rw [ht]; intro h; cases h), ht]; simp [Mk.inUp]
                          · rw [hpres_n u.val (Nat.lt_trans u.isLt hm) hnd (by rw [hpx]; intro h; dsimp only [pxAtom] at h; cases h), hpx]; simp [Mk.inUp]
                  rcases pruned_gate_cases hpr.pruned ⟨m, hm⟩ with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
                  · have hmx : isDIntPair rX.val (evalDagRef x0 d' (Nat.le_of_lt hm) (d'.lhs ⟨m, hm⟩)) (evalDagRef x0 d' (Nat.le_of_lt hm) (d'.rhs ⟨m, hm⟩)) = true := by
                      rcases hgt_qA_int ⟨m, hm⟩ hgt hj with hx | hy
                      · exact hx
                      · exfalso; exact (decide_eq_true_iff.mp (hall ⟨m, hm⟩ (List.mem_finRange _))) ⟨hgt, hj, hy⟩
                    have ⟨ha1, ha2, _⟩ := hpr.pruned.join_atoms ⟨m, hm⟩ hj
                    cases hl : evalDagRef x0 d' (Nat.le_of_lt hm) (d'.lhs ⟨m, hm⟩) <;> cases hr' : evalDagRef x0 d' (Nat.le_of_lt hm) (d'.rhs ⟨m, hm⟩) <;>
                      try (rw [hl, hr'] at hmx; cases hmx)
                    rw [hl, hr'] at hmx; simp only [isDIntPair, decide_eq_true_eq] at hmx
                    have ho1 : _ = oX := Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact hmx.1)
                    have ho2 : _ = oX := Fin.ext (by dsimp [oX, Cell.blockOrbit]; exact hmx.2.1)
                    subst ho1; subst ho2; rename_i s1 s2
                    rw [evalDagGate_eq xw_n' d' ⟨m, hm⟩, hj]; simp only [ite_true]
                    by_cases hs1 : s1 = sX
                    · subst hs1; exact Mk.inUp_join_of_left _ _ _ trivial (href_in _ (Or.inl rfl) (hlp'd.1 ⟨m, hm⟩).1 (Or.inr hl))
                    · have hs2 : s2 = sX := bool_other_eq hmx.2.2 hs1
                      subst hs2; exact Mk.inUp_join_of_right _ _ _ trivial (href_in _ (Or.inr rfl) (hlp'd.1 ⟨m, hm⟩).2 (Or.inr hr'))
                  · simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmtt
                    rw [evalDagGate_eq xw_n' d' ⟨m, hm⟩, hmtt.1.1]; simp only [Bool.false_eq_true, ite_false]
                    rw [Mk.inUp_meet pxAtom _ _ trivial, Bool.and_eq_true]
                    exact ⟨href_in _ (Or.inl rfl) (hlp'd.1 ⟨m, hm⟩).1 (Or.inl hmtt.1.2), href_in _ (Or.inr rfl) (hlp'd.1 ⟨m, hm⟩).2 (Or.inl hmtt.2)⟩
                  · simp only [isMtaGate, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hmta
                    rcases hcond with ht | hpx
                    · exfalso; rcases hmta.2 with ⟨hlt', hrat⟩ | ⟨hlat, hrt⟩
                      · rw [evalDagGate_eq x0 d' ⟨m, hm⟩, hmta.1] at ht; simp only [Bool.false_eq_true, ite_false] at ht; rw [hlt', Mk.meet_top_left] at ht; rw [ht] at hrat; cases hrat
                      · rw [evalDagGate_eq x0 d' ⟨m, hm⟩, hmta.1] at ht; simp only [Bool.false_eq_true, ite_false] at ht; rw [hrt, Mk.meet_top_right] at ht; rw [ht] at hlat; cases hlat
                    · rw [evalDagGate_eq xw_n' d' ⟨m, hm⟩, hmta.1]; simp only [Bool.false_eq_true, ite_false]
                      rw [Mk.inUp_meet pxAtom _ _ trivial, Bool.and_eq_true]
                      rcases hmta.2 with ⟨hlt', _⟩ | ⟨_, hrt⟩
                      · have hev : evalDagGate x0 d' m hm = evalDagRef x0 d' (Nat.le_of_lt hm) (d'.rhs ⟨m, hm⟩) := by rw [evalDagGate_eq x0 d' ⟨m, hm⟩, hmta.1]; simp only [Bool.false_eq_true, ite_false]; rw [hlt', Mk.meet_top_left]
                        exact ⟨href_in _ (Or.inl rfl) (hlp'd.1 ⟨m, hm⟩).1 (Or.inl hlt'), href_in _ (Or.inr rfl) (hlp'd.1 ⟨m, hm⟩).2 (Or.inr (by rw [← hev]; exact hpx))⟩
                      · have hev : evalDagGate x0 d' m hm = evalDagRef x0 d' (Nat.le_of_lt hm) (d'.lhs ⟨m, hm⟩) := by rw [evalDagGate_eq x0 d' ⟨m, hm⟩, hmta.1]; simp only [Bool.false_eq_true, ite_false]; rw [hrt, Mk.meet_top_right]
                        exact ⟨href_in _ (Or.inl rfl) (hlp'd.1 ⟨m, hm⟩).1 (Or.inr (by rw [← hev]; exact hpx)), href_in _ (Or.inr rfl) (hlp'd.1 ⟨m, hm⟩).2 (Or.inl hrt)⟩
                  · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmaa
                    have hev_r : evalDagGate x0 d' m hm = evalDagRef x0 d' (Nat.le_of_lt hm) (d'.rhs ⟨m, hm⟩) := by rw [evalDagGate_eq x0 d' ⟨m, hm⟩, hmaa.1.1.1]; simp only [Bool.false_eq_true, ite_false]; rw [hmaa.2, Mk.meet_self]
                    have hev_l : evalDagGate x0 d' m hm = evalDagRef x0 d' (Nat.le_of_lt hm) (d'.lhs ⟨m, hm⟩) := hev_r.trans hmaa.2.symm
                    rcases hcond with ht | hpx
                    · exfalso; rw [hev_l] at ht; have := hmaa.1.1.2; rw [ht] at this; cases this
                    · rw [evalDagGate_eq xw_n' d' ⟨m, hm⟩, hmaa.1.1.1]; simp only [Bool.false_eq_true, ite_false]
                      rw [Mk.inUp_meet pxAtom _ _ trivial, Bool.and_eq_true]
                      exact ⟨href_in _ (Or.inl rfl) (hlp'd.1 ⟨m, hm⟩).1 (Or.inr (by rw [← hev_l]; exact hpx)),
                             href_in _ (Or.inr rfl) (hlp'd.1 ⟨m, hm⟩).2 (Or.inr (by rw [← hev_r]; exact hpx))⟩
          have hfo : fo = false := by have h := hlp'd.2; rw [ho] at h; exact h
          subst hfo
          have ho_top : evalDagGate x0 d' o.val o.isLt = .top := by have h := hpr.pruned.eval_top; unfold evalDag at h; rw [ho] at h; exact h
          have ho_in := hin o.val o.isLt (pruned_gate_le_out hpr.pruned ho qA) (Or.inl ho_top)
          unfold evalDag at hbot_n; rw [ho] at hbot_n; simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hbot_n
          rw [hbot_n] at ho_in; simp [Mk.inUp, pxAtom] at ho_in
        · simp only [decide_eq_false_iff_not] at hj
          by_cases h1 : qA.val < j.val
          · by_cases h2 : d'.isJoin j = true
            · by_cases h3 : isDIntPair rY.val (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j)) (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = true
              · exact ⟨j, h1, h2, h3⟩
              · exfalso; exact hj (fun h => h3 h.2.2)
            · exfalso; exact hj (fun h => h2 h.2.1)
          · exfalso; exact hj (fun h => h1 h.1)
      obtain ⟨qY1, hqA_lt_qY1, hqY1j, hqY1_intY⟩ := hex_qY_after
      -- Step 3d: There MUST be at least TWO joins strictly after `qA`!
      have hex_two_after : ∃ qB : Fin d'.size, qA.val < qB.val ∧ qB ≠ qY1 ∧ d'.isJoin qB = true := by
        rcases all_true_or_false (fun j : Fin d'.size => decide (¬ (qA.val < j.val ∧ j ≠ qY1 ∧ d'.isJoin j = true)))
            (List.finRange d'.size) with hall | ⟨j, _, hj⟩
        · exfalso
          -- Then `qY1` is the LAST join, and NO join lies strictly between `qA` and `qY1`!
          have hlast_Y1 : ∀ i : Fin d'.size, d'.isJoin i = true → i.val ≤ qY1.val := by
            intro i hji; by_cases hle : i.val ≤ qY1.val; exact hle
            exfalso; have hne : i ≠ qY1 := fun h => by subst h; omega
            exact (decide_eq_true_iff.mp (hall i (List.mem_finRange i))) ⟨by omega, hne, hji⟩
          have hno_join_AY : ∀ i : Fin d'.size, qA.val < i.val → i.val < qY1.val → d'.isJoin i = true → depFromGate d' qA i.val = false := by
            intro i h1 h2 hji; exfalso
            exact (decide_eq_true_iff.mp (hall i (List.mem_finRange i))) ⟨h1, fun h => by subst h; omega, hji⟩
          have hqA_top : evalDagGate x0 d' qA.val qA.isLt = .top := by
            have ⟨ha1, ha2, hne⟩ := hpr.pruned.join_atoms qA hqAj
            rw [evalDagGate_eq x0 d' qA, hqAj]; simp only [ite_true]; exact Mk.join_ne_atoms _ _ ha1 ha2 hne
          -- Check: any gate `m` in `[qA, qY1)` with `depFromGate d' qA m = false` and target `≠ xAtom, .neut`
          -- ALSO has `depFromGate d' qE m = false` (or `≥ qA`), hence keeps its exact target value at `xw_n'`!
          have hqA_nd_exact : ∀ (m : Nat) (hm : m < d'.size), m < qY1.val → depFromGate d' qA m = false →
              evalDagGate x0 d' m hm ≠ xAtom → evalDagGate x0 d' m hm ≠ .neut →
              (evalDagGate x0 d' m hm = .top → qA.val ≤ m ∨ depFromGate d' qE m = false) →
              evalDagGate xw_n' d' m hm = evalDagGate x0 d' m hm := by
            intro m; induction m using Nat.strongRecOn with
            | ind m ih =>
                intro hm hmY hndA hnx hnn htopc
                by_cases hltA : m < qA.val
                · by_cases hmt : evalDagGate x0 d' m hm = .top
                  · rcases htopc hmt with hge | hndE; omega; exact hpres_n m hm hndE hnn
                  · have hndE : depFromGate d' qE m = false := by
                      cases h1 : depFromGate d' qE m with | false => rfl | true => exfalso; exact hnx (hatom_E ⟨m, hm⟩ hltA hmt h1)
                    exact hpres_n m hm hndE hnn
                · have hgtA : qA.val < m := by
                    have hne : m ≠ qA.val := fun h => by subst h; rw [depFromGate_self] at hndA; cases hndA
                    omega
                  have hnj : d'.isJoin ⟨m, hm⟩ = false := by
                    cases h : d'.isJoin ⟨m, hm⟩ with
                    | false => rfl
                    | true => exfalso; exact (decide_eq_true_iff.mp (hall ⟨m, hm⟩ (List.mem_finRange _))) ⟨hgtA, fun he => by have := congrArg Fin.val he; dsimp only at this; omega, h⟩
                  have hdeqA := hndA; rw [depFromGate_eq d' qA ⟨m, hm⟩] at hdeqA
                  simp only [show m ≠ qA.val by omega, ite_false, Bool.or_eq_false_iff] at hdeqA
                  have href' : ∀ (ref : DagRef (n + p) m), (ref = d'.lhs ⟨m, hm⟩ ∨ ref = d'.rhs ⟨m, hm⟩) → ref.isLeafP →
                      refDepFrom d' qA ref = false → evalDagRef x0 d' (Nat.le_of_lt hm) ref ≠ xAtom →
                      evalDagRef x0 d' (Nat.le_of_lt hm) ref ≠ .neut →
                      evalDagRef xw_n' d' (Nat.le_of_lt hm) ref = evalDagRef x0 d' (Nat.le_of_lt hm) ref := by
                    intro ref hlr hrl hrfA hnxr hnnr; cases ref with
                    | inp v f => exact href_n m (Nat.le_of_lt hm) (.inp v f) rfl hnnr
                    | gate u f =>
                        dsimp only [DagRef.isLeafP] at hrl; subst hrl; dsimp only [refDepFrom] at hrfA
                        simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hnxr hnnr ⊢
                        apply ih u.val u.isLt (Nat.lt_trans u.isLt hm) (Nat.lt_trans u.isLt hmY) hrfA hnxr hnnr
                        intro hut
                        by_cases hu_ge : qA.val ≤ u.val; exact Or.inl hu_ge
                        right; cases h1 : depFromGate d' qE u.val with
                        | false => rfl
                        | true =>
                            exfalso
                            have ⟨hl0, hr0⟩ := (hno_esc_E ⟨u.val, Nat.lt_trans u.isLt hm⟩ (by dsimp only; omega) hut h1).2 ⟨m, hm⟩ (by dsimp only; omega)
                            rcases hlr with hEq | hEq
                            · rw [← hEq] at hl0; simp [refUsesGate] at hl0
                            · rw [← hEq] at hr0; simp [refUsesGate] at hr0
                  rcases pruned_gate_cases hpr.pruned ⟨m, hm⟩ with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
                  · rw [hnj] at hj; cases hj
                  · simp only [isMttGate, Bool.and_eq_true, decide_eq_true_eq] at hmtt
                    rw [evalDagGate_eq xw_n' d' ⟨m, hm⟩, evalDagGate_eq x0 d' ⟨m, hm⟩,
                        href' _ (Or.inl rfl) (hlp'd.1 ⟨m, hm⟩).1 hdeqA.1 (by rw [hmtt.1.2]; intro h; dsimp only [xAtom] at h; cases h) (by rw [hmtt.1.2]; intro h; cases h),
                        href' _ (Or.inr rfl) (hlp'd.1 ⟨m, hm⟩).2 hdeqA.2 (by rw [hmtt.2]; intro h; dsimp only [xAtom] at h; cases h) (by rw [hmtt.2]; intro h; cases h)]
                  · simp only [isMtaGate, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hmta
                    rcases hmta.2 with ⟨hlt', _⟩ | ⟨_, hrt⟩
                    · have hev : evalDagGate x0 d' m hm = evalDagRef x0 d' (Nat.le_of_lt hm) (d'.rhs ⟨m, hm⟩) := by rw [evalDagGate_eq x0 d' ⟨m, hm⟩, hmta.1]; simp only [Bool.false_eq_true, ite_false]; rw [hlt', Mk.meet_top_left]
                      rw [evalDagGate_eq xw_n' d' ⟨m, hm⟩, evalDagGate_eq x0 d' ⟨m, hm⟩,
                          href' _ (Or.inl rfl) (hlp'd.1 ⟨m, hm⟩).1 hdeqA.1 (by rw [hlt']; intro h; dsimp only [xAtom] at h; cases h) (by rw [hlt']; intro h; cases h),
                          href' _ (Or.inr rfl) (hlp'd.1 ⟨m, hm⟩).2 hdeqA.2 (by rw [← hev]; exact hnx) (by rw [← hev]; exact hnn)]
                    · have hev : evalDagGate x0 d' m hm = evalDagRef x0 d' (Nat.le_of_lt hm) (d'.lhs ⟨m, hm⟩) := by rw [evalDagGate_eq x0 d' ⟨m, hm⟩, hmta.1]; simp only [Bool.false_eq_true, ite_false]; rw [hrt, Mk.meet_top_right]
                      rw [evalDagGate_eq xw_n' d' ⟨m, hm⟩, evalDagGate_eq x0 d' ⟨m, hm⟩,
                          href' _ (Or.inl rfl) (hlp'd.1 ⟨m, hm⟩).1 hdeqA.1 (by rw [← hev]; exact hnx) (by rw [← hev]; exact hnn),
                          href' _ (Or.inr rfl) (hlp'd.1 ⟨m, hm⟩).2 hdeqA.2 (by rw [hrt]; intro h; dsimp only [xAtom] at h; cases h) (by rw [hrt]; intro h; cases h)]
                  · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmaa
                    have hev_r : evalDagGate x0 d' m hm = evalDagRef x0 d' (Nat.le_of_lt hm) (d'.rhs ⟨m, hm⟩) := by rw [evalDagGate_eq x0 d' ⟨m, hm⟩, hmaa.1.1.1]; simp only [Bool.false_eq_true, ite_false]; rw [hmaa.2, Mk.meet_self]
                    have hev_l : evalDagGate x0 d' m hm = evalDagRef x0 d' (Nat.le_of_lt hm) (d'.lhs ⟨m, hm⟩) := hev_r.trans hmaa.2.symm
                    rw [evalDagGate_eq xw_n' d' ⟨m, hm⟩, evalDagGate_eq x0 d' ⟨m, hm⟩,
                        href' _ (Or.inl rfl) (hlp'd.1 ⟨m, hm⟩).1 hdeqA.1 (by rw [← hev_l]; exact hnx) (by rw [← hev_l]; exact hnn),
                        href' _ (Or.inr rfl) (hlp'd.1 ⟨m, hm⟩).2 hdeqA.2 (by rw [← hev_r]; exact hnx) (by rw [← hev_r]; exact hnn)]
          -- Apply `local_top_fanout_one_taint` to `qA` on `[qA, qY1)`!
          have ⟨haY1, haY2, hneY12⟩ := hpr.pruned.join_atoms qY1 hqY1j
          have hY_ne : evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) (d'.lhs qY1) ≠ xAtom ∧
              evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) (d'.lhs qY1) ≠ .neut ∧
              evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) (d'.rhs qY1) ≠ xAtom ∧
              evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) (d'.rhs qY1) ≠ .neut := by
            cases hl : evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) (d'.lhs qY1) <;> cases hr' : evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) (d'.rhs qY1) <;>
              try (rw [hl, hr'] at hqY1_intY; cases hqY1_intY)
            rw [hl, hr'] at hqY1_intY; simp only [isDIntPair, decide_eq_true_eq] at hqY1_intY
            refine ⟨(fun h => by injection h with ho' _; exact hne_oXY (Fin.ext (by have hv := congrArg Fin.val ho'; dsimp [oX, oY, Cell.blockOrbit] at hv ⊢; omega))),
                    (fun h => by cases h),
                    (fun h => by injection h with ho' _; exact hne_oXY (Fin.ext (by have hv := congrArg Fin.val ho'; dsimp [oX, oY, Cell.blockOrbit] at hv ⊢; omega))),
                    (fun h => by cases h)⟩
          have href_Y_exact : ∀ (ref : DagRef (n + p) qY1.val), ref.isLeafP → refDepFrom d' qA ref = false →
              evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) ref ≠ xAtom →
              evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) ref ≠ .neut →
              evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) ref ≠ .top →
              evalDagRef xw_n' d' (Nat.le_of_lt qY1.isLt) ref = evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) ref := by
            intro ref hrl hrfA hnxr hnnr hnt; cases ref with
            | inp v f => exact href_n qY1.val (Nat.le_of_lt qY1.isLt) (.inp v f) rfl hnnr
            | gate u f =>
                dsimp only [DagRef.isLeafP] at hrl; subst hrl; dsimp only [refDepFrom] at hrfA
                simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hnxr hnnr hnt ⊢
                exact hqA_nd_exact u.val (Nat.lt_trans u.isLt qY1.isLt) u.isLt hrfA hnxr hnnr (fun ht => absurd ht hnt)
          rcases local_top_fanout_one_taint hpr.pruned hlp'd qA hqA_top qY1.val (Nat.le_of_lt qY1.isLt) hqA_lt_qY1
              hno_join_AY (fun t _ htlt htt _ => hout_all t (fun h => by subst h; have := pruned_gate_le_out hpr.pruned ho qY1; omega) htt) with
            ⟨hno_atomA, ⟨_, _⟩⟩ | ⟨hno_escA, ⟨a1, _, hatomA⟩⟩
          · -- Case (a): NO atom-target gate `< qY1` depends on `qA` ⇒ BOTH arms of `qY1` evaluate to target, so `qY1 = .top`!
            have hndA : ∀ (ref : DagRef (n + p) qY1.val), (evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) ref).isCarrierAtom → refDepFrom d' qA ref = false := by
              intro ref hrat; cases ref with
              | inp _ _ => rfl
              | gate u f =>
                  dsimp only [refDepFrom]
                  exact hno_atomA ⟨u.val, Nat.lt_trans u.isLt qY1.isLt⟩ u.isLt
                    (fun ht => by have ht' : evalDagGate x0 d' u.val (Nat.lt_trans u.isLt qY1.isLt) = .top := ht; simp only [evalDagRef, ht', Mk.invPBool_top] at hrat; exact hrat)
            have hqY1_top_w : evalDagGate xw_n' d' qY1.val qY1.isLt = .top := by
              rw [evalDagGate_eq xw_n' d' qY1, hqY1j]; simp only [ite_true]
              rw [href_Y_exact _ (hlp'd.1 qY1).1 (hndA _ haY1) hY_ne.1 hY_ne.2.1 (fun ht => by rw [ht] at haY1; cases haY1),
                  href_Y_exact _ (hlp'd.1 qY1).2 (hndA _ haY2) hY_ne.2.2.1 hY_ne.2.2.2 (fun ht => by rw [ht] at haY2; cases haY2)]
              exact Mk.join_ne_atoms _ _ haY1 haY2 hneY12
            -- Now EVERY `.top`-target gate `≥ qA` stays in `↑pxAtom`!
            have hin : ∀ (m : Nat) (hm : m < d'.size), qA.val ≤ m → evalDagGate x0 d' m hm = .top →
                Mk.inUp pxAtom (evalDagGate xw_n' d' m hm) = true := by
              intro m; induction m using Nat.strongRecOn with
              | ind m ih =>
                  intro hm hge hm_top
                  by_cases hmqA : m = qA.val; subst hmqA; exact hqA_in_px
                  by_cases hmqY : m = qY1.val; subst hmqY; rw [hqY1_top_w]; simp [Mk.inUp]
                  have hnj : d'.isJoin ⟨m, hm⟩ = false := by
                    cases h : d'.isJoin ⟨m, hm⟩ with | false => rfl | true => exfalso; exact (decide_eq_true_iff.mp (hall ⟨m, hm⟩ (List.mem_finRange _))) ⟨by dsimp only; omega, fun he => hmqY (congrArg Fin.val he), h⟩
                  rcases pruned_gate_cases hpr.pruned ⟨m, hm⟩ with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨_, ha⟩ | ⟨_, ha⟩
                  · rw [hnj] at hj; cases hj
                  · simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmtt
                    have href_in : ∀ (ref : DagRef (n + p) m), (ref = d'.lhs ⟨m, hm⟩ ∨ ref = d'.rhs ⟨m, hm⟩) → ref.isLeafP →
                        evalDagRef x0 d' (Nat.le_of_lt hm) ref = .top → Mk.inUp pxAtom (evalDagRef xw_n' d' (Nat.le_of_lt hm) ref) = true := by
                      intro ref hlr hrl hrt; cases ref with
                      | inp v f => exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (embedAtom_isCarrierAtom (padNeut p g.rep v)); simp only [evalDagRef, x0, embed] at hrt; rw [hrt] at ha; exact ha
                      | gate u f =>
                          dsimp only [DagRef.isLeafP] at hrl; subst hrl; simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hrt ⊢
                          by_cases hu_ge : qA.val ≤ u.val; exact ih u.val u.isLt (Nat.lt_trans u.isLt hm) hu_ge hrt
                          have hndE : depFromGate d' qE u.val = false := by
                            cases h1 : depFromGate d' qE u.val with | false => rfl | true =>
                              exfalso; have ⟨hl0, hr0⟩ := (hno_esc_E ⟨u.val, Nat.lt_trans u.isLt hm⟩ (by dsimp only; omega) hrt h1).2 ⟨m, hm⟩ (by dsimp only; omega)
                              rcases hlr with hEq | hEq
                              · rw [← hEq] at hl0; simp [refUsesGate] at hl0
                              · rw [← hEq] at hr0; simp [refUsesGate] at hr0
                          rw [hpres_n u.val (Nat.lt_trans u.isLt hm) hndE (by rw [hrt]; intro h; cases h), hrt]; simp [Mk.inUp]
                    rw [evalDagGate_eq xw_n' d' ⟨m, hm⟩, hmtt.1.1]; simp only [Bool.false_eq_true, ite_false]
                    rw [Mk.inUp_meet pxAtom _ _ trivial, Bool.and_eq_true]
                    exact ⟨href_in _ (Or.inl rfl) (hlp'd.1 ⟨m, hm⟩).1 hmtt.1.2, href_in _ (Or.inr rfl) (hlp'd.1 ⟨m, hm⟩).2 hmtt.2⟩
                  · rw [hm_top] at ha; cases ha
                  · rw [hm_top] at ha; cases ha
            have hfo : fo = false := by have h := hlp'd.2; rw [ho] at h; exact h
            subst hfo
            have ho_top : evalDagGate x0 d' o.val o.isLt = .top := by have h := hpr.pruned.eval_top; unfold evalDag at h; rw [ho] at h; exact h
            have ho_in := hin o.val o.isLt (pruned_gate_le_out hpr.pruned ho qA) ho_top
            unfold evalDag at hbot_n; rw [ho] at hbot_n; simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hbot_n
            rw [hbot_n] at ho_in; simp [Mk.inUp, pxAtom] at ho_in
          · -- Case (b): `qA` captures into single color `a1`; at least one arm of `qY1` has target `≠ a1`!
            have hndA_ne : ∀ (ref : DagRef (n + p) qY1.val), ref.isLeafP →
                (evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) ref).isCarrierAtom →
                evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) ref ≠ a1 → refDepFrom d' qA ref = false := by
              intro ref hrl hrat hne'; cases ref with
              | inp _ _ => rfl
              | gate u f =>
                  dsimp only [DagRef.isLeafP] at hrl; subst hrl; dsimp only [refDepFrom]
                  simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hrat hne'
                  cases h1 : depFromGate d' qA u.val with
                  | false => rfl
                  | true => exfalso; exact hne' (hatomA ⟨u.val, Nat.lt_trans u.isLt qY1.isLt⟩ u.isLt (fun ht => by rw [ht] at hrat; cases hrat) h1)
            have hex_arm : ∃ c1 : Mk k, c1.isCarrierAtom ∧ Mk.inUp c1 (evalDagGate xw_n' d' qY1.val qY1.isLt) = true := by
              by_cases hl_ne : evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) (d'.lhs qY1) ≠ a1
              · refine ⟨evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) (d'.lhs qY1), haY1, ?_⟩
                rw [evalDagGate_eq xw_n' d' qY1, hqY1j]; simp only [ite_true]
                rw [href_Y_exact _ (hlp'd.1 qY1).1 (hndA_ne _ (hlp'd.1 qY1).1 haY1 hl_ne) hY_ne.1 hY_ne.2.1 (fun ht => by rw [ht] at haY1; cases haY1)]
                exact Mk.inUp_join_of_left _ _ _ haY1 (by dsimp only [x0]; simp [Mk.inUp])
              · have hr_ne : evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) (d'.rhs qY1) ≠ a1 := fun h => hneY12 (by
                  have hl_eq : evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) (d'.lhs qY1) = a1 := by
                    by_cases h' : evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) (d'.lhs qY1) = a1; exact h'; exact absurd h' hl_ne
                  exact hl_eq.trans h.symm)
                refine ⟨evalDagRef x0 d' (Nat.le_of_lt qY1.isLt) (d'.rhs qY1), haY2, ?_⟩
                rw [evalDagGate_eq xw_n' d' qY1, hqY1j]; simp only [ite_true]
                rw [href_Y_exact _ (hlp'd.1 qY1).2 (hndA_ne _ (hlp'd.1 qY1).2 haY2 hr_ne) hY_ne.2.2.1 hY_ne.2.2.2 (fun ht => by rw [ht] at haY2; cases haY2)]
                exact Mk.inUp_join_of_right _ _ _ haY2 (by dsimp only [x0]; simp [Mk.inUp])
            obtain ⟨c1, hc1, hqY1_in⟩ := hex_arm
            -- Every `.top`-target gate `≥ qY1` stays in `↑c1`!
            have hinY : ∀ (m : Nat) (hm : m < d'.size), qY1.val ≤ m → evalDagGate x0 d' m hm = .top →
                Mk.inUp c1 (evalDagGate xw_n' d' m hm) = true := by
              intro m; induction m using Nat.strongRecOn with
              | ind m ih =>
                  intro hm hge hm_top
                  by_cases hmqY : m = qY1.val; subst hmqY; exact hqY1_in
                  have hnj : d'.isJoin ⟨m, hm⟩ = false := by
                    cases h : d'.isJoin ⟨m, hm⟩ with | false => rfl | true => exfalso; have := hlast_Y1 ⟨m, hm⟩ h; dsimp at this; omega
                  rcases pruned_gate_cases hpr.pruned ⟨m, hm⟩ with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨_, ha⟩ | ⟨_, ha⟩
                  · rw [hnj] at hj; cases hj
                  · simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmtt
                    have href_in : ∀ (ref : DagRef (n + p) m), (ref = d'.lhs ⟨m, hm⟩ ∨ ref = d'.rhs ⟨m, hm⟩) → ref.isLeafP →
                        evalDagRef x0 d' (Nat.le_of_lt hm) ref = .top → Mk.inUp c1 (evalDagRef xw_n' d' (Nat.le_of_lt hm) ref) = true := by
                      intro ref hlr hrl hrt; cases ref with
                      | inp v f => exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (embedAtom_isCarrierAtom (padNeut p g.rep v)); simp only [evalDagRef, x0, embed] at hrt; rw [hrt] at ha; exact ha
                      | gate u f =>
                          dsimp only [DagRef.isLeafP] at hrl; subst hrl; simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hrt ⊢
                          by_cases hu_ge : qY1.val ≤ u.val; exact ih u.val u.isLt (Nat.lt_trans u.isLt hm) hu_ge hrt
                          have hndA : depFromGate d' qA u.val = false := by
                            cases h1 : depFromGate d' qA u.val with | false => rfl | true =>
                              exfalso; have ⟨hl0, hr0⟩ := (hno_escA ⟨u.val, Nat.lt_trans u.isLt hm⟩ (by dsimp only; omega) hrt h1).2 ⟨m, hm⟩ (by dsimp only; omega)
                              rcases hlr with hEq | hEq
                              · rw [← hEq] at hl0; simp [refUsesGate] at hl0
                              · rw [← hEq] at hr0; simp [refUsesGate] at hr0
                          have htop_ok : qA.val ≤ u.val ∨ depFromGate d' qE u.val = false := by
                            by_cases huA : qA.val ≤ u.val; exact Or.inl huA
                            right; cases h1 : depFromGate d' qE u.val with | false => rfl | true =>
                              exfalso; have ⟨hl0, hr0⟩ := (hno_esc_E ⟨u.val, Nat.lt_trans u.isLt hm⟩ (by dsimp only; omega) hrt h1).2 ⟨m, hm⟩ (by dsimp only; omega)
                              rcases hlr with hEq | hEq
                              · rw [← hEq] at hl0; simp [refUsesGate] at hl0
                              · rw [← hEq] at hr0; simp [refUsesGate] at hr0
                          rw [hqA_nd_exact u.val (Nat.lt_trans u.isLt hm) (by omega) hndA (by rw [hrt]; intro h; dsimp only [xAtom] at h; cases h) (by rw [hrt]; intro h; cases h) (fun _ => htop_ok), hrt]; simp [Mk.inUp]
                    rw [evalDagGate_eq xw_n' d' ⟨m, hm⟩, hmtt.1.1]; simp only [Bool.false_eq_true, ite_false]
                    rw [Mk.inUp_meet _ _ _ hc1, Bool.and_eq_true]
                    exact ⟨href_in _ (Or.inl rfl) (hlp'd.1 ⟨m, hm⟩).1 hmtt.1.2, href_in _ (Or.inr rfl) (hlp'd.1 ⟨m, hm⟩).2 hmtt.2⟩
                  · rw [hm_top] at ha; cases ha
                  · rw [hm_top] at ha; cases ha
            have hfo : fo = false := by have h := hlp'd.2; rw [ho] at h; exact h
            subst hfo
            have ho_top : evalDagGate x0 d' o.val o.isLt = .top := by have h := hpr.pruned.eval_top; unfold evalDag at h; rw [ho] at h; exact h
            have ho_in := hinY o.val o.isLt (pruned_gate_le_out hpr.pruned ho qY1) ho_top
            unfold evalDag at hbot_n; rw [ho] at hbot_n; simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hbot_n
            rw [hbot_n] at ho_in; cases c1 <;> simp [Mk.inUp, Mk.isCarrierAtom] at hc1 ho_in
        · simp only [decide_eq_false_iff_not] at hj
          by_cases h1 : qA.val < j.val
          · by_cases h2 : j ≠ qY1
            · by_cases h3 : d'.isJoin j = true
              · exact ⟨j, h1, h2, h3⟩
              · exfalso; exact hj (fun h => h3 h.2.2)
            · exfalso; exact hj (fun h => h2 h.2.1)
          · exfalso; exact hj (fun h => h1 h.1)
      obtain ⟨qB, hqA_lt_qB, hne_BY1, hqBj⟩ := hex_two_after
      -- Now `{qA, qY1, qB}` are ALL 3 internal joins! Order `q2 < q3` as `{qY1, qB}`!
      let q2 : Fin d'.size := if qY1.val < qB.val then qY1 else qB
      let q3 : Fin d'.size := if qY1.val < qB.val then qB else qY1
      have hq23 : q2.val < q3.val := by
        dsimp only [q2, q3]; have hne' : qY1.val ≠ qB.val := fun h => hne_BY1 (Fin.ext h.symm)
        by_cases h : qY1.val < qB.val <;> simp [h] <;> omega
      have hqA_lt_q2 : qA.val < q2.val := by dsimp only [q2]; split <;> assumption
      have hjq2 : d'.isJoin q2 = true := by dsimp only [q2]; split <;> assumption
      have hjq3 : d'.isJoin q3 = true := by dsimp only [q3]; split <;> assumption
      -- Every internal join is one of `{qA, q2, q3}` (since `d_X + d_Y = 3`)!
      have hne_A2 : qA ≠ q2 := fun h => by subst h; omega
      have hne_A3 : qA ≠ q3 := fun h => by subst h; omega
      have hne_23 : q2 ≠ q3 := fun h => by have := congrArg Fin.val h; omega
      have hall_int_mem : ∀ j : Fin d'.size, d'.isJoin j = true →
          (isDIntPair rX.val (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j)) (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = true ∨
           isDIntPair rY.val (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.lhs j)) (evalDagRef x0 d' (Nat.le_of_lt j.isLt) (d'.rhs j)) = true) →
          j = qA ∨ j = q2 ∨ j = q3 := by
        intro j hjj hint
        by_cases h1 : j = qA; exact Or.inl h1
        by_cases h2 : j = q2; exact Or.inr (Or.inl h2)
        by_cases h3 : j = q3; exact Or.inr (Or.inr h3)
        exfalso
        have h4 : 4 ≤ dIntDag g d' rX + dIntDag g d' rY := by
          unfold dIntDag; rw [countP_eq_sumNat, countP_eq_sumNat, ← sumNat_add]
          have hle := sumNat_le
            (fun u : Fin d'.size => (if u = j then 1 else 0) + (if u = qA then 1 else 0) + (if u = q2 then 1 else 0) + (if u = q3 then 1 else 0))
            (fun u => (if d'.isJoin u && isDIntPair rX.val (evalDagRef x0 d' (Nat.le_of_lt u.isLt) (d'.lhs u)) (evalDagRef x0 d' (Nat.le_of_lt u.isLt) (d'.rhs u)) then 1 else 0) +
                      (if d'.isJoin u && isDIntPair rY.val (evalDagRef x0 d' (Nat.le_of_lt u.isLt) (d'.lhs u)) (evalDagRef x0 d' (Nat.le_of_lt u.isLt) (d'.rhs u)) then 1 else 0))
            (List.finRange d'.size)
            (fun u _ => by
              have hq2i := hgt_qA_int q2 hqA_lt_q2 hjq2
              have hq3i := hgt_qA_int q3 (by omega) hjq3
              by_cases hu1 : u = j
              · subst hu1; rcases hint with h | h <;> simp [h1, h2, h3, hjj, h]
              · by_cases hu2 : u = qA
                · subst hu2; simp [hu1, hne_A2, hne_A3, hqAj, hqA_intX]
                · by_cases hu3 : u = q2
                  · subst hu3; rcases hq2i with h | h <;> simp [hu1, hu2, hne_23, hjq2, h]
                  · by_cases hu4 : u = q3
                    · subst hu4; rcases hq3i with h | h <;> simp [hu1, hu2, hu3, hjq3, h]
                    · simp [hu1, hu2, hu3, hu4])
          rw [sumNat_add, sumNat_add, sumNat_add,
              sumNat_ite_eq_of_mem j 1 _ (List.nodup_finRange _) (List.mem_finRange j),
              sumNat_ite_eq_of_mem qA 1 _ (List.nodup_finRange _) (List.mem_finRange qA),
              sumNat_ite_eq_of_mem q2 1 _ (List.nodup_finRange _) (List.mem_finRange q2),
              sumNat_ite_eq_of_mem q3 1 _ (List.nodup_finRange _) (List.mem_finRange q3)] at hle; omega
        omega
      have hlast3 : ∀ i : Fin d'.size, d'.isJoin i = true → i.val ≤ qA.val ∨ i = q2 ∨ i = q3 := by
        intro i hji
        rcases classify_join_gate g d' hpr.pruned i hji with ⟨r, hr⟩ | heb | ⟨ra, rb, fl', hlt', hcru⟩
        · have hm : i = qA ∨ i = q2 ∨ i = q3 := hall_int_mem i hji (by rcases hr_all r with hrr | hrr <;> (subst r; first | exact Or.inl hr | exact Or.inr hr))
          rcases hm with rfl | rfl | rfl; exact Or.inl (Nat.le_refl _); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
        · left; rw [hqE_uniq i hji heb]; omega
        · left; have := (hcr_norm i hji ra rb hlt' fl' hcru).1; omega
      have hlast2 : ∀ i : Fin d'.size, d'.isJoin i = true → i.val ≤ q2.val ∨ i = q3 := fun i hji => by
        rcases hlast3 i hji with hle | rfl | rfl; exact Or.inl (by omega); exact Or.inl (Nat.le_refl _); exact Or.inr rfl
      have hlast1 : ∀ i : Fin d'.size, d'.isJoin i = true → i.val ≤ q3.val := fun i hji => by
        rcases hlast2 i hji with hle | rfl <;> omega
      -- Exclude ALL 3 orders: `(X, X, Y)`, `(X, Y, X)`, `(X, Y, Y)`!
      rcases hgt_qA_int qB hqA_lt_qB hqBj with hqB_X | hqB_Y
      · -- `qB` is an `X`-join ⇒ `d_X = 2, d_Y = 1`, so `qY1` is ISOLATED!
        have hdY1 : dIntDag g d' rY = 1 := by
          have hdX2 : 2 ≤ dIntDag g d' rX := by
            unfold dIntDag; rw [countP_eq_sumNat]
            have hne_AB : qA ≠ qB := fun h => by subst h; omega
            have hle := sumNat_le (fun u : Fin d'.size => (if u = qA then 1 else 0) + (if u = qB then 1 else 0))
              (fun u => if d'.isJoin u && isDIntPair rX.val (evalDagRef x0 d' (Nat.le_of_lt u.isLt) (d'.lhs u)) (evalDagRef x0 d' (Nat.le_of_lt u.isLt) (d'.rhs u)) then 1 else 0)
              (List.finRange d'.size)
              (fun u _ => by
                by_cases h1 : u = qA
                · subst h1; simp [hne_AB, hqAj, hqA_intX]
                · by_cases h2 : u = qB
                  · subst h2; simp [h1, hqBj, hqB_X]
                  · simp [h1, h2])
            rw [sumNat_add, sumNat_ite_eq_of_mem qA 1 _ (List.nodup_finRange _) (List.mem_finRange qA),
                sumNat_ite_eq_of_mem qB 1 _ (List.nodup_finRange _) (List.mem_finRange qB)] at hle; omega
          omega
        have hqY1_iso : IsIsolatedJoin g d' qY1 :=
          isolated_of_unique_internal_join g d' hpr (by omega) rY qY1 hqY1j hqY1_intY hdY1 (fun j hjj hje => by
            rw [hqE_uniq j hjj hje]
            rcases hqE_arms with ⟨hl, hr⟩ | ⟨hl, hr⟩
            · exact ⟨(fun _ h => by rw [hl] at h; cases h), (fun _ h => by rw [hr] at h; injection h with ho'; exact hne_oXY ho')⟩
            · exact ⟨(fun _ h => by rw [hl] at h; injection h with ho'; exact hne_oXY ho'), (fun _ h => by rw [hr] at h; cases h)⟩)
        by_cases hord : qY1.val < qB.val
        · -- Order `(X, Y, X)`: `qY1 = q2` is PENULTIMATE and isolated with `F_top = 0`!
          have hq2_eq : q2 = qY1 := by simp [q2, hord]
          rw [← hq2_eq] at hqY1_iso
          exact not_penultimate_of_isolated g d' hpr hlp'd q2 q3 hjq2 hjq3 hq23 hlast2
            (fun t _ htlt htt _ => hout_all t (fun h => by subst h; have := pruned_gate_le_out hpr.pruned ho q3; omega) htt)
            hqY1_iso
        · -- Order `(X, X, Y)`: `qY1 = q3` is LAST and isolated!
          have hq3_eq : q3 = qY1 := by simp [q3, hord]
          rw [← hq3_eq] at hqY1_iso
          exact not_last_of_isolated g d' hpr hlp'd q3 hjq3 hlast1 hqY1_iso
      · -- Order `(X, Y, Y)`: BOTH `q2` and `q3` are internal `Y`-joins (`d_Y = 2, d_X = 1`), excluded by erasing `rY`!
        have hq2_Y : isDIntPair rY.val (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.lhs q2)) (evalDagRef x0 d' (Nat.le_of_lt q2.isLt) (d'.rhs q2)) = true := by
          by_cases hord : qY1.val < qB.val
          · have : q2 = qY1 := by simp [q2, hord]
            rw [this]; exact hqY1_intY
          · have : q2 = qB := by simp [q2, hord]
            rw [this]; exact hqB_Y
        have hq3_Y : isDIntPair rY.val (evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.lhs q3)) (evalDagRef x0 d' (Nat.le_of_lt q3.isLt) (d'.rhs q3)) = true := by
          by_cases hord : qY1.val < qB.val
          · have : q3 = qB := by simp [q3, hord]
            rw [this]; exact hqB_Y
          · have : q3 = qY1 := by simp [q3, hord]
            rw [this]; exact hqY1_intY
        let xwY : Word k n := fun v => eraseAtomMap oY (g.rep v)
        have hbotY : evalDag (embed (padNeut p xwY)) d' = .bot := by
          apply hpr.bot_off xwY
          · exact not_match_of_support_diff g (i := g.repCoord rY)
              (Or.inl ⟨by simp [xwY, eraseAtomMap, g.repCoord_val rY, oY, Cell.blockOrbit], by rw [g.repCoord_val rY]; intro h; cases h⟩)
          · exact not_disjoint_of_supp_some g (g.repCoord_inB_false rX)
              (by have hne' : (⟨rX.val, Nat.lt_of_lt_of_le rX.isLt (nonfixed_block_count_le g)⟩ : Fin k) ≠ oY := hne_oXY
                  simp [xwY, eraseAtomMap, g.repCoord_val rX, hne'])
        have hY_to_neut : ∀ q : Fin d'.size, d'.isJoin q = true →
            isDIntPair rY.val (evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.lhs q)) (evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.rhs q)) = true →
            eraseMkMap oY (evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.lhs q)) = .neut ∧
            eraseMkMap oY (evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.rhs q)) = .neut := by
          intro q hjj hqy
          have ⟨ha1, ha2, _⟩ := hpr.pruned.join_atoms q hjj
          cases hl : evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.lhs q) <;> cases hr' : evalDagRef x0 d' (Nat.le_of_lt q.isLt) (d'.rhs q) <;>
            try (rw [hl, hr'] at hqy; cases hqy)
          rw [hl, hr'] at hqy; simp only [isDIntPair, decide_eq_true_eq] at hqy
          rename_i o1 s1 o2 s2
          have h1 : o1 = oY := Fin.ext (by dsimp [oY, Cell.blockOrbit]; exact hqy.1)
          have h2 : o2 = oY := Fin.ext (by dsimp [oY, Cell.blockOrbit]; exact hqy.2.1)
          exact ⟨by dsimp only [eraseMkMap]; rw [ite_eq_left h1], by dsimp only [eraseMkMap]; rw [ite_eq_left h2]⟩
        have ⟨h2l, h2r⟩ := hY_to_neut q2 hjq2 hq2_Y
        have ⟨h3l, h3r⟩ := hY_to_neut q3 hjq3 hq3_Y
        have hneXY_val : rX.val ≠ rY.val := fun h => hneXY (Fin.ext h)
        exact exclude_last_two_same_map_atom g d' hpr hlp'd ho hF0 q2 q3 hjq2 hjq3 hq23 hlast2
          xwY hbotY (eraseMkMap oY) rfl (eraseMkMap_invPBool oY) (fun _ hu => eraseMkMap_isCarrierAtom oY hu)
          (fun v => by simp only [embed, padNeut]; split; exact (eraseMkMap_embedAtom oY _).symm; rfl)
          (fun i hilt hji hne => by
            have hlt2 : i.val < q2.val := by
              have hne' : i.val ≠ q2.val := fun h => hne (Fin.ext h)
              rcases hlast2 i hji with hle | he; omega; subst he; omega
            have ⟨ha1, ha2, hnej⟩ := hpr.pruned.join_atoms i hji
            rcases classify_join_gate g d' hpr.pruned i hji with ⟨r, hr⟩ | heb | ⟨ra, rb, fl', hlt', hcru⟩
            · rcases hr_all r with hrr | hrr
              · subst r
                cases hl : evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.lhs i) <;> cases hr' : evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i) <;>
                  try (rw [hl] at ha1; cases ha1) <;> try (rw [hr'] at ha2; cases ha2) <;> try (rw [hl, hr'] at hr; cases hr)
                rw [hl, hr'] at hr; simp only [isDIntPair, decide_eq_true_eq] at hr
                rename_i o1 s1 o2 s2
                have h1 : o1 ≠ oY := fun h => hne_oXY (Fin.ext (by have hv := congrArg Fin.val h; dsimp [oX, oY, Cell.blockOrbit] at hv ⊢; omega))
                have h2 : o2 ≠ oY := fun h => hne_oXY (Fin.ext (by have hv := congrArg Fin.val h; dsimp [oX, oY, Cell.blockOrbit] at hv ⊢; omega))
                dsimp only [eraseMkMap]; rw [ite_eq_right h1, ite_eq_right h2]; intro he; rw [hl, hr'] at hnej; exact hnej he
              · subst r; exfalso
                rcases hall_int_mem i hji (Or.inr hr) with h | h | h
                · subst i
                  cases hl : evalDagRef x0 d' (Nat.le_of_lt qA.isLt) (d'.lhs qA) <;> cases hr' : evalDagRef x0 d' (Nat.le_of_lt qA.isLt) (d'.rhs qA) <;>
                    rw [hl, hr'] at hr hqA_intX <;> simp [isDIntPair] at hr hqA_intX
                  exact hneXY (Fin.ext (hqA_intX.1.symm.trans hr.1))
                · subst i; omega
                · subst i; omega
            · rw [hqE_uniq i hji heb]
              rcases hqE_arms with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr] <;> (dsimp only [eraseMkMap]; rw [ite_eq_right hne_oXY]; intro h; cases h)
            · cases hl : evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.lhs i) <;> cases hr' : evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i) <;>
                try (rw [hl] at ha1; cases ha1) <;> try (rw [hr'] at ha2; cases ha2) <;> try (rw [hl, hr'] at hcru; cases hcru)
              rw [hl, hr'] at hcru; simp only [isDCrossPair, decide_eq_true_eq] at hcru
              rename_i o1 s1 o2 s2
              by_cases h1 : o1 = oY
              · subst h1; have h2 : o2 ≠ oY := fun h => by subst h; rcases hcru.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
                dsimp only [eraseMkMap]; rw [ite_eq_left rfl, ite_eq_right h2]; intro h; cases h
              · have h2 : o2 = oY := by
                  apply Fin.ext; dsimp [oY, Cell.blockOrbit] at *; have h1' : o1.val ≠ rY.val := fun h => h1 (Fin.ext h)
                  rcases hcru.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> (have := rY.isLt; have := ra.isLt; have := rb.isLt; omega)
                subst h2; dsimp only [eraseMkMap]; rw [ite_eq_right h1, ite_eq_left rfl]; intro h; cases h)
          .neut trivial h2l h2r (by rw [h3l, h3r, Mk.join_self]; simp [Mk.inUp])
  · omega

/-- **Theorem E (Exact Two-Block Mixed Lower Bound for ALL `b = 2, h ≥ 1`, arbitrary pinned `e`)**:
    Every `IsLeafP` exact-guard `d : Dag (n + p)` satisfies `2 * g.mLen + g.hLen + 7 ≤ d.size`. -/
theorem theorem_E_leafP_b2_mixed_lower_pin {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsExactGuardDagPin g p d) (hlp : d.IsLeafP)
    (hb : g.blocks = 2) (hh : 1 ≤ g.hLen) :
    2 * g.mLen + g.hLen + 7 ≤ d.size := by
  obtain ⟨d', hsz, hlp', hpr⟩ := prune_exact_guard_pin g d hd
  exact Nat.le_trans (theorem_E_leafP_b2_mixed_lower_pruned g d' hpr (hlp' hlp) hb hh) hsz

/-- **Theorem E (Constant-Free Corollary)**: `b = 2, h ≥ 1 → 2m + h + 7 ≤ d.size`. -/
theorem theorem_E_leafP_b2_mixed_lower {k n : Nat} (g : Cell k n) (d : Dag n)
    (hd : IsExactGuardDag g d) (hlp : d.IsLeafP)
    (hb : g.blocks = 2) (hh : 1 ≤ g.hLen) :
    2 * g.mLen + g.hLen + 7 ≤ d.size :=
  theorem_E_leafP_b2_mixed_lower_pin (p := 0) g d ((isExactGuardDagPin_zero_iff g d).mpr hd) hlp hb hh

/-! ### 8. Construction C1 (`b ≥ 3`, ALL `h ≥ 0`, exact size + `L04` pruned/1-cross) & Complete Theorem J -/

/-- Select a pivot block for Construction C1: a nonsingleton block (`blockSize ≥ 2`) when
    `h = 0 ∧ b < m`, and block `0` otherwise. -/
def c1PivotBlock {k n : Nat} (g : Cell k n) : Fin g.blocks :=
  if g.hLen = 0 ∧ g.blocks < g.mLen then
    match (List.finRange g.blocks).find? (fun r => decide (2 ≤ g.blockSize r)) with
    | some r => r
    | none => ⟨0, g.hblocks_pos⟩
  else ⟨0, g.hblocks_pos⟩

theorem c1PivotBlock_size_ge2 {k n : Nat} (g : Cell k n)
    (hh : g.hLen = 0) (hm : g.blocks < g.mLen) :
    2 ≤ g.blockSize (c1PivotBlock g) := by
  unfold c1PivotBlock; simp only [hh, hm, and_self, ite_true]
  cases hf : (List.finRange g.blocks).find? (fun r => decide (2 ≤ g.blockSize r)) with
  | some r =>
      have hfind : ∀ (l : List (Fin g.blocks)), l.find? (fun r => decide (2 ≤ g.blockSize r)) = some r → 2 ≤ g.blockSize r := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons a tl ih =>
            intro h; simp only [List.find?] at h
            by_cases ha : 2 ≤ g.blockSize a
            · simp only [decide_eq_true ha] at h; injection h with h'; subst h'; exact ha
            · simp only [decide_eq_false ha] at h; exact ih h
      exact hfind (List.finRange g.blocks) hf
  | none =>
      exfalso
      have hall : ∀ r ∈ List.finRange g.blocks, g.blockSize r ≤ 1 := fun r hr => by
        have hfalse := List.find?_eq_none.mp hf r hr
        by_cases h2 : 2 ≤ g.blockSize r
        · exact absurd (decide_eq_true h2) hfalse
        · omega
      have hle := sumNat_le (fun r => g.blockSize r) (fun _ => 1) (List.finRange g.blocks) hall
      rw [g.sum_blockSize, sumNat_const, List.length_finRange, Nat.one_mul] at hle
      omega

/-- Involution swapping block `0` with `c1PivotBlock g`. -/
def c1Perm {k n : Nat} (g : Cell k n) (i : Fin g.blocks) : Fin g.blocks :=
  let piv := c1PivotBlock g
  if i.val = 0 then piv
  else if i = piv then ⟨0, g.hblocks_pos⟩
  else i

theorem c1Perm_zero {k n : Nat} (g : Cell k n) :
    c1Perm g ⟨0, g.hblocks_pos⟩ = c1PivotBlock g := by
  simp [c1Perm]

theorem c1Perm_invol {k n : Nat} (g : Cell k n) (i : Fin g.blocks) :
    c1Perm g (c1Perm g i) = i := by
  unfold c1Perm; dsimp only
  by_cases h0 : i.val = 0
  · simp only [h0, ite_true]
    by_cases hp : (c1PivotBlock g).val = 0
    · simp only [hp, ite_true]; exact Fin.ext (hp.trans h0.symm)
    · simp only [hp, ite_false]; exact Fin.ext h0.symm
  · by_cases hp : i = c1PivotBlock g
    · subst hp; simp [h0]
    · simp only [h0, hp, ite_false]

theorem c1Perm_inj {k n : Nat} (g : Cell k n) {i j : Fin g.blocks}
    (h : c1Perm g i = c1Perm g j) : i = j := by
  have := congrArg (c1Perm g) h; rwa [c1Perm_invol, c1Perm_invol] at this

/-- Ordered pairs `(i, j)` with `1 ≤ i < j < b` for Construction C1. -/
def c1Pairs (b : Nat) : List (Fin b × Fin b) :=
  (List.finRange b).flatMap fun i =>
    if 1 ≤ i.val then
      ((List.finRange b).filter (fun j => decide (i.val < j.val))).map (fun j => (i, j))
    else []

theorem mem_c1Pairs_iff {b : Nat} (i j : Fin b) :
    (i, j) ∈ c1Pairs b ↔ 1 ≤ i.val ∧ i.val < j.val := by
  unfold c1Pairs
  constructor
  · intro h
    rcases List.mem_flatMap.mp h with ⟨a, _, ha⟩
    by_cases h1 : 1 ≤ a.val
    · simp only [h1, ite_true] at ha
      rcases List.mem_map.mp ha with ⟨c, hc, heq⟩
      have hfilt := (List.mem_filter.mp hc).2
      injection heq with hia hjc; subst hia; subst hjc
      exact ⟨h1, decide_eq_true_iff.mp hfilt⟩
    · simp only [h1, ite_false] at ha; cases ha
  · intro ⟨h1, hlt⟩
    refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
    simp only [h1, ite_true]
    exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hlt⟩, rfl⟩

theorem c1Pairs_nodup (b : Nat) : (c1Pairs b).Nodup := by
  unfold c1Pairs
  have haux : ∀ (ls : List (Fin b)), ls.Nodup →
      (ls.flatMap fun i => if 1 ≤ i.val then
        ((List.finRange b).filter (fun j => decide (i.val < j.val))).map (fun j => (i, j)) else []).Nodup := by
    intro ls; induction ls with
    | nil => intro _; exact List.nodup_nil
    | cons a tl ih =>
        intro hnd
        have ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hnd_tl, fun p hp1 q hp2 heq => ?_⟩
        · by_cases h1 : 1 ≤ a.val
          · simp only [h1, ite_true]
            have hmap_nd : ∀ (l : List (Fin b)), l.Nodup → (l.map (fun j => (a, j))).Nodup := fun l => by
              induction l with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih' =>
                  intro hnd'; have ⟨hnx, hxs⟩ := List.nodup_cons.mp hnd'
                  rw [List.map_cons, List.nodup_cons]
                  exact ⟨fun hm => by rcases List.mem_map.mp hm with ⟨y, hy, heq⟩; injection heq with _ hyx; subst hyx; exact hnx hy, ih' hxs⟩
            exact hmap_nd _ ((List.nodup_finRange b).filter _)
          · simp only [h1, ite_false]; exact List.nodup_nil
        · subst heq
          by_cases h1 : 1 ≤ a.val
          · simp only [h1, ite_true] at hp1
            rcases List.mem_map.mp hp1 with ⟨c, _, rfl⟩
            rcases List.mem_flatMap.mp hp2 with ⟨a', ha', ha'm⟩
            by_cases h1' : 1 ≤ a'.val
            · simp only [h1', ite_true] at ha'm
              rcases List.mem_map.mp ha'm with ⟨_, _, heq'⟩
              injection heq' with hae _; subst hae; exact hnot ha'
            · simp only [h1', ite_false] at ha'm; cases ha'm
          · simp only [h1, ite_false] at hp1; cases hp1
  exact haux (List.finRange b) (List.nodup_finRange b)

theorem c1Pairs_length_twice (b : Nat) (_hb : 1 ≤ b) :
    2 * (c1Pairs b).length = (b - 1) * (b - 2) := by
  have hlen_filter : ∀ (i : Fin b), ((List.finRange b).filter (fun j => decide (i.val < j.val))).length = b - 1 - i.val := by
    intro i
    have haux : ∀ (m : Nat) (t : Nat), ((List.finRange m).filter (fun j : Fin m => decide (t < j.val))).length = m - (t + 1) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
          intro t; rw [List.finRange_succ_last, List.filter_append, List.length_append]
          have h1 : ((List.finRange m).map Fin.castSucc |>.filter (fun j : Fin (m + 1) => decide (t < j.val))).length =
              ((List.finRange m).filter (fun j : Fin m => decide (t < j.val))).length := by
            clear ih; induction (List.finRange m) with
            | nil => rfl
            | cons x xs ih' => simp only [List.map_cons, List.filter_cons, Fin.val_castSucc]; split <;> simp [ih']
          rw [h1, ih t]
          simp only [List.filter_cons, List.filter_nil, Fin.val_last]
          by_cases ht : t < m <;> simp [ht] <;> omega
    have := haux b i.val; omega
  have hlen : (c1Pairs b).length = sumNat (fun i : Fin b => if 1 ≤ i.val then b - 1 - i.val else 0) (List.finRange b) := by
    unfold c1Pairs
    have haux : ∀ (ls : List (Fin b)),
        (ls.flatMap fun i => if 1 ≤ i.val then ((List.finRange b).filter (fun j => decide (i.val < j.val))).map (fun j => (i, j)) else []).length =
        sumNat (fun i : Fin b => if 1 ≤ i.val then b - 1 - i.val else 0) ls := by
      intro ls; induction ls with
      | nil => rfl
      | cons a tl ih =>
          rw [List.flatMap_cons, List.length_append, ih, sumNat]
          by_cases h1 : 1 ≤ a.val
          · simp [h1, hlen_filter a]
          · simp [h1]
    exact haux (List.finRange b)
  rw [hlen]
  have hsum : ∀ m, 2 * sumNat (fun i : Fin m => if 1 ≤ i.val then m - 1 - i.val else 0) (List.finRange m) = (m - 1) * (m - 2) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
        simp only [List.finRange_succ_last, sumNat_append, sumNat_cons, sumNat_nil, Nat.add_zero, Fin.val_last]
        have hlast : (if 1 ≤ m then m + 1 - 1 - m else 0) = 0 := by simp
        rw [hlast, Nat.add_zero]
        have hstep : ∀ (ls : List (Fin m)),
            sumNat (fun i : Fin (m + 1) => if 1 ≤ i.val then m + 1 - 1 - i.val else 0) (ls.map Fin.castSucc) =
            sumNat (fun i : Fin m => if 1 ≤ i.val then m - 1 - i.val else 0) ls +
            sumNat (fun i : Fin m => if 1 ≤ i.val then 1 else 0) ls := by
          intro ls; induction ls with
          | nil => rfl
          | cons a tl ih' =>
              simp only [List.map_cons, sumNat, Fin.val_castSucc, ih']
              by_cases h1 : 1 ≤ a.val
              · simp only [h1, ite_true]; have := a.isLt; omega
              · simp only [h1, ite_false]; omega
        rw [hstep (List.finRange m), Nat.mul_add, ih]
        have hcnt : sumNat (fun i : Fin m => if 1 ≤ i.val then 1 else 0) (List.finRange m) = m - 1 := by
          cases m with
          | zero => rfl
          | succ m' =>
              rw [List.finRange_succ, sumNat_cons]
              have h0 : (if 1 ≤ (0 : Fin (m' + 1)).val then 1 else 0) = 0 := by simp
              rw [h0, Nat.zero_add]
              have h1 : ∀ (ls : List (Fin m')), sumNat (fun i : Fin (m' + 1) => if 1 ≤ i.val then 1 else 0) (ls.map Fin.succ) = ls.length := by
                intro ls; induction ls with | nil => rfl | cons a tl ih' => simp [sumNat, ih']; omega
              rw [h1 (List.finRange m'), List.length_finRange]; omega
        rw [hcnt]
        cases m with
        | zero => rfl
        | succ m' =>
            cases m' with
            | zero => rfl
            | succ m'' =>
                have ha : m'' + 1 + 1 - 2 = m'' := by omega
                have hb' : m'' + 1 + 1 + 1 - 2 = m'' + 1 := by omega
                have hc : m'' + 1 + 1 - 1 = m'' + 1 := by omega
                have hd : m'' + 1 + 1 + 1 - 1 = m'' + 2 := by omega
                rw [ha, hb', hc, hd]
                have h1 : (m'' + 2) * (m'' + 1) = (m'' + 1) * m'' + 2 * (m'' + 1) := by
                  rw [Nat.add_mul, Nat.mul_comm m'' (m'' + 1)]
                omega
  exact hsum b

/-- Semantic value of Construction C1 for `b ≥ 3` (all `h ≥ 0`). -/
def c1ValL {k n : Nat} (g : Cell k n) (x : Word k n) : Mk k :=
  if g.hLen = 0 ∧ g.blocks < g.mLen then
    match g.blockList (c1PivotBlock g) with
    | vA :: _ => normVal g x vA
    | [] => .bot
  else if g.hLen = 0 then
    blockVal g x (c1PivotBlock g)
  else
    match g.neutralList with
    | v0 :: vs => neutVal x v0 vs
    | [] => .neut

def c1ValR {k n : Nat} (g : Cell k n) (x : Word k n) : Mk k :=
  if g.hLen = 0 ∧ g.blocks < g.mLen then
    match g.blockList (c1PivotBlock g) with
    | _ :: vB :: rest => meetList (normVal g x vB) (rest.map (normVal g x))
    | _ => .bot
  else
    blockVal g x (c1PivotBlock g)

def c1QSem {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (x : Word k n) : Mk k :=
  let r0 := c1Perm g ⟨0, by omega⟩
  let rs := c1Perm g ⟨g.blocks - 1, by omega⟩
  let x0 := embed x (g.repCoord r0)
  let zs := blockVal g x rs
  Mk.meet (Mk.meet (Mk.invP (blockVal g x r0)) (Mk.join x0 zs)) (Mk.join x0 (Mk.invP zs))

def c1USem {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (x : Word k n) : Mk k :=
  Mk.join (c1ValL g x) (c1QSem g hb x)

def c1V1Sem {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (x : Word k n) : Mk k :=
  Mk.meet (Mk.invP (blockVal g x (c1Perm g ⟨1, by omega⟩))) (c1USem g hb x)

def c1VSem {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (x : Word k n) (i : Fin g.blocks) : Mk k :=
  if i.val = 1 then
    c1V1Sem g hb x
  else if h2 : 2 ≤ i.val then
    let n0 := Mk.invP (blockVal g x (c1Perm g ⟨0, by omega⟩))
    let prev : Fin g.blocks := ⟨i.val - 1, by omega⟩
    let dPrev := if i.val = 2 then c1V1Sem g hb x else Mk.invP (blockVal g x (c1Perm g prev))
    Mk.meet (Mk.meet (Mk.invP (blockVal g x (c1Perm g i))) (Mk.join n0 (blockVal g x (c1Perm g prev))))
            (Mk.join n0 dPrev)
  else .top

def c1FSem {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (x : Word k n) (i : Fin g.blocks) : Mk k :=
  Mk.join (blockVal g x (c1Perm g i)) (c1VSem g hb x i)

def c1PairPosSem {k n : Nat} (g : Cell k n) (x : Word k n) (p : Fin g.blocks × Fin g.blocks) : Mk k :=
  Mk.join (Mk.invP (blockVal g x (c1Perm g p.2))) (blockVal g x (c1Perm g p.1))

def c1PairNegSem {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (x : Word k n) (p : Fin g.blocks × Fin g.blocks) : Mk k :=
  if p.1.val = 1 ∧ p.2.val = 2 then
    Mk.join (c1VSem g hb x p.2) (c1V1Sem g hb x)
  else
    Mk.join (Mk.invP (blockVal g x (c1Perm g p.2))) (Mk.invP (blockVal g x (c1Perm g p.1)))

def c1MSem {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (x : Word k n) : Mk k :=
  let f1 := c1FSem g hb x ⟨1, by omega⟩
  let fRest := ((List.finRange g.blocks).filter (fun i => decide (2 ≤ i.val))).map (c1FSem g hb x)
  let pFactors := (c1Pairs g.blocks).flatMap (fun p => [c1PairPosSem g x p, c1PairNegSem g hb x p])
  meetList f1 (fRest ++ pFactors)

def c1GSem {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (x : Word k n) : Mk k :=
  let m := c1MSem g hb x
  Mk.join (Mk.meet (c1ValR g x) m) (Mk.meet (c1QSem g hb x) m)

theorem c1_split_meet_eq {k n : Nat} (g : Cell k n) (x : Word k n)
    (hh : g.hLen = 0) (hm : g.blocks < g.mLen) :
    Mk.meet (c1ValL g x) (c1ValR g x) = blockVal g x (c1PivotBlock g) := by
  have h2 := c1PivotBlock_size_ge2 g hh hm
  unfold c1ValL c1ValR blockVal
  simp only [hh, hm, and_self, ite_true]
  cases hbl : g.blockList (c1PivotBlock g) with
  | nil => unfold Cell.blockSize at h2; rw [hbl] at h2; simp at h2
  | cons vA tl =>
      cases tl with
      | nil => unfold Cell.blockSize at h2; rw [hbl] at h2; simp at h2
      | cons vB rest =>
          simp only [List.map_cons, meetList]
          have hassoc : ∀ (a b : Mk k) (ls : List (Mk k)),
              Mk.meet a (meetList b ls) = meetList (Mk.meet a b) ls := fun a b ls => by
            induction ls generalizing a b with
            | nil => rfl
            | cons c cs ih => simp only [meetList, ih, Mk.meet_assoc]
          exact hassoc (normVal g x vA) (normVal g x vB) (rest.map (normVal g x))

private theorem c1ValR_consistent {k n : Nat} (g : Cell k n) (x : Word k n)
    (hcls : ∀ j ∈ g.blockList (c1PivotBlock g), normVal g x j = embed x (g.repCoord (c1PivotBlock g))) :
    c1ValR g x = embed x (g.repCoord (c1PivotBlock g)) := by
  unfold c1ValR
  by_cases hsp : g.hLen = 0 ∧ g.blocks < g.mLen
  · simp only [hsp]
    have h2 := c1PivotBlock_size_ge2 g hsp.1 hsp.2
    cases hbl : g.blockList (c1PivotBlock g) with
    | nil => unfold Cell.blockSize at h2; rw [hbl] at h2; simp at h2
    | cons vA tl =>
        cases tl with
        | nil => unfold Cell.blockSize at h2; rw [hbl] at h2; simp at h2
        | cons vB rest =>
            apply meetList_eq_const (embed x (g.repCoord (c1PivotBlock g)))
            · exact hcls vB (by rw [hbl]; exact List.Mem.tail _ (List.Mem.head _))
            · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
              exact hcls u (by rw [hbl]; exact List.Mem.tail _ (List.Mem.tail _ hu))
  · simp only [hsp, ite_false]; unfold blockVal
    cases hbl : g.blockList (c1PivotBlock g) with
    | nil => exact absurd hbl (g.blockList_ne_nil _)
    | cons vA rest =>
        apply meetList_eq_const (embed x (g.repCoord (c1PivotBlock g)))
        · exact hcls vA (by rw [hbl]; exact List.Mem.head _)
        · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
          exact hcls u (by rw [hbl]; exact List.Mem.tail _ hu)

private theorem c1ValL_consistent_h0 {k n : Nat} (g : Cell k n) (x : Word k n) (hh : g.hLen = 0)
    (hcls : ∀ j ∈ g.blockList (c1PivotBlock g), normVal g x j = embed x (g.repCoord (c1PivotBlock g))) :
    c1ValL g x = embed x (g.repCoord (c1PivotBlock g)) := by
  unfold c1ValL
  by_cases hm : g.blocks < g.mLen
  · simp only [hh, hm, and_self, ite_true]
    cases hbl : g.blockList (c1PivotBlock g) with
    | nil => exact absurd hbl (g.blockList_ne_nil _)
    | cons vA _ => exact hcls vA (by rw [hbl]; exact List.Mem.head _)
  · simp only [hh, hm, and_false, ite_false, ite_true]; unfold blockVal
    cases hbl : g.blockList (c1PivotBlock g) with
    | nil => exact absurd hbl (g.blockList_ne_nil _)
    | cons vA rest =>
        apply meetList_eq_const (embed x (g.repCoord (c1PivotBlock g)))
        · exact hcls vA (by rw [hbl]; exact List.Mem.head _)
        · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
          exact hcls u (by rw [hbl]; exact List.Mem.tail _ hu)

private theorem c1ValL_h_ge1_cases {k n : Nat} (g : Cell k n) (x : Word k n) (hh : g.hLen ≠ 0) :
    (c1ValL g x = .neut ↔ ∀ v : Fin n, g.inB v = true → x v = none) ∧
    (c1ValL g x = .neut ∨ c1ValL g x = .bot) := by
  have hne : g.neutralList ≠ [] := fun h => hh (by unfold Cell.hLen; rw [h]; rfl)
  unfold c1ValL; simp only [hh, false_and, ite_false]
  cases hnl : g.neutralList with
  | nil => exact absurd hnl hne
  | cons v0 vs =>
      have hiff : ∀ v, g.inB v = true ↔ v ∈ v0 :: vs := fun v => by
        rw [← hnl]; unfold Cell.neutralList; simp [List.mem_finRange]
      have he := eval_neutVal x v0 vs
      constructor
      · constructor
        · intro h v hv
          rcases all_true_or_false (fun w => (x w).isNone) (v0 :: vs) with hall | ⟨w, hw, hne'⟩
          · exact Option.isNone_iff_eq_none.mp (hall v ((hiff v).mp hv))
          · exfalso; dsimp only at h; have hbot : neutVal x v0 vs = .bot := he.2 ⟨w, hw, fun h' => by simp [h'] at hne'⟩; rw [hbot] at h; cases h
        · intro hall; exact he.1 (fun w hw => hall w ((hiff w).mpr hw))
      · rcases all_true_or_false (fun w => (x w).isNone) (v0 :: vs) with hall | ⟨w, hw, hne'⟩
        · exact Or.inl (he.1 (fun v hv => Option.isNone_iff_eq_none.mp (hall v hv)))
        · exact Or.inr (he.2 ⟨w, hw, fun h' => by simp [h'] at hne'⟩)

private theorem c1MSem_le_F {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (x : Word k n)
    (i : Fin g.blocks) (hi : 1 ≤ i.val) :
    Mk.le (c1MSem g hb x) (c1FSem g hb x i) := by
  unfold c1MSem
  by_cases h1 : i.val = 1
  · have hi1 : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hi1]; exact (meetList_le_elem _ _).1
  · exact (meetList_le_elem _ _).2 _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true (by omega)⟩, rfl⟩))

private theorem c1MSem_le_pairPos {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (x : Word k n)
    (i j : Fin g.blocks) (hi : 1 ≤ i.val) (hlt : i.val < j.val) :
    Mk.le (c1MSem g hb x) (c1PairPosSem g x (i, j)) := by
  unfold c1MSem; exact (meetList_le_elem _ _).2 _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨(i, j), (mem_c1Pairs_iff i j).mpr ⟨hi, hlt⟩, List.Mem.head _⟩))

private theorem c1MSem_le_pairNeg {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (x : Word k n)
    (i j : Fin g.blocks) (hi : 1 ≤ i.val) (hlt : i.val < j.val) :
    Mk.le (c1MSem g hb x) (c1PairNegSem g hb x (i, j)) := by
  unfold c1MSem; exact (meetList_le_elem _ _).2 _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨(i, j), (mem_c1Pairs_iff i j).mpr ⟨hi, hlt⟩, List.Mem.tail _ (List.Mem.head _)⟩))

private theorem c1VSem_le_invP {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (x : Word k n)
    (i : Fin g.blocks) (hi : 1 ≤ i.val) :
    Mk.le (c1VSem g hb x i) (Mk.invP (blockVal g x (c1Perm g i))) := by
  unfold c1VSem
  by_cases h1 : i.val = 1
  · simp only [h1, ite_true]; unfold c1V1Sem
    have hi1 : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hi1]; exact Mk.meet_le_left _ _
  · have h2 : 2 ≤ i.val := by omega
    simp only [h1, h2, ite_false, dite_true]
    exact Mk.le_trans (Mk.meet_le_left _ _) (Mk.meet_le_left _ _)

private theorem mk_le_atoms_eq {k : Nat} {a b : Mk k}
    (ha : a.isCarrierAtom) (hb : b.isCarrierAtom) (h : Mk.le a b) : a = b := by
  cases a <;> cases b <;> simp [Mk.isCarrierAtom, Mk.le] at ha hb h ⊢
  exact ⟨h.1, h.2⟩

private theorem mk_le_of_meet_atom_ne_bot {k : Nat} {a m : Mk k}
    (ha : a.isCarrierAtom) (hne : Mk.meet a m ≠ .bot) : Mk.le a m := by
  have hne_top : a ≠ .top := by cases a with | bot | top => cases ha | neut | atom _ _ => intro h; cases h
  unfold Mk.meet at hne
  simp only [hne_top, ite_false] at hne
  by_cases hm : m = .top
  · exact Or.inr (Or.inl hm)
  · simp only [hm, ite_false] at hne
    by_cases heq : a = m
    · exact Or.inr (Or.inr heq)
    · simp only [heq, ite_false] at hne; exact absurd rfl hne

private theorem c1QSem_le_invP0 {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (x : Word k n) :
    Mk.le (c1QSem g hb x) (Mk.invP (blockVal g x (c1Perm g ⟨0, by omega⟩))) := by
  unfold c1QSem; exact Mk.le_trans (Mk.meet_le_left _ _) (Mk.meet_le_left _ _)

private theorem c1Sem_is_exact_guard {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (d : Dag n) (hev : ∀ x : Word k n, evalDag (embed x) d = c1GSem g hb x) :
    IsExactGuardDag g d := by
  let p0 : Fin g.blocks := ⟨0, by omega⟩
  let p1 : Fin g.blocks := ⟨1, by omega⟩
  let ps : Fin g.blocks := ⟨g.blocks - 1, by omega⟩
  apply isExactGuardDag_of_cases
  · -- Target word `SameCell g x`
    intro x hsc; rw [hev x]
    have ⟨hB, hcls, hnf, hdiff⟩ := (sameCell_iff_normVal g x).mp hsc
    have hbv : ∀ r : Fin g.blocks, blockVal g x r = embed x (g.repCoord r) := fun r => by
      unfold blockVal; cases hbl : g.blockList r with
      | nil => exact absurd hbl (g.blockList_ne_nil r)
      | cons j js =>
          apply meetList_eq_const (embed x (g.repCoord r))
          · exact hcls r j (by rw [hbl]; exact List.Mem.head _)
          · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
            exact hcls r u (by rw [hbl]; exact List.Mem.tail _ hu)
    have hne_u : ∀ (i j : Fin g.blocks) (fl : Bool), i ≠ j →
        embed x (g.repCoord (c1Perm g i)) ≠ Mk.invPBool fl (embed x (g.repCoord (c1Perm g j))) := by
      intro i j fl hne heq
      have hnep : c1Perm g i ≠ c1Perm g j := fun h => hne (c1Perm_inj g h)
      cases h1 : x (g.repCoord (c1Perm g i)) with
      | none => have := hnf (c1Perm g i); simp [embed, h1, embedAtom, Mk.isNonFixed] at this
      | some ob1 =>
          cases h2 : x (g.repCoord (c1Perm g j)) with
          | none => have := hnf (c1Perm g j); simp [embed, h2, embedAtom, Mk.isNonFixed] at this
          | some ob2 =>
              simp only [embed, h1, h2, embedAtom, Mk.invPBool_atom] at heq
              exact hdiff _ _ hnep ob1.1 ob1.2 ob2.1 ob2.2 (by simp [embed, h1, embedAtom]) (by simp [embed, h2, embedAtom]) (by injection heq)
    have hQ : c1QSem g hb x = Mk.invP (embed x (g.repCoord (c1Perm g p0))) := by
      unfold c1QSem; dsimp only; rw [hbv, hbv]
      have h0s : p0 ≠ ps := fun h => by have := congrArg Fin.val h; dsimp [p0, ps] at this; omega
      rw [Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf _)) (Mk.isCarrierAtom_of_nonFixed (hnf _)) (hne_u p0 ps false h0s),
          Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf _)) (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf _))) (hne_u p0 ps true h0s),
          Mk.meet_top_right, Mk.meet_top_right]
    have hR : c1ValR g x = embed x (g.repCoord (c1Perm g p0)) := by
      rw [c1Perm_zero]; exact c1ValR_consistent g x (fun j hj => hcls _ j hj)
    have hU : c1USem g hb x = .top := by
      unfold c1USem; rw [hQ]
      by_cases hh : g.hLen = 0
      · rw [c1ValL_consistent_h0 g x hh (fun j hj => hcls _ j hj), ← c1Perm_zero]
        exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf _))
          (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf _))) (Mk.invP_ne_self_of_nonFixed _ (hnf _)).symm
      · have hL : c1ValL g x = .neut := (c1ValL_h_ge1_cases g x hh).1.mpr hB
        rw [hL]
        exact Mk.join_ne_atoms .neut _ trivial (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf _)))
          (fun h => by have hn := Mk.isNonFixed_invP (hnf (c1Perm g p0)); rw [← h] at hn; cases hn)
    have hV1 : c1V1Sem g hb x = Mk.invP (embed x (g.repCoord (c1Perm g p1))) := by
      unfold c1V1Sem; rw [hbv, hU, Mk.meet_top_right]
    have hV : ∀ i : Fin g.blocks, 1 ≤ i.val → c1VSem g hb x i = Mk.invP (embed x (g.repCoord (c1Perm g i))) := fun i hi => by
      unfold c1VSem
      by_cases h1 : i.val = 1
      · simp only [h1, ite_true]; have hi1 : i = p1 := Fin.ext h1; rw [hi1]; exact hV1
      · have h2 : 2 ≤ i.val := by omega
        simp only [h1, h2, ite_false, dite_true]
        let prev : Fin g.blocks := ⟨i.val - 1, by omega⟩
        have h0p : p0 ≠ prev := fun h => by have := congrArg Fin.val h; dsimp [p0, prev] at this; omega
        have hd_eq : (if i.val = 2 then c1V1Sem g hb x else Mk.invP (blockVal g x (c1Perm g prev))) =
            Mk.invP (embed x (g.repCoord (c1Perm g prev))) := by
          by_cases h2e : i.val = 2
          · simp only [h2e, ite_true, hV1]; congr 4; exact Fin.ext (by dsimp [p1, prev]; omega)
          · simp only [h2e, ite_false, hbv]
        rw [hd_eq, hbv, hbv, hbv]
        have hne1 : Mk.invP (embed x (g.repCoord (c1Perm g p0))) ≠ embed x (g.repCoord (c1Perm g prev)) := fun h =>
          hne_u prev p0 true h0p.symm h.symm
        have hne2 : Mk.invP (embed x (g.repCoord (c1Perm g p0))) ≠ Mk.invP (embed x (g.repCoord (c1Perm g prev))) := fun h =>
          hne_u p0 prev false h0p (by have := congrArg Mk.invP h; rwa [Mk.invP_invP, Mk.invP_invP] at this)
        rw [Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf _))) (Mk.isCarrierAtom_of_nonFixed (hnf _)) hne1,
            Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf _))) (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf _))) hne2,
            Mk.meet_top_right, Mk.meet_top_right]
    have hF : ∀ i : Fin g.blocks, 1 ≤ i.val → c1FSem g hb x i = .top := fun i hi => by
      unfold c1FSem; rw [hbv, hV i hi]
      exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf _))
        (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf _))) (Mk.invP_ne_self_of_nonFixed _ (hnf _)).symm
    have hM : c1MSem g hb x = .top := by
      unfold c1MSem; rw [meetList_eq_top_iff]; refine ⟨hF p1 (by simp [p1]), fun v hv => ?_⟩
      rcases List.mem_append.mp hv with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨i, hi, rfl⟩
        exact hF i (by have := decide_eq_true_iff.mp (List.mem_filter.mp hi).2; omega)
      · rcases List.mem_flatMap.mp h2 with ⟨⟨a, c⟩, hac, hmem⟩
        have ⟨ha1, hlt⟩ := (mem_c1Pairs_iff a c).mp hac
        have hne_ac : a ≠ c := fun h => by have := congrArg Fin.val h; omega
        have hne_pos : Mk.invP (embed x (g.repCoord (c1Perm g c))) ≠ embed x (g.repCoord (c1Perm g a)) := fun h =>
          hne_u a c true hne_ac h.symm
        have hne_neg : Mk.invP (embed x (g.repCoord (c1Perm g c))) ≠ Mk.invP (embed x (g.repCoord (c1Perm g a))) := fun h =>
          hne_u c a false hne_ac.symm (by have := congrArg Mk.invP h; rwa [Mk.invP_invP, Mk.invP_invP] at this)
        cases hmem with
        | head =>
            unfold c1PairPosSem; rw [hbv, hbv]
            exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf _))) (Mk.isCarrierAtom_of_nonFixed (hnf _)) hne_pos
        | tail _ hmem' =>
            cases hmem' with
            | head =>
                unfold c1PairNegSem
                by_cases h12 : a.val = 1 ∧ c.val = 2
                · simp only [h12, and_self, ite_true, hV c (by omega), hV1]
                  have ha_eq : a = p1 := Fin.ext h12.1; subst ha_eq
                  exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf _))) (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf _))) hne_neg
                · simp only [h12, ite_false, hbv]
                  exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf _))) (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf _))) hne_neg
            | tail _ hnil => cases hnil
    unfold c1GSem; dsimp only; rw [hR, hQ, hM, Mk.meet_top_right, Mk.meet_top_right]
    exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hnf _))
      (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf _))) (Mk.invP_ne_self_of_nonFixed _ (hnf _)).symm
  · -- Disjoint support `g.disjointSupport x`
    intro x hdisj; rw [hev x]
    have hu_e : ∀ r : Fin g.blocks, embed x (g.repCoord r) = .neut := fun r => by
      simp [embed, hdisj _ (g.repCoord_inB_false r), embedAtom]
    have hcls_e : ∀ (r : Fin g.blocks) (j : Fin n), j ∈ g.blockList r → normVal g x j = .neut := fun r j hj =>
      (normVal_eq_neut_iff g x j).mpr (hdisj j (g.inBlock_inB_false (List.mem_filter.mp hj).2))
    have hbv_e : ∀ r : Fin g.blocks, blockVal g x r = .neut := fun r => by
      unfold blockVal; cases hbl : g.blockList r with
      | nil => exact absurd hbl (g.blockList_ne_nil r)
      | cons j js =>
          apply meetList_eq_const .neut
          · exact hcls_e r j (by rw [hbl]; exact List.Mem.head _)
          · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
            exact hcls_e r u (by rw [hbl]; exact List.Mem.tail _ hu)
    have hR_e : c1ValR g x = .neut := by
      have := c1ValR_consistent g x (fun j hj => (hcls_e _ j hj).trans (hu_e _).symm)
      exact this.trans (hu_e _)
    have hQ_e : c1QSem g hb x = .neut := by simp [c1QSem, hbv_e, hu_e, Mk.invP, Mk.join_self, Mk.meet_self]
    have hU_e : c1USem g hb x = .neut := by
      unfold c1USem; rw [hQ_e]
      by_cases hh : g.hLen = 0
      · have hL : c1ValL g x = .neut := (c1ValL_consistent_h0 g x hh (fun j hj => (hcls_e _ j hj).trans (hu_e _).symm)).trans (hu_e _)
        rw [hL, Mk.join_self]
      · rcases (c1ValL_h_ge1_cases g x hh).2 with h | h <;> rw [h] <;> simp [Mk.join_self, Mk.join_bot_left]
    have hV1_e : c1V1Sem g hb x = .neut := by simp [c1V1Sem, hbv_e, hU_e, Mk.invP, Mk.meet_self]
    have hV_e : ∀ i : Fin g.blocks, 1 ≤ i.val → c1VSem g hb x i = .neut := fun i hi => by
      unfold c1VSem
      by_cases h1 : i.val = 1
      · simp [h1, hV1_e]
      · have h2 : 2 ≤ i.val := by omega
        simp only [h1, h2, ite_false, dite_true, hbv_e, Mk.invP, Mk.join_self, Mk.meet_self]
        split <;> simp [hV1_e, Mk.join_self, Mk.meet_self]
    have hF_e : ∀ i : Fin g.blocks, 1 ≤ i.val → c1FSem g hb x i = .neut := fun i hi => by
      simp [c1FSem, hbv_e, hV_e i hi, Mk.join_self]
    have hM_e : c1MSem g hb x = .neut := by
      unfold c1MSem; apply meetList_eq_const .neut
      · exact hF_e p1 (by simp [p1])
      · intro v hv; rcases List.mem_append.mp hv with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨i, hi, rfl⟩
          exact hF_e i (by have := decide_eq_true_iff.mp (List.mem_filter.mp hi).2; omega)
        · rcases List.mem_flatMap.mp h2 with ⟨⟨a, c⟩, hac, hmem⟩
          have ⟨ha1, hlt⟩ := (mem_c1Pairs_iff a c).mp hac
          cases hmem with
          | head => simp [c1PairPosSem, hbv_e, Mk.invP, Mk.join_self]
          | tail _ hmem' =>
              cases hmem' with
              | head =>
                  unfold c1PairNegSem; split
                  · simp [hV_e c (by omega), hV1_e, Mk.join_self]
                  · simp [hbv_e, Mk.invP, Mk.join_self]
              | tail _ hnil => cases hnil
    unfold c1GSem; dsimp only; rw [hR_e, hQ_e, hM_e, Mk.meet_self, Mk.join_self]
  · -- Off-cell word `¬ SameCell g x ∧ ¬ g.disjointSupport x`
    intro x hns hnd; rw [hev x]
    rcases classify_word_blocks g x hnd with ⟨r_bad, hbot⟩ | ⟨hall_ok, hcases⟩
    · -- Inconsistent block `r_bad`!
      let i_bad := c1Perm g r_bad
      have hbi : blockVal g x (c1Perm g i_bad) = .bot := by dsimp [i_bad]; rw [c1Perm_invol]; exact hbot
      by_cases hi0 : i_bad.val = 0
      · -- Inconsistent block `0` (`r_bad = c1PivotBlock g`)!
        have hr0 : r_bad = c1PivotBlock g := by
          have := congrArg (c1Perm g) (Fin.ext hi0 : i_bad = p0)
          dsimp [i_bad] at this; rw [c1Perm_invol, c1Perm_zero] at this; exact this
        subst hr0
        have hQ_bot : c1QSem g hb x = .bot := by
          unfold c1QSem; dsimp only; rw [c1Perm_zero, hbot, Mk.invP, Mk.meet_bot_left, Mk.meet_bot_left]
        by_cases hsp : g.hLen = 0 ∧ g.blocks < g.mLen
        · -- Split case: `L ∧ R = .bot`, `V_1 ≤ L`, `V_2 ≤ V_1`, `M ≤ V_2 ∨ V_1 ≤ L`!
          have hLR : Mk.meet (c1ValL g x) (c1ValR g x) = .bot := (c1_split_meet_eq g x hsp.1 hsp.2).trans hbot
          have hU_eq : c1USem g hb x = c1ValL g x := by unfold c1USem; rw [hQ_bot, Mk.join_bot_right]
          have hV1_le : Mk.le (c1V1Sem g hb x) (c1ValL g x) := by unfold c1V1Sem; rw [hU_eq]; exact Mk.meet_le_right _ _
          let p2 : Fin g.blocks := ⟨2, by omega⟩
          have hV2_le : Mk.le (c1VSem g hb x p2) (c1V1Sem g hb x) := by
            unfold c1VSem; simp only [p2, show (2 : Nat) ≠ 1 by omega, show (2 : Nat) ≤ 2 by omega, ite_false, dite_true, ite_true]
            rw [c1Perm_zero, hbot, Mk.invP, Mk.join_bot_left]
            exact Mk.meet_le_right _ _
          have hM_le : Mk.le (c1MSem g hb x) (c1ValL g x) := by
            have hp := c1MSem_le_pairNeg g hb x p1 p2 (by simp [p1]) (by simp [p1, p2])
            unfold c1PairNegSem at hp; simp only [p1, p2, and_self, ite_true] at hp
            exact Mk.le_trans hp (by have := Mk.le_join (Mk.le_trans hV2_le hV1_le) hV1_le; rwa [Mk.join_self] at this)
          have hRM_bot : Mk.meet (c1ValR g x) (c1MSem g hb x) = .bot := by
            have hle := Mk.le_meet (Mk.le_refl (c1ValR g x)) hM_le
            rw [Mk.meet_comm (c1ValR g x) (c1ValL g x), hLR] at hle
            exact Mk.le_bot_iff.mp hle
          unfold c1GSem; dsimp only; rw [hRM_bot, hQ_bot, Mk.meet_bot_left, Mk.join_self]
        · have hR_bot : c1ValR g x = .bot := by unfold c1ValR; simp [hsp, hbot]
          unfold c1GSem; dsimp only; rw [hR_bot, hQ_bot, Mk.meet_bot_left, Mk.join_self]
      · -- Inconsistent block `i_bad ≥ 1` ⇒ `F_{i_bad} = .bot` ⇒ `M = .bot` ⇒ `G = .bot`!
        have hF_bot : c1FSem g hb x i_bad = .bot := by
          unfold c1FSem
          have hv : c1VSem g hb x i_bad = .bot := by
            have := c1VSem_le_invP g hb x i_bad (by omega)
            rw [hbi, Mk.invP] at this; exact Mk.le_bot_iff.mp this
          rw [hbi, hv, Mk.join_self]
        have hM_bot : c1MSem g hb x = .bot := Mk.le_bot_iff.mp (by rw [← hF_bot]; exact c1MSem_le_F g hb x i_bad (by omega))
        unfold c1GSem; dsimp only; rw [hM_bot, Mk.meet_bot_right, Mk.meet_bot_right, Mk.join_self]
    · -- All blocks consistent!
      have hbv : ∀ r : Fin g.blocks, blockVal g x r = embed x (g.repCoord r) := fun r => (hall_ok r).2
      let u : Fin g.blocks → Mk k := fun i => embed x (g.repCoord (c1Perm g i))
      have hR_eq : c1ValR g x = u p0 := by
        dsimp [u]; rw [c1Perm_zero]; exact c1ValR_consistent g x (hall_ok (c1PivotBlock g)).1
      have hQ_le : Mk.le (c1QSem g hb x) (Mk.invP (u p0)) := by
        have := c1QSem_le_invP0 g hb x; rwa [hbv] at this
      have hV_le : ∀ i : Fin g.blocks, 1 ≤ i.val → Mk.le (c1VSem g hb x i) (Mk.invP (u i)) := fun i hi => by
        have := c1VSem_le_invP g hb x i hi; rwa [hbv] at this
      have hpairPos_le : ∀ i j : Fin g.blocks, 1 ≤ i.val → i.val < j.val →
          Mk.le (c1MSem g hb x) (Mk.join (Mk.invP (u j)) (u i)) := fun i j hi hlt => by
        have := c1MSem_le_pairPos g hb x i j hi hlt; unfold c1PairPosSem at this; rwa [hbv, hbv] at this
      have hpairNeg_le : ∀ i j : Fin g.blocks, 1 ≤ i.val → i.val < j.val →
          Mk.le (c1MSem g hb x) (Mk.join (Mk.invP (u j)) (Mk.invP (u i))) := fun i j hi hlt => by
        have := c1MSem_le_pairNeg g hb x i j hi hlt; unfold c1PairNegSem at this
        by_cases h12 : i.val = 1 ∧ j.val = 2
        · simp only [h12, and_self, ite_true] at this
          have hi1 : i = p1 := Fin.ext h12.1
          have h1 := hV_le j (by omega)
          have h2 : Mk.le (c1V1Sem g hb x) (Mk.invP (u i)) := by rw [hi1]; exact hV_le p1 (by simp [p1])
          exact Mk.le_trans this (Mk.le_join h1 h2)
        · simp only [h12, ite_false] at this; rwa [hbv, hbv] at this
      have hkill_of_M_le : ∀ a : Mk k, a.isCarrierAtom → a ≠ u p0 → a ≠ Mk.invP (u p0) →
          Mk.le (c1MSem g hb x) a → c1GSem g hb x = .bot := fun a ha hne1 hne2 hle => by
        have hu0a : (u p0).isCarrierAtom := embedAtom_isCarrierAtom _
        have hpu0a : (Mk.invP (u p0)).isCarrierAtom := (Mk.isCarrierAtom_invP_iff _).mpr hu0a
        have h1 : Mk.meet (c1ValR g x) (c1MSem g hb x) = .bot := by
          rw [hR_eq]; exact Mk.le_bot_iff.mp (Mk.le_trans (Mk.le_meet (Mk.le_refl _) hle) (by rw [Mk.meet_ne_atoms _ _ hu0a ha hne1.symm]; exact Mk.le_refl _))
        have h2 : Mk.meet (c1QSem g hb x) (c1MSem g hb x) = .bot :=
          Mk.le_bot_iff.mp (Mk.le_trans (Mk.le_meet hQ_le hle) (by rw [Mk.meet_ne_atoms _ _ hpu0a ha hne2.symm]; exact Mk.le_refl _))
        unfold c1GSem; dsimp only; rw [h1, h2, Mk.join_self]
      -- Case split on whether all blocks are occupied (`u i ≠ .neut`)!
      by_cases hu0_e : u p0 = .neut
      · -- Missing block `0`! Find the smallest `i ≥ 1` with `u i ≠ .neut`!
        have hex_occ : ∃ i : Fin g.blocks, 1 ≤ i.val ∧ u i ≠ .neut := by
          rcases hcases with ⟨r1, r2, hne_r, o, s1, s2, hx1, hx2⟩ | ⟨_, ⟨r_occ, hrocc⟩, _⟩
          · let i1 := c1Perm g r1; let i2 := c1Perm g r2
            have hne12 : i1 ≠ i2 := fun h => hne_r (c1Perm_inj g h)
            have hu1 : u i1 ≠ .neut := by dsimp [u, i1]; rw [c1Perm_invol]; simp [embed, hx1, embedAtom]
            have hu2 : u i2 ≠ .neut := by dsimp [u, i2]; rw [c1Perm_invol]; simp [embed, hx2, embedAtom]
            by_cases h01 : i1.val = 0
            · exact ⟨i2, by have : i2.val ≠ 0 := fun h => hne12 (Fin.ext (by omega)); omega, hu2⟩
            · exact ⟨i1, by omega, hu1⟩
          · let i0 := c1Perm g r_occ
            have hui : u i0 ≠ .neut := by
              dsimp [u, i0]; rw [c1Perm_invol]; cases h : x (g.repCoord r_occ) with
              | none => exact absurd h hrocc | some _ => simp [embed, h, embedAtom]
            have hi0_pos : 1 ≤ i0.val := by
              by_cases h0 : i0.val = 0
              · exfalso; have h0' : i0 = p0 := Fin.ext h0; rw [h0'] at hui; exact hui hu0_e
              · omega
            exact ⟨i0, hi0_pos, hui⟩
        -- Pick minimum `i_min ≥ 1` with `u i_min ≠ .neut`!
        have hmin : ∃ i : Fin g.blocks, 1 ≤ i.val ∧ u i ≠ .neut ∧ ∀ j : Fin g.blocks, 1 ≤ j.val → j.val < i.val → u j = .neut := by
          have haux : ∀ m (hm : m ≤ g.blocks), (∃ i : Fin g.blocks, i.val < m ∧ 1 ≤ i.val ∧ u i ≠ .neut) →
              ∃ i : Fin g.blocks, 1 ≤ i.val ∧ u i ≠ .neut ∧ ∀ j : Fin g.blocks, 1 ≤ j.val → j.val < i.val → u j = .neut := by
            intro m; induction m with
            | zero => intro _ ⟨_, h, _⟩; exact absurd h (Nat.not_lt_zero _)
            | succ m ih =>
                intro hm hex
                by_cases hprev : ∃ i : Fin g.blocks, i.val < m ∧ 1 ≤ i.val ∧ u i ≠ .neut
                · exact ih (Nat.le_of_succ_le hm) hprev
                · obtain ⟨i, hilt, hi1, hne⟩ := hex
                  have him : i.val = m := by
                    by_cases hlt : i.val < m; exact absurd ⟨i, hlt, hi1, hne⟩ hprev; clear hex_occ hprev; omega
                  refine ⟨i, hi1, hne, fun j hj1 hjlt => ?_⟩
                  by_cases hje : u j = .neut; exact hje
                  exact absurd ⟨j, by clear hex_occ hprev; omega, hj1, hje⟩ hprev
          obtain ⟨i, hi1, hne⟩ := hex_occ
          exact haux g.blocks (Nat.le_refl _) ⟨i, i.isLt, hi1, hne⟩
        obtain ⟨im, him1, hum_ne, hprev_e⟩ := hmin
        clear hex_occ
        have hFm : c1FSem g hb x im = u im := by
          unfold c1FSem; rw [hbv]
          have hVm_bot : c1VSem g hb x im = .bot := by
            by_cases h1 : im.val = 1
            · unfold c1VSem; simp only [h1, ite_true]; unfold c1V1Sem; rw [hbv]
              have him_eq : im = p1 := Fin.ext h1; subst him_eq
              have hL_le : Mk.le (c1ValL g x) .neut := by
                by_cases hh : g.hLen = 0
                · rw [c1ValL_consistent_h0 g x hh (hall_ok _).1, ← c1Perm_zero]; change Mk.le (u p0) .neut; rw [hu0_e]; exact Mk.le_refl _
                · rcases (c1ValL_h_ge1_cases g x hh).2 with h | h <;> rw [h] <;> simp [Mk.le]
              have hU_le : Mk.le (c1USem g hb x) .neut := by
                unfold c1USem; have := Mk.le_join hL_le (by rw [hu0_e, Mk.invP] at hQ_le; exact hQ_le); rwa [Mk.join_self] at this
              have hpu1_ne : Mk.invP (u p1) ≠ .neut := fun h => hum_ne (by have := congrArg Mk.invP h; rwa [Mk.invP_invP] at this)
              change Mk.meet (Mk.invP (u p1)) (c1USem g hb x) = .bot
              exact Mk.le_bot_iff.mp (Mk.le_trans (Mk.le_meet (Mk.le_refl _) hU_le)
                (by rw [Mk.meet_ne_atoms (Mk.invP (u p1)) .neut ((Mk.isCarrierAtom_invP_iff _).mpr (embedAtom_isCarrierAtom _)) trivial hpu1_ne]; exact Mk.le_refl _))
            · have h2 : 2 ≤ im.val := by omega
              unfold c1VSem; simp only [h1, h2, ite_false, dite_true, hbv]
              let prev : Fin g.blocks := ⟨im.val - 1, by omega⟩
              have hpe : u prev = .neut := hprev_e prev (by dsimp [prev]; omega) (by dsimp [prev]; omega)
              have hjoin_e : Mk.join (Mk.invP (u p0)) (u prev) = .neut := by rw [hu0_e, hpe, Mk.invP, Mk.join_self]
              have hpum_ne : Mk.invP (u im) ≠ .neut := fun h => hum_ne (by have := congrArg Mk.invP h; rwa [Mk.invP_invP] at this)
              change Mk.meet (Mk.meet (Mk.invP (u im)) (Mk.join (Mk.invP (u p0)) (u prev))) _ = .bot
              rw [hjoin_e, Mk.meet_ne_atoms (Mk.invP (u im)) .neut ((Mk.isCarrierAtom_invP_iff _).mpr (embedAtom_isCarrierAtom _)) trivial hpum_ne, Mk.meet_bot_left]
          rw [hVm_bot, Mk.join_bot_right]
        exact hkill_of_M_le (u im) (embedAtom_isCarrierAtom _) (by rw [hu0_e]; exact hum_ne) (by rw [hu0_e, Mk.invP]; exact hum_ne)
          (by rw [← hFm]; exact c1MSem_le_F g hb x im him1)
      · -- Block `0` is occupied (`u p0 ≠ .neut`, hence non-fixed)!
        have hu0_nf : (u p0).isNonFixed := by
          cases h : x (g.repCoord (c1Perm g p0)) with
          | none => exfalso; exact hu0_e (by simp [u, embed, h, embedAtom])
          | some _ => simp [u, embed, h, embedAtom, Mk.isNonFixed]
        by_cases hmis : ∃ i : Fin g.blocks, 1 ≤ i.val ∧ u i = .neut
        · -- Some block `i ≥ 1` is missing ⇒ `F_i = .neut` ⇒ `M ≤ .neut` ⇒ `G = .bot`!
          obtain ⟨im, him1, hum_e⟩ := hmis
          have hFm : c1FSem g hb x im = .neut := by
            unfold c1FSem; rw [hbv]
            have hle := hV_le im him1; rw [hum_e, Mk.invP] at hle
            have hj := Mk.le_join (Mk.le_refl .neut) hle; rw [Mk.join_self] at hj
            change Mk.join (u im) (c1VSem g hb x im) = .neut; rw [hum_e]
            cases hv : c1VSem g hb x im <;> rw [hv] at hj <;> simp [Mk.le, Mk.join] at hj ⊢
          exact hkill_of_M_le .neut trivial (fun h => hu0_e h.symm)
            (fun h => hu0_e (by have := congrArg Mk.invP h; rw [Mk.invP_invP] at this; exact this.symm))
            (by rw [← hFm]; exact c1MSem_le_F g hb x im him1)
        · -- ALL blocks `0..s` are occupied (non-fixed atoms)!
          have hall_nf : ∀ i : Fin g.blocks, (u i).isNonFixed := fun i => by
            have hne_e : u i ≠ .neut := by
              by_cases h0 : i.val = 0
              · have : i = p0 := Fin.ext h0; subst this; exact hu0_e
              · exact fun h => hmis ⟨i, by omega, h⟩
            cases h : x (g.repCoord (c1Perm g i)) with
            | none => exfalso; exact hne_e (by simp [u, embed, h, embedAtom])
            | some _ => simp [u, embed, h, embedAtom, Mk.isNonFixed]
          have hpu0_ne_u0 : Mk.invP (u p0) ≠ u p0 := Mk.invP_ne_self_of_nonFixed _ hu0_nf
          by_cases hmerg0 : ∃ i : Fin g.blocks, 1 ≤ i.val ∧ (u i = u p0 ∨ u i = Mk.invP (u p0))
          · -- Merge involving block `0`!
            obtain ⟨im0, him0_1, him0_u⟩ := hmerg0
            have hQ_bot_of_us : u ps = u p0 ∨ u ps = Mk.invP (u p0) → c1QSem g hb x = .bot := fun hus => by
              unfold c1QSem; dsimp only; rw [hbv, hbv]
              change Mk.meet (Mk.meet (Mk.invP (u p0)) (Mk.join (u p0) (u ps))) (Mk.join (u p0) (Mk.invP (u ps))) = .bot
              rcases hus with h | h <;> rw [h]
              · rw [Mk.join_self, Mk.meet_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hu0_nf)) (Mk.isCarrierAtom_of_nonFixed hu0_nf) hpu0_ne_u0, Mk.meet_bot_left]
              · rw [Mk.invP_invP, Mk.join_self, Mk.meet_assoc, Mk.meet_comm (Mk.join _ _), ← Mk.meet_assoc,
                    Mk.meet_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hu0_nf)) (Mk.isCarrierAtom_of_nonFixed hu0_nf) hpu0_ne_u0, Mk.meet_bot_left]
            by_cases hex_mid : ∃ i : Fin g.blocks, 1 ≤ i.val ∧ i.val < g.blocks - 1 ∧ (u i = u p0 ∨ u i = Mk.invP (u p0))
            · -- Suppose `G ≠ .bot`; then `∃ a ∈ {u 0, Pu 0}` with `a ≤ M` (and `a = Pu 0 → Q = Pu 0`).
              obtain ⟨i0, hi01, hi0lt, hui0⟩ := hex_mid
              by_cases hGbot : c1GSem g hb x = .bot; exact hGbot
              exfalso
              have hsurv : (Mk.le (u p0) (c1MSem g hb x)) ∨ (c1QSem g hb x = Mk.invP (u p0) ∧ Mk.le (Mk.invP (u p0)) (c1MSem g hb x)) := by
                unfold c1GSem at hGbot; dsimp only at hGbot; rw [hR_eq] at hGbot
                by_cases h1 : Mk.meet (u p0) (c1MSem g hb x) = .bot
                · right; rw [h1, Mk.join_bot_left] at hGbot
                  have hneQ : c1QSem g hb x ≠ .bot := fun h => hGbot (by rw [h, Mk.meet_bot_left])
                  have hQeq : c1QSem g hb x = Mk.invP (u p0) := by
                    have hpu0a := Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hu0_nf)
                    cases hq : c1QSem g hb x with
                    | bot => exact absurd hq hneQ
                    | top => exfalso; rw [hq] at hQ_le; cases hu : Mk.invP (u p0) <;> rw [hu] at hQ_le hpu0a <;> simp [Mk.le, Mk.isCarrierAtom] at hQ_le hpu0a
                    | neut => rw [hq] at hQ_le; exact mk_le_atoms_eq trivial hpu0a hQ_le
                    | atom _ _ => rw [hq] at hQ_le; exact mk_le_atoms_eq trivial hpu0a hQ_le
                  rw [hQeq] at hGbot
                  exact ⟨hQeq, mk_le_of_meet_atom_ne_bot (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hu0_nf)) hGbot⟩
                · exact Or.inl (mk_le_of_meet_atom_ne_bot (Mk.isCarrierAtom_of_nonFixed hu0_nf) h1)
              -- Step propagation: for any `1 ≤ j < s` with `u j ∈ {u 0, Pu 0}`,
              -- we get `u (j+1) ∈ {u 0, Pu 0}` AND `a = Pu (j+1)` (which forces `a ≠ u 0`, hence `a = Pu 0`!)
              have hstep_prop : ∀ (a : Mk k), (a = u p0 ∨ a = Mk.invP (u p0)) → Mk.le a (c1MSem g hb x) →
                  ∀ (j : Fin g.blocks) (_ : 1 ≤ j.val) (hjlt : j.val < g.blocks - 1), (u j = u p0 ∨ u j = Mk.invP (u p0)) →
                  let j1 : Fin g.blocks := ⟨j.val + 1, by omega⟩
                  (u j1 = u p0 ∨ u j1 = Mk.invP (u p0)) ∧ a = Mk.invP (u p0) := by
                intro a ha_mem ha_le j hj1 hjlt huj j1
                have ha_at : a.isCarrierAtom := by rcases ha_mem with rfl | rfl; exact Mk.isCarrierAtom_of_nonFixed hu0_nf; exact Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hu0_nf)
                have hVj1_le : Mk.le (c1VSem g hb x j1) (Mk.meet (Mk.invP (u j1)) (Mk.invP (u p0))) := by
                  unfold c1VSem; simp only [j1, show j.val + 1 ≠ 1 by omega, show 2 ≤ j.val + 1 by omega, ite_false, dite_true, hbv]
                  have hprev_eq : (⟨j.val + 1 - 1, by omega⟩ : Fin g.blocks) = j := Fin.ext (by dsimp only; omega)
                  rw [hprev_eq]
                  have hD_le : Mk.le (if j.val + 1 = 2 then c1V1Sem g hb x else Mk.invP (u j)) (Mk.invP (u j)) := by
                    by_cases h2 : j.val + 1 = 2
                    · simp only [h2, ite_true]; have hj_eq : j = p1 := Fin.ext (by dsimp [p1]; omega); rw [hj_eq]; exact hV_le p1 (by simp [p1])
                    · simp only [h2, ite_false]; exact Mk.le_refl _
                  change Mk.le (Mk.meet (Mk.meet (Mk.invP (u j1)) (Mk.join (Mk.invP (u p0)) (u j)))
                    (Mk.join (Mk.invP (u p0)) (if j.val + 1 = 2 then c1V1Sem g hb x else Mk.invP (u j)))) (Mk.meet (Mk.invP (u j1)) (Mk.invP (u p0)))
                  rcases huj with h | h
                  · have hjoin : Mk.le (Mk.join (Mk.invP (u p0)) (if j.val + 1 = 2 then c1V1Sem g hb x else Mk.invP (u j))) (Mk.invP (u p0)) := by
                      have hD' : Mk.le (if j.val + 1 = 2 then c1V1Sem g hb x else Mk.invP (u j)) (Mk.invP (u p0)) :=
                        Mk.le_trans hD_le (by rw [h]; exact Mk.le_refl _)
                      have := Mk.le_join (Mk.le_refl (Mk.invP (u p0))) hD'
                      rwa [Mk.join_self] at this
                    exact Mk.le_meet (Mk.meet_le_left (Mk.invP (u j1)) _) hjoin
                  · have hjoin : Mk.join (Mk.invP (u p0)) (u j) = Mk.invP (u p0) := by rw [h, Mk.join_self]
                    rw [hjoin]; exact Mk.meet_le_left _ _
                have huj1_in : u j1 = u p0 ∨ u j1 = Mk.invP (u p0) := by
                  by_cases hin : u j1 = u p0 ∨ u j1 = Mk.invP (u p0); exact hin
                  exfalso
                  have hne_p : Mk.invP (u j1) ≠ Mk.invP (u p0) := fun h => hin (Or.inl (by have := congrArg Mk.invP h; rwa [Mk.invP_invP, Mk.invP_invP] at this))
                  have hVj1_bot : c1VSem g hb x j1 = .bot := Mk.le_bot_iff.mp (Mk.le_trans hVj1_le (by
                    rw [Mk.meet_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hall_nf j1))) (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hu0_nf)) hne_p]; exact Mk.le_refl _))
                  have hFj1 : c1FSem g hb x j1 = u j1 := by unfold c1FSem; rw [hbv, hVj1_bot, Mk.join_bot_right]
                  have hle_a : Mk.le a (u j1) := Mk.le_trans ha_le (by rw [← hFj1]; exact c1MSem_le_F g hb x j1 (by dsimp [j1]; omega))
                  have heq_a : a = u j1 := mk_le_atoms_eq ha_at (Mk.isCarrierAtom_of_nonFixed (hall_nf j1)) hle_a
                  rcases ha_mem with rfl | rfl
                  · exact hin (Or.inl heq_a.symm)
                  · exact hin (Or.inr heq_a.symm)
                -- Pair factors `(j, j1)` force `M ≤ Pu j1`, hence `a = Pu j1`!
                have hM_le_puj1 : Mk.le (c1MSem g hb x) (Mk.invP (u j1)) := by
                  have hor : u j = Mk.invP (u j1) ∨ Mk.invP (u j) = Mk.invP (u j1) := by
                    rcases huj with h1 | h1 <;> rcases huj1_in with h2 | h2
                    · right; rw [h1, h2]
                    · left; rw [h1, h2, Mk.invP_invP]
                    · left; rw [h1, h2]
                    · right; rw [h1, h2]
                  rcases hor with h | h
                  · have hp := hpairPos_le j j1 hj1 (by dsimp [j1]; omega); rwa [h, Mk.join_self] at hp
                  · have hn := hpairNeg_le j j1 hj1 (by dsimp [j1]; omega); rwa [h, Mk.join_self] at hn
                have ha_eq_puj1 : a = Mk.invP (u j1) :=
                  mk_le_atoms_eq ha_at (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hall_nf j1))) (Mk.le_trans ha_le hM_le_puj1)
                refine ⟨huj1_in, ?_⟩
                rcases ha_mem with rfl | rfl
                · exfalso
                  have huj1_eq : u j1 = Mk.invP (u p0) := by have := congrArg Mk.invP ha_eq_puj1; rw [Mk.invP_invP] at this; exact this.symm
                  have hVj1_bot : c1VSem g hb x j1 = .bot := Mk.le_bot_iff.mp (Mk.le_trans hVj1_le (by
                    rw [← ha_eq_puj1, Mk.meet_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed hu0_nf) (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hu0_nf)) hpu0_ne_u0.symm]; exact Mk.le_refl _))
                  have hFj1 : c1FSem g hb x j1 = Mk.invP (u p0) := by
                    unfold c1FSem; rw [hbv, hVj1_bot, Mk.join_bot_right]; exact huj1_eq
                  have hle : Mk.le (u p0) (Mk.invP (u p0)) := Mk.le_trans ha_le (by rw [← hFj1]; exact c1MSem_le_F g hb x j1 (by dsimp [j1]; omega))
                  exact hpu0_ne_u0.symm (mk_le_atoms_eq (Mk.isCarrierAtom_of_nonFixed hu0_nf) (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hu0_nf)) hle)
                · rfl
              -- Propagate from `i0` to `ps`!
              have hreach_s : ∀ (a : Mk k), (a = u p0 ∨ a = Mk.invP (u p0)) → Mk.le a (c1MSem g hb x) →
                  (u ps = u p0 ∨ u ps = Mk.invP (u p0)) ∧ a = Mk.invP (u p0) := by
                intro a ha_mem ha_le
                have hind : ∀ (d : Nat) (j : Fin g.blocks), 1 ≤ j.val → j.val + d = g.blocks - 1 →
                    (u j = u p0 ∨ u j = Mk.invP (u p0)) →
                    (u ps = u p0 ∨ u ps = Mk.invP (u p0)) ∧ (d ≠ 0 → a = Mk.invP (u p0)) := by
                  intro d; induction d with
                  | zero =>
                      intro j _ heq huj
                      have hj_eq : j = ps := Fin.ext (by dsimp [ps]; omega); subst hj_eq
                      exact ⟨huj, fun h => absurd rfl h⟩
                  | succ d ih =>
                      intro j hj1 heq huj
                      have ⟨huj1, ha_eq⟩ := hstep_prop a ha_mem ha_le j hj1 (by omega) huj
                      have ⟨hus, _⟩ := ih ⟨j.val + 1, by have := j.isLt; omega⟩ (by dsimp only; omega) (by dsimp only; omega) huj1
                      exact ⟨hus, fun _ => ha_eq⟩
                have ⟨hus, haq⟩ := hind (g.blocks - 1 - i0.val) i0 hi01 (by omega) hui0
                exact ⟨hus, haq (by clear haq; omega)⟩
              rcases hsurv with hle0 | ⟨hQeq, hlep⟩
              · have ⟨_, ha_eq⟩ := hreach_s (u p0) (Or.inl rfl) hle0; exact hpu0_ne_u0 ha_eq.symm
              · have ⟨hus, _⟩ := hreach_s (Mk.invP (u p0)) (Or.inr rfl) hlep
                rw [hQ_bot_of_us hus] at hQeq
                have hnf0 := Mk.isNonFixed_invP hu0_nf; rw [← hQeq] at hnf0; cases hnf0
            · -- Only `ps` shares orbit with `p0` (in particular `p1` does NOT)!
              have hi0_s : im0 = ps := Fin.ext (by
                by_cases hlt : im0.val < g.blocks - 1
                · exact absurd ⟨im0, him0_1, hlt, him0_u⟩ hex_mid
                · have := im0.isLt; dsimp [ps]; omega)
              subst hi0_s
              have hQ_bot : c1QSem g hb x = .bot := hQ_bot_of_us him0_u
              have hu1_not : u p1 ≠ u p0 ∧ u p1 ≠ Mk.invP (u p0) := ⟨
                fun h => hex_mid ⟨p1, by simp [p1], by dsimp [p1]; omega, Or.inl h⟩,
                fun h => hex_mid ⟨p1, by simp [p1], by dsimp [p1]; omega, Or.inr h⟩⟩
              have hpu1_ne_u0 : Mk.invP (u p1) ≠ u p0 := fun h => hu1_not.2 (by have := congrArg Mk.invP h; rw [Mk.invP_invP] at this; exact this)
              have hU_eq : c1USem g hb x = c1ValL g x := by unfold c1USem; rw [hQ_bot, Mk.join_bot_right]
              have hV1_bot : c1V1Sem g hb x = .bot := by
                unfold c1V1Sem; rw [hbv, hU_eq]
                by_cases hh : g.hLen = 0
                · rw [c1ValL_consistent_h0 g x hh (hall_ok _).1, ← c1Perm_zero]
                  exact Mk.meet_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hall_nf p1))) (Mk.isCarrierAtom_of_nonFixed hu0_nf) hpu1_ne_u0
                · rcases (c1ValL_h_ge1_cases g x hh).2 with h | h <;> rw [h]
                  · exact Mk.meet_ne_atoms _ .neut (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hall_nf p1))) trivial (fun h' => by have hn := Mk.isNonFixed_invP (hall_nf p1); rw [h'] at hn; cases hn)
                  · exact Mk.meet_bot_right _
              have hF1 : c1FSem g hb x p1 = u p1 := by
                unfold c1FSem; rw [hbv]; unfold c1VSem; simp only [p1, ite_true, hV1_bot, Mk.join_bot_right]; rfl
              exact hkill_of_M_le (u p1) (Mk.isCarrierAtom_of_nonFixed (hall_nf p1)) hu1_not.1 hu1_not.2
                (by rw [← hF1]; exact c1MSem_le_F g hb x p1 (by simp [p1]))
          · -- NO `i ≥ 1` shares orbit with `p0`!
            have hno0 : ∀ i : Fin g.blocks, 1 ≤ i.val → u i ≠ u p0 ∧ u i ≠ Mk.invP (u p0) := fun i hi =>
              ⟨fun h => hmerg0 ⟨i, hi, Or.inl h⟩, fun h => hmerg0 ⟨i, hi, Or.inr h⟩⟩
            rcases hcases with ⟨r1, r2, hne_r, o, s1, s2, hx1, hx2⟩ | ⟨hdiff, _, hmiss' | hall_occ⟩
            · -- Merge between `r1` and `r2` (both `≥ 1` after `c1Perm`)!
              let i1 := c1Perm g r1; let i2 := c1Perm g r2
              have hne12 : i1 ≠ i2 := fun h => hne_r (c1Perm_inj g h)
              have hu1 : u i1 = .atom o s1 := by dsimp [u, i1]; rw [c1Perm_invol]; simp [embed, hx1, embedAtom]
              have hu2 : u i2 = .atom o s2 := by dsimp [u, i2]; rw [c1Perm_invol]; simp [embed, hx2, embedAtom]
              have hor12 : u i1 = u i2 ∨ u i1 = Mk.invP (u i2) := by
                rw [hu1, hu2, Mk.invP]; cases s1 <;> cases s2 <;> simp
              have h1pos : 1 ≤ i1.val := by
                by_cases h0 : i1.val = 0
                · exfalso; have hi10 : i1 = p0 := Fin.ext h0; rw [hi10] at hor12
                  have h2pos : 1 ≤ i2.val := by have : i2.val ≠ 0 := fun h => hne12 (Fin.ext (by omega)); omega
                  rcases hor12 with h | h
                  · exact (hno0 i2 h2pos).1 h.symm
                  · exact (hno0 i2 h2pos).2 (by have := congrArg Mk.invP h; rw [Mk.invP_invP] at this; exact this.symm)
                · omega
              have h2pos : 1 ≤ i2.val := by
                by_cases h0 : i2.val = 0
                · exfalso; have hi20 : i2 = p0 := Fin.ext h0; rw [hi20] at hor12
                  rcases hor12 with h | h
                  · exact (hno0 i1 h1pos).1 h
                  · exact (hno0 i1 h1pos).2 h
                · omega
              let a := if i1.val < i2.val then i1 else i2
              let c := if i1.val < i2.val then i2 else i1
              have hac_lt : a.val < c.val := by
                dsimp [a, c]; have : i1.val ≠ i2.val := fun h => hne12 (Fin.ext h)
                by_cases h : i1.val < i2.val <;> simp [h] <;> omega
              have ha1 : 1 ≤ a.val := by dsimp [a]; split <;> assumption
              have hc1 : 1 ≤ c.val := by omega
              have hor_ac : u a = Mk.invP (u c) ∨ Mk.invP (u a) = Mk.invP (u c) := by
                dsimp [a, c]; by_cases h : i1.val < i2.val
                · simp only [h, ite_true]
                  rcases hor12 with h' | h'
                  · right; rw [h']
                  · left; exact h'
                · simp only [h, ite_false]
                  rcases hor12 with h' | h'
                  · right; rw [h']
                  · left; have := congrArg Mk.invP h'; rw [Mk.invP_invP] at this; exact this.symm
              have hM_le_puc : Mk.le (c1MSem g hb x) (Mk.invP (u c)) := by
                rcases hor_ac with h | h
                · have hp := hpairPos_le a c ha1 hac_lt; rwa [h, Mk.join_self] at hp
                · have hn := hpairNeg_le a c ha1 hac_lt; rwa [h, Mk.join_self] at hn
              have hpuc_ne : Mk.invP (u c) ≠ u p0 ∧ Mk.invP (u c) ≠ Mk.invP (u p0) := ⟨
                fun h => (hno0 c hc1).2 (by have := congrArg Mk.invP h; rw [Mk.invP_invP] at this; exact this),
                fun h => (hno0 c hc1).1 (by have := congrArg Mk.invP h; rwa [Mk.invP_invP, Mk.invP_invP] at this)⟩
              exact hkill_of_M_le (Mk.invP (u c)) (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hall_nf c))) hpuc_ne.1 hpuc_ne.2 hM_le_puc
            · obtain ⟨r_mis, hmis'⟩ := hmiss'
              exfalso; have := hall_nf (c1Perm g r_mis); dsimp [u] at this; rw [c1Perm_invol] at this
              simp [embed, hmis', embedAtom, Mk.isNonFixed] at this
            · -- All `b` blocks occupied in distinct orbits ⇒ MUST have `h ≥ 1` and bad neutral (`E = .bot`)!
              have hne_h0 : g.hLen ≠ 0 := by
                intro hh; apply hns; apply (sameCell_iff_normVal g x).mpr
                refine ⟨(fun v hv => by rw [g.inB_false_of_hLen_zero hh v] at hv; cases hv),
                        fun r => (hall_ok r).1,
                        (fun r => by have := hall_nf (c1Perm g r); dsimp [u] at this; rwa [c1Perm_invol] at this),
                        fun r1 r2 hne o1 s1 o2 s2 h1 h2 => by
                          cases hx1 : x (g.repCoord r1) with
                          | none => simp [embed, hx1, embedAtom] at h1
                          | some ob1 =>
                              cases hx2 : x (g.repCoord r2) with
                              | none => simp [embed, hx2, embedAtom] at h2
                              | some ob2 =>
                                  simp only [embed, hx1, hx2, embedAtom] at h1 h2
                                  injection h1 with ho1 hs1; injection h2 with ho2 hs2
                                  exact hdiff r1 r2 hne o1 s1 o2 s2 (by rw [hx1]; exact congrArg some (Prod.ext ho1 hs1))
                                    (by rw [hx2]; exact congrArg some (Prod.ext ho2 hs2))⟩
              have hL_bot : c1ValL g x = .bot := by
                rcases (c1ValL_h_ge1_cases g x hne_h0).2 with h | h
                · exfalso; apply hns; apply (sameCell_iff_normVal g x).mpr
                  refine ⟨(c1ValL_h_ge1_cases g x hne_h0).1.mp h,
                          fun r => (hall_ok r).1,
                          (fun r => by have := hall_nf (c1Perm g r); dsimp [u] at this; rwa [c1Perm_invol] at this),
                          fun r1 r2 hne o1 s1 o2 s2 h1 h2 => by
                            cases hx1 : x (g.repCoord r1) with
                            | none => simp [embed, hx1, embedAtom] at h1
                            | some ob1 =>
                                cases hx2 : x (g.repCoord r2) with
                                | none => simp [embed, hx2, embedAtom] at h2
                                | some ob2 =>
                                    simp only [embed, hx1, hx2, embedAtom] at h1 h2
                                    injection h1 with ho1 hs1; injection h2 with ho2 hs2
                                    exact hdiff r1 r2 hne o1 s1 o2 s2 (by rw [hx1]; exact congrArg some (Prod.ext ho1 hs1))
                                      (by rw [hx2]; exact congrArg some (Prod.ext ho2 hs2))⟩
                · exact h
              have hU_le : Mk.le (c1USem g hb x) (Mk.invP (u p0)) := by
                unfold c1USem; rw [hL_bot, Mk.join_bot_left]; exact hQ_le
              have hpu1_ne_pu0 : Mk.invP (u p1) ≠ Mk.invP (u p0) := fun h =>
                (hno0 p1 (by simp [p1])).1 (by have := congrArg Mk.invP h; rwa [Mk.invP_invP, Mk.invP_invP] at this)
              have hV1_bot : c1V1Sem g hb x = .bot := by
                unfold c1V1Sem; rw [hbv]
                exact Mk.le_bot_iff.mp (Mk.le_trans (Mk.le_meet (Mk.le_refl _) hU_le)
                  (by rw [Mk.meet_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hall_nf p1)))
                        (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hu0_nf)) hpu1_ne_pu0]; exact Mk.le_refl _))
              have hF1 : c1FSem g hb x p1 = u p1 := by
                unfold c1FSem; rw [hbv]; unfold c1VSem; simp only [p1, ite_true, hV1_bot, Mk.join_bot_right]; rfl
              exact hkill_of_M_le (u p1) (Mk.isCarrierAtom_of_nonFixed (hall_nf p1)) (hno0 p1 (by simp [p1])).1 (hno0 p1 (by simp [p1])).2
                (by rw [← hF1]; exact c1MSem_le_F g hb x p1 (by simp [p1]))

private theorem pushMeetW_gate_structure {n : Nat} :
    (tl : List (WRef n)) → (gs : List (WGate n)) → (hd : WRef n) →
    let res := pushMeetW gs hd tl
    (∃ suf, res.1 = gs ++ suf ∧ suf.length = tl.length) ∧
    (∀ (j : Nat) (hj : j < res.1.length), gs.length ≤ j → (res.1[j]'hj).isJoin = false) ∧
    (∀ (j : Nat) (hj1 : j + 1 < res.1.length), gs.length ≤ j → (res.1[j + 1]'hj1).l = (.inr j, false)) ∧
    (tl ≠ [] → res.2 = (.inr (res.1.length - 1), false))
  | [], gs, _ =>
      ⟨⟨[], (List.append_nil gs).symm, rfl⟩,
       fun j hj hge => by exfalso; dsimp only [pushMeetW] at hj; omega,
       fun j hj1 hge => by exfalso; dsimp only [pushMeetW] at hj1; omega,
       fun h => absurd rfl h⟩
  | r :: rs, gs, hd => by
      let gs' := gs ++ [⟨false, hd, r⟩]
      have hlen' : gs'.length = gs.length + 1 := List.length_append
      obtain ⟨⟨suf, hsuf, hsufl⟩, hih_j, hih_l, hih_out⟩ := pushMeetW_gate_structure rs gs' (.inr gs.length, false)
      have hres_eq : (pushMeetW gs hd (r :: rs)).1 = gs' ++ suf := hsuf
      refine ⟨⟨⟨false, hd, r⟩ :: suf, by simp only [pushMeetW]; rw [hsuf, List.append_assoc]; rfl, by simp [hsufl]⟩, ?_, ?_, ?_⟩
      · intro j hj hge
        by_cases h0 : j = gs.length
        · subst h0
          have hget : (pushMeetW gs hd (r :: rs)).1[gs.length]'hj = gs'[gs.length]'(by rw [hlen']; omega) := by
            have hlt' : gs.length < gs'.length := by rw [hlen']; omega
            have h' : (gs' ++ suf)[gs.length]'(by rw [← hres_eq]; exact hj) = gs'[gs.length]'hlt' := List.getElem_append_left hlt'
            simpa [hres_eq] using h'
          rw [hget]; dsimp only [gs']; rw [List.getElem_append_right (Nat.le_refl _)]; simp
        · exact hih_j j hj (by rw [hlen']; omega)
      · intro j hj1 hge
        by_cases h0 : j = gs.length
        · subst h0
          cases rs with
          | nil =>
              exfalso; dsimp only [pushMeetW] at hj1
              rw [List.length_append] at hj1; simp at hj1
          | cons r2 rs2 =>
              let gs'' := gs' ++ [⟨false, (.inr gs.length, false), r2⟩]
              obtain ⟨⟨suf2, hsuf2, _⟩, _, _, _⟩ := pushMeetW_gate_structure rs2 gs'' (.inr gs'.length, false)
              have hres2 : (pushMeetW gs hd (r :: r2 :: rs2)).1 = gs'' ++ suf2 := hsuf2
              have hget : (pushMeetW gs hd (r :: r2 :: rs2)).1[gs.length + 1]'hj1 = gs''[gs.length + 1]'(by dsimp [gs'']; rw [List.length_append, hlen']; simp) := by
                have hlt'' : gs.length + 1 < gs''.length := by dsimp [gs'']; rw [List.length_append, hlen']; simp
                have h' : (gs'' ++ suf2)[gs.length + 1]'(by rw [← hres2]; exact hj1) = gs''[gs.length + 1]'hlt'' := List.getElem_append_left hlt''
                simpa [hres2] using h'
              rw [hget]; dsimp only [gs'']
              have h1 : gs'.length ≤ gs.length + 1 := by rw [hlen']; exact Nat.le_refl _
              rw [List.getElem_append_right h1]; simp [hlen']
        · exact hih_l j hj1 (by rw [hlen']; omega)
      · intro _
        cases rs with
        | nil => simp [pushMeetW]
        | cons r2 rs2 => exact hih_out (fun h => by cases h)

/-- Helper: sequentially append `pushMeetW` for a list of `(acc, rest)` block conjunctions. -/
private def pushBlockLoop {n : Nat} :
    List (WRef n × List (WRef n)) → List (WGate n) → List (WGate n) × List (WRef n)
  | [], gs => (gs, [])
  | (a, rs) :: tl, gs =>
      let p := pushMeetW gs a rs
      let q := pushBlockLoop tl p.1
      (q.1, p.2 :: q.2)

private theorem pushBlockLoop_spec {k n : Nat} (items : List (WRef n × List (WRef n))) :
    ∀ (gs : List (WGate n)), wfWList gs → lpWList gs →
      (∀ it ∈ items, it.1.wf gs.length ∧ it.1.lp ∧ ∀ r ∈ it.2, r.wf gs.length ∧ r.lp) →
      let res := pushBlockLoop items gs
      (∃ suf, res.1 = gs ++ suf ∧ suf.length = sumNat (fun it => it.2.length) items) ∧
      wfWList res.1 ∧ lpWList res.1 ∧
      res.2.length = items.length ∧
      (∀ r ∈ res.2, r.wf res.1.length ∧ r.lp) ∧
      (∀ (x : Fin n → Mk k) (j : Nat) (hj : j < items.length) (hj' : j < res.2.length),
        evalWRef x res.1 (res.2[j]'hj') =
          meetList (evalWRef x gs (items[j]'hj).1) ((items[j]'hj).2.map (evalWRef x gs))) ∧
      (∀ (j : Nat) (hj : j < res.1.length), gs.length ≤ j →
        (res.1[j]'hj).isJoin = false ∧
        ((∃ (t : Nat) (ht : t < res.1.length), (res.1[t]'ht).l = (.inr j, false) ∨ (res.1[t]'ht).r = (.inr j, false)) ∨
         (.inr j, false) ∈ res.2)) ∧
      (∀ (x : Fin n → Mk k), (∀ it ∈ items, evalWRef x gs it.1 ≠ .bot ∧ ∀ r ∈ it.2, evalWRef x gs r = evalWRef x gs it.1) →
        ∀ (j : Nat) (_hj : j < res.1.length), gs.length ≤ j → evalWList x res.1 j ≠ .bot) := by
  induction items with
  | nil =>
      intro gs hwf hlp _
      refine ⟨⟨[], by simp [pushBlockLoop], rfl⟩, hwf, hlp, rfl, (fun _ h => by cases h),
        (fun _ _ hj _ => by cases hj), (fun j hj hge => by exfalso; dsimp only [pushBlockLoop] at hj; omega),
        (fun _ _ j hj hge => by exfalso; dsimp only [pushBlockLoop] at hj; omega)⟩
  | cons it tl ih =>
      rcases it with ⟨a, rs⟩
      intro gs hwf hlp hall
      have hit := hall (a, rs) (List.Mem.head _)
      let p := pushMeetW gs a rs
      obtain ⟨⟨suf1, hsuf1, hlen1⟩, hp_wf, hp_rwf, hp_lp, hp_ev⟩ := pushMeetW_spec rs gs a hwf hit.1 (fun r hr => (hit.2.2 r hr).1)
      have hlp_p := hp_lp hlp hit.2.1 (fun r hr => (hit.2.2 r hr).2)
      have hlen_ge : gs.length ≤ p.1.length := by rw [hsuf1, List.length_append]; exact Nat.le_add_right _ _
      have htl_ok : ∀ it' ∈ tl, it'.1.wf p.1.length ∧ it'.1.lp ∧ ∀ r ∈ it'.2, r.wf p.1.length ∧ r.lp := fun it' hm => by
        have h := hall it' (List.Mem.tail _ hm)
        exact ⟨WRef.wf_mono hlen_ge h.1, h.2.1, fun r hr => ⟨WRef.wf_mono hlen_ge (h.2.2 r hr).1, (h.2.2 r hr).2⟩⟩
      obtain ⟨⟨suf2, hsuf2, hlen2⟩, hih_wf, hih_lp, hih_len, hih_refs, hih_ev, hih_st, hih_nb⟩ := ih p.1 hp_wf hlp_p.1 htl_ok
      have hres_eq : (pushBlockLoop ((a, rs) :: tl) gs).1 = gs ++ (suf1 ++ suf2) := by
        dsimp only [pushBlockLoop]; rw [hsuf2, hsuf1, List.append_assoc]
      have hres_eq2 : (pushBlockLoop ((a, rs) :: tl) gs).1 = p.1 ++ suf2 := hsuf2
      have hres_len_ge : p.1.length ≤ (pushBlockLoop ((a, rs) :: tl) gs).1.length := by
        rw [hres_eq2, List.length_append]; exact Nat.le_add_right _ _
      refine ⟨⟨suf1 ++ suf2, hres_eq, by rw [List.length_append, hlen1, hlen2]; rfl⟩,
        hih_wf, hih_lp, by change (pushBlockLoop tl p.1).2.length + 1 = tl.length + 1; rw [hih_len], ?_, ?_, ?_, ?_⟩
      · intro r hr; dsimp only [pushBlockLoop] at hr; cases hr with
        | head => exact ⟨WRef.wf_mono hres_len_ge hp_rwf, hlp_p.2⟩
        | tail _ hm => exact hih_refs r hm
      · intro x j hj hj'; cases j with
        | zero =>
            change evalWRef x (pushBlockLoop tl p.1).1 p.2 = meetList (evalWRef x gs a) (rs.map (evalWRef x gs))
            rw [hsuf2, evalWRef_append_left x p.1 suf2 hp_rwf]
            exact hp_ev k x
        | succ j' =>
            have hj_tl : j' < tl.length := Nat.lt_of_succ_lt_succ hj
            have hj'_res : j' < (pushBlockLoop tl p.1).2.length := by
              change j' + 1 < (pushBlockLoop tl p.1).2.length + 1 at hj'; omega
            change evalWRef x (pushBlockLoop tl p.1).1 ((pushBlockLoop tl p.1).2[j']'hj'_res) =
              meetList (evalWRef x gs (tl[j']'hj_tl).1) ((tl[j']'hj_tl).2.map (evalWRef x gs))
            have h1 := hih_ev x j' hj_tl hj'_res
            have hit' := hall (tl[j']'hj_tl) (List.Mem.tail _ (List.getElem_mem _))
            have hmap_eq : (tl[j']'hj_tl).2.map (evalWRef x p.1) = (tl[j']'hj_tl).2.map (evalWRef x gs) :=
              List.map_congr_left (fun r hr => by rw [hsuf1]; exact evalWRef_append_left x gs suf1 (hit'.2.2 r hr).1)
            have hev_fst : evalWRef x p.1 (tl[j']'hj_tl).1 = evalWRef x gs (tl[j']'hj_tl).1 := by
              rw [hsuf1]; exact evalWRef_append_left x gs suf1 hit'.1
            rw [h1, hev_fst, hmap_eq]
      · intro j hj hge
        by_cases hjp : j < p.1.length
        · have hget_p : (pushBlockLoop ((a, rs) :: tl) gs).1[j]'hj = p.1[j]'hjp := by
            have h' : (p.1 ++ suf2)[j]'(by rw [← hres_eq2]; exact hj) = p.1[j]'hjp := List.getElem_append_left hjp
            simpa [hres_eq2] using h'
          obtain ⟨⟨_, _⟩, hst_j, hst_l, hst_out⟩ := pushMeetW_gate_structure rs gs a
          refine ⟨by rw [hget_p]; exact hst_j j hjp hge, ?_⟩
          by_cases hlast : j + 1 < p.1.length
          · left; refine ⟨j + 1, by omega, Or.inl ?_⟩
            have hget_next : (pushBlockLoop ((a, rs) :: tl) gs).1[j + 1]'(by omega) = p.1[j + 1]'hlast := by
              have h' : (p.1 ++ suf2)[j + 1]'(by rw [← hres_eq2]; omega) = p.1[j + 1]'hlast := List.getElem_append_left hlast
              simpa [hres_eq2] using h'
            rw [hget_next]; exact hst_l j hlast hge
          · right; dsimp only [pushBlockLoop]
            have hlast_eq : j = p.1.length - 1 := by omega
            have hne_nil : rs ≠ [] := fun h => by rw [h, List.length_nil] at hlen1; rw [hsuf1, List.length_append, hlen1] at hjp; omega
            have hp2 : p.2 = (.inr j, false) := by rw [hlast_eq]; exact hst_out hne_nil
            rw [← hp2]; exact List.Mem.head _
        · have h2 := hih_st j hj (by omega)
          refine ⟨h2.1, ?_⟩
          rcases h2.2 with hu | hm
          · exact Or.inl hu
          · exact Or.inr (List.Mem.tail _ hm)
      · intro x hok j hj hge
        have hok_it := hok (a, rs) (List.Mem.head _)
        by_cases hjp : j < p.1.length
        · have h1 : evalWList x (pushBlockLoop ((a, rs) :: tl) gs).1 j = evalWList x p.1 j := by
            rw [hres_eq2]; exact evalWList_append_left x p.1 suf2 j hjp
          rw [h1]
          have hinfo := pushMeetW_pruned_info x (evalWRef x gs a) rs gs a hwf hit.1 (fun r hr => (hit.2.2 r hr).1) rfl (fun r hr => hok_it.2 r hr)
          rw [(hinfo.1 j hjp hge).2]; exact hok_it.1
        · apply hih_nb x (fun it' hm => by
            have h := hok it' (List.Mem.tail _ hm)
            have hit' := hall it' (List.Mem.tail _ hm)
            rw [hsuf1, evalWRef_append_left x gs suf1 hit'.1]
            exact ⟨h.1, fun r hr => by rw [evalWRef_append_left x gs suf1 (hit'.2.2 r hr).1]; exact h.2 r hr⟩) j hj (by omega)

private def c1IdxNZ (b : Nat) : List (Fin b) :=
  (List.finRange b).filter (fun i => decide (1 ≤ i.val))

private def c1IdxGe2 (b : Nat) : List (Fin b) :=
  (List.finRange b).filter (fun i => decide (2 ≤ i.val))

private def c1ZItems {k n : Nat} (g : Cell k n) : List (WRef n × List (WRef n)) :=
  (c1IdxNZ g.blocks).map (fun i => blockLitRefs g false (c1Perm g i))

private def c1NItems {k n : Nat} (g : Cell k n) : List (WRef n × List (WRef n)) :=
  (c1IdxNZ g.blocks).map (fun i => blockLitRefs g true (c1Perm g i))

private def c1PZ {k n : Nat} (g : Cell k n) : List (WGate n) × List (WRef n) :=
  pushBlockLoop (c1ZItems g) []

private def c1PN {k n : Nat} (g : Cell k n) : List (WGate n) × List (WRef n) :=
  pushBlockLoop (c1NItems g) (c1PZ g).1

private def c1R0 {k n : Nat} (g : Cell k n) : Fin g.blocks :=
  c1Perm g ⟨0, g.hblocks_pos⟩

private def c1PN0 {k n : Nat} (g : Cell k n) : List (WGate n) × WRef n :=
  pushMeetW (c1PN g).1 (blockLitRefs g true (c1R0 g)).1 (blockLitRefs g true (c1R0 g)).2

private def c1PLR {k n : Nat} (g : Cell k n) : List (WGate n) × WRef n × WRef n :=
  if g.hLen = 0 ∧ g.blocks < g.mLen then
    match g.blockList (c1R0 g) with
    | vA :: vB :: rest =>
        let lRef : WRef n := (.inl vA, g.coordSign vA)
        let pR := pushMeetW (c1PN0 g).1 (.inl vB, g.coordSign vB) (rest.map (fun j => (.inl j, g.coordSign j)))
        (pR.1, lRef, pR.2)
    | _ => ((c1PN0 g).1, (.inl (g.repCoord (c1R0 g)), false), (.inl (g.repCoord (c1R0 g)), false))
  else if g.hLen = 0 then
    let pZ0 := pushMeetW (c1PN0 g).1 (blockLitRefs g false (c1R0 g)).1 (blockLitRefs g false (c1R0 g)).2
    (pZ0.1, pZ0.2, pZ0.2)
  else
    let pZ0 := pushMeetW (c1PN0 g).1 (blockLitRefs g false (c1R0 g)).1 (blockLitRefs g false (c1R0 g)).2
    match g.neutralList with
    | v0 :: vs =>
        let pE := pushMeetW pZ0.1 (.inl v0, true) ((.inl v0, false) :: vs.map (fun v => (.inl v, false)))
        (pE.1, pE.2, pZ0.2)
    | [] => (pZ0.1, pZ0.2, pZ0.2)

private def c1Gs0 {k n : Nat} (g : Cell k n) : List (WGate n) := (c1PLR g).1
private def c1LRef {k n : Nat} (g : Cell k n) : WRef n := (c1PLR g).2.1
private def c1RRef {k n : Nat} (g : Cell k n) : WRef n := (c1PLR g).2.2
private def c1N0Ref {k n : Nat} (g : Cell k n) : WRef n := (c1PN0 g).2
private def c1ZRef {k n : Nat} (g : Cell k n) (i : Fin g.blocks) : WRef n :=
  (c1PZ g).2.getD (i.val - 1) (.inl (g.repCoord (c1R0 g)), false)
private def c1NRef {k n : Nat} (g : Cell k n) (i : Fin g.blocks) : WRef n :=
  (c1PN g).2.getD (i.val - 1) (.inl (g.repCoord (c1R0 g)), true)
private def c1U0Ref {k n : Nat} (g : Cell k n) : WRef n := (.inl (g.repCoord (c1R0 g)), false)
private def c1B0 {k n : Nat} (g : Cell k n) : Nat := (c1Gs0 g).length

private def c1Core1 {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) :=
  let b0 := c1B0 g
  let ps : Fin g.blocks := ⟨g.blocks - 1, by omega⟩
  let p1 : Fin g.blocks := ⟨1, by omega⟩
  [ ⟨true,  c1U0Ref g, c1ZRef g ps⟩,
    ⟨true,  c1U0Ref g, c1NRef g ps⟩,
    ⟨false, c1N0Ref g, (.inr (b0 + 0), false)⟩,
    ⟨false, (.inr (b0 + 2), false), (.inr (b0 + 1), false)⟩,
    ⟨true,  c1LRef g,  (.inr (b0 + 3), false)⟩,
    ⟨false, c1NRef g p1, (.inr (b0 + 4), false)⟩,
    ⟨true,  c1ZRef g p1, (.inr (b0 + 5), false)⟩ ]

private def c1QRef {k n : Nat} (g : Cell k n) : WRef n := (.inr (c1B0 g + 3), false)
private def c1V1Ref {k n : Nat} (g : Cell k n) : WRef n := (.inr (c1B0 g + 5), false)
private def c1F1Ref {k n : Nat} (g : Cell k n) : WRef n := (.inr (c1B0 g + 6), false)

private def c1Gs1 {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) :=
  c1Gs0 g ++ c1Core1 g hb

private def c1BV {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : Nat := (c1Gs1 g hb).length

private def c1BuildV {k n : Nat} (g : Cell k n) (i : Fin g.blocks) (off : Nat) : List (WGate n) :=
  let prev : Fin g.blocks := ⟨i.val - 1, by omega⟩
  let dRef := if i.val = 2 then c1V1Ref g else c1NRef g prev
  [ ⟨true,  c1N0Ref g, c1ZRef g prev⟩,
    ⟨true,  c1N0Ref g, dRef⟩,
    ⟨false, c1NRef g i, (.inr (off + 0), false)⟩,
    ⟨false, (.inr (off + 2), false), (.inr (off + 1), false)⟩,
    ⟨true,  c1ZRef g i, (.inr (off + 3), false)⟩ ]

private def c1VLoop {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) × List (WRef n) :=
  (c1IdxGe2 g.blocks).foldl (fun acc i =>
    let off := c1BV g hb + acc.1.length
    (acc.1 ++ c1BuildV g i off, acc.2 ++ [(.inr (off + 4), false)])) ([], [])

private def c1V2Ref {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : WRef n :=
  (.inr (c1BV g hb + 3), false)

private def c1Gs2 {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) :=
  c1Gs1 g hb ++ (c1VLoop g hb).1

private def c1BP {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : Nat := (c1Gs2 g hb).length

private def c1PairLoop {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) × List (WRef n) :=
  (c1Pairs g.blocks).foldl (fun acc p =>
    let off := c1BP g hb + acc.1.length
    let gPos : WGate n := ⟨true, c1NRef g p.2, c1ZRef g p.1⟩
    let gNeg : WGate n :=
      if p.1.val = 1 ∧ p.2.val = 2 then ⟨true, c1V2Ref g hb, c1V1Ref g⟩
      else ⟨true, c1NRef g p.2, c1NRef g p.1⟩
    (acc.1 ++ [gPos, gNeg], acc.2 ++ [(.inr off, false), (.inr (off + 1), false)])) ([], [])

private def c1Gs3 {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) :=
  c1Gs2 g hb ++ (c1PairLoop g hb).1

private def c1PM {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) × WRef n :=
  pushMeetW (c1Gs3 g hb) (c1F1Ref g) ((c1VLoop g hb).2 ++ (c1PairLoop g hb).2)

private def c1MRef {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : WRef n := (c1PM g hb).2
private def c1BG {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : Nat := (c1PM g hb).1.length

private def c1CoreG {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) :=
  let bG := c1BG g hb
  [ ⟨false, c1RRef g, c1MRef g hb⟩,
    ⟨false, c1QRef g, c1MRef g hb⟩,
    ⟨true,  (.inr (bG + 0), false), (.inr (bG + 1), false)⟩ ]

private def c1Gs {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : List (WGate n) :=
  (c1PM g hb).1 ++ c1CoreG g hb

private def c1OutRef {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : WRef n :=
  (.inr (c1BG g hb + 2), false)

/-- Build the `WGate` list and output `WRef` for Construction C1 (`b ≥ 3`, ALL `h ≥ 0`). -/
def buildC1Gates {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) :
    List (WGate n) × WRef n :=
  (c1Gs g hb, c1OutRef g hb)

private theorem filter_ge1_getElem (b : Nat) (i : Fin b) (hi : 1 ≤ i.val) :
    let ls := (List.finRange b).filter (fun j => decide (1 ≤ j.val))
    ls.length = b - 1 ∧ ∀ h : i.val - 1 < ls.length, ls[i.val - 1]'h = i := by
  have haux : ∀ m, ((List.finRange m).filter (fun j : Fin m => decide (1 ≤ j.val))) =
      (List.finRange (m - 1)).map (fun j : Fin (m - 1) => (⟨j.val + 1, by omega⟩ : Fin m)) := by
    intro m; cases m with
    | zero => rfl
    | succ m' =>
        rw [List.finRange_succ, List.filter_cons]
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
  dsimp only; rw [haux b]
  refine ⟨by simp, fun h => ?_⟩
  simp only [List.getElem_map, List.getElem_finRange]
  exact Fin.ext (by simp; omega)

private theorem filter_ge2_eq (b : Nat) :
    ((List.finRange b).filter (fun j : Fin b => decide (2 ≤ j.val))) =
    (List.finRange (b - 2)).map (fun j : Fin (b - 2) => (⟨j.val + 2, by omega⟩ : Fin b)) := by
  cases b with
  | zero => rfl
  | succ b1 =>
      cases b1 with
      | zero => rfl
      | succ b2 =>
          rw [List.finRange_succ, List.filter_cons]
          have h0 : decide (2 ≤ (0 : Fin (b2 + 2)).val) = false := by simp
          rw [h0]
          rw [List.finRange_succ, List.map_cons, List.filter_cons]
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

private theorem foldl_buildV_spec {k n : Nat} (g : Cell k n)
    (bV : Nat) (n0Ref v1Ref : WRef n) (zRef nRef : Fin g.blocks → WRef n)
    (ls : List (Fin g.blocks)) :
    ∀ (accG : List (WGate n)) (accR : List (WRef n)),
      let buildV (i : Fin g.blocks) (off : Nat) : List (WGate n) :=
        let prev : Fin g.blocks := ⟨i.val - 1, by omega⟩
        let dRef := if i.val = 2 then v1Ref else nRef prev
        [ ⟨true,  n0Ref, zRef prev⟩,
          ⟨true,  n0Ref, dRef⟩,
          ⟨false, nRef i, (.inr (off + 0), false)⟩,
          ⟨false, (.inr (off + 2), false), (.inr (off + 1), false)⟩,
          ⟨true,  zRef i, (.inr (off + 3), false)⟩ ]
      let res := ls.foldl (fun acc i =>
        let off := bV + acc.1.length
        (acc.1 ++ buildV i off, acc.2 ++ [(.inr (off + 4), false)])) (accG, accR)
      res.1.length = accG.length + 5 * ls.length ∧
      res.2 = accR ++ (List.finRange ls.length).map (fun j => (.inr (bV + accG.length + 5 * j.val + 4), false)) ∧
      (∀ (idx : Nat), idx < accG.length → res.1[idx]? = accG[idx]?) ∧
      (∀ (j : Nat) (hj : j < ls.length) (t : Nat) (ht : t < 5),
        let off := bV + accG.length + 5 * j
        res.1[accG.length + 5 * j + t]? = some ((buildV (ls[j]'hj) off)[t]'ht)) := by
  induction ls with
  | nil =>
      intro accG accR
      refine ⟨by simp, by simp, fun _ _ => rfl, fun _ hj => by cases hj⟩
  | cons a tl ih =>
      intro accG accR
      let buildV (i : Fin g.blocks) (off : Nat) : List (WGate n) :=
        let prev : Fin g.blocks := ⟨i.val - 1, by omega⟩
        let dRef := if i.val = 2 then v1Ref else nRef prev
        [ ⟨true,  n0Ref, zRef prev⟩,
          ⟨true,  n0Ref, dRef⟩,
          ⟨false, nRef i, (.inr (off + 0), false)⟩,
          ⟨false, (.inr (off + 2), false), (.inr (off + 1), false)⟩,
          ⟨true,  zRef i, (.inr (off + 3), false)⟩ ]
      let off0 := bV + accG.length
      let accG' := accG ++ buildV a off0
      let accR' := accR ++ [(.inr (off0 + 4), false)]
      have hlenG' : accG'.length = accG.length + 5 := by simp [accG', buildV]
      have hih := ih accG' accR'
      dsimp only [List.foldl_cons]
      refine ⟨by rw [hih.1, hlenG']; simp; omega, ?_, ?_, ?_⟩
      · rw [hih.2.1, List.length_cons, List.finRange_succ, List.map_cons, List.map_map]
        dsimp only [accR', off0]; rw [List.append_assoc]; congr 1
        simp only [List.cons_append, List.nil_append]; congr 1
        apply List.map_congr_left; intro j _; dsimp only [Function.comp, Fin.val_succ]; rw [hlenG']; congr 2; omega
      · intro idx hlt
        rw [hih.2.2.1 idx (by rw [hlenG']; omega)]
        simp only [accG', List.getElem?_append_left hlt]
      · intro j hj t ht
        cases j with
        | zero =>
            rw [hih.2.2.1 (accG.length + 5 * 0 + t) (by rw [hlenG']; omega)]
            have hge : accG.length ≤ accG.length + 5 * 0 + t := by omega
            simp only [accG', List.getElem?_append_right hge, show accG.length + 5 * 0 + t - accG.length = t by omega,
              List.getElem?_eq_getElem (show t < (buildV a off0).length by simp [buildV]; omega)]
            congr 2
        | succ j' =>
            have h1 := hih.2.2.2 j' (Nat.lt_of_succ_lt_succ hj) t ht
            have heq1 : accG'.length + 5 * j' + t = accG.length + 5 * (j' + 1) + t := by rw [hlenG']; omega
            have heq2 : bV + accG'.length + 5 * j' = bV + accG.length + 5 * (j' + 1) := by rw [hlenG']; omega
            rw [heq1, heq2] at h1
            exact h1

private theorem foldl_pairLoop_spec {k n : Nat} (g : Cell k n)
    (bP : Nat) (v1Ref v2Ref : WRef n) (zRef nRef : Fin g.blocks → WRef n)
    (ls : List (Fin g.blocks × Fin g.blocks)) :
    ∀ (accG : List (WGate n)) (accR : List (WRef n)),
      let gPos (p : Fin g.blocks × Fin g.blocks) : WGate n := ⟨true, nRef p.2, zRef p.1⟩
      let gNeg (p : Fin g.blocks × Fin g.blocks) : WGate n :=
        if p.1.val = 1 ∧ p.2.val = 2 then ⟨true, v2Ref, v1Ref⟩
        else ⟨true, nRef p.2, nRef p.1⟩
      let res := ls.foldl (fun acc p =>
        let off := bP + acc.1.length
        (acc.1 ++ [gPos p, gNeg p], acc.2 ++ [(.inr off, false), (.inr (off + 1), false)])) (accG, accR)
      res.1.length = accG.length + 2 * ls.length ∧
      res.2 = accR ++ (List.finRange ls.length).flatMap (fun j =>
        [(.inr (bP + accG.length + 2 * j.val), false), (.inr (bP + accG.length + 2 * j.val + 1), false)]) ∧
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
      let gPos (q : Fin g.blocks × Fin g.blocks) : WGate n := ⟨true, nRef q.2, zRef q.1⟩
      let gNeg (q : Fin g.blocks × Fin g.blocks) : WGate n :=
        if q.1.val = 1 ∧ q.2.val = 2 then ⟨true, v2Ref, v1Ref⟩
        else ⟨true, nRef q.2, nRef q.1⟩
      let off0 := bP + accG.length
      let accG' := accG ++ [gPos p, gNeg p]
      let accR' := accR ++ [(.inr off0, false), (.inr (off0 + 1), false)]
      have hlenG' : accG'.length = accG.length + 2 := by simp [accG']
      have hih := ih accG' accR'
      dsimp only [List.foldl_cons]
      refine ⟨by rw [hih.1, hlenG']; simp; omega, ?_, ?_, ?_⟩
      · rw [hih.2.1, List.length_cons, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
        dsimp only [accR', off0]; rw [List.append_assoc]; congr 1
        simp only [List.cons_append, List.nil_append]; congr 1
        congr 1
        have hfm : ∀ (l : List (Fin tl.length)),
                l.flatMap (fun j => [((.inr (bP + accG'.length + 2 * j.val), false) : WRef n), (.inr (bP + accG'.length + 2 * j.val + 1), false)]) =
                l.flatMap (fun j => [((.inr (bP + accG.length + 2 * (j.val + 1)), false) : WRef n), (.inr (bP + accG.length + 2 * (j.val + 1) + 1), false)]) := fun l => by
              induction l with
              | nil => rfl
              | cons x xs ih' =>
                  simp only [List.flatMap_cons, ih']
                  have h1 : bP + accG'.length + 2 * x.val = bP + accG.length + 2 * (x.val + 1) := by rw [hlenG']; omega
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

private theorem list_getD_eq_getElem {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d = l[i]'h := by
  simp [List.getD, List.getElem?_eq_getElem h]

private theorem pushMeetW_prefix_exists {n : Nat} (l : List (WRef n)) (b' : List (WGate n)) (a' : WRef n) :
    ∃ suf', (pushMeetW b' a' l).1 = b' ++ suf' := by
  induction l generalizing b' a' with
  | nil => exact ⟨[], by simp [pushMeetW]⟩
  | cons x xs ih =>
      obtain ⟨s', hs'⟩ := ih (b' ++ [⟨false, a', x⟩]) (.inr b'.length, false)
      exact ⟨⟨false, a', x⟩ :: s', by simp [pushMeetW, hs']⟩

private theorem pushMeetW_length_eq {n : Nat} (l : List (WRef n)) (b' : List (WGate n)) (a' : WRef n) :
    (pushMeetW b' a' l).1.length = b'.length + l.length := by
  induction l generalizing b' a' with
  | nil => simp [pushMeetW]
  | cons x xs ih => simp [pushMeetW, ih]; omega

private theorem pushMeetW_r_getElem {n : Nat} (rest : List (WRef n)) (base : List (WGate n)) (acc : WRef n)
    (k' : Nat) (hk' : k' < rest.length) :
    ((pushMeetW base acc rest).1[base.length + k']'(by rw [pushMeetW_length_eq]; omega)).r = rest[k']'hk' := by
  induction rest generalizing base acc k' with
  | nil => cases hk'
  | cons a tl ih =>
      cases k' with
      | zero =>
          let g0 : WGate n := ⟨false, acc, a⟩
          obtain ⟨suf', hsuf'⟩ := pushMeetW_prefix_exists tl (base ++ [g0]) (.inr base.length, false)
          have h1 : (pushMeetW base acc (a :: tl)).1[base.length + 0]? = some g0 := by
            dsimp only [pushMeetW]
            rw [Nat.add_zero, hsuf', List.getElem?_append_left (by simp), List.getElem?_append_right (Nat.le_refl _)]
            simp [g0]
          rw [List.getElem?_eq_getElem (by rw [pushMeetW_length_eq]; omega)] at h1
          rw [Option.some.inj h1]; rfl
      | succ k'' =>
          let g0 : WGate n := ⟨false, acc, a⟩
          have hk'' : k'' < tl.length := Nat.lt_of_succ_lt_succ hk'
          have h1 : (pushMeetW base acc (a :: tl)).1[base.length + (k'' + 1)]? =
              (pushMeetW (base ++ [g0]) (.inr base.length, false) tl).1[(base ++ [g0]).length + k'']? := by
            dsimp only [pushMeetW]; congr 1; simp; omega
          rw [List.getElem?_eq_getElem (by rw [pushMeetW_length_eq]; omega),
              List.getElem?_eq_getElem (by rw [pushMeetW_length_eq]; simp; omega)] at h1
          rw [Option.some.inj h1]
          exact ih (base ++ [g0]) (.inr base.length, false) k'' hk''

private theorem c1_bl_ok {k n : Nat} (g : Cell k n) (neg : Bool) (r : Fin g.blocks) (m : Nat) :
    (blockLitRefs g neg r).1.wf m ∧ (blockLitRefs g neg r).1.lp ∧
    ∀ wr ∈ (blockLitRefs g neg r).2, wr.wf m ∧ wr.lp := by
  unfold blockLitRefs; cases g.blockList r with
  | nil => exact ⟨trivial, trivial, fun _ h => by cases h⟩
  | cons _ _ => exact ⟨trivial, trivial, fun wr hr => by rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; exact ⟨trivial, trivial⟩⟩

private theorem c1_bl_len {k n : Nat} (g : Cell k n) (neg : Bool) (r : Fin g.blocks) :
    (blockLitRefs g neg r).2.length = g.blockSize r - 1 := by
  unfold blockLitRefs Cell.blockSize; cases g.blockList r <;> simp

private theorem c1_bl_eval {k n : Nat} (g : Cell k n) (x : Word k n) (neg : Bool) (r : Fin g.blocks)
    (gs' : List (WGate n)) :
    meetList (evalWRef (embed x) gs' (blockLitRefs g neg r).1)
             ((blockLitRefs g neg r).2.map (evalWRef (embed x) gs')) =
    Mk.invPBool neg (blockVal g x r) := by
  unfold blockLitRefs blockVal
  cases hbl : g.blockList r with
  | nil => exact absurd hbl (g.blockList_ne_nil r)
  | cons j js =>
      have heq1 : evalWRef (embed x) gs' (.inl j, xor neg (g.coordSign j)) = Mk.invPBool neg (normVal g x j) := by
        dsimp only [evalWRef, normVal]; rw [Mk.invPBool_invPBool]
      have heq2 : (js.map fun u => (.inl u, xor neg (g.coordSign u))).map (evalWRef (embed x) gs') =
          (js.map (normVal g x)).map (Mk.invPBool neg) := by
        rw [List.map_map, List.map_map]; apply List.map_congr_left; intro u _
        dsimp only [Function.comp, evalWRef, normVal]; rw [Mk.invPBool_invPBool]
      rw [heq1, heq2, ← meetList_invPBool]

private theorem c1_rep_norm {k n : Nat} (g : Cell k n) (r : Fin g.blocks) (u : Fin n)
    (hu : u ∈ g.blockList r) : normVal g g.rep u = .atom (g.blockOrbit r) false := by
  have hsc : SameCell g.rep g.rep := (word_matches_unique_cell g.rep g).mp (cellOfRepresentative g)
  have ⟨_, hcls, _, _⟩ := (sameCell_iff_normVal g g.rep).mp hsc
  rw [hcls r u hu]; simp [embed, g.repCoord_val r, embedAtom, Cell.blockOrbit]

private theorem c1_rep_bl_eval {k n : Nat} (g : Cell k n) (neg : Bool) (r : Fin g.blocks)
    (gs' : List (WGate n)) :
    evalWRef (embed g.rep) gs' (blockLitRefs g neg r).1 = .atom (g.blockOrbit r) neg ∧
    ∀ wr ∈ (blockLitRefs g neg r).2, evalWRef (embed g.rep) gs' wr = .atom (g.blockOrbit r) neg := by
  unfold blockLitRefs; cases hbl : g.blockList r with
  | nil => exact absurd hbl (g.blockList_ne_nil r)
  | cons j js =>
      have h1 : evalWRef (embed g.rep) gs' (.inl j, xor neg (g.coordSign j)) = .atom (g.blockOrbit r) neg := by
        have h := c1_rep_norm g r j (by rw [hbl]; exact List.Mem.head _)
        dsimp only [evalWRef]; rw [← Mk.invPBool_invPBool]; unfold normVal at h; rw [h]
        cases neg <;> simp [Mk.invPBool, Mk.invP]
      refine ⟨h1, fun wr hwr => ?_⟩
      rcases List.mem_map.mp hwr with ⟨u, hu, rfl⟩
      have h := c1_rep_norm g r u (by rw [hbl]; exact List.Mem.tail _ hu)
      dsimp only [evalWRef]; rw [← Mk.invPBool_invPBool]; unfold normVal at h; rw [h]
      cases neg <;> simp [Mk.invPBool, Mk.invP]

private theorem list_getElem_of_append {α : Type} {l a b : List α} (h : l = a ++ b)
    {i : Nat} (hi : i < l.length) (ha : i < a.length) : l[i]'hi = a[i]'ha := by
  subst h; exact List.getElem_append_left ha

private structure C1PreSpec {k n : Nat} (g : Cell k n) : Prop where
  hidxNZ_len : (c1IdxNZ g.blocks).length = g.blocks - 1
  hidxGe2_len : (c1IdxGe2 g.blocks).length = g.blocks - 2
  hidxGe2_get : ∀ (j : Nat) (hj : j < (c1IdxGe2 g.blocks).length),
    (c1IdxGe2 g.blocks)[j]'hj = ⟨j + 2, by omega⟩
  hgs0_len : c1B0 g = 2 * (g.mLen - g.blocks) + g.hLen - (if g.hLen = 0 ∧ g.blocks < g.mLen then 1 else 0)
  hwf0 : wfWList (c1Gs0 g)
  hlp0 : lpWList (c1Gs0 g)
  hlwf0 : (c1LRef g).wf (c1B0 g)
  hllp0 : (c1LRef g).lp
  hrwf0 : (c1RRef g).wf (c1B0 g)
  hrlp0 : (c1RRef g).lp
  hn0wf0 : (c1N0Ref g).wf (c1B0 g)
  hn0lp0 : (c1N0Ref g).lp
  hzRef_wf : ∀ (i : Fin g.blocks), 1 ≤ i.val → (c1ZRef g i).wf (c1B0 g) ∧ (c1ZRef g i).lp
  hnRef_wf : ∀ (i : Fin g.blocks), 1 ≤ i.val → (c1NRef g i).wf (c1B0 g) ∧ (c1NRef g i).lp
  hzRef_eval : ∀ (x : Word k n) (i : Fin g.blocks), 1 ≤ i.val →
    evalWRef (embed x) (c1Gs0 g) (c1ZRef g i) = blockVal g x (c1Perm g i)
  hnRef_eval : ∀ (x : Word k n) (i : Fin g.blocks), 1 ≤ i.val →
    evalWRef (embed x) (c1Gs0 g) (c1NRef g i) = Mk.invP (blockVal g x (c1Perm g i))
  hn0Ref_eval : ∀ x : Word k n, evalWRef (embed x) (c1Gs0 g) (c1N0Ref g) = Mk.invP (blockVal g x (c1R0 g))
  hevLR : ∀ x : Word k n, evalWRef (embed x) (c1Gs0 g) (c1LRef g) = c1ValL g x ∧
    evalWRef (embed x) (c1Gs0 g) (c1RRef g) = c1ValR g x
  hgs0_no_join : ∀ (j : Nat) (hj : j < (c1Gs0 g).length), ((c1Gs0 g)[j]'hj).isJoin = false
  hgs0_no_bot : ∀ (j : Nat), j < (c1Gs0 g).length → evalWList (embed g.rep) (c1Gs0 g) j ≠ .bot
  hgs0_use : ∀ (i : Nat), i < (c1Gs0 g).length →
    (∃ (t : Nat) (ht : t < (c1Gs0 g).length),
      ((c1Gs0 g)[t]'ht).l.1 = .inr i ∨ ((c1Gs0 g)[t]'ht).r.1 = .inr i) ∨
    (∃ idx : Fin g.blocks, 1 ≤ idx.val ∧ (c1ZRef g idx = (.inr i, false) ∨ c1NRef g idx = (.inr i, false))) ∨
    c1N0Ref g = (.inr i, false) ∨ c1LRef g = (.inr i, false) ∨ c1RRef g = (.inr i, false)

private theorem c1_pre_spec {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : C1PreSpec g := by
  let p0 : Fin g.blocks := ⟨0, by omega⟩
  let p1 : Fin g.blocks := ⟨1, by omega⟩
  let r0 := c1R0 g
  have hidxNZ_len : (c1IdxNZ g.blocks).length = g.blocks - 1 :=
    (filter_ge1_getElem g.blocks p1 (by simp [p1])).1
  have hidxGe2_len : (c1IdxGe2 g.blocks).length = g.blocks - 2 := by
    unfold c1IdxGe2; rw [filter_ge2_eq, List.length_map, List.length_finRange]
  have hidxGe2_get : ∀ (j : Nat) (hj : j < (c1IdxGe2 g.blocks).length),
      (c1IdxGe2 g.blocks)[j]'hj = ⟨j + 2, by omega⟩ := fun j hj => by
    have hlt : j < g.blocks - 2 := by rw [hidxGe2_len] at hj; exact hj
    have h1 : (c1IdxGe2 g.blocks)[j]? = some (⟨j + 2, by omega⟩ : Fin g.blocks) := by
      unfold c1IdxGe2; rw [filter_ge2_eq, List.getElem?_eq_getElem (by simp; exact hlt)]; simp
    rw [List.getElem?_eq_getElem hj] at h1; exact Option.some.inj h1
  have hsum_perm : sumNat (fun i : Fin g.blocks => g.blockSize (c1Perm g i) - 1) (List.finRange g.blocks) = g.mLen - g.blocks := by
    have hbij : sumNat (fun i : Fin g.blocks => g.blockSize (c1Perm g i)) (List.finRange g.blocks) =
        sumNat (fun i : Fin g.blocks => g.blockSize i) (List.finRange g.blocks) := by
      by_cases hp0 : c1PivotBlock g = p0
      · apply sumNat_congr; intro i _
        have hid : c1Perm g i = i := by
          unfold c1Perm; dsimp only; rw [hp0]
          by_cases h0 : i.val = 0
          · simp only [h0, ite_true]; exact Fin.ext h0.symm
          · have hne : i ≠ p0 := fun h => h0 (congrArg Fin.val h); simp [h0, hne]
        rw [hid]
      · have hsub : ∀ i : Fin g.blocks,
            g.blockSize (c1Perm g i) + (if i = p0 then g.blockSize p0 else 0) + (if i = c1PivotBlock g then g.blockSize (c1PivotBlock g) else 0) =
            g.blockSize i + (if i = p0 then g.blockSize (c1PivotBlock g) else 0) + (if i = c1PivotBlock g then g.blockSize p0 else 0) := fun i => by
          by_cases h1 : i = p0
          · subst h1; have hne : p0 ≠ c1PivotBlock g := fun h => hp0 h.symm
            have hc0 : c1Perm g p0 = c1PivotBlock g := c1Perm_zero g
            simp only [hc0, hne, ite_true, ite_false]; omega
          · by_cases h2' : i = c1PivotBlock g
            · subst h2'; have hne : (c1PivotBlock g).val ≠ 0 := fun h => hp0 (Fin.ext h)
              have hci : c1Perm g (c1PivotBlock g) = p0 := by unfold c1Perm; simp [hne]; rfl
              simp only [hci, h1, ite_true, ite_false]; omega
            · have hne0 : i.val ≠ 0 := fun h => h1 (Fin.ext h)
              have hci : c1Perm g i = i := by unfold c1Perm; simp [hne0, h2']
              simp only [hci, h1, h2', ite_false]
        have hEq := sumNat_congr _ _ (List.finRange g.blocks) (fun i _ => hsub i)
        rw [sumNat_add, sumNat_add, sumNat_add, sumNat_add,
            sumNat_ite_eq_of_mem p0 _ _ (List.nodup_finRange _) (List.mem_finRange p0),
            sumNat_ite_eq_of_mem (c1PivotBlock g) _ _ (List.nodup_finRange _) (List.mem_finRange _),
            sumNat_ite_eq_of_mem p0 _ _ (List.nodup_finRange _) (List.mem_finRange p0),
            sumNat_ite_eq_of_mem (c1PivotBlock g) _ _ (List.nodup_finRange _) (List.mem_finRange _)] at hEq
        change sumNat (fun i : Fin g.blocks => g.blockSize (c1Perm g i)) (List.finRange g.blocks) + g.blockSize p0 + g.blockSize (c1PivotBlock g) =
          sumNat (fun i : Fin g.blocks => g.blockSize i) (List.finRange g.blocks) + g.blockSize (c1PivotBlock g) + g.blockSize p0 at hEq
        omega
    have hsub1 : sumNat (fun i : Fin g.blocks => g.blockSize (c1Perm g i) - 1) (List.finRange g.blocks) + g.blocks =
        sumNat (fun i : Fin g.blocks => g.blockSize (c1Perm g i)) (List.finRange g.blocks) := by
      have h1 := sumNat_congr (fun i : Fin g.blocks => (g.blockSize (c1Perm g i) - 1) + 1)
        (fun i => g.blockSize (c1Perm g i)) (List.finRange g.blocks)
        (fun i _ => by have := g.blockSize_pos (c1Perm g i); omega)
      rw [sumNat_add, sumNat_const, List.length_finRange, Nat.one_mul] at h1; exact h1
    rw [hbij, g.sum_blockSize] at hsub1; have := g.blocks_le_mLen; omega
  have hsum_nz : sumNat (fun i : Fin g.blocks => g.blockSize (c1Perm g i) - 1) (c1IdxNZ g.blocks) + (g.blockSize r0 - 1) = g.mLen - g.blocks := by
    have hfr : List.finRange g.blocks = p0 :: c1IdxNZ g.blocks := by
      refine List.ext_getElem (by simp [hidxNZ_len]; omega) fun j h1 h2 => ?_
      cases j with
      | zero => exact Fin.ext (by simp [p0])
      | succ j' =>
          simp only [List.getElem_finRange, List.getElem_cons_succ]
          have hlt : j' + 1 < g.blocks := by simp at h1; exact h1
          have hget := (filter_ge1_getElem g.blocks ⟨j' + 1, hlt⟩ (by dsimp; omega)).2
            (by dsimp; rw [show ((List.finRange g.blocks).filter (fun i => decide (1 ≤ i.val))).length = g.blocks - 1 from hidxNZ_len]; omega)
          exact hget.symm
    have hsplit : sumNat (fun i : Fin g.blocks => g.blockSize (c1Perm g i) - 1) (List.finRange g.blocks) =
        (g.blockSize r0 - 1) + sumNat (fun i : Fin g.blocks => g.blockSize (c1Perm g i) - 1) (c1IdxNZ g.blocks) := by
      conv => lhs; rw [hfr]
      rfl
    omega
  obtain ⟨⟨sufZ, hsufZ, hlenZ⟩, hpZ_wf, hpZ_lp, hpZ_len2, hpZ_refs, hpZ_ev, hpZ_st, hpZ_nb⟩ :=
    pushBlockLoop_spec (k := k) (c1ZItems g) [] wfWList_nil (fun _ h => by cases h)
      (fun it hit => by rcases List.mem_map.mp hit with ⟨i, _, rfl⟩; exact c1_bl_ok g false (c1Perm g i) 0)
  have hpZ_len : (c1PZ g).1.length = sumNat (fun i : Fin g.blocks => g.blockSize (c1Perm g i) - 1) (c1IdxNZ g.blocks) := by
    unfold c1PZ; rw [hsufZ, List.nil_append, hlenZ]; unfold c1ZItems
    have haux : ∀ ls : List (Fin g.blocks),
        sumNat (fun it => it.2.length) (ls.map fun i => blockLitRefs g false (c1Perm g i)) =
        sumNat (fun i => g.blockSize (c1Perm g i) - 1) ls := fun ls => by
      induction ls with | nil => rfl | cons a tl ih => simp [sumNat, c1_bl_len, ih]
    exact haux (c1IdxNZ g.blocks)
  obtain ⟨⟨sufN, hsufN, hlenN⟩, hpN_wf, hpN_lp, hpN_len2, hpN_refs, hpN_ev, hpN_st, hpN_nb⟩ :=
    pushBlockLoop_spec (k := k) (c1NItems g) (c1PZ g).1 hpZ_wf hpZ_lp
      (fun it hit => by rcases List.mem_map.mp hit with ⟨i, _, rfl⟩; exact c1_bl_ok g true (c1Perm g i) (c1PZ g).1.length)
  have hpN_len : (c1PN g).1.length = 2 * sumNat (fun i : Fin g.blocks => g.blockSize (c1Perm g i) - 1) (c1IdxNZ g.blocks) := by
    unfold c1PN; rw [hsufN, List.length_append, hpZ_len, hlenN]; unfold c1NItems
    have haux : ∀ ls : List (Fin g.blocks),
        sumNat (fun it => it.2.length) (ls.map fun i => blockLitRefs g true (c1Perm g i)) =
        sumNat (fun i => g.blockSize (c1Perm g i) - 1) ls := fun ls => by
      induction ls with | nil => rfl | cons a tl ih => simp [sumNat, c1_bl_len, ih]
    rw [haux]; omega
  obtain ⟨⟨sufN0, hsufN0, hlenN0⟩, hpN0_wf, hpN0_rwf, hpN0_lp, hpN0_ev⟩ :=
    pushMeetW_spec (blockLitRefs g true r0).2 (c1PN g).1 (blockLitRefs g true r0).1 hpN_wf
      (c1_bl_ok g true r0 _).1 (fun wr h => ((c1_bl_ok g true r0 _).2.2 wr h).1)
  have hlpN0 := hpN0_lp hpN_lp (c1_bl_ok g true r0 0).2.1 (fun wr h => ((c1_bl_ok g true r0 0).2.2 wr h).2)
  have hpN0_len : (c1PN0 g).1.length = (c1PN g).1.length + (g.blockSize r0 - 1) := by
    unfold c1PN0; rw [hsufN0, List.length_append, hlenN0, c1_bl_len]
  have hpLR_spec :
      (∃ sufLR, c1Gs0 g = (c1PN0 g).1 ++ sufLR) ∧
      (c1Gs0 g).length = 2 * (g.mLen - g.blocks) + g.hLen - (if g.hLen = 0 ∧ g.blocks < g.mLen then 1 else 0) ∧
      wfWList (c1Gs0 g) ∧ lpWList (c1Gs0 g) ∧
      (c1LRef g).wf (c1Gs0 g).length ∧ (c1LRef g).lp ∧ (c1RRef g).wf (c1Gs0 g).length ∧ (c1RRef g).lp ∧
      (∀ x : Word k n, evalWRef (embed x) (c1Gs0 g) (c1LRef g) = c1ValL g x ∧
        evalWRef (embed x) (c1Gs0 g) (c1RRef g) = c1ValR g x) ∧
      (∀ (j : Nat) (hj : j < (c1Gs0 g).length), (c1PN0 g).1.length ≤ j →
        ((c1Gs0 g)[j]'hj).isJoin = false ∧
        evalWList (embed g.rep) (c1Gs0 g) j ≠ .bot ∧
        ((∃ (t : Nat) (ht : t < (c1Gs0 g).length),
            ((c1Gs0 g)[t]'ht).l.1 = .inr j ∨ ((c1Gs0 g)[t]'ht).r.1 = .inr j) ∨
         c1LRef g = (.inr j, false) ∨ c1RRef g = (.inr j, false))) := by
    have hr0_eq : r0 = c1PivotBlock g := c1Perm_zero g
    unfold c1Gs0 c1LRef c1RRef c1PLR
    by_cases hsp : g.hLen = 0 ∧ g.blocks < g.mLen
    · simp only [hsp, and_self, ite_true]
      have h2' : 2 ≤ g.blockSize (c1R0 g) := by change 2 ≤ g.blockSize r0; rw [hr0_eq]; exact c1PivotBlock_size_ge2 g hsp.1 hsp.2
      cases hbl : g.blockList (c1R0 g) with
      | nil => exfalso; unfold Cell.blockSize at h2'; rw [hbl] at h2'; simp at h2'
      | cons vA tl =>
          cases tl with
          | nil => exfalso; unfold Cell.blockSize at h2'; rw [hbl] at h2'; simp at h2'
          | cons vB rest =>
              dsimp only
              let pR := pushMeetW (c1PN0 g).1 (.inl vB, g.coordSign vB) (rest.map (fun j => (.inl j, g.coordSign j)))
              obtain ⟨⟨sufR, hsufR, hlenR⟩, hpR_wf, hpR_rwf, hpR_lp, hpR_ev⟩ :=
                pushMeetW_spec (rest.map (fun j => (.inl j, g.coordSign j))) (c1PN0 g).1 (.inl vB, g.coordSign vB)
                  hpN0_wf trivial (fun wr h => by rcases List.mem_map.mp h with ⟨_, _, rfl⟩; trivial)
              have hlpR := hpR_lp hlpN0.1 trivial (fun wr h => by rcases List.mem_map.mp h with ⟨_, _, rfl⟩; trivial)
              have hbr0 : g.blockSize r0 = rest.length + 2 := by unfold Cell.blockSize; change (g.blockList (c1R0 g)).length = _; rw [hbl]; simp
              have hlen_eq : pR.1.length = 2 * (g.mLen - g.blocks) + g.hLen - 1 := by
                dsimp only [pR]; rw [hsufR, List.length_append, hlenR, List.length_map, hpN0_len, hpN_len]
                have := hsp.1; have := hsp.2; omega
              have hinfoR := pushMeetW_pruned_info (embed g.rep) (.atom (g.blockOrbit r0) false)
                (rest.map (fun j => (.inl j, g.coordSign j))) (c1PN0 g).1 (.inl vB, g.coordSign vB) hpN0_wf trivial
                (fun wr h => by rcases List.mem_map.mp h with ⟨_, _, rfl⟩; trivial)
                (c1_rep_norm g r0 vB (by change vB ∈ g.blockList (c1R0 g); rw [hbl]; exact List.Mem.tail _ (List.Mem.head _)))
                (fun wr h => by rcases List.mem_map.mp h with ⟨u, hu, rfl⟩; exact c1_rep_norm g r0 u (by change u ∈ g.blockList (c1R0 g); rw [hbl]; exact List.Mem.tail _ (List.Mem.tail _ hu)))
              refine ⟨⟨sufR, hsufR⟩, by rw [← hsp.1]; exact hlen_eq, hpR_wf, hlpR.1, trivial, trivial, hpR_rwf, hlpR.2, fun x => ⟨?_, ?_⟩, fun j hj hge => ?_⟩
              · unfold c1ValL; simp only [hsp, ite_true, ← hr0_eq]
                change evalWRef (embed x) pR.1 (.inl vA, g.coordSign vA) = match g.blockList (c1R0 g) with | vA :: _ => normVal g x vA | [] => _; rw [hbl]; rfl
              · unfold c1ValR; simp only [hsp, ← hr0_eq]
                change evalWRef (embed x) pR.1 pR.2 = match g.blockList (c1R0 g) with | _ :: vB :: rest => meetList (normVal g x vB) (rest.map (normVal g x)) | _ => _
                rw [hbl, hpR_ev k (embed x), List.map_map]; rfl
              · have hji := hinfoR.1 j hj hge
                refine ⟨hji.1, (fun hc => by rw [hji.2] at hc; cases hc), ?_⟩
                by_cases hlast : j + 1 < pR.1.length
                · exact Or.inl ⟨j + 1, hlast, Or.inl (hinfoR.2.1 j hlast hge)⟩
                · right; right
                  have hpos : 0 < (rest.map (fun u => ((.inl u, g.coordSign u) : WRef n))).length := by
                    rw [hsufR, List.length_append, hlenR] at hj; omega
                  change pR.2 = (.inr j, false)
                  have hj' : j < pR.1.length := hj
                  rw [hinfoR.2.2.1 hpos, show pR.1.length - 1 = j by omega]
    · simp only [hsp, ite_false]
      let pZ0 := pushMeetW (c1PN0 g).1 (blockLitRefs g false r0).1 (blockLitRefs g false r0).2
      obtain ⟨⟨sufZ0, hsufZ0, hlenZ0⟩, hpZ0_wf, hpZ0_rwf, hpZ0_lp, hpZ0_ev⟩ :=
        pushMeetW_spec (blockLitRefs g false r0).2 (c1PN0 g).1 (blockLitRefs g false r0).1 hpN0_wf
          (c1_bl_ok g false r0 _).1 (fun wr h => ((c1_bl_ok g false r0 _).2.2 wr h).1)
      have hlpZ0 := hpZ0_lp hlpN0.1 (c1_bl_ok g false r0 0).2.1 (fun wr h => ((c1_bl_ok g false r0 0).2.2 wr h).2)
      have hinfoZ0 := pushMeetW_pruned_info (embed g.rep) (.atom (g.blockOrbit r0) false)
        (blockLitRefs g false r0).2 (c1PN0 g).1 (blockLitRefs g false r0).1 hpN0_wf (c1_bl_ok g false r0 _).1
        (fun wr h => ((c1_bl_ok g false r0 _).2.2 wr h).1) (c1_rep_bl_eval g false r0 _).1 (c1_rep_bl_eval g false r0 _).2
      by_cases hh0 : g.hLen = 0
      · simp only [hh0, ite_true]
        have hlen_eq : pZ0.1.length = 2 * (g.mLen - g.blocks) + 0 - 0 := by
          dsimp only [pZ0]; rw [hsufZ0, List.length_append, hlenZ0, c1_bl_len, hpN0_len, hpN_len]; clear hsp; omega
        refine ⟨⟨sufZ0, hsufZ0⟩, hlen_eq, hpZ0_wf, hlpZ0.1, hpZ0_rwf, hlpZ0.2, hpZ0_rwf, hlpZ0.2, fun x => ⟨?_, ?_⟩, fun j hj hge => ?_⟩
        · unfold c1ValL; simp only [hh0, ite_true, ← hr0_eq]
          have hbm : ¬ (g.blocks < g.mLen) := fun h => hsp ⟨hh0, h⟩
          simp only [hbm, and_false, ite_false]
          change evalWRef (embed x) pZ0.1 pZ0.2 = blockVal g x r0
          rw [hpZ0_ev k (embed x), c1_bl_eval g x false r0]; rfl
        · unfold c1ValR; simp only [hsp, ite_false, ← hr0_eq]
          change evalWRef (embed x) pZ0.1 pZ0.2 = blockVal g x r0
          rw [hpZ0_ev k (embed x), c1_bl_eval g x false r0]; rfl
        · have hji := hinfoZ0.1 j hj hge
          refine ⟨hji.1, (fun hc => by rw [hji.2] at hc; cases hc), ?_⟩
          by_cases hlast : j + 1 < pZ0.1.length
          · exact Or.inl ⟨j + 1, hlast, Or.inl (hinfoZ0.2.1 j hlast hge)⟩
          · right; left
            have hpos : 0 < (blockLitRefs g false r0).2.length := by
              rw [hsufZ0, List.length_append, hlenZ0] at hj; clear hsp; omega
            change pZ0.2 = (.inr j, false)
            have hj' : j < pZ0.1.length := hj
            rw [hinfoZ0.2.2.1 hpos, show pZ0.1.length - 1 = j by clear hsp; omega]
      · simp only [hh0, ite_false]
        have hne_nl : g.neutralList ≠ [] := fun h => hh0 (by unfold Cell.hLen; rw [h]; rfl)
        cases hnl : g.neutralList with
        | nil => exact absurd hnl hne_nl
        | cons v0 vs =>
            dsimp only
            let pE := pushMeetW pZ0.1 (.inl v0, true) ((.inl v0, false) :: vs.map (fun v => (.inl v, false)))
            obtain ⟨⟨sufE, hsufE, hlenE⟩, hpE_wf, hpE_rwf, hpE_lp, hpE_ev⟩ :=
              pushMeetW_spec ((.inl v0, false) :: vs.map (fun v => (.inl v, false))) pZ0.1 (.inl v0, true) hpZ0_wf trivial
                (fun wr h => by cases h with | head => trivial | tail _ hm => rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; trivial)
            have hlpE := hpE_lp hlpZ0.1 trivial
              (fun wr h => by cases h with | head => trivial | tail _ hm => rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; trivial)
            have hlen_nl : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
            have hlen_ge : pZ0.1.length ≤ pE.1.length := by rw [hsufE, List.length_append]; exact Nat.le_add_right _ _
            have hlen_eq : pE.1.length = 2 * (g.mLen - g.blocks) + g.hLen - 0 := by
              dsimp only [pE]; rw [hsufE, List.length_append, hlenE, List.length_cons, List.length_map,
                hsufZ0, List.length_append, hlenZ0, c1_bl_len, hpN0_len, hpN_len]; clear hsp; omega
            have hrep_nl : ∀ v ∈ v0 :: vs, embed g.rep v = .neut := fun v hv => by
              have hmem : v ∈ g.neutralList := by rw [hnl]; exact hv
              simp [embed, g.embed_inB_true (List.mem_filter.mp hmem).2, embedAtom]
            have hinfoE := pushMeetW_pruned_info (embed g.rep) .neut
              ((.inl v0, false) :: vs.map (fun v => (.inl v, false))) pZ0.1 (.inl v0, true) hpZ0_wf trivial
              (fun wr h => by cases h with | head => trivial | tail _ hm => rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; trivial)
              (by simp [evalWRef, hrep_nl v0 (List.Mem.head _), Mk.invPBool, Mk.invP])
              (fun wr h => by
                cases h with
                | head => simp [evalWRef, hrep_nl v0 (List.Mem.head _), Mk.invPBool]
                | tail _ hm => rcases List.mem_map.mp hm with ⟨v, hv, rfl⟩; simp [evalWRef, hrep_nl v (List.Mem.tail _ hv), Mk.invPBool])
            refine ⟨⟨sufZ0 ++ sufE, by change pE.1 = _; rw [hsufE, hsufZ0, List.append_assoc]⟩,
              hlen_eq, hpE_wf, hlpE.1, hpE_rwf, hlpE.2, WRef.wf_mono hlen_ge hpZ0_rwf, hlpZ0.2, fun x => ⟨?_, ?_⟩, fun j hj hge => ?_⟩
            · unfold c1ValL; simp only [hh0, ite_false, hnl]
              change evalWRef (embed x) pE.1 pE.2 = neutVal x v0 vs
              rw [hpE_ev k (embed x)]; unfold neutVal; simp [evalWRef, Mk.invPBool, List.map_map]; rfl
            · unfold c1ValR; simp only [hsp, ite_false, ← hr0_eq]
              change evalWRef (embed x) pE.1 pZ0.2 = blockVal g x r0
              rw [hsufE, evalWRef_append_left (embed x) pZ0.1 sufE hpZ0_rwf, hpZ0_ev k (embed x), c1_bl_eval g x false r0]; rfl
            · by_cases hjZ : j < pZ0.1.length
              · have hget : pE.1[j]'hj = pZ0.1[j]'hjZ := list_getElem_of_append hsufE hj hjZ
                have hji := hinfoZ0.1 j hjZ hge
                refine ⟨by rw [hget]; exact hji.1, ?_, ?_⟩
                · have hev : evalWList (embed g.rep) pE.1 j = evalWList (embed g.rep) pZ0.1 j := by
                    rw [hsufE]; exact evalWList_append_left (embed g.rep) pZ0.1 sufE j hjZ
                  rw [hev, hji.2]; intro h; cases h
                · by_cases hlast : j + 1 < pZ0.1.length
                  · left; refine ⟨j + 1, by change j + 1 < pE.1.length; clear hsp; omega, Or.inl ?_⟩
                    have hget' : pE.1[j + 1]'(by change j + 1 < pE.1.length; clear hsp; omega) = pZ0.1[j + 1]'hlast :=
                      list_getElem_of_append hsufE _ hlast
                    rw [hget']; exact hinfoZ0.2.1 j hlast hge
                  · right; right
                    have hpos : 0 < (blockLitRefs g false r0).2.length := by
                      rw [hsufZ0, List.length_append, hlenZ0] at hjZ; clear hsp; omega
                    change pZ0.2 = (.inr j, false)
                    rw [hinfoZ0.2.2.1 hpos, show pZ0.1.length - 1 = j by clear hsp; omega]
              · have hji := hinfoE.1 j hj (by clear hsp; omega)
                refine ⟨hji.1, (fun hc => by rw [hji.2] at hc; cases hc), ?_⟩
                by_cases hlast : j + 1 < pE.1.length
                · exact Or.inl ⟨j + 1, hlast, Or.inl (hinfoE.2.1 j hlast (by clear hsp; omega))⟩
                · right; left
                  change pE.2 = (.inr j, false)
                  have hj' : j < pE.1.length := hj
                  rw [hinfoE.2.2.1 (by simp), show pE.1.length - 1 = j by clear hsp; omega]
  obtain ⟨⟨sufLR, hsufLR⟩, hgs0_len, hwf0, hlp0, hlwf0, hllp0, hrwf0, hrlp0, hevLR, hinfoLR⟩ := hpLR_spec
  have hle_ZN : (c1PZ g).1.length ≤ (c1PN g).1.length := by unfold c1PN; rw [hsufN, List.length_append]; exact Nat.le_add_right _ _
  have hle_NN0 : (c1PN g).1.length ≤ (c1PN0 g).1.length := by unfold c1PN0; rw [hsufN0, List.length_append]; exact Nat.le_add_right _ _
  have hle_N00 : (c1PN0 g).1.length ≤ (c1Gs0 g).length := by rw [hsufLR, List.length_append]; exact Nat.le_add_right _ _
  have hgs0_from_Z : c1Gs0 g = (c1PZ g).1 ++ (sufN ++ sufN0 ++ sufLR) := by
    rw [hsufLR]; unfold c1PN0; rw [hsufN0]; unfold c1PN; rw [hsufN]; simp [List.append_assoc]
  have hgs0_from_N : c1Gs0 g = (c1PN g).1 ++ (sufN0 ++ sufLR) := by
    rw [hsufLR]; unfold c1PN0; rw [hsufN0, List.append_assoc]
  have hzRef_eq : ∀ (i : Fin g.blocks) (hi : 1 ≤ i.val),
      c1ZRef g i = (c1PZ g).2[i.val - 1]'(by unfold c1PZ; rw [hpZ_len2]; unfold c1ZItems; rw [List.length_map, hidxNZ_len]; exact Nat.sub_lt_sub_right hi i.isLt) := fun i hi => by
    unfold c1ZRef; exact list_getD_eq_getElem _ _ _ _
  have hnRef_eq : ∀ (i : Fin g.blocks) (hi : 1 ≤ i.val),
      c1NRef g i = (c1PN g).2[i.val - 1]'(by unfold c1PN; rw [hpN_len2]; unfold c1NItems; rw [List.length_map, hidxNZ_len]; exact Nat.sub_lt_sub_right hi i.isLt) := fun i hi => by
    unfold c1NRef; exact list_getD_eq_getElem _ _ _ _
  have hinfoN0 := pushMeetW_pruned_info (embed g.rep) (evalWRef (embed g.rep) (c1PN g).1 (blockLitRefs g true r0).1)
    (blockLitRefs g true r0).2 (c1PN g).1 (blockLitRefs g true r0).1 hpN_wf (c1_bl_ok g true r0 _).1
    (fun wr h => ((c1_bl_ok g true r0 _).2.2 wr h).1) rfl
    (fun wr h => by rw [(c1_rep_bl_eval g true r0 _).1, (c1_rep_bl_eval g true r0 _).2 wr h])
  refine {
    hidxNZ_len := hidxNZ_len
    hidxGe2_len := hidxGe2_len
    hidxGe2_get := hidxGe2_get
    hgs0_len := hgs0_len
    hwf0 := hwf0
    hlp0 := hlp0
    hlwf0 := hlwf0
    hllp0 := hllp0
    hrwf0 := hrwf0
    hrlp0 := hrlp0
    hn0wf0 := WRef.wf_mono hle_N00 hpN0_rwf
    hn0lp0 := hlpN0.2
    hzRef_wf := fun i hi => by
      have hlt2 : i.val - 1 < (c1PZ g).2.length := by unfold c1PZ; rw [hpZ_len2]; unfold c1ZItems; rw [List.length_map, hidxNZ_len]; exact Nat.sub_lt_sub_right hi i.isLt
      rw [hzRef_eq i hi]; have h := hpZ_refs _ (List.getElem_mem hlt2)
      exact ⟨WRef.wf_mono (Nat.le_trans hle_ZN (Nat.le_trans hle_NN0 hle_N00)) h.1, h.2⟩
    hnRef_wf := fun i hi => by
      have hlt2 : i.val - 1 < (c1PN g).2.length := by unfold c1PN; rw [hpN_len2]; unfold c1NItems; rw [List.length_map, hidxNZ_len]; exact Nat.sub_lt_sub_right hi i.isLt
      rw [hnRef_eq i hi]; have h := hpN_refs _ (List.getElem_mem hlt2)
      exact ⟨WRef.wf_mono (Nat.le_trans hle_NN0 hle_N00) h.1, h.2⟩
    hzRef_eval := fun x i hi => by
      rw [hzRef_eq i hi, hgs0_from_Z]
      have hlt : i.val - 1 < (c1ZItems g).length := by unfold c1ZItems; rw [List.length_map, hidxNZ_len]; exact Nat.sub_lt_sub_right hi i.isLt
      have hlt2 : i.val - 1 < (c1PZ g).2.length := by unfold c1PZ; rw [hpZ_len2]; exact hlt
      have hwf_i : ((c1PZ g).2[i.val - 1]'hlt2).wf (c1PZ g).1.length := (hpZ_refs _ (List.getElem_mem hlt2)).1
      rw [evalWRef_append_left (embed x) (c1PZ g).1 _ hwf_i]
      have h1 := hpZ_ev (embed x) (i.val - 1) hlt hlt2
      have hget : (c1ZItems g)[i.val - 1]'hlt = blockLitRefs g false (c1Perm g i) := by
        simp only [c1ZItems, List.getElem_map]
        have hnz : (c1IdxNZ g.blocks)[i.val - 1]'(by rw [hidxNZ_len]; exact Nat.sub_lt_sub_right hi i.isLt) = i :=
          (filter_ge1_getElem g.blocks i hi).2 (by rw [show ((List.finRange g.blocks).filter (fun j => decide (1 ≤ j.val))).length = g.blocks - 1 from hidxNZ_len]; exact Nat.sub_lt_sub_right hi i.isLt)
        congr 2
      rw [hget] at h1; exact h1.trans (c1_bl_eval g x false (c1Perm g i) [])
    hnRef_eval := fun x i hi => by
      rw [hnRef_eq i hi, hgs0_from_N]
      have hlt : i.val - 1 < (c1NItems g).length := by unfold c1NItems; rw [List.length_map, hidxNZ_len]; exact Nat.sub_lt_sub_right hi i.isLt
      have hlt2 : i.val - 1 < (c1PN g).2.length := by unfold c1PN; rw [hpN_len2]; exact hlt
      have hwf_i : ((c1PN g).2[i.val - 1]'hlt2).wf (c1PN g).1.length := (hpN_refs _ (List.getElem_mem hlt2)).1
      rw [evalWRef_append_left (embed x) (c1PN g).1 _ hwf_i]
      have h1 := hpN_ev (embed x) (i.val - 1) hlt hlt2
      have hget : (c1NItems g)[i.val - 1]'hlt = blockLitRefs g true (c1Perm g i) := by
        simp only [c1NItems, List.getElem_map]
        have hnz : (c1IdxNZ g.blocks)[i.val - 1]'(by rw [hidxNZ_len]; exact Nat.sub_lt_sub_right hi i.isLt) = i :=
          (filter_ge1_getElem g.blocks i hi).2 (by rw [show ((List.finRange g.blocks).filter (fun j => decide (1 ≤ j.val))).length = g.blocks - 1 from hidxNZ_len]; exact Nat.sub_lt_sub_right hi i.isLt)
        congr 2
      rw [hget] at h1; exact h1.trans (c1_bl_eval g x true (c1Perm g i) _)
    hn0Ref_eval := fun x => by
      unfold c1N0Ref; rw [hsufLR]
      have hwf_n0 : (c1PN0 g).2.wf (c1PN0 g).1.length := hpN0_rwf
      rw [evalWRef_append_left (embed x) (c1PN0 g).1 sufLR hwf_n0]
      exact (hpN0_ev k (embed x)).trans (c1_bl_eval g x true r0 _)
    hevLR := hevLR
    hgs0_no_join := fun j hj => by
      by_cases h1 : j < (c1PZ g).1.length
      · rw [list_getElem_of_append hgs0_from_Z hj h1]; exact (hpZ_st j h1 (Nat.zero_le _)).1
      · by_cases h2 : j < (c1PN g).1.length
        · rw [list_getElem_of_append hgs0_from_N hj h2]; exact (hpN_st j h2 (Nat.le_of_not_lt h1)).1
        · by_cases h3 : j < (c1PN0 g).1.length
          · rw [list_getElem_of_append hsufLR hj h3]; exact (hinfoN0.1 j h3 (Nat.le_of_not_lt h2)).1
          · exact (hinfoLR j hj (Nat.le_of_not_lt h3)).1
    hgs0_no_bot := fun j hj => by
      by_cases h1 : j < (c1PZ g).1.length
      · rw [hgs0_from_Z, evalWList_append_left _ (c1PZ g).1 _ j h1]
        exact hpZ_nb (embed g.rep) (fun it hit => by
          rcases List.mem_map.mp hit with ⟨idx, _, rfl⟩
          have h := c1_rep_bl_eval g false (c1Perm g idx) []
          exact ⟨(fun hc => by rw [h.1] at hc; cases hc), (fun wr hwr => by rw [h.1, h.2 wr hwr])⟩) j h1 (Nat.zero_le _)
      · by_cases h2 : j < (c1PN g).1.length
        · rw [hgs0_from_N, evalWList_append_left _ (c1PN g).1 _ j h2]
          exact hpN_nb (embed g.rep) (fun it hit => by
            rcases List.mem_map.mp hit with ⟨idx, _, rfl⟩
            have h := c1_rep_bl_eval g true (c1Perm g idx) (c1PZ g).1
            exact ⟨(fun hc => by rw [h.1] at hc; cases hc), (fun wr hwr => by rw [h.1, h.2 wr hwr])⟩) j h2 (Nat.le_of_not_lt h1)
        · by_cases h3 : j < (c1PN0 g).1.length
          · rw [hsufLR, evalWList_append_left _ (c1PN0 g).1 _ j h3]
            have hnb := (hinfoN0.1 j h3 (Nat.le_of_not_lt h2)).2
            change evalWList (embed g.rep) (c1PN0 g).1 j = _ at hnb
            rw [hnb, (c1_rep_bl_eval g true r0 _).1]; intro hc; cases hc
          · exact (hinfoLR j hj (Nat.le_of_not_lt h3)).2.1
    hgs0_use := fun i hi => by
      by_cases h1 : i < (c1PZ g).1.length
      · rcases (hpZ_st i h1 (Nat.zero_le _)).2 with ⟨t, ht, hu⟩ | hm
        · have ht' : t < (c1PZ g).1.length := ht
          have ht0 : t < (c1Gs0 g).length := Nat.lt_of_lt_of_le ht' (Nat.le_trans hle_ZN (Nat.le_trans hle_NN0 hle_N00))
          left; refine ⟨t, ht0, ?_⟩
          rw [list_getElem_of_append hgs0_from_Z ht0 ht']
          change ((c1PZ g).1[t]'ht').l = (.inr i, false) ∨ ((c1PZ g).1[t]'ht').r = (.inr i, false) at hu
          rcases hu with hl | hr; exact Or.inl (by rw [hl]); exact Or.inr (by rw [hr])
        · right; left; obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hm
          have hj' : j < g.blocks - 1 := by rw [hpZ_len2] at hj; unfold c1ZItems at hj; rw [List.length_map, hidxNZ_len] at hj; exact hj
          have hj_lt : j + 1 < g.blocks := Nat.add_lt_of_lt_sub hj'
          refine ⟨⟨j + 1, hj_lt⟩, Nat.succ_le_succ (Nat.zero_le j), Or.inl ?_⟩
          rw [hzRef_eq ⟨j + 1, hj_lt⟩ (Nat.succ_le_succ (Nat.zero_le j))]
          exact hget
      · by_cases h2 : i < (c1PN g).1.length
        · rcases (hpN_st i h2 (Nat.le_of_not_lt h1)).2 with ⟨t, ht, hu⟩ | hm
          · have ht' : t < (c1PN g).1.length := ht
            have ht0 : t < (c1Gs0 g).length := Nat.lt_of_lt_of_le ht' (Nat.le_trans hle_NN0 hle_N00)
            left; refine ⟨t, ht0, ?_⟩
            rw [list_getElem_of_append hgs0_from_N ht0 ht']
            change ((c1PN g).1[t]'ht').l = (.inr i, false) ∨ ((c1PN g).1[t]'ht').r = (.inr i, false) at hu
            rcases hu with hl | hr; exact Or.inl (by rw [hl]); exact Or.inr (by rw [hr])
          · right; left; obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hm
            have hj' : j < g.blocks - 1 := by rw [hpN_len2] at hj; unfold c1NItems at hj; rw [List.length_map, hidxNZ_len] at hj; exact hj
            have hj_lt : j + 1 < g.blocks := Nat.add_lt_of_lt_sub hj'
            refine ⟨⟨j + 1, hj_lt⟩, Nat.succ_le_succ (Nat.zero_le j), Or.inr ?_⟩
            rw [hnRef_eq ⟨j + 1, hj_lt⟩ (Nat.succ_le_succ (Nat.zero_le j))]
            exact hget
        · by_cases h3 : i < (c1PN0 g).1.length
          · by_cases hlast : i + 1 < (c1PN0 g).1.length
            · have hi1 : i + 1 < (c1Gs0 g).length := Nat.lt_of_lt_of_le hlast hle_N00
              left; refine ⟨i + 1, hi1, Or.inl ?_⟩
              rw [list_getElem_of_append hsufLR hi1 hlast]; exact hinfoN0.2.1 i hlast (Nat.le_of_not_lt h2)
            · right; right; left
              have hpos : 0 < (blockLitRefs g true r0).2.length := by
                unfold c1PN0 at h3; rw [hsufN0, List.length_append, hlenN0] at h3
                exact Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_of_not_lt h2) h3)
              have hsub : (pushMeetW (c1PN g).1 (blockLitRefs g true r0).1 (blockLitRefs g true r0).2).1.length - 1 = i := by
                change (c1PN0 g).1.length - 1 = i
                exact Nat.sub_eq_of_eq_add (Nat.le_antisymm (Nat.le_of_not_lt hlast) h3)
              unfold c1N0Ref c1PN0; rw [hinfoN0.2.2.1 hpos, hsub]
          · rcases (hinfoLR i hi (Nat.le_of_not_lt h3)).2.2 with hu | hl | hr
            · exact Or.inl hu
            · exact Or.inr (Or.inr (Or.inr (Or.inl hl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr hr)))
  }

private structure C1WfSpec {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) : Prop where
  hbV_eq : c1BV g hb = c1B0 g + 7
  hvLoop_len : (c1VLoop g hb).1.length = 5 * (g.blocks - 2)
  hvLoopR_len : (c1VLoop g hb).2.length = g.blocks - 2
  hbP_eq : c1BP g hb = c1BV g hb + 5 * (g.blocks - 2)
  hpLoop_len : (c1PairLoop g hb).1.length = (g.blocks - 1) * (g.blocks - 2)
  hpLoopR_len : (c1PairLoop g hb).2.length = (g.blocks - 1) * (g.blocks - 2)
  hgs3_len : (c1Gs3 g hb).length = c1BP g hb + (g.blocks - 1) * (g.blocks - 2)
  hbG_eq : c1BG g hb = (c1Gs3 g hb).length + (g.blocks - 2) + (g.blocks - 1) * (g.blocks - 2)
  hgs_len : (c1Gs g hb).length = exactLeafPDagSize g
  hwf3 : wfWList (c1Gs3 g hb)
  hM_refs_ok : ∀ wr ∈ (c1VLoop g hb).2 ++ (c1PairLoop g hb).2, wr.wf (c1Gs3 g hb).length ∧ wr.lp
  hwf : wfWList (c1Gs g hb)
  hlp : lpWList (c1Gs g hb)
  hout : (c1OutRef g hb).wf (c1Gs g hb).length
  hsufM : ∃ sufM, (c1PM g hb).1 = c1Gs3 g hb ++ sufM ∧ sufM.length = ((c1VLoop g hb).2 ++ (c1PairLoop g hb).2).length
  hgs_from_0 : ∃ suf, c1Gs g hb = c1Gs0 g ++ suf
  hgs_from_1 : ∃ suf, c1Gs g hb = c1Gs1 g hb ++ suf
  hgs_from_2 : ∃ suf, c1Gs g hb = c1Gs2 g hb ++ suf
  hgs_from_3 : ∃ suf, c1Gs g hb = c1Gs3 g hb ++ suf
  hget_c1 : ∀ t (ht : t < 7) (hbd : c1B0 g + t < (c1Gs g hb).length),
    (c1Gs g hb)[c1B0 g + t]'hbd = (c1Core1 g hb)[t]'ht
  hget_v : ∀ (q : Nat) (hq : q < (c1IdxGe2 g.blocks).length) (t : Nat) (ht : t < 5)
      (hbd : c1BV g hb + 5 * q + t < (c1Gs g hb).length),
    (c1Gs g hb)[c1BV g hb + 5 * q + t]'hbd = (c1BuildV g ((c1IdxGe2 g.blocks)[q]'hq) (c1BV g hb + 5 * q))[t]'ht
  hget_p : ∀ (q : Nat) (hq : q < (c1Pairs g.blocks).length)
      (hbd0 : c1BP g hb + 2 * q < (c1Gs g hb).length)
      (hbd1 : c1BP g hb + 2 * q + 1 < (c1Gs g hb).length),
    (c1Gs g hb)[c1BP g hb + 2 * q]'hbd0 =
      ⟨true, c1NRef g ((c1Pairs g.blocks)[q]'hq).2, c1ZRef g ((c1Pairs g.blocks)[q]'hq).1⟩ ∧
    (c1Gs g hb)[c1BP g hb + 2 * q + 1]'hbd1 =
      (if ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2 then ⟨true, c1V2Ref g hb, c1V1Ref g⟩
       else ⟨true, c1NRef g ((c1Pairs g.blocks)[q]'hq).2, c1NRef g ((c1Pairs g.blocks)[q]'hq).1⟩)
  hget_cG : ∀ t (ht : t < 3) (hbd : c1BG g hb + t < (c1Gs g hb).length),
    (c1Gs g hb)[c1BG g hb + t]'hbd = (c1CoreG g hb)[t]'ht
  hvLoopR_eq : (c1VLoop g hb).2 =
    (List.finRange (c1IdxGe2 g.blocks).length).map (fun j => (.inr (c1BV g hb + 5 * j.val + 4), false))
  hpLoopR_eq : (c1PairLoop g hb).2 =
    (List.finRange (c1Pairs g.blocks).length).flatMap (fun j =>
      [(.inr (c1BP g hb + 2 * j.val), false), (.inr (c1BP g hb + 2 * j.val + 1), false)])

private theorem c1_wf_spec {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (pre : C1PreSpec g) :
    C1WfSpec g hb := by
  let p1 : Fin g.blocks := ⟨1, by omega⟩
  let ps : Fin g.blocks := ⟨g.blocks - 1, by omega⟩
  have hvSpec := foldl_buildV_spec g (c1BV g hb) (c1N0Ref g) (c1V1Ref g) (c1ZRef g) (c1NRef g) (c1IdxGe2 g.blocks) [] []
  have hpSpec := foldl_pairLoop_spec g (c1BP g hb) (c1V1Ref g) (c1V2Ref g hb) (c1ZRef g) (c1NRef g) (c1Pairs g.blocks) [] []
  have hbV_eq : c1BV g hb = c1B0 g + 7 := by unfold c1BV c1Gs1 c1B0 c1Core1; simp
  have hvLoop_len : (c1VLoop g hb).1.length = 5 * (g.blocks - 2) := by
    have h := hvSpec.1; simp only [List.length_nil, Nat.zero_add, pre.hidxGe2_len] at h; exact h
  have hvLoopR_eq : (c1VLoop g hb).2 =
      (List.finRange (c1IdxGe2 g.blocks).length).map (fun j => (.inr (c1BV g hb + 5 * j.val + 4), false)) := by
    have h := hvSpec.2.1; simp only [List.nil_append, List.length_nil, Nat.add_zero] at h; exact h
  have hvLoopR_len : (c1VLoop g hb).2.length = g.blocks - 2 := by
    rw [hvLoopR_eq, List.length_map, List.length_finRange, pre.hidxGe2_len]
  have hbP_eq : c1BP g hb = c1BV g hb + 5 * (g.blocks - 2) := by
    unfold c1BP c1Gs2 c1BV; rw [List.length_append, hvLoop_len]
  have hpLoop_len : (c1PairLoop g hb).1.length = (g.blocks - 1) * (g.blocks - 2) := by
    have h := hpSpec.1; simp only [List.length_nil, Nat.zero_add] at h
    change (c1PairLoop g hb).1.length = 2 * (c1Pairs g.blocks).length at h
    rw [h, c1Pairs_length_twice g.blocks (by omega)]
  have hpLoopR_eq : (c1PairLoop g hb).2 =
      (List.finRange (c1Pairs g.blocks).length).flatMap (fun j =>
        [(.inr (c1BP g hb + 2 * j.val), false), (.inr (c1BP g hb + 2 * j.val + 1), false)]) := by
    have h := hpSpec.2.1; simp only [List.nil_append, List.length_nil, Nat.add_zero] at h; exact h
  have hpLoopR_len : (c1PairLoop g hb).2.length = (g.blocks - 1) * (g.blocks - 2) := by
    rw [hpLoopR_eq]
    have hfm : ∀ (l : List (Fin (c1Pairs g.blocks).length)),
        (l.flatMap (fun j => [((.inr (c1BP g hb + 2 * j.val), false) : WRef n), (.inr (c1BP g hb + 2 * j.val + 1), false)])).length = 2 * l.length := fun l => by
      induction l with | nil => rfl | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [hfm, List.length_finRange, c1Pairs_length_twice g.blocks (by omega)]
  have hgs3_len : (c1Gs3 g hb).length = c1BP g hb + (g.blocks - 1) * (g.blocks - 2) := by
    unfold c1Gs3 c1BP; rw [List.length_append, hpLoop_len]
  have hwf1 : wfWList (c1Gs1 g hb) ∧ lpWList (c1Gs1 g hb) := by
    have hboth : ∀ (j : Nat) (hj : j < (c1Gs1 g hb).length),
        (((c1Gs1 g hb)[j]'hj).l.wf j ∧ ((c1Gs1 g hb)[j]'hj).r.wf j) ∧
        (((c1Gs1 g hb)[j]'hj).l.lp ∧ ((c1Gs1 g hb)[j]'hj).r.lp) := fun j hj => by
      by_cases hlt : j < c1B0 g
      · have hget : (c1Gs1 g hb)[j]'hj = (c1Gs0 g)[j]'hlt := List.getElem_append_left hlt
        rw [hget]; exact ⟨pre.hwf0 j hlt, pre.hlp0 j hlt⟩
      · have hsub : j - c1B0 g < (c1Core1 g hb).length := by
          have hj' : j < c1B0 g + 7 := by change j < c1BV g hb at hj; omega
          unfold c1Core1; simp; omega
        have hget : (c1Gs1 g hb)[j]'hj = (c1Core1 g hb)[j - c1B0 g]'hsub := List.getElem_append_right (by unfold c1B0 at hlt; omega)
        rw [hget]
        generalize hk : j - c1B0 g = t at hsub ⊢
        have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by unfold c1Core1 at hsub; simp at hsub; omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [c1Core1, List.getElem_cons_zero, List.getElem_cons_succ]
        · exact ⟨⟨trivial, WRef.wf_mono (by omega) (pre.hzRef_wf ps (by dsimp [ps]; omega)).1⟩, ⟨trivial, (pre.hzRef_wf ps (by dsimp [ps]; omega)).2⟩⟩
        · exact ⟨⟨trivial, WRef.wf_mono (by omega) (pre.hnRef_wf ps (by dsimp [ps]; omega)).1⟩, ⟨trivial, (pre.hnRef_wf ps (by dsimp [ps]; omega)).2⟩⟩
        · exact ⟨⟨WRef.wf_mono (by omega) pre.hn0wf0, by simp [WRef.wf]; omega⟩, ⟨pre.hn0lp0, rfl⟩⟩
        · exact ⟨⟨by simp [WRef.wf]; omega, by simp [WRef.wf]; omega⟩, ⟨rfl, rfl⟩⟩
        · exact ⟨⟨WRef.wf_mono (by omega) pre.hlwf0, by simp [WRef.wf]; omega⟩, ⟨pre.hllp0, rfl⟩⟩
        · exact ⟨⟨WRef.wf_mono (by omega) (pre.hnRef_wf p1 (by simp [p1])).1, by simp [WRef.wf]; omega⟩, ⟨(pre.hnRef_wf p1 (by simp [p1])).2, rfl⟩⟩
        · exact ⟨⟨WRef.wf_mono (by omega) (pre.hzRef_wf p1 (by simp [p1])).1, by simp [WRef.wf]; omega⟩, ⟨(pre.hzRef_wf p1 (by simp [p1])).2, rfl⟩⟩
    exact ⟨fun j hj => (hboth j hj).1, fun j hj => (hboth j hj).2⟩
  have hwf2 : wfWList (c1Gs2 g hb) ∧ lpWList (c1Gs2 g hb) := by
    have hboth : ∀ (j : Nat) (hj : j < (c1Gs2 g hb).length),
        (((c1Gs2 g hb)[j]'hj).l.wf j ∧ ((c1Gs2 g hb)[j]'hj).r.wf j) ∧
        (((c1Gs2 g hb)[j]'hj).l.lp ∧ ((c1Gs2 g hb)[j]'hj).r.lp) := fun j hj => by
      by_cases hlt : j < c1BV g hb
      · have hget : (c1Gs2 g hb)[j]'hj = (c1Gs1 g hb)[j]'hlt := List.getElem_append_left hlt
        rw [hget]; exact ⟨hwf1.1 j hlt, hwf1.2 j hlt⟩
      · have hsub : j - c1BV g hb < (c1VLoop g hb).1.length := by change j < c1BP g hb at hj; rw [hbP_eq] at hj; rw [hvLoop_len]; omega
        have hget : (c1Gs2 g hb)[j]'hj = (c1VLoop g hb).1[j - c1BV g hb]'hsub := List.getElem_append_right (by unfold c1BV at hlt; omega)
        let q := (j - c1BV g hb) / 5
        have hq : q < (c1IdxGe2 g.blocks).length := by rw [hvLoop_len] at hsub; rw [pre.hidxGe2_len]; omega
        have ht_lt : (j - c1BV g hb) % 5 < 5 := Nat.mod_lt _ (by omega)
        have hdecomp : 0 + 5 * q + (j - c1BV g hb) % 5 = j - c1BV g hb := by dsimp [q]; omega
        have hget' : (c1VLoop g hb).1[j - c1BV g hb]'hsub = (c1BuildV g ((c1IdxGe2 g.blocks)[q]'hq) (c1BV g hb + 5 * q))[(j - c1BV g hb) % 5]'ht_lt := by
          have h1 := hvSpec.2.2.2 q hq ((j - c1BV g hb) % 5) ht_lt
          simp only [List.length_nil, Nat.zero_add, Nat.add_zero] at h1
          have h2 : 5 * q + (j - c1BV g hb) % 5 = j - c1BV g hb := by omega
          rw [h2] at h1
          change (c1VLoop g hb).1[j - c1BV g hb]? = some _ at h1
          rw [List.getElem?_eq_getElem hsub] at h1; exact Option.some.inj h1
        rw [hget, hget']
        have hi_eq := pre.hidxGe2_get q hq
        have hi_val : ((c1IdxGe2 g.blocks)[q]'hq).val = q + 2 := congrArg Fin.val hi_eq
        have hi1 : 1 ≤ ((c1IdxGe2 g.blocks)[q]'hq).val := by omega
        have hp1' : 1 ≤ (⟨((c1IdxGe2 g.blocks)[q]'hq).val - 1, by omega⟩ : Fin g.blocks).val := by dsimp only; omega
        generalize ht_eq : (j - c1BV g hb) % 5 = t at ht_lt hdecomp ⊢
        have hj_eq : j = c1BV g hb + 5 * q + t := by dsimp [q] at hdecomp; omega
        have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
        rcases htc with rfl | rfl | rfl | rfl | rfl <;>
          simp only [c1BuildV, List.getElem_cons_zero, List.getElem_cons_succ]
        · exact ⟨⟨WRef.wf_mono (by omega) pre.hn0wf0, WRef.wf_mono (by omega) (pre.hzRef_wf _ hp1').1⟩, ⟨pre.hn0lp0, (pre.hzRef_wf _ hp1').2⟩⟩
        · constructor
          · refine ⟨WRef.wf_mono (by omega) pre.hn0wf0, ?_⟩
            by_cases h2 : ((c1IdxGe2 g.blocks)[q]'hq).val = 2
            · simp only [h2, ite_true, c1V1Ref, WRef.wf]; omega
            · simp only [h2, ite_false]; exact WRef.wf_mono (by omega) (pre.hnRef_wf _ hp1').1
          · refine ⟨pre.hn0lp0, ?_⟩
            by_cases h2 : ((c1IdxGe2 g.blocks)[q]'hq).val = 2
            · simp only [h2, ite_true, c1V1Ref, WRef.lp]
            · simp only [h2, ite_false]; exact (pre.hnRef_wf _ hp1').2
        · exact ⟨⟨WRef.wf_mono (by omega) (pre.hnRef_wf _ hi1).1, by simp [WRef.wf]; omega⟩, ⟨(pre.hnRef_wf _ hi1).2, rfl⟩⟩
        · exact ⟨⟨by simp [WRef.wf]; omega, by simp [WRef.wf]; omega⟩, ⟨rfl, rfl⟩⟩
        · exact ⟨⟨WRef.wf_mono (by omega) (pre.hzRef_wf _ hi1).1, by simp [WRef.wf]; omega⟩, ⟨(pre.hzRef_wf _ hi1).2, rfl⟩⟩
    exact ⟨fun j hj => (hboth j hj).1, fun j hj => (hboth j hj).2⟩
  have hwf3 : wfWList (c1Gs3 g hb) ∧ lpWList (c1Gs3 g hb) := by
    have hboth : ∀ (j : Nat) (hj : j < (c1Gs3 g hb).length),
        (((c1Gs3 g hb)[j]'hj).l.wf j ∧ ((c1Gs3 g hb)[j]'hj).r.wf j) ∧
        (((c1Gs3 g hb)[j]'hj).l.lp ∧ ((c1Gs3 g hb)[j]'hj).r.lp) := fun j hj => by
      by_cases hlt : j < c1BP g hb
      · have hget : (c1Gs3 g hb)[j]'hj = (c1Gs2 g hb)[j]'hlt := List.getElem_append_left hlt
        rw [hget]; exact ⟨hwf2.1 j hlt, hwf2.2 j hlt⟩
      · have hsub : j - c1BP g hb < (c1PairLoop g hb).1.length := by rw [hgs3_len] at hj; rw [hpLoop_len]; omega
        have hget : (c1Gs3 g hb)[j]'hj = (c1PairLoop g hb).1[j - c1BP g hb]'hsub := List.getElem_append_right (by unfold c1BP at hlt; omega)
        let q := (j - c1BP g hb) / 2
        have hq : q < (c1Pairs g.blocks).length := by have := c1Pairs_length_twice g.blocks (by omega); rw [hpLoop_len] at hsub; omega
        have hp_mem := (mem_c1Pairs_iff ((c1Pairs g.blocks)[q]'hq).1 ((c1Pairs g.blocks)[q]'hq).2).mp (List.getElem_mem _)
        have hpSpec_q := hpSpec.2.2.2 q hq
        simp only [List.length_nil, Nat.zero_add] at hpSpec_q
        rw [hget]
        by_cases hev : (j - c1BP g hb) % 2 = 0
        · have h1 : (c1PairLoop g hb).1[j - c1BP g hb]'hsub =
              ⟨true, c1NRef g ((c1Pairs g.blocks)[q]'hq).2, c1ZRef g ((c1Pairs g.blocks)[q]'hq).1⟩ := by
            have h := hpSpec_q.1; rw [show 2 * q = j - c1BP g hb by dsimp [q]; omega] at h
            change (c1PairLoop g hb).1[j - c1BP g hb]? = some _ at h
            rw [List.getElem?_eq_getElem hsub] at h; exact Option.some.inj h
          rw [h1]
          exact ⟨⟨WRef.wf_mono (by omega) (pre.hnRef_wf _ (by omega)).1, WRef.wf_mono (by omega) (pre.hzRef_wf _ hp_mem.1).1⟩,
                 ⟨(pre.hnRef_wf _ (by omega)).2, (pre.hzRef_wf _ hp_mem.1).2⟩⟩
        · have h1 : (c1PairLoop g hb).1[j - c1BP g hb]'hsub =
              (if ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2 then ⟨true, c1V2Ref g hb, c1V1Ref g⟩
               else ⟨true, c1NRef g ((c1Pairs g.blocks)[q]'hq).2, c1NRef g ((c1Pairs g.blocks)[q]'hq).1⟩) := by
            have h := hpSpec_q.2; rw [show 2 * q + 1 = j - c1BP g hb by dsimp [q]; omega] at h
            change (c1PairLoop g hb).1[j - c1BP g hb]? = some _ at h
            rw [List.getElem?_eq_getElem hsub] at h; exact Option.some.inj h
          rw [h1]
          split
          · exact ⟨⟨by simp [c1V2Ref, WRef.wf]; omega, by simp [c1V1Ref, WRef.wf]; omega⟩, ⟨rfl, rfl⟩⟩
          · exact ⟨⟨WRef.wf_mono (by omega) (pre.hnRef_wf _ (by omega)).1, WRef.wf_mono (by omega) (pre.hnRef_wf _ hp_mem.1).1⟩,
                   ⟨(pre.hnRef_wf _ (by omega)).2, (pre.hnRef_wf _ hp_mem.1).2⟩⟩
    exact ⟨fun j hj => (hboth j hj).1, fun j hj => (hboth j hj).2⟩
  have hM_refs_ok : ∀ wr ∈ (c1VLoop g hb).2 ++ (c1PairLoop g hb).2, wr.wf (c1Gs3 g hb).length ∧ wr.lp := fun wr hwr => by
    rcases List.mem_append.mp hwr with h1 | h2
    · rw [hvLoopR_eq] at h1; rcases List.mem_map.mp h1 with ⟨j, _, rfl⟩
      have hj : j.val < g.blocks - 2 := by rw [← pre.hidxGe2_len]; exact j.isLt
      exact ⟨by simp only [WRef.wf]; omega, rfl⟩
    · rw [hpLoopR_eq] at h2; rcases List.mem_flatMap.mp h2 with ⟨j, _, hm⟩
      have hj := j.isLt; have h2c := c1Pairs_length_twice g.blocks (by omega)
      cases hm with
      | head => exact ⟨by simp only [WRef.wf]; omega, rfl⟩
      | tail _ hm' =>
          cases hm' with
          | head => exact ⟨by simp only [WRef.wf]; omega, rfl⟩
          | tail _ hnil => cases hnil
  obtain ⟨⟨sufM, hsufM, hlenM⟩, hpM_wf, hpM_rwf, hpM_lp, _⟩ := pushMeetW_spec ((c1VLoop g hb).2 ++ (c1PairLoop g hb).2) (c1Gs3 g hb) (c1F1Ref g) hwf3.1
    (by simp [c1F1Ref, WRef.wf]; omega) (fun wr h => (hM_refs_ok wr h).1)
  have hlpM := hpM_lp hwf3.2 rfl (fun wr h => (hM_refs_ok wr h).2)
  have hbG_eq : c1BG g hb = (c1Gs3 g hb).length + (g.blocks - 2) + (g.blocks - 1) * (g.blocks - 2) := by
    unfold c1BG c1PM; rw [hsufM, List.length_append, hlenM, List.length_append, hvLoopR_len, hpLoopR_len]; omega
  have hgs_len_G : (c1Gs g hb).length = c1BG g hb + 3 := by unfold c1Gs c1CoreG c1BG; rw [List.length_append]; simp
  have hwf : wfWList (c1Gs g hb) ∧ lpWList (c1Gs g hb) := by
    have hboth : ∀ (j : Nat) (hj : j < (c1Gs g hb).length),
        (((c1Gs g hb)[j]'hj).l.wf j ∧ ((c1Gs g hb)[j]'hj).r.wf j) ∧
        (((c1Gs g hb)[j]'hj).l.lp ∧ ((c1Gs g hb)[j]'hj).r.lp) := fun j hj => by
      by_cases hlt : j < c1BG g hb
      · have hget : (c1Gs g hb)[j]'hj = (c1PM g hb).1[j]'hlt := List.getElem_append_left hlt
        rw [hget]; exact ⟨hpM_wf j hlt, hlpM.1 j hlt⟩
      · have hsub : j - c1BG g hb < (c1CoreG g hb).length := by unfold c1CoreG; simp; omega
        have hget : (c1Gs g hb)[j]'hj = (c1CoreG g hb)[j - c1BG g hb]'hsub := List.getElem_append_right (by unfold c1BG at hlt; omega)
        rw [hget]
        generalize hk : j - c1BG g hb = t at hsub ⊢
        have hc : t = 0 ∨ t = 1 ∨ t = 2 := by unfold c1CoreG at hsub; simp at hsub; omega
        have hwfM : (c1MRef g hb).wf (c1BG g hb) := hpM_rwf
        rcases hc with rfl | rfl | rfl <;>
          simp only [c1CoreG, List.getElem_cons_zero, List.getElem_cons_succ]
        · exact ⟨⟨WRef.wf_mono (by omega) pre.hrwf0, WRef.wf_mono (by omega) hwfM⟩, ⟨pre.hrlp0, hlpM.2⟩⟩
        · exact ⟨⟨by simp [c1QRef, WRef.wf]; omega, WRef.wf_mono (by omega) hwfM⟩, ⟨rfl, hlpM.2⟩⟩
        · exact ⟨⟨by simp [WRef.wf]; omega, by simp [WRef.wf]; omega⟩, ⟨rfl, rfl⟩⟩
    exact ⟨fun j hj => (hboth j hj).1, fun j hj => (hboth j hj).2⟩
  have hgs_len : (c1Gs g hb).length = exactLeafPDagSize g := by
    have htotal : (c1Gs g hb).length = c1B0 g + 2 * g.blocks * g.blocks + 2 := by
      rw [hgs_len_G]
      have hsq : (g.blocks - 1) * (g.blocks - 2) + 3 * g.blocks = g.blocks * g.blocks + 2 := by
        have ha : g.blocks = (g.blocks - 2) + 2 := by omega
        have hb' : g.blocks - 1 = (g.blocks - 2) + 1 := by omega
        conv => rhs; rw [ha]
        rw [hb', Nat.add_mul, Nat.mul_add, Nat.add_mul]; omega
      have h2 : 2 * g.blocks * g.blocks = 2 * (g.blocks * g.blocks) := Nat.mul_assoc 2 g.blocks g.blocks
      omega
    rw [htotal, pre.hgs0_len]; unfold exactLeafPDagSize
    have hb1 : g.blocks ≠ 1 := by omega
    have hb2 : g.blocks ≠ 2 := by omega
    simp only [hb1, hb2, ite_false]
    by_cases hh0 : g.hLen = 0
    · simp only [hh0, ite_true, true_and]
      by_cases hbm : g.blocks < g.mLen
      · simp only [hbm, ite_true]; have := g.blocks_le_mLen; omega
      · simp only [hbm, ite_false]; omega
    · simp only [hh0, ite_false, false_and]; omega
  have hgs_from_3 : c1Gs g hb = c1Gs3 g hb ++ (sufM ++ c1CoreG g hb) := by
    unfold c1Gs; rw [show (c1PM g hb).1 = c1Gs3 g hb ++ sufM from hsufM, List.append_assoc]
  have hgs_from_2 : c1Gs g hb = c1Gs2 g hb ++ ((c1PairLoop g hb).1 ++ sufM ++ c1CoreG g hb) := by
    rw [hgs_from_3]; unfold c1Gs3; simp [List.append_assoc]
  have hgs_from_1 : c1Gs g hb = c1Gs1 g hb ++ ((c1VLoop g hb).1 ++ (c1PairLoop g hb).1 ++ sufM ++ c1CoreG g hb) := by
    rw [hgs_from_2]; unfold c1Gs2; simp [List.append_assoc]
  have hgs_from_0 : c1Gs g hb = c1Gs0 g ++ (c1Core1 g hb ++ (c1VLoop g hb).1 ++ (c1PairLoop g hb).1 ++ sufM ++ c1CoreG g hb) := by
    rw [hgs_from_1]; unfold c1Gs1; simp [List.append_assoc]
  refine {
    hbV_eq := hbV_eq
    hvLoop_len := hvLoop_len
    hvLoopR_len := hvLoopR_len
    hbP_eq := hbP_eq
    hpLoop_len := hpLoop_len
    hpLoopR_len := hpLoopR_len
    hgs3_len := hgs3_len
    hbG_eq := hbG_eq
    hgs_len := hgs_len
    hwf3 := hwf3.1
    hM_refs_ok := hM_refs_ok
    hwf := hwf.1
    hlp := hwf.2
    hout := by unfold c1OutRef WRef.wf; rw [hgs_len_G]; omega
    hsufM := ⟨sufM, hsufM, hlenM⟩
    hgs_from_0 := ⟨_, hgs_from_0⟩
    hgs_from_1 := ⟨_, hgs_from_1⟩
    hgs_from_2 := ⟨_, hgs_from_2⟩
    hgs_from_3 := ⟨_, hgs_from_3⟩
    hget_c1 := fun t ht hbd => by
      have hlt : c1B0 g + t < (c1Gs1 g hb).length := by change c1B0 g + t < c1BV g hb; omega
      have h1 : (c1Gs g hb)[c1B0 g + t]'hbd = (c1Gs1 g hb)[c1B0 g + t]'hlt := by
        have h' : (c1Gs1 g hb ++ ((c1VLoop g hb).1 ++ (c1PairLoop g hb).1 ++ sufM ++ c1CoreG g hb))[c1B0 g + t]'(by rw [← hgs_from_1]; exact hbd) =
            (c1Gs1 g hb)[c1B0 g + t]'hlt := List.getElem_append_left hlt
        simpa [hgs_from_1] using h'
      rw [h1]
      have h2 : (c1Gs1 g hb)[c1B0 g + t]'hlt = (c1Core1 g hb)[c1B0 g + t - (c1Gs0 g).length]'(by unfold c1B0 c1Core1; simp; omega) :=
        List.getElem_append_right (by unfold c1B0; omega)
      rw [h2]; congr 1; unfold c1B0; omega
    hget_v := fun q hq t ht hbd => by
      have hlt2 : c1BV g hb + 5 * q + t < (c1Gs2 g hb).length := by
        change c1BV g hb + 5 * q + t < c1BP g hb; rw [hbP_eq]; rw [pre.hidxGe2_len] at hq; omega
      have h1 : (c1Gs g hb)[c1BV g hb + 5 * q + t]'hbd = (c1Gs2 g hb)[c1BV g hb + 5 * q + t]'hlt2 := by
        have h' : (c1Gs2 g hb ++ ((c1PairLoop g hb).1 ++ sufM ++ c1CoreG g hb))[c1BV g hb + 5 * q + t]'(by rw [← hgs_from_2]; exact hbd) =
            (c1Gs2 g hb)[c1BV g hb + 5 * q + t]'hlt2 := List.getElem_append_left hlt2
        simpa [hgs_from_2] using h'
      rw [h1]
      have hsub : 5 * q + t < (c1VLoop g hb).1.length := by rw [hvLoop_len]; rw [pre.hidxGe2_len] at hq; omega
      have h2 : (c1Gs2 g hb)[c1BV g hb + 5 * q + t]'hlt2 = (c1VLoop g hb).1[c1BV g hb + 5 * q + t - (c1Gs1 g hb).length]'(by unfold c1BV; omega) :=
        List.getElem_append_right (by unfold c1BV; omega)
      rw [h2]
      have hidx : (c1VLoop g hb).1[c1BV g hb + 5 * q + t - (c1Gs1 g hb).length]'(by unfold c1BV; omega) = (c1VLoop g hb).1[5 * q + t]'hsub := by
        congr 1; unfold c1BV; omega
      rw [hidx]
      have h3 := hvSpec.2.2.2 q hq t ht
      simp only [List.length_nil, Nat.zero_add, Nat.add_zero] at h3
      change (c1VLoop g hb).1[5 * q + t]? = some _ at h3
      rw [List.getElem?_eq_getElem hsub] at h3; exact Option.some.inj h3
    hget_p := fun q hq hbd0 hbd1 => by
      have h2c := c1Pairs_length_twice g.blocks (by omega)
      have hsub0 : 2 * q < (c1PairLoop g hb).1.length := by rw [hpLoop_len]; omega
      have hsub1 : 2 * q + 1 < (c1PairLoop g hb).1.length := by rw [hpLoop_len]; omega
      have hlt0 : c1BP g hb + 2 * q < (c1Gs3 g hb).length := by rw [hgs3_len]; omega
      have hlt1 : c1BP g hb + 2 * q + 1 < (c1Gs3 g hb).length := by rw [hgs3_len]; omega
      have hsp := hpSpec.2.2.2 q hq
      simp only [List.length_nil, Nat.zero_add] at hsp
      constructor
      · have h1 : (c1Gs g hb)[c1BP g hb + 2 * q]'hbd0 = (c1Gs3 g hb)[c1BP g hb + 2 * q]'hlt0 := by
          have h' : (c1Gs3 g hb ++ (sufM ++ c1CoreG g hb))[c1BP g hb + 2 * q]'(by rw [← hgs_from_3]; exact hbd0) =
              (c1Gs3 g hb)[c1BP g hb + 2 * q]'hlt0 := List.getElem_append_left hlt0
          simpa [hgs_from_3] using h'
        rw [h1]
        have h2 : (c1Gs3 g hb)[c1BP g hb + 2 * q]'hlt0 = (c1PairLoop g hb).1[c1BP g hb + 2 * q - (c1Gs2 g hb).length]'(by unfold c1BP; omega) :=
          List.getElem_append_right (by unfold c1BP; omega)
        rw [h2]
        have hidx : (c1PairLoop g hb).1[c1BP g hb + 2 * q - (c1Gs2 g hb).length]'(by unfold c1BP; omega) = (c1PairLoop g hb).1[2 * q]'hsub0 := by
          congr 1; unfold c1BP; omega
        rw [hidx]; have h := hsp.1; change (c1PairLoop g hb).1[2 * q]? = some _ at h
        rw [List.getElem?_eq_getElem hsub0] at h; exact Option.some.inj h
      · have h1 : (c1Gs g hb)[c1BP g hb + 2 * q + 1]'hbd1 = (c1Gs3 g hb)[c1BP g hb + 2 * q + 1]'hlt1 := by
          have h' : (c1Gs3 g hb ++ (sufM ++ c1CoreG g hb))[c1BP g hb + 2 * q + 1]'(by rw [← hgs_from_3]; exact hbd1) =
              (c1Gs3 g hb)[c1BP g hb + 2 * q + 1]'hlt1 := List.getElem_append_left hlt1
          simpa [hgs_from_3] using h'
        rw [h1]
        have h2 : (c1Gs3 g hb)[c1BP g hb + 2 * q + 1]'hlt1 = (c1PairLoop g hb).1[c1BP g hb + 2 * q + 1 - (c1Gs2 g hb).length]'(by unfold c1BP; omega) :=
          List.getElem_append_right (by unfold c1BP; omega)
        rw [h2]
        have hidx : (c1PairLoop g hb).1[c1BP g hb + 2 * q + 1 - (c1Gs2 g hb).length]'(by unfold c1BP; omega) = (c1PairLoop g hb).1[2 * q + 1]'hsub1 := by
          congr 1; unfold c1BP; omega
        rw [hidx]; have h := hsp.2; change (c1PairLoop g hb).1[2 * q + 1]? = some _ at h
        rw [List.getElem?_eq_getElem hsub1] at h; exact Option.some.inj h
    hget_cG := fun t ht hbd => by
      have h2 : (c1Gs g hb)[c1BG g hb + t]'hbd = (c1CoreG g hb)[c1BG g hb + t - (c1PM g hb).1.length]'(by unfold c1BG c1CoreG; simp; omega) :=
        List.getElem_append_right (by unfold c1BG; omega)
      rw [h2]; congr 1; unfold c1BG; omega
    hvLoopR_eq := hvLoopR_eq
    hpLoopR_eq := hpLoopR_eq
  }

private structure C1EvalSpec {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (wf : C1WfSpec g hb) : Prop where
  hstep_gs : ∀ (x : Word k n) (idx : Nat) (hidx : idx < (c1Gs g hb).length),
    evalWList (embed x) (c1Gs g hb) idx =
      let gt := (c1Gs g hb)[idx]'hidx
      if gt.isJoin then Mk.join (evalWRef (embed x) (c1Gs g hb) gt.l) (evalWRef (embed x) (c1Gs g hb) gt.r)
      else Mk.meet (evalWRef (embed x) (c1Gs g hb) gt.l) (evalWRef (embed x) (c1Gs g hb) gt.r)
  hev_z : ∀ (x : Word k n) (i : Fin g.blocks), 1 ≤ i.val →
    evalWRef (embed x) (c1Gs g hb) (c1ZRef g i) = blockVal g x (c1Perm g i)
  hev_n : ∀ (x : Word k n) (i : Fin g.blocks), 1 ≤ i.val →
    evalWRef (embed x) (c1Gs g hb) (c1NRef g i) = Mk.invP (blockVal g x (c1Perm g i))
  hev_n0 : ∀ x : Word k n, evalWRef (embed x) (c1Gs g hb) (c1N0Ref g) = Mk.invP (blockVal g x (c1R0 g))
  hev_L : ∀ x : Word k n, evalWRef (embed x) (c1Gs g hb) (c1LRef g) = c1ValL g x
  hev_R : ∀ x : Word k n, evalWRef (embed x) (c1Gs g hb) (c1RRef g) = c1ValR g x
  hev_c1 : ∀ x : Word k n,
    evalWList (embed x) (c1Gs g hb) (c1B0 g + 0) = Mk.join (embed x (g.repCoord (c1R0 g))) (blockVal g x (c1Perm g ⟨g.blocks - 1, by omega⟩)) ∧
    evalWList (embed x) (c1Gs g hb) (c1B0 g + 1) = Mk.join (embed x (g.repCoord (c1R0 g))) (Mk.invP (blockVal g x (c1Perm g ⟨g.blocks - 1, by omega⟩))) ∧
    evalWList (embed x) (c1Gs g hb) (c1B0 g + 2) = Mk.meet (Mk.invP (blockVal g x (c1R0 g))) (Mk.join (embed x (g.repCoord (c1R0 g))) (blockVal g x (c1Perm g ⟨g.blocks - 1, by omega⟩))) ∧
    evalWList (embed x) (c1Gs g hb) (c1B0 g + 3) = c1QSem g hb x ∧
    evalWList (embed x) (c1Gs g hb) (c1B0 g + 4) = c1USem g hb x ∧
    evalWList (embed x) (c1Gs g hb) (c1B0 g + 5) = c1V1Sem g hb x ∧
    evalWList (embed x) (c1Gs g hb) (c1B0 g + 6) = c1FSem g hb x ⟨1, by omega⟩
  hev_v : ∀ (x : Word k n) (q : Nat) (hq : q < (c1IdxGe2 g.blocks).length),
    let i := (c1IdxGe2 g.blocks)[q]'hq
    let prev : Fin g.blocks := ⟨i.val - 1, by omega⟩
    evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 0) = Mk.join (Mk.invP (blockVal g x (c1R0 g))) (blockVal g x (c1Perm g prev)) ∧
    evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 1) = Mk.join (Mk.invP (blockVal g x (c1R0 g))) (if i.val = 2 then c1V1Sem g hb x else Mk.invP (blockVal g x (c1Perm g prev))) ∧
    evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 2) = Mk.meet (Mk.invP (blockVal g x (c1Perm g i))) (evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 0)) ∧
    evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 3) = c1VSem g hb x i ∧
    evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 4) = c1FSem g hb x i
  hev_p : ∀ (x : Word k n) (q : Nat) (hq : q < (c1Pairs g.blocks).length),
    evalWList (embed x) (c1Gs g hb) (c1BP g hb + 2 * q) = c1PairPosSem g x ((c1Pairs g.blocks)[q]'hq) ∧
    evalWList (embed x) (c1Gs g hb) (c1BP g hb + 2 * q + 1) = c1PairNegSem g hb x ((c1Pairs g.blocks)[q]'hq)
  hev_M : ∀ x : Word k n, evalWRef (embed x) (c1Gs g hb) (c1MRef g hb) = c1MSem g hb x
  hev_out : ∀ x : Word k n, evalDag (embed x) (compileDag (c1Gs g hb) wf.hwf (c1OutRef g hb) wf.hout) = c1GSem g hb x
  hexact : IsExactGuardDag g (compileDag (c1Gs g hb) wf.hwf (c1OutRef g hb) wf.hout)

private theorem c1_eval_spec {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (pre : C1PreSpec g) (wf : C1WfSpec g hb) : C1EvalSpec g hb wf := by
  let p1 : Fin g.blocks := ⟨1, by omega⟩
  let ps : Fin g.blocks := ⟨g.blocks - 1, by omega⟩
  obtain ⟨suf0, hsuf0⟩ := wf.hgs_from_0
  obtain ⟨suf2, hsuf2⟩ := wf.hgs_from_2
  obtain ⟨suf3, hsuf3⟩ := wf.hgs_from_3
  have hlen_ge_G : c1BG g hb + 3 ≤ (c1Gs g hb).length := by unfold c1Gs c1CoreG c1BG; rw [List.length_append]; simp
  have hlen_ge_3 : (c1Gs3 g hb).length ≤ (c1Gs g hb).length := by rw [hsuf3, List.length_append]; omega
  have hlen_ge_2 : c1BP g hb ≤ (c1Gs g hb).length := by rw [hsuf2, List.length_append]; change c1BP g hb ≤ c1BP g hb + _; omega
  have hstep_gs : ∀ (x : Word k n) (idx : Nat) (hidx : idx < (c1Gs g hb).length),
      evalWList (embed x) (c1Gs g hb) idx =
        let gt := (c1Gs g hb)[idx]'hidx
        if gt.isJoin then Mk.join (evalWRef (embed x) (c1Gs g hb) gt.l) (evalWRef (embed x) (c1Gs g hb) gt.r)
        else Mk.meet (evalWRef (embed x) (c1Gs g hb) gt.l) (evalWRef (embed x) (c1Gs g hb) gt.r) := fun x idx hidx => by
    have h1 := eval_compileDag_gate (embed x) (c1Gs g hb) wf.hwf (c1OutRef g hb) wf.hout idx hidx
    rw [← h1, evalDagGate_eq (embed x) (compileDag (c1Gs g hb) wf.hwf (c1OutRef g hb) wf.hout) ⟨idx, hidx⟩]
    have href : ∀ (r : WRef n) (hr : r.wf idx),
        evalDagRef (embed x) (compileDag (c1Gs g hb) wf.hwf (c1OutRef g hb) wf.hout) (Nat.le_of_lt hidx) (r.toDagRef hr) =
        evalWRef (embed x) (c1Gs g hb) r := by
      intro r hr; rcases r with ⟨v | m, f⟩
      · rfl
      · simp only [WRef.toDagRef, evalDagRef, evalWRef]
        rw [eval_compileDag_gate (embed x) (c1Gs g hb) wf.hwf (c1OutRef g hb) wf.hout m (Nat.lt_trans hr hidx)]
    change (if ((c1Gs g hb)[idx]'hidx).isJoin then
              Mk.join (evalDagRef (embed x) _ (Nat.le_of_lt hidx) (((c1Gs g hb)[idx]'hidx).l.toDagRef (wf.hwf idx hidx).1))
                      (evalDagRef (embed x) _ (Nat.le_of_lt hidx) (((c1Gs g hb)[idx]'hidx).r.toDagRef (wf.hwf idx hidx).2))
            else
              Mk.meet (evalDagRef (embed x) _ (Nat.le_of_lt hidx) (((c1Gs g hb)[idx]'hidx).l.toDagRef (wf.hwf idx hidx).1))
                      (evalDagRef (embed x) _ (Nat.le_of_lt hidx) (((c1Gs g hb)[idx]'hidx).r.toDagRef (wf.hwf idx hidx).2))) = _
    rw [href _ (wf.hwf idx hidx).1, href _ (wf.hwf idx hidx).2]
  have hev_z : ∀ (x : Word k n) (i : Fin g.blocks), 1 ≤ i.val →
      evalWRef (embed x) (c1Gs g hb) (c1ZRef g i) = blockVal g x (c1Perm g i) := fun x i hi => by
    rw [hsuf0, evalWRef_append_left _ (c1Gs0 g) suf0 (pre.hzRef_wf i hi).1, pre.hzRef_eval x i hi]
  have hev_n : ∀ (x : Word k n) (i : Fin g.blocks), 1 ≤ i.val →
      evalWRef (embed x) (c1Gs g hb) (c1NRef g i) = Mk.invP (blockVal g x (c1Perm g i)) := fun x i hi => by
    rw [hsuf0, evalWRef_append_left _ (c1Gs0 g) suf0 (pre.hnRef_wf i hi).1, pre.hnRef_eval x i hi]
  have hev_n0 : ∀ x : Word k n, evalWRef (embed x) (c1Gs g hb) (c1N0Ref g) = Mk.invP (blockVal g x (c1R0 g)) := fun x => by
    rw [hsuf0, evalWRef_append_left _ (c1Gs0 g) suf0 pre.hn0wf0, pre.hn0Ref_eval x]
  have hev_L : ∀ x : Word k n, evalWRef (embed x) (c1Gs g hb) (c1LRef g) = c1ValL g x := fun x => by
    rw [hsuf0, evalWRef_append_left _ (c1Gs0 g) suf0 pre.hlwf0, (pre.hevLR x).1]
  have hev_R : ∀ x : Word k n, evalWRef (embed x) (c1Gs g hb) (c1RRef g) = c1ValR g x := fun x => by
    rw [hsuf0, evalWRef_append_left _ (c1Gs0 g) suf0 pre.hrwf0, (pre.hevLR x).2]
  have hev_c1 : ∀ x : Word k n,
      evalWList (embed x) (c1Gs g hb) (c1B0 g + 0) = Mk.join (embed x (g.repCoord (c1R0 g))) (blockVal g x (c1Perm g ps)) ∧
      evalWList (embed x) (c1Gs g hb) (c1B0 g + 1) = Mk.join (embed x (g.repCoord (c1R0 g))) (Mk.invP (blockVal g x (c1Perm g ps))) ∧
      evalWList (embed x) (c1Gs g hb) (c1B0 g + 2) = Mk.meet (Mk.invP (blockVal g x (c1R0 g))) (Mk.join (embed x (g.repCoord (c1R0 g))) (blockVal g x (c1Perm g ps))) ∧
      evalWList (embed x) (c1Gs g hb) (c1B0 g + 3) = c1QSem g hb x ∧
      evalWList (embed x) (c1Gs g hb) (c1B0 g + 4) = c1USem g hb x ∧
      evalWList (embed x) (c1Gs g hb) (c1B0 g + 5) = c1V1Sem g hb x ∧
      evalWList (embed x) (c1Gs g hb) (c1B0 g + 6) = c1FSem g hb x p1 := fun x => by
    have hbd : ∀ t < 7, c1B0 g + t < (c1Gs g hb).length := fun t ht => by
      have := wf.hbV_eq; have := wf.hbP_eq; omega
    have g0 : evalWList (embed x) (c1Gs g hb) (c1B0 g + 0) = Mk.join (embed x (g.repCoord (c1R0 g))) (blockVal g x (c1Perm g ps)) := by
      rw [hstep_gs x (c1B0 g + 0) (hbd 0 (by omega)), wf.hget_c1 0 (by omega) _]
      dsimp only [c1Core1, List.getElem_cons_zero, ite_true]
      rw [hev_z x ps (by dsimp [ps]; omega)]; rfl
    have g1 : evalWList (embed x) (c1Gs g hb) (c1B0 g + 1) = Mk.join (embed x (g.repCoord (c1R0 g))) (Mk.invP (blockVal g x (c1Perm g ps))) := by
      rw [hstep_gs x (c1B0 g + 1) (hbd 1 (by omega)), wf.hget_c1 1 (by omega) _]
      dsimp only [c1Core1, List.getElem_cons_succ, List.getElem_cons_zero, ite_true]
      rw [hev_n x ps (by dsimp [ps]; omega)]; rfl
    have g2 : evalWList (embed x) (c1Gs g hb) (c1B0 g + 2) = Mk.meet (Mk.invP (blockVal g x (c1R0 g))) (Mk.join (embed x (g.repCoord (c1R0 g))) (blockVal g x (c1Perm g ps))) := by
      rw [hstep_gs x (c1B0 g + 2) (hbd 2 (by omega)), wf.hget_c1 2 (by omega) _]
      simp only [c1Core1, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
      rw [hev_n0 x]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, g0]
    have g3 : evalWList (embed x) (c1Gs g hb) (c1B0 g + 3) = c1QSem g hb x := by
      rw [hstep_gs x (c1B0 g + 3) (hbd 3 (by omega)), wf.hget_c1 3 (by omega) _]
      simp only [c1Core1, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool, g2, g1]; rfl
    have g4 : evalWList (embed x) (c1Gs g hb) (c1B0 g + 4) = c1USem g hb x := by
      rw [hstep_gs x (c1B0 g + 4) (hbd 4 (by omega)), wf.hget_c1 4 (by omega) _]
      simp only [c1Core1, List.getElem_cons_succ, List.getElem_cons_zero, ite_true]
      rw [hev_L x]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, g3]; rfl
    have g5 : evalWList (embed x) (c1Gs g hb) (c1B0 g + 5) = c1V1Sem g hb x := by
      rw [hstep_gs x (c1B0 g + 5) (hbd 5 (by omega)), wf.hget_c1 5 (by omega) _]
      simp only [c1Core1, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
      rw [hev_n x p1 (by simp [p1])]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, g4]; rfl
    have g6 : evalWList (embed x) (c1Gs g hb) (c1B0 g + 6) = c1FSem g hb x p1 := by
      rw [hstep_gs x (c1B0 g + 6) (hbd 6 (by omega)), wf.hget_c1 6 (by omega) _]
      simp only [c1Core1, List.getElem_cons_succ, List.getElem_cons_zero, ite_true]
      rw [hev_z x p1 (by simp [p1])]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, g5]
      unfold c1FSem c1VSem; simp [p1]
    exact ⟨g0, g1, g2, g3, g4, g5, g6⟩
  have hev_v : ∀ (x : Word k n) (q : Nat) (hq : q < (c1IdxGe2 g.blocks).length),
      let i := (c1IdxGe2 g.blocks)[q]'hq
      let prev : Fin g.blocks := ⟨i.val - 1, by omega⟩
      evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 0) = Mk.join (Mk.invP (blockVal g x (c1R0 g))) (blockVal g x (c1Perm g prev)) ∧
      evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 1) = Mk.join (Mk.invP (blockVal g x (c1R0 g))) (if i.val = 2 then c1V1Sem g hb x else Mk.invP (blockVal g x (c1Perm g prev))) ∧
      evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 2) = Mk.meet (Mk.invP (blockVal g x (c1Perm g i))) (evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 0)) ∧
      evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 3) = c1VSem g hb x i ∧
      evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 4) = c1FSem g hb x i := fun x q hq => by
    have hi_eq := pre.hidxGe2_get q hq
    have hi_val : ((c1IdxGe2 g.blocks)[q]'hq).val = q + 2 := congrArg Fin.val hi_eq
    have hi2 : 2 ≤ ((c1IdxGe2 g.blocks)[q]'hq).val := by omega
    have hprev1 : 1 ≤ (⟨((c1IdxGe2 g.blocks)[q]'hq).val - 1, by omega⟩ : Fin g.blocks).val := by dsimp only; omega
    have hbd : ∀ t < 5, c1BV g hb + 5 * q + t < (c1Gs g hb).length := fun t ht => by
      have := wf.hbP_eq; rw [pre.hidxGe2_len] at hq; omega
    have g0 : evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 0) = Mk.join (Mk.invP (blockVal g x (c1R0 g))) (blockVal g x (c1Perm g ⟨((c1IdxGe2 g.blocks)[q]'hq).val - 1, by omega⟩)) := by
      rw [hstep_gs x _ (hbd 0 (by omega)), wf.hget_v q hq 0 (by omega) _]
      simp only [c1BuildV, List.getElem_cons_zero, ite_true]
      rw [hev_n0 x, hev_z x _ hprev1]
    have g1 : evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 1) =
        Mk.join (Mk.invP (blockVal g x (c1R0 g))) (if ((c1IdxGe2 g.blocks)[q]'hq).val = 2 then c1V1Sem g hb x else Mk.invP (blockVal g x (c1Perm g ⟨((c1IdxGe2 g.blocks)[q]'hq).val - 1, by omega⟩))) := by
      rw [hstep_gs x _ (hbd 1 (by omega)), wf.hget_v q hq 1 (by omega) _]
      simp only [c1BuildV, List.getElem_cons_succ, List.getElem_cons_zero, ite_true]
      rw [hev_n0 x]
      by_cases h2 : ((c1IdxGe2 g.blocks)[q]'hq).val = 2
      · simp only [h2, ite_true, c1V1Ref, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (hev_c1 x).2.2.2.2.2.1]
      · simp only [h2, ite_false]; rw [hev_n x _ hprev1]
    have g2 : evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 2) = Mk.meet (Mk.invP (blockVal g x (c1Perm g ((c1IdxGe2 g.blocks)[q]'hq)))) (evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 0)) := by
      rw [hstep_gs x _ (hbd 2 (by omega)), wf.hget_v q hq 2 (by omega) _]
      simp only [c1BuildV, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
      rw [hev_n x _ (by omega)]; rfl
    have g3 : evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 3) = c1VSem g hb x ((c1IdxGe2 g.blocks)[q]'hq) := by
      rw [hstep_gs x _ (hbd 3 (by omega)), wf.hget_v q hq 3 (by omega) _]
      simp only [c1BuildV, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool, g2, g0, g1]
      unfold c1VSem; simp only [show ((c1IdxGe2 g.blocks)[q]'hq).val ≠ 1 by omega, hi2, ite_false, dite_true]; rfl
    have g4 : evalWList (embed x) (c1Gs g hb) (c1BV g hb + 5 * q + 4) = c1FSem g hb x ((c1IdxGe2 g.blocks)[q]'hq) := by
      rw [hstep_gs x _ (hbd 4 (by omega)), wf.hget_v q hq 4 (by omega) _]
      simp only [c1BuildV, List.getElem_cons_succ, List.getElem_cons_zero, ite_true]
      rw [hev_z x _ (by omega)]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, g3]; rfl
    exact ⟨g0, g1, g2, g3, g4⟩
  have hev_p : ∀ (x : Word k n) (q : Nat) (hq : q < (c1Pairs g.blocks).length),
      evalWList (embed x) (c1Gs g hb) (c1BP g hb + 2 * q) = c1PairPosSem g x ((c1Pairs g.blocks)[q]'hq) ∧
      evalWList (embed x) (c1Gs g hb) (c1BP g hb + 2 * q + 1) = c1PairNegSem g hb x ((c1Pairs g.blocks)[q]'hq) := fun x q hq => by
    have h2c := c1Pairs_length_twice g.blocks (by omega)
    have hpm := (mem_c1Pairs_iff ((c1Pairs g.blocks)[q]'hq).1 ((c1Pairs g.blocks)[q]'hq).2).mp (List.getElem_mem _)
    have h1a : 1 ≤ ((c1Pairs g.blocks)[q]'hq).1.val := hpm.1
    have h1b : 1 ≤ ((c1Pairs g.blocks)[q]'hq).2.val := by have := hpm.2; omega
    have hbd0 : c1BP g hb + 2 * q < (c1Gs g hb).length := by have := wf.hgs3_len; omega
    have hbd1 : c1BP g hb + 2 * q + 1 < (c1Gs g hb).length := by have := wf.hgs3_len; omega
    have ⟨hg0, hg1⟩ := wf.hget_p q hq hbd0 hbd1
    constructor
    · rw [hstep_gs x _ hbd0, hg0]; simp only [ite_true]; rw [hev_n x _ h1b, hev_z x _ h1a]; rfl
    · rw [hstep_gs x _ hbd1, hg1]; unfold c1PairNegSem
      by_cases h12 : ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2
      · simp only [h12, and_self, ite_true, c1V2Ref, c1V1Ref, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (hev_c1 x).2.2.2.2.2.1]
        have hq0 : 0 < (c1IdxGe2 g.blocks).length := by rw [pre.hidxGe2_len]; omega
        have hv2 := (hev_v x 0 hq0).2.2.2.1
        rw [Nat.mul_zero, Nat.add_zero] at hv2; rw [hv2]
        congr 2; exact Fin.ext (by rw [pre.hidxGe2_get 0 hq0]; exact h12.2.symm)
      · simp only [h12, ite_false, ite_true]; rw [hev_n x _ h1b, hev_n x _ h1a]
  obtain ⟨⟨_, _, _⟩, _, hpM_rwf, _, hpM_ev⟩ := pushMeetW_spec ((c1VLoop g hb).2 ++ (c1PairLoop g hb).2) (c1Gs3 g hb) (c1F1Ref g) wf.hwf3
    (by simp [c1F1Ref, WRef.wf]; have := wf.hgs3_len; have := wf.hbP_eq; have := wf.hbV_eq; omega) (fun wr h => (wf.hM_refs_ok wr h).1)
  have hev_M : ∀ x : Word k n, evalWRef (embed x) (c1Gs g hb) (c1MRef g hb) = c1MSem g hb x := fun x => by
    unfold c1MRef c1Gs
    have hwfM : (c1PM g hb).2.wf (c1PM g hb).1.length := hpM_rwf
    rw [evalWRef_append_left _ (c1PM g hb).1 (c1CoreG g hb) hwfM]
    unfold c1PM; rw [hpM_ev k (embed x)]
    have hf1 : evalWRef (embed x) (c1Gs3 g hb) (c1F1Ref g) = c1FSem g hb x p1 := by
      have hwf_f1 : (c1F1Ref g).wf (c1Gs3 g hb).length := by
        unfold c1F1Ref WRef.wf; have := wf.hgs3_len; have := wf.hbP_eq; have := wf.hbV_eq; omega
      have h1 := evalWRef_append_left (embed x) (c1Gs3 g hb) suf3 hwf_f1
      rw [← hsuf3] at h1; rw [← h1]; exact (hev_c1 x).2.2.2.2.2.2
    have hmapV : (c1VLoop g hb).2.map (evalWRef (embed x) (c1Gs3 g hb)) = (c1IdxGe2 g.blocks).map (c1FSem g hb x) := by
      rw [wf.hvLoopR_eq, List.map_map]
      refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_finRange, Function.comp]
      have hlt : j < (c1IdxGe2 g.blocks).length := by simp at h2; exact h2
      have hwfj : WRef.wf (c1Gs3 g hb).length ((.inr (c1BV g hb + 5 * j + 4), false) : WRef n) := by
        simp only [WRef.wf]; have := wf.hgs3_len; have := wf.hbP_eq; rw [pre.hidxGe2_len] at hlt; omega
      have h1' := evalWRef_append_left (embed x) (c1Gs3 g hb) suf3 hwfj
      rw [← hsuf3] at h1'
      change evalWRef (embed x) (c1Gs3 g hb) (.inr (c1BV g hb + 5 * j + 4), false) = _
      rw [← h1']; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      exact (hev_v x j hlt).2.2.2.2
    have hmapP : (c1PairLoop g hb).2.map (evalWRef (embed x) (c1Gs3 g hb)) =
        (c1Pairs g.blocks).flatMap (fun p => [c1PairPosSem g x p, c1PairNegSem g hb x p]) := by
      rw [wf.hpLoopR_eq, List.map_flatMap]
      have haux : ∀ (ls : List (Fin (c1Pairs g.blocks).length)),
          ls.flatMap (fun j => [evalWRef (embed x) (c1Gs3 g hb) (.inr (c1BP g hb + 2 * j.val), false),
                                evalWRef (embed x) (c1Gs3 g hb) (.inr (c1BP g hb + 2 * j.val + 1), false)]) =
          ls.flatMap (fun j => [c1PairPosSem g x ((c1Pairs g.blocks)[j.val]'j.isLt),
                                c1PairNegSem g hb x ((c1Pairs g.blocks)[j.val]'j.isLt)]) := fun ls => by
        induction ls with
        | nil => rfl
        | cons j tl ih =>
            simp only [List.flatMap_cons, ih]
            have h2c := c1Pairs_length_twice g.blocks (by omega)
            have h0 := evalWRef_append_left (embed x) (c1Gs3 g hb) suf3 (r := (.inr (c1BP g hb + 2 * j.val), false))
              (by simp [WRef.wf]; have := wf.hgs3_len; have := j.isLt; omega)
            have h1 := evalWRef_append_left (embed x) (c1Gs3 g hb) suf3 (r := (.inr (c1BP g hb + 2 * j.val + 1), false))
              (by simp [WRef.wf]; have := wf.hgs3_len; have := j.isLt; omega)
            rw [← hsuf3] at h0 h1; rw [← h0, ← h1]
            simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
            rw [(hev_p x j.val j.isLt).1, (hev_p x j.val j.isLt).2]
      have hgen : ∀ (l : List (Fin g.blocks × Fin g.blocks)) (f : Fin g.blocks × Fin g.blocks → List (Mk k)),
          (List.finRange l.length).flatMap (fun j => f (l[j.val]'j.isLt)) = l.flatMap f := fun l f => by
        induction l with
        | nil => rfl
        | cons a tl ih =>
            simp only [List.length_cons, List.finRange_succ, List.flatMap_cons, List.flatMap_map, Fin.val_zero, List.getElem_cons_zero]
            exact congrArg (f a ++ ·) ih
      change (List.finRange (c1Pairs g.blocks).length).flatMap
        (fun j => [evalWRef (embed x) (c1Gs3 g hb) (.inr (c1BP g hb + 2 * j.val), false),
                   evalWRef (embed x) (c1Gs3 g hb) (.inr (c1BP g hb + 2 * j.val + 1), false)]) = _
      rw [haux, hgen (c1Pairs g.blocks) (fun p => [c1PairPosSem g x p, c1PairNegSem g hb x p])]
    unfold c1MSem; rw [hf1, List.map_append, hmapV, hmapP]; rfl
  have hev_out : ∀ x : Word k n, evalDag (embed x) (compileDag (c1Gs g hb) wf.hwf (c1OutRef g hb) wf.hout) = c1GSem g hb x := fun x => by
    rw [eval_compileDag (embed x) (c1Gs g hb) wf.hwf (c1OutRef g hb) wf.hout]
    dsimp only [c1OutRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
    have g0 : evalWList (embed x) (c1Gs g hb) (c1BG g hb + 0) = Mk.meet (c1ValR g x) (c1MSem g hb x) := by
      rw [hstep_gs x (c1BG g hb + 0) (by omega), wf.hget_cG 0 (by omega) _]
      simp only [c1CoreG, List.getElem_cons_zero, Bool.false_eq_true, ite_false]; rw [hev_R x, hev_M x]
    have g1 : evalWList (embed x) (c1Gs g hb) (c1BG g hb + 1) = Mk.meet (c1QSem g hb x) (c1MSem g hb x) := by
      rw [hstep_gs x (c1BG g hb + 1) (by omega), wf.hget_cG 1 (by omega) _]
      simp only [c1CoreG, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
      rw [hev_M x]; simp only [c1QRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (hev_c1 x).2.2.2.1]
    rw [hstep_gs x (c1BG g hb + 2) (by omega), wf.hget_cG 2 (by omega) _]
    simp only [c1CoreG, List.getElem_cons_succ, List.getElem_cons_zero, ite_true, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, g0, g1]; rfl
  exact {
    hstep_gs := hstep_gs
    hev_z := hev_z
    hev_n := hev_n
    hev_n0 := hev_n0
    hev_L := hev_L
    hev_R := hev_R
    hev_c1 := hev_c1
    hev_v := hev_v
    hev_p := hev_p
    hev_M := hev_M
    hev_out := hev_out
    hexact := c1Sem_is_exact_guard g hb _ hev_out
  }

private theorem c1_rep_vals {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) :
    (∀ r : Fin g.blocks, blockVal g g.rep r = .atom (g.blockOrbit r) false) ∧
    (∀ r : Fin g.blocks, embed g.rep (g.repCoord r) = .atom (g.blockOrbit r) false) ∧
    (∀ (i j : Fin g.blocks) (s1 s2 : Bool), i ≠ j →
      (Mk.atom (g.blockOrbit (c1Perm g i)) s1 : Mk k) ≠ .atom (g.blockOrbit (c1Perm g j)) s2) ∧
    (∀ r : Fin g.blocks, (Mk.atom (g.blockOrbit r) false : Mk k) ≠ .atom (g.blockOrbit r) true) ∧
    c1ValR g g.rep = .atom (g.blockOrbit (c1R0 g)) false ∧
    c1ValL g g.rep = (if g.hLen = 0 then .atom (g.blockOrbit (c1R0 g)) false else .neut) ∧
    c1QSem g hb g.rep = .atom (g.blockOrbit (c1R0 g)) true ∧
    c1USem g hb g.rep = .top ∧
    c1V1Sem g hb g.rep = .atom (g.blockOrbit (c1Perm g ⟨1, by omega⟩)) true ∧
    (∀ i : Fin g.blocks, 1 ≤ i.val → c1VSem g hb g.rep i = .atom (g.blockOrbit (c1Perm g i)) true) ∧
    (∀ i : Fin g.blocks, 1 ≤ i.val → c1FSem g hb g.rep i = .top) ∧
    c1MSem g hb g.rep = .top := by
  let p0 : Fin g.blocks := ⟨0, by omega⟩
  let p1 : Fin g.blocks := ⟨1, by omega⟩
  let ps : Fin g.blocks := ⟨g.blocks - 1, by omega⟩
  have hsc : SameCell g.rep g.rep := (word_matches_unique_cell g.rep g).mp (cellOfRepresentative g)
  have ⟨hB, hcls, _, _⟩ := (sameCell_iff_normVal g g.rep).mp hsc
  have hrep_u : ∀ r : Fin g.blocks, embed g.rep (g.repCoord r) = .atom (g.blockOrbit r) false := fun r => by
    simp [embed, g.repCoord_val r, embedAtom, Cell.blockOrbit]
  have hrep_bv : ∀ r : Fin g.blocks, blockVal g g.rep r = .atom (g.blockOrbit r) false := fun r => by
    unfold blockVal; cases hbl : g.blockList r with
    | nil => exact absurd hbl (g.blockList_ne_nil r)
    | cons j js =>
        rw [← hrep_u r]
        exact meetList_eq_const (embed g.rep (g.repCoord r)) (normVal g g.rep j) (js.map (normVal g g.rep))
          (hcls r j (by rw [hbl]; exact List.Mem.head _))
          (fun v hv => by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact hcls r u (by rw [hbl]; exact List.Mem.tail _ hu))
  have hatom_ne : ∀ (i j : Fin g.blocks) (s1 s2 : Bool), i ≠ j →
      (Mk.atom (g.blockOrbit (c1Perm g i)) s1 : Mk k) ≠ .atom (g.blockOrbit (c1Perm g j)) s2 := fun i j _ _ hne h => by
    injection h with ho _; exact hne (c1Perm_inj g (Fin.ext (by have := congrArg Fin.val ho; dsimp [Cell.blockOrbit] at this; exact this)))
  have hflip_ne : ∀ r : Fin g.blocks, (Mk.atom (g.blockOrbit r) false : Mk k) ≠ .atom (g.blockOrbit r) true := fun _ h => by
    injection h with _ hs; cases hs
  have hrep_R : c1ValR g g.rep = .atom (g.blockOrbit (c1R0 g)) false := by
    rw [c1ValR_consistent g g.rep (fun j hj => hcls _ j hj)]; unfold c1R0; rw [c1Perm_zero]; exact hrep_u _
  have hrep_L : c1ValL g g.rep = if g.hLen = 0 then .atom (g.blockOrbit (c1R0 g)) false else .neut := by
    by_cases hh : g.hLen = 0
    · simp only [hh, ite_true]; rw [c1ValL_consistent_h0 g g.rep hh (fun j hj => hcls _ j hj)]; unfold c1R0; rw [c1Perm_zero]; exact hrep_u _
    · simp only [hh, ite_false]; exact (c1ValL_h_ge1_cases g g.rep hh).1.mpr hB
  have hrep_Q : c1QSem g hb g.rep = .atom (g.blockOrbit (c1R0 g)) true := by
    unfold c1QSem; dsimp only; rw [hrep_u, hrep_bv, hrep_bv]; simp only [Mk.invP, Bool.not_false]
    have h0s : p0 ≠ ps := fun h => by have := congrArg Fin.val h; dsimp [p0, ps] at this; omega
    have hj1 : Mk.join (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g ps)) false) = (.top : Mk k) :=
      Mk.join_ne_atoms _ _ trivial trivial (hatom_ne p0 ps false false h0s)
    have hj2 : Mk.join (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g ps)) true) = (.top : Mk k) :=
      Mk.join_ne_atoms _ _ trivial trivial (hatom_ne p0 ps false true h0s)
    change Mk.meet (Mk.meet (.atom (g.blockOrbit (c1Perm g p0)) true) (Mk.join (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g ps)) false)))
      (Mk.join (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g ps)) true)) = _
    rw [hj1, hj2, Mk.meet_top_right, Mk.meet_top_right]; rfl
  have hrep_U : c1USem g hb g.rep = .top := by
    unfold c1USem; rw [hrep_L, hrep_Q]
    by_cases hh : g.hLen = 0
    · simp only [hh, ite_true]; exact Mk.join_ne_atoms _ _ trivial trivial (hflip_ne (c1R0 g))
    · simp only [hh, ite_false]; exact Mk.join_ne_atoms .neut _ trivial trivial (fun h => nomatch h)
  have hrep_V1 : c1V1Sem g hb g.rep = .atom (g.blockOrbit (c1Perm g p1)) true := by
    unfold c1V1Sem; rw [hrep_bv, hrep_U, Mk.meet_top_right]; rfl
  have hrep_V : ∀ i : Fin g.blocks, 1 ≤ i.val → c1VSem g hb g.rep i = .atom (g.blockOrbit (c1Perm g i)) true := fun i hi => by
    unfold c1VSem
    by_cases h1 : i.val = 1
    · simp only [h1, ite_true, hrep_V1]; congr 3; exact Fin.ext h1.symm
    · have h2 : 2 ≤ i.val := by omega
      simp only [h1, h2, ite_false, dite_true]
      let prev : Fin g.blocks := ⟨i.val - 1, by omega⟩
      have h0p : p0 ≠ prev := fun h => by have := congrArg Fin.val h; dsimp [p0, prev] at this; omega
      have hd : (if i.val = 2 then c1V1Sem g hb g.rep else Mk.invP (blockVal g g.rep (c1Perm g prev))) = .atom (g.blockOrbit (c1Perm g prev)) true := by
        split
        · rw [hrep_V1]; congr 3; exact Fin.ext (by dsimp [p1, prev]; omega)
        · rw [hrep_bv]; rfl
      rw [hd, hrep_bv, hrep_bv, hrep_bv]; simp only [Mk.invP, Bool.not_false]
      have hj1 : Mk.join (.atom (g.blockOrbit (c1Perm g p0)) true) (.atom (g.blockOrbit (c1Perm g prev)) false) = (.top : Mk k) :=
        Mk.join_ne_atoms _ _ trivial trivial (hatom_ne p0 prev true false h0p)
      have hj2 : Mk.join (.atom (g.blockOrbit (c1Perm g p0)) true) (.atom (g.blockOrbit (c1Perm g prev)) true) = (.top : Mk k) :=
        Mk.join_ne_atoms _ _ trivial trivial (hatom_ne p0 prev true true h0p)
      change Mk.meet (Mk.meet (.atom (g.blockOrbit (c1Perm g i)) true) (Mk.join (.atom (g.blockOrbit (c1Perm g p0)) true) (.atom (g.blockOrbit (c1Perm g prev)) false)))
        (Mk.join (.atom (g.blockOrbit (c1Perm g p0)) true) (.atom (g.blockOrbit (c1Perm g prev)) true)) = _
      rw [hj1, hj2, Mk.meet_top_right, Mk.meet_top_right]
  have hrep_F : ∀ i : Fin g.blocks, 1 ≤ i.val → c1FSem g hb g.rep i = .top := fun i hi => by
    unfold c1FSem; rw [hrep_bv, hrep_V i hi]; exact Mk.join_ne_atoms _ _ trivial trivial (hflip_ne (c1Perm g i))
  have hrep_M : c1MSem g hb g.rep = .top := by
    unfold c1MSem; rw [meetList_eq_top_iff]; refine ⟨hrep_F p1 (by simp [p1]), fun v hv => ?_⟩
    rcases List.mem_append.mp hv with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨i, hi, rfl⟩
      exact hrep_F i (by have := decide_eq_true_iff.mp (List.mem_filter.mp hi).2; omega)
    · rcases List.mem_flatMap.mp h2 with ⟨⟨a, c⟩, hac, hm⟩
      have ⟨ha1, hlt⟩ := (mem_c1Pairs_iff a c).mp hac
      have hne : c ≠ a := fun h => by have := congrArg Fin.val h; omega
      cases hm with
      | head => unfold c1PairPosSem; rw [hrep_bv, hrep_bv]; simp only [Mk.invP, Bool.not_false]; exact Mk.join_ne_atoms _ _ trivial trivial (hatom_ne c a true false hne)
      | tail _ hm' =>
          cases hm' with
          | head =>
              unfold c1PairNegSem; by_cases h12 : a.val = 1 ∧ c.val = 2
              · simp only [h12, and_self, ite_true]
                rw [hrep_V c (by omega), hrep_V1]
                have ha_eq : a = p1 := Fin.ext h12.1; subst ha_eq
                exact Mk.join_ne_atoms _ _ trivial trivial (hatom_ne c p1 true true hne)
              · simp only [h12, ite_false, hrep_bv]; simp only [Mk.invP, Bool.not_false]; exact Mk.join_ne_atoms _ _ trivial trivial (hatom_ne c a true true hne)
          | tail _ hnil => cases hnil
  exact ⟨hrep_bv, hrep_u, hatom_ne, hflip_ne, hrep_R, hrep_L, hrep_Q, hrep_U, hrep_V1, hrep_V, hrep_F, hrep_M⟩

private theorem c1_isTargetPruned {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (pre : C1PreSpec g) (wf : C1WfSpec g hb) (ev : C1EvalSpec g hb wf) :
    IsTargetPruned (embed g.rep) (compileDag (c1Gs g hb) wf.hwf (c1OutRef g hb) wf.hout) := by
  let p0 : Fin g.blocks := ⟨0, by omega⟩
  let p1 : Fin g.blocks := ⟨1, by omega⟩
  let ps : Fin g.blocks := ⟨g.blocks - 1, by omega⟩
  obtain ⟨hrep_bv, hrep_u, hatom_ne, hflip_ne, hrep_R, hrep_L, hrep_Q, hrep_U, hrep_V1, hrep_V, hrep_F, hrep_M⟩ :=
    c1_rep_vals g hb
  obtain ⟨suf0, hsuf0⟩ := wf.hgs_from_0
  obtain ⟨suf3, hsuf3⟩ := wf.hgs_from_3
  obtain ⟨sufM, hsufM, hlenM⟩ := wf.hsufM
  have hG_len : (c1Gs g hb).length = c1BG g hb + 3 := by unfold c1Gs c1CoreG c1BG; rw [List.length_append]; simp
  have hlen_c1 : c1B0 g + 7 ≤ (c1Gs3 g hb).length := by have := wf.hbV_eq; have := wf.hbP_eq; have := wf.hgs3_len; omega
  have hlen_3G : (c1Gs3 g hb).length ≤ c1BG g hb := by have := wf.hbG_eq; omega
  have hinfoM := pushMeetW_pruned_info (embed g.rep) .top ((c1VLoop g hb).2 ++ (c1PairLoop g hb).2) (c1Gs3 g hb) (c1F1Ref g) wf.hwf3
    (by simp [c1F1Ref, WRef.wf]; omega) (fun wr h => (wf.hM_refs_ok wr h).1)
    (by have h1 := evalWRef_append_left (embed g.rep) (c1Gs3 g hb) suf3 (r := c1F1Ref g) (by simp [c1F1Ref, WRef.wf]; omega)
        rw [← hsuf3] at h1; rw [← h1]; simp only [c1F1Ref, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
        rw [(ev.hev_c1 g.rep).2.2.2.2.2.2, hrep_F p1 (by simp [p1])])
    (fun wr hwr => by
      have h1 := evalWRef_append_left (embed g.rep) (c1Gs3 g hb) suf3 (wf.hM_refs_ok wr hwr).1
      rw [← hsuf3] at h1; rw [← h1]
      rcases List.mem_append.mp hwr with hm1 | hm2
      · rw [wf.hvLoopR_eq] at hm1; rcases List.mem_map.mp hm1 with ⟨j, _, rfl⟩
        simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
        have hjv := congrArg Fin.val (pre.hidxGe2_get j.val j.isLt); dsimp only at hjv
        rw [(ev.hev_v g.rep j.val j.isLt).2.2.2.2, hrep_F _ (by omega)]
      · rw [wf.hpLoopR_eq] at hm2; rcases List.mem_flatMap.mp hm2 with ⟨j, _, hm⟩
        have hpm := (mem_c1Pairs_iff ((c1Pairs g.blocks)[j.val]'j.isLt).1 ((c1Pairs g.blocks)[j.val]'j.isLt).2).mp (List.getElem_mem _)
        have hne : ((c1Pairs g.blocks)[j.val]'j.isLt).2 ≠ ((c1Pairs g.blocks)[j.val]'j.isLt).1 := fun h => by have := congrArg Fin.val h; have := hpm.2; omega
        cases hm with
        | head =>
            simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (ev.hev_p g.rep j.val j.isLt).1]
            unfold c1PairPosSem; rw [hrep_bv, hrep_bv]; simp only [Mk.invP, Bool.not_false]
            exact Mk.join_ne_atoms _ _ trivial trivial (hatom_ne _ _ true false hne)
        | tail _ hm' =>
            cases hm' with
            | head =>
                simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (ev.hev_p g.rep j.val j.isLt).2]
                unfold c1PairNegSem
                by_cases h12 : ((c1Pairs g.blocks)[j.val]'j.isLt).1.val = 1 ∧ ((c1Pairs g.blocks)[j.val]'j.isLt).2.val = 2
                · simp only [h12, and_self, ite_true]
                  rw [hrep_V _ (by have := hpm.1; have := hpm.2; omega), hrep_V1]
                  have ha_eq : ((c1Pairs g.blocks)[j.val]'j.isLt).1 = p1 := Fin.ext h12.1
                  rw [ha_eq] at hne; exact Mk.join_ne_atoms _ _ trivial trivial (hatom_ne _ p1 true true hne)
                · simp only [h12, ite_false, hrep_bv]; simp only [Mk.invP, Bool.not_false]
                  exact Mk.join_ne_atoms _ _ trivial trivial (hatom_ne _ _ true true hne)
            | tail _ hnil => cases hnil)
  have hlast_eq : (c1Gs g hb).length - 1 = c1BG g hb + 2 := by omega
  have hpr : IsTargetPruned (embed g.rep)
      (compileDag (c1Gs g hb) wf.hwf (.inr ((c1Gs g hb).length - 1), false) (by simp [WRef.wf]; omega)) := by
    apply isTargetPruned_compileDag (embed g.rep) (c1Gs g hb) wf.hwf (by omega)
    · have h := ev.hev_out g.rep; rw [eval_compileDag (embed g.rep) (c1Gs g hb) wf.hwf (c1OutRef g hb) wf.hout] at h
      simp only [c1OutRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false] at h
      rw [hlast_eq, h]; rw [← ev.hev_out g.rep, ev.hexact g.rep, cellOfRepresentative g]; simp
    · -- `no_bot`
      intro i hi
      by_cases h0 : i < c1B0 g
      · rw [hsuf0, evalWList_append_left _ (c1Gs0 g) suf0 i h0]; exact pre.hgs0_no_bot i h0
      · by_cases h1 : i < c1BV g hb
        · have hsub : i = c1B0 g + 0 ∨ i = c1B0 g + 1 ∨ i = c1B0 g + 2 ∨ i = c1B0 g + 3 ∨ i = c1B0 g + 4 ∨ i = c1B0 g + 5 ∨ i = c1B0 g + 6 := by have := wf.hbV_eq; omega
          have hc := ev.hev_c1 g.rep; have h0s : p0 ≠ ps := fun h => by have := congrArg Fin.val h; dsimp [p0, ps] at this; omega
          have hj00 : Mk.join (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g ps)) false) = (.top : Mk k) :=
            Mk.join_ne_atoms _ _ trivial trivial (hatom_ne p0 ps false false h0s)
          have hj01 : Mk.join (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g ps)) true) = (.top : Mk k) :=
            Mk.join_ne_atoms _ _ trivial trivial (hatom_ne p0 ps false true h0s)
          rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hc.1, hrep_u, hrep_bv]; change Mk.join (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g ps)) false) ≠ .bot; rw [hj00]; intro h; cases h
          · rw [hc.2.1, hrep_u, hrep_bv]; simp only [Mk.invP, Bool.not_false]; change Mk.join (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g ps)) true) ≠ .bot; rw [hj01]; intro h; cases h
          · rw [hc.2.2.1, hrep_u, hrep_bv, hrep_bv]; simp only [Mk.invP, Bool.not_false]; change Mk.meet _ (Mk.join (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g ps)) false)) ≠ .bot; rw [hj00, Mk.meet_top_right]; intro h; cases h
          · rw [hc.2.2.2.1, hrep_Q]; intro h; cases h
          · rw [hc.2.2.2.2.1, hrep_U]; intro h; cases h
          · rw [hc.2.2.2.2.2.1, hrep_V1]; intro h; cases h
          · rw [hc.2.2.2.2.2.2, hrep_F p1 (by simp [p1])]; intro h; cases h
        · by_cases h2 : i < c1BP g hb
          · let q := (i - c1BV g hb) / 5; let t := (i - c1BV g hb) % 5
            have hq : q < (c1IdxGe2 g.blocks).length := by have := wf.hbP_eq; rw [pre.hidxGe2_len]; omega
            have hi_eq : i = c1BV g hb + 5 * q + t := by dsimp [q, t]; omega
            have hv := ev.hev_v g.rep q hq
            have hi_val := congrArg Fin.val (pre.hidxGe2_get q hq); dsimp only at hi_val
            have hi2 : 2 ≤ ((c1IdxGe2 g.blocks)[q]'hq).val := by omega
            let prev : Fin g.blocks := ⟨((c1IdxGe2 g.blocks)[q]'hq).val - 1, by omega⟩
            have h0p : p0 ≠ prev := fun h => by have := congrArg Fin.val h; dsimp [p0, prev] at this; omega
            have hj1 : Mk.join (.atom (g.blockOrbit (c1Perm g p0)) true) (.atom (g.blockOrbit (c1Perm g prev)) false) = (.top : Mk k) :=
              Mk.join_ne_atoms _ _ trivial trivial (hatom_ne p0 prev true false h0p)
            have hj2 : Mk.join (.atom (g.blockOrbit (c1Perm g p0)) true) (.atom (g.blockOrbit (c1Perm g prev)) true) = (.top : Mk k) :=
              Mk.join_ne_atoms _ _ trivial trivial (hatom_ne p0 prev true true h0p)
            have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by dsimp [t]; omega
            rw [hi_eq]; rcases htc with h | h | h | h | h <;> rw [h]
            · rw [hv.1, hrep_bv, hrep_bv]; simp only [Mk.invP, Bool.not_false]
              change Mk.join (.atom (g.blockOrbit (c1Perm g p0)) true) (.atom (g.blockOrbit (c1Perm g prev)) false) ≠ .bot; rw [hj1]; intro hc; cases hc
            · rw [hv.2.1, hrep_bv]; simp only [Mk.invP, Bool.not_false]
              have hd : (if ((c1IdxGe2 g.blocks)[q]'hq).val = 2 then c1V1Sem g hb g.rep else Mk.invP (blockVal g g.rep (c1Perm g prev))) =
                  .atom (g.blockOrbit (c1Perm g prev)) true := by
                by_cases h2' : ((c1IdxGe2 g.blocks)[q]'hq).val = 2
                · simp only [h2', ite_true, hrep_V1]; congr 3; exact Fin.ext (by dsimp [p1, prev]; omega)
                · simp only [h2', ite_false, hrep_bv]; rfl
              change Mk.join (.atom (g.blockOrbit (c1Perm g p0)) true) (if ((c1IdxGe2 g.blocks)[q]'hq).val = 2 then c1V1Sem g hb g.rep else Mk.invP (blockVal g g.rep (c1Perm g prev))) ≠ .bot
              rw [hd, hj2]; intro hc; cases hc
            · rw [hv.2.2.1, hv.1, hrep_bv, hrep_bv, hrep_bv]; simp only [Mk.invP, Bool.not_false]
              change Mk.meet _ (Mk.join (.atom (g.blockOrbit (c1Perm g p0)) true) (.atom (g.blockOrbit (c1Perm g prev)) false)) ≠ .bot
              rw [hj1, Mk.meet_top_right]; intro hc; cases hc
            · rw [hv.2.2.2.1, hrep_V _ (by omega)]; intro hc; cases hc
            · rw [hv.2.2.2.2, hrep_F _ (by omega)]; intro hc; cases hc
          · by_cases h3 : i < (c1Gs3 g hb).length
            · let q := (i - c1BP g hb) / 2
              have hq : q < (c1Pairs g.blocks).length := by have := c1Pairs_length_twice g.blocks (by omega); have := wf.hgs3_len; omega
              have hpm := (mem_c1Pairs_iff ((c1Pairs g.blocks)[q]'hq).1 ((c1Pairs g.blocks)[q]'hq).2).mp (List.getElem_mem _)
              have hne : ((c1Pairs g.blocks)[q]'hq).2 ≠ ((c1Pairs g.blocks)[q]'hq).1 := fun h => by have := congrArg Fin.val h; have := hpm.2; omega
              by_cases hev : (i - c1BP g hb) % 2 = 0
              · rw [show i = c1BP g hb + 2 * q by dsimp [q]; omega, (ev.hev_p g.rep q hq).1]
                unfold c1PairPosSem; rw [hrep_bv, hrep_bv]; simp only [Mk.invP, Bool.not_false]
                rw [Mk.join_ne_atoms (.atom _ _) (.atom _ _) trivial trivial (hatom_ne _ _ true false hne)]; intro hc; cases hc
              · rw [show i = c1BP g hb + 2 * q + 1 by dsimp [q]; omega, (ev.hev_p g.rep q hq).2]
                unfold c1PairNegSem; by_cases h12 : ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2
                · simp only [h12, and_self, ite_true]
                  rw [hrep_V _ (by have := hpm.1; have := hpm.2; omega), hrep_V1]
                  have ha_eq : ((c1Pairs g.blocks)[q]'hq).1 = p1 := Fin.ext h12.1
                  rw [ha_eq] at hne
                  rw [Mk.join_ne_atoms (.atom _ _) (.atom _ _) trivial trivial (hatom_ne _ p1 true true hne)]; intro hc; cases hc
                · simp only [h12, ite_false, hrep_bv]; simp only [Mk.invP, Bool.not_false]
                  rw [Mk.join_ne_atoms (.atom _ _) (.atom _ _) trivial trivial (hatom_ne _ _ true true hne)]; intro hc; cases hc
            · by_cases h4 : i < c1BG g hb
              · unfold c1Gs; rw [evalWList_append_left _ (c1PM g hb).1 (c1CoreG g hb) i h4]
                have hnb := (hinfoM.1 i h4 (by omega)).2
                change evalWList (embed g.rep) (c1PM g hb).1 i = .top at hnb
                rw [hnb]; intro hc; cases hc
              · have hc : i = c1BG g hb + 0 ∨ i = c1BG g hb + 1 ∨ i = c1BG g hb + 2 := by omega
                rcases hc with rfl | rfl | rfl
                · rw [ev.hstep_gs g.rep _ hi, wf.hget_cG 0 (by omega) _]
                  simp only [c1CoreG, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
                  rw [ev.hev_R g.rep, ev.hev_M g.rep, hrep_R, hrep_M, Mk.meet_top_right]; intro h; cases h
                · rw [ev.hstep_gs g.rep _ hi, wf.hget_cG 1 (by omega) _]
                  simp only [c1CoreG, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
                  rw [ev.hev_M g.rep, hrep_M]; simp only [c1QRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (ev.hev_c1 g.rep).2.2.2.1, hrep_Q, Mk.meet_top_right]; intro h; cases h
                · have h := ev.hev_out g.rep; rw [eval_compileDag (embed g.rep) (c1Gs g hb) wf.hwf (c1OutRef g hb) wf.hout] at h
                  simp only [c1OutRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false] at h
                  rw [h, show c1GSem g hb g.rep = .top by rw [← ev.hev_out g.rep, ev.hexact g.rep, cellOfRepresentative g]; simp]; intro hc; cases hc
    · -- `join_atoms`
      intro i hi hji
      by_cases h0 : i < c1B0 g
      · have hget : (c1Gs g hb)[i]'hi = (c1Gs0 g)[i]'h0 := by
          have h' : (c1Gs0 g ++ suf0)[i]'(by rw [← hsuf0]; exact hi) = (c1Gs0 g)[i]'h0 := List.getElem_append_left h0
          simpa [hsuf0] using h'
        rw [hget, pre.hgs0_no_join i h0] at hji; cases hji
      · by_cases h1 : i < c1BV g hb
        · have hc : i = c1B0 g + 0 ∨ i = c1B0 g + 1 ∨ i = c1B0 g + 2 ∨ i = c1B0 g + 3 ∨ i = c1B0 g + 4 ∨ i = c1B0 g + 5 ∨ i = c1B0 g + 6 := by have := wf.hbV_eq; omega
          have h0s : p0 ≠ ps := fun h => by have := congrArg Fin.val h; dsimp [p0, ps] at this; omega
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [wf.hget_c1 0 (by omega) _]; dsimp only [c1Core1, List.getElem_cons_zero]
            rw [ev.hev_z g.rep ps (by dsimp [ps]; omega), hrep_bv]; dsimp only [c1U0Ref, evalWRef, Mk.invPBool]; rw [hrep_u]
            exact ⟨trivial, trivial, hatom_ne p0 ps false false h0s⟩
          · rw [wf.hget_c1 1 (by omega) _]; dsimp only [c1Core1, List.getElem_cons_succ, List.getElem_cons_zero]
            rw [ev.hev_n g.rep ps (by dsimp [ps]; omega), hrep_bv]; dsimp only [c1U0Ref, evalWRef, Mk.invPBool, Mk.invP]; rw [hrep_u]
            exact ⟨trivial, trivial, hatom_ne p0 ps false true h0s⟩
          · rw [wf.hget_c1 2 (by omega) _] at hji; cases hji
          · rw [wf.hget_c1 3 (by omega) _] at hji; cases hji
          · rw [wf.hget_c1 4 (by omega) _]; dsimp only [c1Core1, List.getElem_cons_succ, List.getElem_cons_zero]
            rw [ev.hev_L g.rep, hrep_L]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (ev.hev_c1 g.rep).2.2.2.1, hrep_Q]
            by_cases hh : g.hLen = 0
            · simp only [hh, ite_true]; exact ⟨trivial, trivial, hflip_ne (c1R0 g)⟩
            · simp only [hh, ite_false]; exact ⟨trivial, trivial, fun h => nomatch h⟩
          · rw [wf.hget_c1 5 (by omega) _] at hji; cases hji
          · rw [wf.hget_c1 6 (by omega) _]; dsimp only [c1Core1, List.getElem_cons_succ, List.getElem_cons_zero]
            rw [ev.hev_z g.rep p1 (by simp [p1]), hrep_bv]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (ev.hev_c1 g.rep).2.2.2.2.2.1, hrep_V1]
            exact ⟨trivial, trivial, hflip_ne (c1Perm g p1)⟩
        · by_cases h2 : i < c1BP g hb
          · let q := (i - c1BV g hb) / 5
            let t := (i - c1BV g hb) % 5
            have hq : q < (c1IdxGe2 g.blocks).length := by have := wf.hbP_eq; rw [pre.hidxGe2_len]; omega
            have hi_val := congrArg Fin.val (pre.hidxGe2_get q hq); dsimp only at hi_val
            have hi2 : 2 ≤ ((c1IdxGe2 g.blocks)[q]'hq).val := by omega
            have h0p : p0 ≠ (⟨((c1IdxGe2 g.blocks)[q]'hq).val - 1, by omega⟩ : Fin g.blocks) := fun h => by have := congrArg Fin.val h; dsimp [p0] at this; omega
            have hi_eq : i = c1BV g hb + 5 * q + t := by dsimp [q, t]; omega
            have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by dsimp [t]; omega
            have hget_t : ∀ t' (ht' : t' < 5), t = t' →
                (c1Gs g hb)[i]'hi = (c1BuildV g ((c1IdxGe2 g.blocks)[q]'hq) (c1BV g hb + 5 * q))[t']'ht' := fun t' ht' heq => by
              have h1' : (c1Gs g hb)[i]'hi = (c1Gs g hb)[c1BV g hb + 5 * q + t']'(by omega) := by congr 1; omega
              rw [h1', wf.hget_v q hq t' ht' _]
            rcases htc with h | h | h | h | h
            · rw [hget_t 0 (by omega) h]; dsimp only [c1BuildV, List.getElem_cons_zero]
              rw [ev.hev_n0 g.rep, ev.hev_z g.rep _ (by dsimp only; omega), hrep_bv, hrep_bv]; simp only [Mk.invP, Bool.not_false]
              exact ⟨trivial, trivial, hatom_ne p0 _ true false h0p⟩
            · rw [hget_t 1 (by omega) h]; dsimp only [c1BuildV, List.getElem_cons_succ, List.getElem_cons_zero]
              rw [ev.hev_n0 g.rep, hrep_bv]; simp only [Mk.invP, Bool.not_false]
              have hd : evalWRef (embed g.rep) (c1Gs g hb) (if ((c1IdxGe2 g.blocks)[q]'hq).val = 2 then c1V1Ref g else c1NRef g ⟨((c1IdxGe2 g.blocks)[q]'hq).val - 1, by omega⟩) =
                  .atom (g.blockOrbit (c1Perm g ⟨((c1IdxGe2 g.blocks)[q]'hq).val - 1, by omega⟩)) true := by
                by_cases h2' : ((c1IdxGe2 g.blocks)[q]'hq).val = 2
                · simp only [h2', ite_true, c1V1Ref, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (ev.hev_c1 g.rep).2.2.2.2.2.1, hrep_V1]
                · simp only [h2', ite_false]; rw [ev.hev_n g.rep _ (by dsimp only; omega), hrep_bv]; rfl
              rw [hd]; exact ⟨trivial, trivial, hatom_ne p0 _ true true h0p⟩
            · rw [hget_t 2 (by omega) h] at hji; cases hji
            · rw [hget_t 3 (by omega) h] at hji; cases hji
            · rw [hget_t 4 (by omega) h]; dsimp only [c1BuildV, List.getElem_cons_succ, List.getElem_cons_zero]
              rw [ev.hev_z g.rep _ (by omega), hrep_bv]
              simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (ev.hev_v g.rep q hq).2.2.2.1, hrep_V ((c1IdxGe2 g.blocks)[q]'hq) (by omega)]
              exact ⟨trivial, trivial, hflip_ne _⟩
          · by_cases h3 : i < (c1Gs3 g hb).length
            · let q := (i - c1BP g hb) / 2
              have hq : q < (c1Pairs g.blocks).length := by have := c1Pairs_length_twice g.blocks (by omega); have := wf.hgs3_len; omega
              have hpm := (mem_c1Pairs_iff ((c1Pairs g.blocks)[q]'hq).1 ((c1Pairs g.blocks)[q]'hq).2).mp (List.getElem_mem _)
              have hne : ((c1Pairs g.blocks)[q]'hq).2 ≠ ((c1Pairs g.blocks)[q]'hq).1 := fun h => by have := congrArg Fin.val h; have := hpm.2; omega
              by_cases hev : (i - c1BP g hb) % 2 = 0
              · have hget_i : (c1Gs g hb)[i]'hi = (c1Gs g hb)[c1BP g hb + 2 * q]'(by dsimp [q]; omega) := by congr 1; dsimp [q]; omega
                rw [hget_i, (wf.hget_p q hq (by dsimp [q]; omega) (by have := wf.hgs3_len; have := c1Pairs_length_twice g.blocks (by omega); omega)).1]
                dsimp only; rw [ev.hev_n g.rep _ (by have := hpm.1; have := hpm.2; omega), ev.hev_z g.rep _ hpm.1, hrep_bv, hrep_bv]; simp only [Mk.invP, Bool.not_false]
                exact ⟨trivial, trivial, hatom_ne _ _ true false hne⟩
              · have hget_i : (c1Gs g hb)[i]'hi = (c1Gs g hb)[c1BP g hb + 2 * q + 1]'(by dsimp [q]; omega) := by congr 1; dsimp [q]; omega
                rw [hget_i, (wf.hget_p q hq (by dsimp [q]; omega) (by dsimp [q]; omega)).2]
                by_cases h12 : ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2
                · simp only [h12, and_self, ite_true, c1V2Ref, c1V1Ref, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (ev.hev_c1 g.rep).2.2.2.2.2.1, hrep_V1]
                  have hq0 : 0 < (c1IdxGe2 g.blocks).length := by rw [pre.hidxGe2_len]; omega
                  have hv2 := (ev.hev_v g.rep 0 hq0).2.2.2.1; rw [Nat.mul_zero, Nat.add_zero] at hv2
                  rw [hv2, hrep_V _ (by rw [pre.hidxGe2_get 0 hq0]; dsimp only; omega)]
                  have h1' : ((c1Pairs g.blocks)[q]'hq).1 = p1 := Fin.ext h12.1
                  have h2' : (c1IdxGe2 g.blocks)[0]'hq0 = ((c1Pairs g.blocks)[q]'hq).2 := Fin.ext (by rw [pre.hidxGe2_get 0 hq0]; exact h12.2.symm)
                  rw [h1'] at hne; rw [h2']; exact ⟨trivial, trivial, hatom_ne _ p1 true true hne⟩
                · simp only [h12, ite_false]
                  rw [ev.hev_n g.rep _ (by have := hpm.1; have := hpm.2; omega), ev.hev_n g.rep _ hpm.1, hrep_bv, hrep_bv]; simp only [Mk.invP, Bool.not_false]
                  exact ⟨trivial, trivial, hatom_ne _ _ true true hne⟩
            · by_cases h4 : i < c1BG g hb
              · have hget : (c1Gs g hb)[i]'hi = (c1PM g hb).1[i]'h4 := List.getElem_append_left h4
                have hnj := (hinfoM.1 i h4 (by omega)).1
                change ((c1PM g hb).1[i]'h4).isJoin = false at hnj
                rw [hget, hnj] at hji; cases hji
              · have hc : i = c1BG g hb + 0 ∨ i = c1BG g hb + 1 ∨ i = c1BG g hb + 2 := by omega
                rcases hc with rfl | rfl | rfl
                · rw [wf.hget_cG 0 (by omega) _] at hji; cases hji
                · rw [wf.hget_cG 1 (by omega) _] at hji; cases hji
                · rw [wf.hget_cG 2 (by omega) _]; simp only [c1CoreG, List.getElem_cons_succ, List.getElem_cons_zero, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
                  have h0 : evalWList (embed g.rep) (c1Gs g hb) (c1BG g hb + 0) = .atom (g.blockOrbit (c1R0 g)) false := by
                    rw [ev.hstep_gs g.rep (c1BG g hb + 0) (by omega), wf.hget_cG 0 (by omega) _]
                    simp only [c1CoreG, List.getElem_cons_zero, Bool.false_eq_true, ite_false]; rw [ev.hev_R g.rep, ev.hev_M g.rep, hrep_R, hrep_M, Mk.meet_top_right]
                  have h1 : evalWList (embed g.rep) (c1Gs g hb) (c1BG g hb + 1) = .atom (g.blockOrbit (c1R0 g)) true := by
                    rw [ev.hstep_gs g.rep (c1BG g hb + 1) (by omega), wf.hget_cG 1 (by omega) _]
                    simp only [c1CoreG, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
                    rw [ev.hev_M g.rep, hrep_M]; simp only [c1QRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (ev.hev_c1 g.rep).2.2.2.1, hrep_Q, Mk.meet_top_right]
                  rw [h0, h1]; exact ⟨trivial, trivial, hflip_ne (c1R0 g)⟩
    · -- `outdeg_pos`
      intro i hilt
      have hbd_c1 : ∀ t < 7, c1B0 g + t < (c1Gs g hb).length := fun t ht => by omega
      have hle_P3 : c1BP g hb ≤ (c1Gs3 g hb).length := by have := wf.hgs3_len; omega
      by_cases h0 : i < c1B0 g
      · rcases pre.hgs0_use i h0 with ⟨t, ht, hu⟩ | ⟨idx, hidx, hz | hn⟩ | hn0 | hl | hr
        · have ht_g : t < (c1Gs g hb).length := by rw [hsuf0, List.length_append]; omega
          refine ⟨t, ht_g, ?_⟩
          rw [list_getElem_of_append hsuf0 ht_g ht]; exact hu
        · by_cases h1 : idx.val = 1
          · have : idx = p1 := Fin.ext h1; subst this
            refine ⟨c1B0 g + 6, hbd_c1 6 (by omega), Or.inl ?_⟩
            rw [wf.hget_c1 6 (by omega) _]; dsimp only [c1Core1, List.getElem_cons_succ, List.getElem_cons_zero]; rw [hz]
          · have hq : idx.val - 2 < (c1IdxGe2 g.blocks).length := by rw [pre.hidxGe2_len]; have := idx.isLt; omega
            have hbd : c1BV g hb + 5 * (idx.val - 2) + 4 < (c1Gs g hb).length := by
              have := wf.hbP_eq; rw [pre.hidxGe2_len] at hq; omega
            refine ⟨c1BV g hb + 5 * (idx.val - 2) + 4, hbd, Or.inl ?_⟩
            rw [wf.hget_v (idx.val - 2) hq 4 (by omega) _]; dsimp only [c1BuildV, List.getElem_cons_succ, List.getElem_cons_zero]
            have hget : (c1IdxGe2 g.blocks)[idx.val - 2]'hq = idx := Fin.ext (by have := congrArg Fin.val (pre.hidxGe2_get (idx.val - 2) hq); dsimp only at this; omega)
            rw [hget, hz]
        · by_cases h1 : idx.val = 1
          · have : idx = p1 := Fin.ext h1; subst this
            refine ⟨c1B0 g + 5, hbd_c1 5 (by omega), Or.inl ?_⟩
            rw [wf.hget_c1 5 (by omega) _]; dsimp only [c1Core1, List.getElem_cons_succ, List.getElem_cons_zero]; rw [hn]
          · have hq : idx.val - 2 < (c1IdxGe2 g.blocks).length := by rw [pre.hidxGe2_len]; have := idx.isLt; omega
            have hbd : c1BV g hb + 5 * (idx.val - 2) + 2 < (c1Gs g hb).length := by
              have := wf.hbP_eq; rw [pre.hidxGe2_len] at hq; omega
            refine ⟨c1BV g hb + 5 * (idx.val - 2) + 2, hbd, Or.inl ?_⟩
            rw [wf.hget_v (idx.val - 2) hq 2 (by omega) _]; dsimp only [c1BuildV, List.getElem_cons_succ, List.getElem_cons_zero]
            have hget : (c1IdxGe2 g.blocks)[idx.val - 2]'hq = idx := Fin.ext (by have := congrArg Fin.val (pre.hidxGe2_get (idx.val - 2) hq); dsimp only at this; omega)
            rw [hget, hn]
        · refine ⟨c1B0 g + 2, hbd_c1 2 (by omega), Or.inl ?_⟩
          rw [wf.hget_c1 2 (by omega) _]; dsimp only [c1Core1, List.getElem_cons_succ, List.getElem_cons_zero]; rw [hn0]
        · refine ⟨c1B0 g + 4, hbd_c1 4 (by omega), Or.inl ?_⟩
          rw [wf.hget_c1 4 (by omega) _]; dsimp only [c1Core1, List.getElem_cons_succ, List.getElem_cons_zero]; rw [hl]
        · refine ⟨c1BG g hb + 0, by omega, Or.inl ?_⟩
          rw [wf.hget_cG 0 (by omega) _]; dsimp only [c1CoreG, List.getElem_cons_zero]; rw [hr]
      · by_cases h1 : i < c1BV g hb
        · have hc : i = c1B0 g + 0 ∨ i = c1B0 g + 1 ∨ i = c1B0 g + 2 ∨ i = c1B0 g + 3 ∨ i = c1B0 g + 4 ∨ i = c1B0 g + 5 ∨ i = c1B0 g + 6 := by have := wf.hbV_eq; omega
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨c1B0 g + 2, hbd_c1 2 (by omega), Or.inr (by rw [wf.hget_c1 2 (by omega) _]; rfl)⟩
          · exact ⟨c1B0 g + 3, hbd_c1 3 (by omega), Or.inr (by rw [wf.hget_c1 3 (by omega) _]; rfl)⟩
          · exact ⟨c1B0 g + 3, hbd_c1 3 (by omega), Or.inl (by rw [wf.hget_c1 3 (by omega) _]; rfl)⟩
          · exact ⟨c1B0 g + 4, hbd_c1 4 (by omega), Or.inr (by rw [wf.hget_c1 4 (by omega) _]; rfl)⟩
          · exact ⟨c1B0 g + 5, hbd_c1 5 (by omega), Or.inr (by rw [wf.hget_c1 5 (by omega) _]; rfl)⟩
          · exact ⟨c1B0 g + 6, hbd_c1 6 (by omega), Or.inr (by rw [wf.hget_c1 6 (by omega) _]; rfl)⟩
          · have hne_m : (c1VLoop g hb).2 ++ (c1PairLoop g hb).2 ≠ [] := by
              intro h; have := congrArg List.length h; simp [wf.hvLoopR_len] at this; omega
            have hlt_m : (c1Gs3 g hb).length < (c1PM g hb).1.length := by
              rw [hsufM, List.length_append, hlenM, List.length_append, wf.hvLoopR_len]; omega
            refine ⟨(c1Gs3 g hb).length, by unfold c1Gs; rw [List.length_append]; omega, Or.inl ?_⟩
            have hget : (c1Gs g hb)[(c1Gs3 g hb).length]'(by unfold c1Gs; rw [List.length_append]; omega) = (c1PM g hb).1[(c1Gs3 g hb).length]'hlt_m :=
              List.getElem_append_left hlt_m
            rw [hget]
            cases hm : (c1VLoop g hb).2 ++ (c1PairLoop g hb).2 with
            | nil => exact absurd hm hne_m
            | cons a tl =>
                obtain ⟨suf', hsuf'⟩ := pushMeetW_prefix_exists tl (c1Gs3 g hb ++ [⟨false, c1F1Ref g, a⟩]) (.inr (c1Gs3 g hb).length, false)
                have hpM' : (c1PM g hb).1 = (c1Gs3 g hb ++ [⟨false, c1F1Ref g, a⟩]) ++ suf' := by
                  unfold c1PM; rw [hm]; dsimp only [pushMeetW]; exact hsuf'
                have hget1 : (c1PM g hb).1[(c1Gs3 g hb).length]'hlt_m = (c1Gs3 g hb ++ [⟨false, c1F1Ref g, a⟩])[(c1Gs3 g hb).length]'(by rw [List.length_append]; simp) :=
                  list_getElem_of_append hpM' hlt_m (by rw [List.length_append]; simp)
                rw [hget1, List.getElem_append_right (Nat.le_refl _)]; simp [c1F1Ref]
        · by_cases h2 : i < c1BP g hb
          · let q := (i - c1BV g hb) / 5; let t := (i - c1BV g hb) % 5
            have hq : q < (c1IdxGe2 g.blocks).length := by have := wf.hbP_eq; rw [pre.hidxGe2_len]; omega
            have hi_eq : i = c1BV g hb + 5 * q + t := by dsimp [q, t]; omega
            have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by dsimp [t]; omega
            have hbd : ∀ t' < 5, c1BV g hb + 5 * q + t' < (c1Gs g hb).length := fun t' ht' => by
              have := wf.hbP_eq; rw [pre.hidxGe2_len] at hq; omega
            rcases htc with h | h | h | h | h
            · exact ⟨c1BV g hb + 5 * q + 2, hbd 2 (by omega), Or.inr (by rw [wf.hget_v q hq 2 (by omega) _]; simp [c1BuildV, hi_eq, h])⟩
            · exact ⟨c1BV g hb + 5 * q + 3, hbd 3 (by omega), Or.inr (by rw [wf.hget_v q hq 3 (by omega) _]; simp [c1BuildV, hi_eq, h])⟩
            · exact ⟨c1BV g hb + 5 * q + 3, hbd 3 (by omega), Or.inl (by rw [wf.hget_v q hq 3 (by omega) _]; simp [c1BuildV, hi_eq, h])⟩
            · exact ⟨c1BV g hb + 5 * q + 4, hbd 4 (by omega), Or.inr (by rw [wf.hget_v q hq 4 (by omega) _]; simp [c1BuildV, hi_eq, h])⟩
            · have hq_lt : q < ((c1VLoop g hb).2 ++ (c1PairLoop g hb).2).length := by rw [List.length_append, wf.hvLoopR_len]; rw [pre.hidxGe2_len] at hq; omega
              have hlt_m : (c1Gs3 g hb).length + q < (c1PM g hb).1.length := by rw [hsufM, List.length_append, hlenM]; omega
              refine ⟨(c1Gs3 g hb).length + q, by unfold c1Gs; rw [List.length_append]; omega, Or.inr ?_⟩
              have hget : (c1Gs g hb)[(c1Gs3 g hb).length + q]'(by unfold c1Gs; rw [List.length_append]; omega) = (c1PM g hb).1[(c1Gs3 g hb).length + q]'hlt_m :=
                List.getElem_append_left hlt_m
              rw [hget]
              have hr := pushMeetW_r_getElem ((c1VLoop g hb).2 ++ (c1PairLoop g hb).2) (c1Gs3 g hb) (c1F1Ref g) q hq_lt
              change ((c1PM g hb).1[(c1Gs3 g hb).length + q]'hlt_m).r = _ at hr
              rw [hr, List.getElem_append_left (by rw [wf.hvLoopR_len]; rw [pre.hidxGe2_len] at hq; omega)]
              have hgetV : (c1VLoop g hb).2[q]'(by rw [wf.hvLoopR_len]; rw [pre.hidxGe2_len] at hq; omega) = (.inr (c1BV g hb + 5 * q + 4), false) := by
                simp [wf.hvLoopR_eq]
              rw [hgetV, hi_eq, h]
          · by_cases h3 : i < (c1Gs3 g hb).length
            · let idx := i - c1BP g hb
              have hidx_lt : idx < (c1PairLoop g hb).2.length := by rw [wf.hpLoopR_len]; have := wf.hgs3_len; dsimp [idx]; omega
              let pos := (c1VLoop g hb).2.length + idx
              have hpos_lt : pos < ((c1VLoop g hb).2 ++ (c1PairLoop g hb).2).length := by rw [List.length_append]; dsimp [pos]; omega
              have hlt_m : (c1Gs3 g hb).length + pos < (c1PM g hb).1.length := by rw [hsufM, List.length_append, hlenM]; omega
              refine ⟨(c1Gs3 g hb).length + pos, by unfold c1Gs; rw [List.length_append]; omega, Or.inr ?_⟩
              have hget : (c1Gs g hb)[(c1Gs3 g hb).length + pos]'(by unfold c1Gs; rw [List.length_append]; omega) = (c1PM g hb).1[(c1Gs3 g hb).length + pos]'hlt_m :=
                List.getElem_append_left hlt_m
              rw [hget]
              have hr := pushMeetW_r_getElem ((c1VLoop g hb).2 ++ (c1PairLoop g hb).2) (c1Gs3 g hb) (c1F1Ref g) pos hpos_lt
              change ((c1PM g hb).1[(c1Gs3 g hb).length + pos]'hlt_m).r = _ at hr
              rw [hr, List.getElem_append_right (by dsimp [pos]; omega)]
              have hgetP : (c1PairLoop g hb).2[idx]'hidx_lt = (.inr i, false) := by
                have hgen : ∀ (m : Nat) (k' : Nat) (hk' : k' < 2 * m),
                    ((List.finRange m).flatMap (fun j => [((.inr (c1BP g hb + 2 * j.val), false) : WRef n), (.inr (c1BP g hb + 2 * j.val + 1), false)]))[k']'(by
                      have hlen : ∀ (l : List (Fin m)), (l.flatMap (fun j => [((.inr (c1BP g hb + 2 * j.val), false) : WRef n), (.inr (c1BP g hb + 2 * j.val + 1), false)])).length = 2 * l.length := fun l => by
                        induction l with | nil => rfl | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
                      rw [hlen, List.length_finRange]; exact hk') = (.inr (c1BP g hb + k'), false) := by
                  intro m; induction m with
                  | zero => intro _ hk'; omega
                  | succ m ih =>
                      intro k' hk'
                      have hlist : (List.finRange (m + 1)).flatMap (fun j => [((.inr (c1BP g hb + 2 * j.val), false) : WRef n), (.inr (c1BP g hb + 2 * j.val + 1), false)]) =
                          (List.finRange m).flatMap (fun j => [((.inr (c1BP g hb + 2 * j.val), false) : WRef n), (.inr (c1BP g hb + 2 * j.val + 1), false)]) ++
                            [(.inr (c1BP g hb + 2 * m), false), (.inr (c1BP g hb + 2 * m + 1), false)] := by
                        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]; rfl
                      have hlen_l : ((List.finRange m).flatMap (fun j : Fin m => [((.inr (c1BP g hb + 2 * j.val), false) : WRef n), (.inr (c1BP g hb + 2 * j.val + 1), false)])).length = 2 * m := by
                        clear ih hk' hlist; have : ∀ (l : List (Fin m)), (l.flatMap (fun j => [((.inr (c1BP g hb + 2 * j.val), false) : WRef n), (.inr (c1BP g hb + 2 * j.val + 1), false)])).length = 2 * l.length := fun l => by
                          induction l with | nil => rfl | cons _ tl ih' => simp [List.flatMap_cons, ih']; omega
                        rw [this, List.length_finRange]
                      have hget_eq : ∀ (l1 l2 : List (WRef n)) (h : l1 = l2) (h1 : k' < l1.length),
                          l1[k']'h1 = l2[k']'(h ▸ h1) := fun _ _ h _ => by subst h; rfl
                      rw [hget_eq _ _ hlist _]
                      by_cases hlt' : k' < 2 * m
                      · rw [List.getElem_append_left (by rw [hlen_l]; exact hlt')]; exact ih k' hlt'
                      · rw [List.getElem_append_right (by rw [hlen_l]; omega)]
                        simp only [hlen_l]
                        have hc : k' - 2 * m = 0 ∨ k' - 2 * m = 1 := by omega
                        rcases hc with h | h <;> simp [h] <;> omega
                have h2c := c1Pairs_length_twice g.blocks (by omega)
                have hidx' : idx < 2 * (c1Pairs g.blocks).length := by rw [wf.hpLoopR_len] at hidx_lt; omega
                have h2' := hgen (c1Pairs g.blocks).length idx hidx'
                have h3' : (c1PairLoop g hb).2[idx]'hidx_lt = (.inr (c1BP g hb + idx), false) := by simpa [wf.hpLoopR_eq] using h2'
                rw [h3', show c1BP g hb + idx = i by dsimp [idx]; omega]
              have hpos_sub : pos - (c1VLoop g hb).2.length = idx := by dsimp [pos]; omega
              have hget_sub : (c1PairLoop g hb).2[pos - (c1VLoop g hb).2.length]'(by omega) = (c1PairLoop g hb).2[idx]'hidx_lt := by
                congr 1
              rw [hget_sub, hgetP]
            · by_cases h4 : i < c1BG g hb
              · by_cases hlast : i + 1 < c1BG g hb
                · refine ⟨i + 1, by omega, Or.inl ?_⟩
                  have hget : (c1Gs g hb)[i + 1]'(by omega) = (c1PM g hb).1[i + 1]'hlast := List.getElem_append_left hlast
                  rw [hget]; exact hinfoM.2.1 i hlast (by omega)
                · have hpos : 0 < ((c1VLoop g hb).2 ++ (c1PairLoop g hb).2).length := by
                    rw [List.length_append, wf.hvLoopR_len]; omega
                  have hm_eq : c1MRef g hb = (.inr i, false) := by
                    unfold c1MRef c1PM; rw [hinfoM.2.2.1 hpos, show (pushMeetW (c1Gs3 g hb) (c1F1Ref g) ((c1VLoop g hb).2 ++ (c1PairLoop g hb).2)).1.length - 1 = i by unfold c1BG c1PM at h4 hlast; omega]
                  exact ⟨c1BG g hb + 0, by omega, Or.inr (by rw [wf.hget_cG 0 (by omega) _]; simp [c1CoreG, hm_eq])⟩
              · have hc : i = c1BG g hb + 0 ∨ i = c1BG g hb + 1 := by omega
                rcases hc with rfl | rfl
                · exact ⟨c1BG g hb + 2, by omega, Or.inl (by rw [wf.hget_cG 2 (by omega) _]; rfl)⟩
                · exact ⟨c1BG g hb + 2, by omega, Or.inr (by rw [wf.hget_cG 2 (by omega) _]; rfl)⟩
  have hdag_eq : compileDag (c1Gs g hb) wf.hwf (c1OutRef g hb) wf.hout =
      compileDag (c1Gs g hb) wf.hwf (.inr ((c1Gs g hb).length - 1), false) (by simp [WRef.wf]; omega) := by
    have href : c1OutRef g hb = (.inr ((c1Gs g hb).length - 1), false) := by unfold c1OutRef; rw [hlast_eq]
    have hgen : ∀ (r1 r2 : WRef n) (h1 : r1.wf (c1Gs g hb).length) (h2 : r2.wf (c1Gs g hb).length),
        r1 = r2 → compileDag (c1Gs g hb) wf.hwf r1 h1 = compileDag (c1Gs g hb) wf.hwf r2 h2 := by
      intro r1 r2 h1 h2 heq; subst heq; rfl
    exact hgen _ _ _ _ href
  rw [hdag_eq]; exact hpr

private theorem c1_cross1 {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (pre : C1PreSpec g) (wf : C1WfSpec g hb) (ev : C1EvalSpec g hb wf)
    (r1 r2 : Fin g.blocks) (hlt12 : r1.val < r2.val) (flip : Bool) :
    crossDag (p := 0) g (compileDag (c1Gs g hb) wf.hwf (c1OutRef g hb) wf.hout) r1 r2 flip = 1 := by
  let p0 : Fin g.blocks := ⟨0, by omega⟩
  let p1 : Fin g.blocks := ⟨1, by omega⟩
  let ps : Fin g.blocks := ⟨g.blocks - 1, by omega⟩
  obtain ⟨hrep_bv, hrep_u, _, _, hrep_R, hrep_L, hrep_Q, _, hrep_V1, hrep_V, _, hrep_M⟩ := c1_rep_vals g hb
  obtain ⟨suf0, hsuf0⟩ := wf.hgs_from_0
  obtain ⟨suf3, hsuf3⟩ := wf.hgs_from_3
  obtain ⟨sufM, hsufM, _⟩ := wf.hsufM
  have hG_len : (c1Gs g hb).length = c1BG g hb + 3 := by unfold c1Gs c1CoreG c1BG; rw [List.length_append]; simp
  rw [crossDag_compileDag_eq g (c1Gs g hb) wf.hwf (c1OutRef g hb) wf.hout r1 r2 flip]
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
  have hle1 : c1B0 g ≤ c1BV g hb := by have := wf.hbV_eq; omega
  have hle2 : c1BV g hb ≤ c1BP g hb := by have := wf.hbP_eq; omega
  have hle3 : c1BP g hb ≤ (c1Gs3 g hb).length := by have := wf.hgs3_len; omega
  have hle4 : (c1Gs3 g hb).length ≤ (c1Gs g hb).length := by rw [hsuf3, List.length_append]; omega
  rw [countCrossWRange_split g (c1Gs g hb) r1 r2 flip (Nat.zero_le (c1Gs3 g hb).length) hle4,
      countCrossWRange_split g (c1Gs g hb) r1 r2 flip (Nat.zero_le (c1BP g hb)) hle3,
      countCrossWRange_split g (c1Gs g hb) r1 r2 flip (Nat.zero_le (c1BV g hb)) hle2,
      countCrossWRange_split g (c1Gs g hb) r1 r2 flip (Nat.zero_le (c1B0 g)) hle1]
  have hseg1 : countCrossWRange g (c1Gs g hb) r1 r2 flip 0 (c1B0 g) = 0 :=
    countCrossWRange_zero_of_no_joins g (c1Gs g hb) r1 r2 flip 0 (c1B0 g) (fun j hj _ hlt => by
      have hget : (c1Gs g hb)[j]'hj = (c1Gs0 g)[j]'hlt := by
        have h' : (c1Gs0 g ++ suf0)[j]'(by rw [← hsuf0]; exact hj) = (c1Gs0 g)[j]'hlt := List.getElem_append_left hlt
        simpa [hsuf0] using h'
      rw [hget]; exact pre.hgs0_no_join j hlt)
  have hseg5 : countCrossWRange g (c1Gs g hb) r1 r2 flip (c1Gs3 g hb).length (c1Gs g hb).length = 0 := by
    have hleM : (c1Gs3 g hb).length ≤ c1BG g hb := by have := wf.hbG_eq; omega
    rw [countCrossWRange_split g (c1Gs g hb) r1 r2 flip hleM (by omega)]
    have hM0 : countCrossWRange g (c1Gs g hb) r1 r2 flip (c1Gs3 g hb).length (c1BG g hb) = 0 :=
      countCrossWRange_zero_of_no_joins g (c1Gs g hb) r1 r2 flip (c1Gs3 g hb).length (c1BG g hb) (fun j hj hge hlt => by
        have hget : (c1Gs g hb)[j]'hj = (c1PM g hb).1[j]'hlt := List.getElem_append_left hlt
        rw [hget]
        exact (pushMeetW_gate_structure ((c1VLoop g hb).2 ++ (c1PairLoop g hb).2) (c1Gs3 g hb) (c1F1Ref g)).2.1 j hlt hge)
    rw [hM0, Nat.zero_add, hG_len,
        countCrossWRange_split g (c1Gs g hb) r1 r2 flip (show c1BG g hb ≤ c1BG g hb + 1 by omega) (show c1BG g hb + 1 ≤ c1BG g hb + 3 by omega),
        countCrossWRange_split g (c1Gs g hb) r1 r2 flip (show c1BG g hb + 1 ≤ c1BG g hb + 2 by omega) (show c1BG g hb + 2 ≤ c1BG g hb + 3 by omega),
        countCrossWRange_single g (c1Gs g hb) r1 r2 flip (c1BG g hb) (by omega),
        countCrossWRange_single g (c1Gs g hb) r1 r2 flip (c1BG g hb + 1) (by omega),
        countCrossWRange_single g (c1Gs g hb) r1 r2 flip (c1BG g hb + 2) (by omega)]
    have h0 : (c1Gs g hb)[c1BG g hb]'(by omega) = (c1CoreG g hb)[0]'(by simp [c1CoreG]) :=
      wf.hget_cG 0 (by omega) (by omega)
    rw [h0, wf.hget_cG 1 (by omega) (by omega), wf.hget_cG 2 (by omega) (by omega)]
    simp only [c1CoreG, List.getElem_cons_zero, List.getElem_cons_succ, Bool.false_and, Bool.true_and]
    have hg0 : evalWRef (embed g.rep) (c1Gs g hb) (.inr (c1BG g hb + 0), false) = .atom (g.blockOrbit (c1Perm g p0)) false := by
      simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      rw [ev.hstep_gs g.rep (c1BG g hb + 0) (by omega), wf.hget_cG 0 (by omega) _]
      simp only [c1CoreG, List.getElem_cons_zero, Bool.false_eq_true, ite_false]; rw [ev.hev_R g.rep, ev.hev_M g.rep, hrep_R, hrep_M, Mk.meet_top_right]; rfl
    have hg1 : evalWRef (embed g.rep) (c1Gs g hb) (.inr (c1BG g hb + 1), false) = .atom (g.blockOrbit (c1Perm g p0)) true := by
      simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      rw [ev.hstep_gs g.rep (c1BG g hb + 1) (by omega), wf.hget_cG 1 (by omega) _]
      simp only [c1CoreG, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false]
      rw [ev.hev_M g.rep, hrep_M]; simp only [c1QRef, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (ev.hev_c1 g.rep).2.2.2.1, hrep_Q, Mk.meet_top_right]; rfl
    rw [hg0, hg1, hisCr_eq p0 p0 false true]
    have hnot : ¬ ((p0 = a ∧ p0 = c) ∨ (p0 = c ∧ p0 = a)) := fun h => by rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> (have := congrArg Fin.val (h1'.symm.trans h2'); omega)
    simp [hnot]
  have hseg2 : countCrossWRange g (c1Gs g hb) r1 r2 flip (c1B0 g) (c1BV g hb) = if a = p0 ∧ c = ps then 1 else 0 := by
    rw [wf.hbV_eq]
    have hsp : ∀ (m : Nat), countCrossWRange g (c1Gs g hb) r1 r2 flip (c1B0 g) (c1B0 g + (m + 1)) =
        countCrossWRange g (c1Gs g hb) r1 r2 flip (c1B0 g) (c1B0 g + m) + countCrossWRange g (c1Gs g hb) r1 r2 flip (c1B0 g + m) (c1B0 g + (m + 1)) := fun m =>
      countCrossWRange_split g (c1Gs g hb) r1 r2 flip (by omega) (by omega)
    rw [hsp 6, hsp 5, hsp 4, hsp 3, hsp 2, hsp 1, hsp 0]
    have hzero : countCrossWRange g (c1Gs g hb) r1 r2 flip (c1B0 g) (c1B0 g + 0) = 0 := by unfold countCrossWRange; simp
    have hbd : ∀ t < 7, c1B0 g + t < (c1Gs g hb).length := fun t ht => by have := wf.hbV_eq; omega
    rw [hzero, Nat.zero_add,
        countCrossWRange_single g (c1Gs g hb) r1 r2 flip (c1B0 g + 0) (hbd 0 (by omega)),
        countCrossWRange_single g (c1Gs g hb) r1 r2 flip (c1B0 g + 1) (hbd 1 (by omega)),
        countCrossWRange_single g (c1Gs g hb) r1 r2 flip (c1B0 g + 2) (hbd 2 (by omega)),
        countCrossWRange_single g (c1Gs g hb) r1 r2 flip (c1B0 g + 3) (hbd 3 (by omega)),
        countCrossWRange_single g (c1Gs g hb) r1 r2 flip (c1B0 g + 4) (hbd 4 (by omega)),
        countCrossWRange_single g (c1Gs g hb) r1 r2 flip (c1B0 g + 5) (hbd 5 (by omega)),
        countCrossWRange_single g (c1Gs g hb) r1 r2 flip (c1B0 g + 6) (hbd 6 (by omega)),
        wf.hget_c1 0 (by omega) _, wf.hget_c1 1 (by omega) _, wf.hget_c1 2 (by omega) _, wf.hget_c1 3 (by omega) _,
        wf.hget_c1 4 (by omega) _, wf.hget_c1 5 (by omega) _, wf.hget_c1 6 (by omega) _]
    simp only [c1Core1, List.getElem_cons_zero, List.getElem_cons_succ, Bool.false_and, Bool.true_and, Nat.add_zero]
    have h4_0 : isDCrossPair r1.val r2.val flip (evalWRef (embed g.rep) (c1Gs g hb) (c1LRef g)) (evalWRef (embed g.rep) (c1Gs g hb) (.inr (c1B0 g + 3), false)) = false := by
      rw [ev.hev_L g.rep, hrep_L]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (ev.hev_c1 g.rep).2.2.2.1, hrep_Q]
      by_cases hh : g.hLen = 0
      · simp only [hh, ite_true]
        change isDCrossPair r1.val r2.val flip (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g p0)) true) = false
        rw [hisCr_eq p0 p0 false true]
        have : ¬ ((p0 = a ∧ p0 = c) ∨ (p0 = c ∧ p0 = a)) := fun h => by rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> (have := congrArg Fin.val (h1'.symm.trans h2'); omega)
        simp [this]
      · simp [hh, isDCrossPair]
    have h6_0 : isDCrossPair r1.val r2.val flip (evalWRef (embed g.rep) (c1Gs g hb) (c1ZRef g p1)) (evalWRef (embed g.rep) (c1Gs g hb) (.inr (c1B0 g + 5), false)) = false := by
      rw [ev.hev_z g.rep p1 (by simp [p1]), hrep_bv]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (ev.hev_c1 g.rep).2.2.2.2.2.1, hrep_V1]
      rw [hisCr_eq p1 p1 false true]
      have : ¬ ((p1 = a ∧ p1 = c) ∨ (p1 = c ∧ p1 = a)) := fun h => by rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> (have := congrArg Fin.val (h1'.symm.trans h2'); omega)
      simp [this]
    rw [h4_0, h6_0]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    have ht0 : isDCrossPair r1.val r2.val flip (evalWRef (embed g.rep) (c1Gs g hb) (c1U0Ref g)) (evalWRef (embed g.rep) (c1Gs g hb) (c1ZRef g ps)) =
        decide (a = p0 ∧ c = ps ∧ flip = false) := by
      rw [ev.hev_z g.rep ps (by dsimp [ps]; omega), hrep_bv]
      simp only [c1U0Ref, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hrep_u]
      change isDCrossPair r1.val r2.val flip (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g ps)) false) = _
      rw [hisCr_eq p0 ps false false]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
      constructor
      · intro ⟨h1, h2⟩; rcases h1 with ⟨h1a, h1c⟩ | ⟨h1a, h1c⟩
        · exact ⟨h1a.symm, h1c.symm, by cases flip <;> simp_all⟩
        · exfalso; have := congrArg Fin.val h1a; have := congrArg Fin.val h1c; dsimp [p0, ps] at this; omega
      · intro ⟨ha', hc', hf⟩; rw [ha', hc', hf]; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
    have ht1 : isDCrossPair r1.val r2.val flip (evalWRef (embed g.rep) (c1Gs g hb) (c1U0Ref g)) (evalWRef (embed g.rep) (c1Gs g hb) (c1NRef g ps)) =
        decide (a = p0 ∧ c = ps ∧ flip = true) := by
      rw [ev.hev_n g.rep ps (by dsimp [ps]; omega), hrep_bv]
      simp only [c1U0Ref, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, Mk.invP, Bool.not_false, hrep_u]
      change isDCrossPair r1.val r2.val flip (.atom (g.blockOrbit (c1Perm g p0)) false) (.atom (g.blockOrbit (c1Perm g ps)) true) = _
      rw [hisCr_eq p0 ps false true]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
      constructor
      · intro ⟨h1, h2⟩; rcases h1 with ⟨h1a, h1c⟩ | ⟨h1a, h1c⟩
        · exact ⟨h1a.symm, h1c.symm, by cases flip <;> simp_all⟩
        · exfalso; have h1' := congrArg Fin.val h1a; have h2' := congrArg Fin.val h1c; dsimp only [p0, ps] at h1' h2'; omega
      · intro ⟨ha', hc', hf⟩; rw [ha', hc', hf]; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
    rw [ht0, ht1]; by_cases h0s : a = p0 ∧ c = ps <;> cases flip <;> simp [h0s]
  have hseg3 : countCrossWRange g (c1Gs g hb) r1 r2 flip (c1BV g hb) (c1BP g hb) = if a = p0 ∧ 1 ≤ c.val ∧ c.val < g.blocks - 1 then 1 else 0 := by
    have hstep5 : ∀ (q : Nat) (hq : q < (c1IdxGe2 g.blocks).length),
        countCrossWRange g (c1Gs g hb) r1 r2 flip (c1BV g hb + 5 * q) (c1BV g hb + 5 * (q + 1)) =
          if a = p0 ∧ c.val = q + 1 then 1 else 0 := fun q hq => by
      have hbd : ∀ t < 5, c1BV g hb + 5 * q + t < (c1Gs g hb).length := fun t ht => by
        have := wf.hbP_eq; rw [pre.hidxGe2_len] at hq; omega
      have hsp : ∀ t, countCrossWRange g (c1Gs g hb) r1 r2 flip (c1BV g hb + 5 * q) (c1BV g hb + 5 * q + (t + 1)) =
          countCrossWRange g (c1Gs g hb) r1 r2 flip (c1BV g hb + 5 * q) (c1BV g hb + 5 * q + t) +
          countCrossWRange g (c1Gs g hb) r1 r2 flip (c1BV g hb + 5 * q + t) (c1BV g hb + 5 * q + (t + 1)) := fun t =>
        countCrossWRange_split g (c1Gs g hb) r1 r2 flip (by omega) (by omega)
      rw [show c1BV g hb + 5 * (q + 1) = c1BV g hb + 5 * q + 5 by omega, hsp 4, hsp 3, hsp 2, hsp 1, hsp 0]
      have hz : countCrossWRange g (c1Gs g hb) r1 r2 flip (c1BV g hb + 5 * q) (c1BV g hb + 5 * q + 0) = 0 := by
        unfold countCrossWRange; simp only [Nat.add_zero, Nat.sub_self, List.range_zero, List.countP_nil]
      rw [hz, Nat.zero_add,
          countCrossWRange_single g (c1Gs g hb) r1 r2 flip (c1BV g hb + 5 * q + 0) (hbd 0 (by omega)),
          countCrossWRange_single g (c1Gs g hb) r1 r2 flip (c1BV g hb + 5 * q + 1) (hbd 1 (by omega)),
          countCrossWRange_single g (c1Gs g hb) r1 r2 flip (c1BV g hb + 5 * q + 2) (hbd 2 (by omega)),
          countCrossWRange_single g (c1Gs g hb) r1 r2 flip (c1BV g hb + 5 * q + 3) (hbd 3 (by omega)),
          countCrossWRange_single g (c1Gs g hb) r1 r2 flip (c1BV g hb + 5 * q + 4) (hbd 4 (by omega)),
          wf.hget_v q hq 0 (by omega) _, wf.hget_v q hq 1 (by omega) _, wf.hget_v q hq 2 (by omega) _,
          wf.hget_v q hq 3 (by omega) _, wf.hget_v q hq 4 (by omega) _]
      simp only [c1BuildV, List.getElem_cons_zero, List.getElem_cons_succ, Bool.false_and, Bool.true_and, Nat.add_zero]
      have hi_eq := pre.hidxGe2_get q hq
      have hi_val := congrArg Fin.val hi_eq; dsimp only at hi_val
      let prev : Fin g.blocks := ⟨((c1IdxGe2 g.blocks)[q]'hq).val - 1, by omega⟩
      have hprev_val : prev.val = q + 1 := by dsimp [prev]; omega
      have h4_0 : isDCrossPair r1.val r2.val flip (evalWRef (embed g.rep) (c1Gs g hb) (c1ZRef g ((c1IdxGe2 g.blocks)[q]'hq)))
          (evalWRef (embed g.rep) (c1Gs g hb) (.inr (c1BV g hb + 5 * q + 3), false)) = false := by
        rw [ev.hev_z g.rep _ (by omega), hrep_bv]
        simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (ev.hev_v g.rep q hq).2.2.2.1, hrep_V ((c1IdxGe2 g.blocks)[q]'hq) (by omega)]
        rw [hisCr_eq _ _ false true]
        have : ¬ (((c1IdxGe2 g.blocks)[q]'hq = a ∧ (c1IdxGe2 g.blocks)[q]'hq = c) ∨ ((c1IdxGe2 g.blocks)[q]'hq = c ∧ (c1IdxGe2 g.blocks)[q]'hq = a)) := fun h => by
          rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> (have := congrArg Fin.val (h1'.symm.trans h2'); omega)
        simp [this]
      rw [h4_0]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      have ht0 : isDCrossPair r1.val r2.val flip (evalWRef (embed g.rep) (c1Gs g hb) (c1N0Ref g)) (evalWRef (embed g.rep) (c1Gs g hb) (c1ZRef g prev)) =
          decide (a = p0 ∧ c.val = q + 1 ∧ flip = true) := by
        rw [ev.hev_n0 g.rep, ev.hev_z g.rep prev (by omega), hrep_bv, hrep_bv]; simp only [Mk.invP, Bool.not_false]
        change isDCrossPair r1.val r2.val flip (.atom (g.blockOrbit (c1Perm g p0)) true) (.atom (g.blockOrbit (c1Perm g prev)) false) = _
        rw [hisCr_eq p0 prev true false]
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
        constructor
        · intro ⟨h1, h2⟩; rcases h1 with ⟨h1a, h1c⟩ | ⟨h1a, h1c⟩
          · exact ⟨h1a.symm, by rw [← h1c, hprev_val], by cases flip <;> simp_all⟩
          · exfalso; have h1' := congrArg Fin.val h1a; have h2' := congrArg Fin.val h1c; dsimp only [p0, prev] at h1' h2'; omega
        · intro ⟨ha', hcv, hf⟩; rw [ha', hf]; exact ⟨Or.inl ⟨rfl, Fin.ext (hprev_val.trans hcv.symm)⟩, rfl⟩
      have ht1 : isDCrossPair r1.val r2.val flip (evalWRef (embed g.rep) (c1Gs g hb) (c1N0Ref g))
          (evalWRef (embed g.rep) (c1Gs g hb) (if ((c1IdxGe2 g.blocks)[q]'hq).val = 2 then c1V1Ref g else c1NRef g prev)) =
          decide (a = p0 ∧ c.val = q + 1 ∧ flip = false) := by
        rw [ev.hev_n0 g.rep, hrep_bv]; simp only [Mk.invP, Bool.not_false]
        have hd : evalWRef (embed g.rep) (c1Gs g hb) (if ((c1IdxGe2 g.blocks)[q]'hq).val = 2 then c1V1Ref g else c1NRef g prev) =
            .atom (g.blockOrbit (c1Perm g prev)) true := by
          by_cases h2' : ((c1IdxGe2 g.blocks)[q]'hq).val = 2
          · simp only [h2', ite_true, c1V1Ref, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (ev.hev_c1 g.rep).2.2.2.2.2.1, hrep_V1]; congr 3; exact Fin.ext (by dsimp [p1, prev]; omega)
          · simp only [h2', ite_false]; rw [ev.hev_n g.rep prev (by omega), hrep_bv]; rfl
        rw [hd]
        change isDCrossPair r1.val r2.val flip (.atom (g.blockOrbit (c1Perm g p0)) true) (.atom (g.blockOrbit (c1Perm g prev)) true) = _
        rw [hisCr_eq p0 prev true true]
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
        constructor
        · intro ⟨h1, h2⟩; rcases h1 with ⟨h1a, h1c⟩ | ⟨h1a, h1c⟩
          · exact ⟨h1a.symm, by rw [← h1c, hprev_val], by cases flip <;> simp_all⟩
          · exfalso; have h1' := congrArg Fin.val h1a; have h2' := congrArg Fin.val h1c; dsimp only [p0, prev] at h1' h2'; omega
        · intro ⟨ha', hcv, hf⟩; rw [ha', hf]; exact ⟨Or.inl ⟨rfl, Fin.ext (hprev_val.trans hcv.symm)⟩, rfl⟩
      rw [ht0, ht1]; by_cases hq' : a = p0 ∧ c.val = q + 1 <;> cases flip <;> simp [hq']
    have haux : ∀ m (hm : m ≤ (c1IdxGe2 g.blocks).length),
        countCrossWRange g (c1Gs g hb) r1 r2 flip (c1BV g hb) (c1BV g hb + 5 * m) = if a = p0 ∧ 1 ≤ c.val ∧ c.val ≤ m then 1 else 0 := by
      intro m; induction m with
      | zero =>
          intro _; unfold countCrossWRange
          simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_self, List.range_zero, List.countP_nil]
          split
          · rename_i h; exfalso; omega
          · rfl
      | succ m ih =>
          intro hm
          rw [countCrossWRange_split g (c1Gs g hb) r1 r2 flip (show c1BV g hb ≤ c1BV g hb + 5 * m by omega) (show c1BV g hb + 5 * m ≤ c1BV g hb + 5 * (m + 1) by omega),
              ih (by omega), hstep5 m (by omega)]
          by_cases ha0 : a = p0
          · by_cases hc1 : 1 ≤ c.val
            · by_cases hle : c.val ≤ m
              · have hne : c.val ≠ m + 1 := by omega
                have hle1 : c.val ≤ m + 1 := by omega
                simp only [ha0, hc1, hle, hne, hle1, and_self, and_false, ite_true, ite_false, Nat.add_zero]
              · by_cases heq : c.val = m + 1
                · have hle1 : c.val ≤ m + 1 := by omega
                  rw [ite_eq_right (fun h => hle h.2.2), ite_eq_left ⟨ha0, heq⟩, ite_eq_left ⟨ha0, hc1, hle1⟩]
                · have hnle1 : ¬ (c.val ≤ m + 1) := by omega
                  simp only [ha0, hc1, hle, heq, hnle1, and_false, ite_false, Nat.add_zero]
            · have hne : c.val ≠ m + 1 := by omega
              simp only [ha0, hc1, hne, false_and, and_false, ite_false, Nat.add_zero]
          · simp only [ha0, false_and, ite_false, Nat.add_zero]
    rw [wf.hbP_eq, ← pre.hidxGe2_len, haux (c1IdxGe2 g.blocks).length (Nat.le_refl _), pre.hidxGe2_len]
    by_cases ha0 : a = p0
    · by_cases hc1 : 1 ≤ c.val
      · by_cases hlt : c.val < g.blocks - 1
        · have hle : c.val ≤ g.blocks - 2 := by generalize c.val = cv at hlt ⊢; omega
          simp only [ha0, hc1, hlt, hle, and_self, ite_true]
        · have hnle : ¬ (c.val ≤ g.blocks - 2) := by generalize c.val = cv at hlt ⊢; omega
          simp only [ha0, hc1, hlt, hnle, and_false, ite_false]
      · simp only [ha0, hc1, false_and, and_false, ite_false]
    · simp only [ha0, false_and, ite_false]
  have hseg4 : countCrossWRange g (c1Gs g hb) r1 r2 flip (c1BP g hb) (c1Gs3 g hb).length = if 1 ≤ a.val then 1 else 0 := by
    have hstep2 : ∀ (q : Nat) (hq : q < (c1Pairs g.blocks).length),
        countCrossWRange g (c1Gs g hb) r1 r2 flip (c1BP g hb + 2 * q) (c1BP g hb + 2 * (q + 1)) =
          if (c1Pairs g.blocks)[q]'hq = (a, c) then 1 else 0 := fun q hq => by
      have h2c := c1Pairs_length_twice g.blocks (by omega)
      have hbd0 : c1BP g hb + 2 * q < (c1Gs g hb).length := by have := wf.hgs3_len; omega
      have hbd1 : c1BP g hb + 2 * q + 1 < (c1Gs g hb).length := by have := wf.hgs3_len; omega
      rw [show c1BP g hb + 2 * (q + 1) = (c1BP g hb + 2 * q + 1) + 1 by omega,
          countCrossWRange_split g (c1Gs g hb) r1 r2 flip (show c1BP g hb + 2 * q ≤ c1BP g hb + 2 * q + 1 by omega) (by omega),
          countCrossWRange_single g (c1Gs g hb) r1 r2 flip (c1BP g hb + 2 * q) hbd0,
          countCrossWRange_single g (c1Gs g hb) r1 r2 flip (c1BP g hb + 2 * q + 1) hbd1,
          (wf.hget_p q hq hbd0 hbd1).1, (wf.hget_p q hq hbd0 hbd1).2]
      have hpm := (mem_c1Pairs_iff ((c1Pairs g.blocks)[q]'hq).1 ((c1Pairs g.blocks)[q]'hq).2).mp (List.getElem_mem _)
      have h1a : 1 ≤ ((c1Pairs g.blocks)[q]'hq).1.val := hpm.1
      have h1b : 1 ≤ ((c1Pairs g.blocks)[q]'hq).2.val := by have := hpm.2; omega
      have h1 : isDCrossPair r1.val r2.val flip
          (evalWRef (embed g.rep) (c1Gs g hb) (c1NRef g ((c1Pairs g.blocks)[q]'hq).2))
          (evalWRef (embed g.rep) (c1Gs g hb) (c1ZRef g ((c1Pairs g.blocks)[q]'hq).1)) =
          decide ((c1Pairs g.blocks)[q]'hq = (a, c) ∧ flip = true) := by
        rw [ev.hev_n g.rep _ h1b, ev.hev_z g.rep _ h1a, hrep_bv, hrep_bv]; simp only [Mk.invP, Bool.not_false]
        rw [hisCr_eq _ _ true false]
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
        constructor
        · intro ⟨h, hf⟩; rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exfalso; have := congrArg Fin.val h1'; have := congrArg Fin.val h2'; have := hpm.2; omega
          · exact ⟨Prod.ext h2' h1', by cases flip <;> simp_all⟩
        · intro ⟨heq, hf⟩; rw [heq, hf]; exact ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩
      have h2 : isDCrossPair r1.val r2.val flip
          (evalWRef (embed g.rep) (c1Gs g hb) (if ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2 then (⟨true, c1V2Ref g hb, c1V1Ref g⟩ : WGate n) else ⟨true, c1NRef g ((c1Pairs g.blocks)[q]'hq).2, c1NRef g ((c1Pairs g.blocks)[q]'hq).1⟩).l)
          (evalWRef (embed g.rep) (c1Gs g hb) (if ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2 then (⟨true, c1V2Ref g hb, c1V1Ref g⟩ : WGate n) else ⟨true, c1NRef g ((c1Pairs g.blocks)[q]'hq).2, c1NRef g ((c1Pairs g.blocks)[q]'hq).1⟩).r) =
          decide ((c1Pairs g.blocks)[q]'hq = (a, c) ∧ flip = false) := by
        have hlr : evalWRef (embed g.rep) (c1Gs g hb) (if ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2 then (⟨true, c1V2Ref g hb, c1V1Ref g⟩ : WGate n) else ⟨true, c1NRef g ((c1Pairs g.blocks)[q]'hq).2, c1NRef g ((c1Pairs g.blocks)[q]'hq).1⟩).l =
              .atom (g.blockOrbit (c1Perm g ((c1Pairs g.blocks)[q]'hq).2)) true ∧
            evalWRef (embed g.rep) (c1Gs g hb) (if ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2 then (⟨true, c1V2Ref g hb, c1V1Ref g⟩ : WGate n) else ⟨true, c1NRef g ((c1Pairs g.blocks)[q]'hq).2, c1NRef g ((c1Pairs g.blocks)[q]'hq).1⟩).r =
              .atom (g.blockOrbit (c1Perm g ((c1Pairs g.blocks)[q]'hq).1)) true := by
          by_cases h12 : ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2
          · simp only [h12, and_self, ite_true, c1V2Ref, c1V1Ref, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, (ev.hev_c1 g.rep).2.2.2.2.2.1, hrep_V1]
            have hq0 : 0 < (c1IdxGe2 g.blocks).length := by rw [pre.hidxGe2_len]; omega
            have hv2 := (ev.hev_v g.rep 0 hq0).2.2.2.1; rw [Nat.mul_zero, Nat.add_zero] at hv2
            rw [hv2, hrep_V _ (by rw [pre.hidxGe2_get 0 hq0]; dsimp only; omega)]
            exact ⟨by congr 3; exact Fin.ext (by rw [pre.hidxGe2_get 0 hq0]; exact h12.2.symm),
                   by congr 3; exact Fin.ext (by dsimp [p1]; exact h12.1.symm)⟩
          · simp only [h12, ite_false]; rw [ev.hev_n g.rep _ h1b, ev.hev_n g.rep _ h1a, hrep_bv, hrep_bv]; exact ⟨rfl, rfl⟩
        rw [hlr.1, hlr.2, hisCr_eq _ _ true true]
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
        constructor
        · intro ⟨h, hf⟩; rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exfalso; have := congrArg Fin.val h1'; have := congrArg Fin.val h2'; have := hpm.2; omega
          · exact ⟨Prod.ext h2' h1', by cases flip <;> simp_all⟩
        · intro ⟨heq, hf⟩; rw [heq, hf]; exact ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩
      have hjoin2 : (if ((c1Pairs g.blocks)[q]'hq).1.val = 1 ∧ ((c1Pairs g.blocks)[q]'hq).2.val = 2 then (⟨true, c1V2Ref g hb, c1V1Ref g⟩ : WGate n) else ⟨true, c1NRef g ((c1Pairs g.blocks)[q]'hq).2, c1NRef g ((c1Pairs g.blocks)[q]'hq).1⟩).isJoin = true := by split <;> rfl
      simp only [Bool.true_and, hjoin2, h1, h2]
      by_cases heq : (c1Pairs g.blocks)[q]'hq = (a, c) <;> cases flip <;> simp [heq]
    have haux : ∀ m (hm : m ≤ (c1Pairs g.blocks).length),
        countCrossWRange g (c1Gs g hb) r1 r2 flip (c1BP g hb) (c1BP g hb + 2 * m) =
          sumNat (fun j : Fin m => if (c1Pairs g.blocks)[j.val]'(by omega) = (a, c) then 1 else 0) (List.finRange m) := by
      intro m; induction m with
      | zero => intro _; unfold countCrossWRange; simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_self, List.range_zero, List.finRange_zero, List.countP_nil, sumNat]
      | succ m ih =>
          intro hm
          rw [countCrossWRange_split g (c1Gs g hb) r1 r2 flip (show c1BP g hb ≤ c1BP g hb + 2 * m by omega) (show c1BP g hb + 2 * m ≤ c1BP g hb + 2 * (m + 1) by omega),
              ih (by omega), hstep2 m (by omega)]
          simp only [List.finRange_succ_last, sumNat_append, sumNat_cons, sumNat_nil, Nat.add_zero, Fin.val_last]
          congr 1
          have hmap : ∀ (l : List (Fin m)),
              sumNat (fun j : Fin (m + 1) => if (c1Pairs g.blocks)[j.val]'(by omega) = (a, c) then 1 else 0) (l.map Fin.castSucc) =
              sumNat (fun j : Fin m => if (c1Pairs g.blocks)[j.val]'(by omega) = (a, c) then 1 else 0) l := fun l => by
            induction l with | nil => rfl | cons x tl ih' => simp [sumNat, ih']
          exact (hmap (List.finRange m)).symm
    rw [wf.hgs3_len, ← c1Pairs_length_twice g.blocks (by omega), haux (c1Pairs g.blocks).length (Nat.le_refl _)]
    have hsum_eq : sumNat (fun j : Fin (c1Pairs g.blocks).length => if (c1Pairs g.blocks)[j.val]'j.isLt = (a, c) then 1 else 0)
          (List.finRange (c1Pairs g.blocks).length) =
        sumNat (fun p => if p = (a, c) then 1 else 0) (c1Pairs g.blocks) := by
      have hgen : ∀ (l : List (Fin g.blocks × Fin g.blocks)) (f : Fin g.blocks × Fin g.blocks → Nat),
          sumNat (fun j : Fin l.length => f (l[j.val]'j.isLt)) (List.finRange l.length) = sumNat f l := fun l f => by
        induction l with
        | nil => rfl
        | cons x tl ih =>
            simp only [List.length_cons, List.finRange_succ, sumNat_cons, Fin.val_zero, List.getElem_cons_zero]
            have hmap : ∀ (ls : List (Fin tl.length)),
                sumNat (fun j : Fin (tl.length + 1) => f ((x :: tl)[j.val]'j.isLt)) (ls.map Fin.succ) =
                sumNat (fun j : Fin tl.length => f (tl[j.val]'j.isLt)) ls := fun ls => by
              induction ls with | nil => rfl | cons y ys ih' => simp [sumNat, ih']
            rw [hmap, ih]
      exact hgen (c1Pairs g.blocks) (fun p => if p = (a, c) then 1 else 0)
    rw [hsum_eq]
    by_cases ha1 : 1 ≤ a.val
    · simp only [ha1, ite_true]
      exact sumNat_ite_eq_of_mem (a, c) 1 (c1Pairs g.blocks) (c1Pairs_nodup g.blocks) ((mem_c1Pairs_iff a c).mpr ⟨ha1, hac_lt⟩)
    · simp only [ha1, ite_false]
      have hnot : (a, c) ∉ c1Pairs g.blocks := fun hm => ha1 ((mem_c1Pairs_iff a c).mp hm).1
      have h0 : ∀ p ∈ c1Pairs g.blocks, (if p = (a, c) then 1 else 0) = 0 := fun p hp => by
        have hne : p ≠ (a, c) := fun h => hnot (h ▸ hp); simp [hne]
      rw [sumNat_congr _ (fun _ => 0) _ h0, sumNat_const, Nat.zero_mul]
  rw [hseg1, hseg2, hseg3, hseg4, hseg5, Nat.zero_add, Nat.add_zero]
  by_cases ha1 : 1 ≤ a.val
  · have ha_ne0 : a ≠ p0 := fun h => by have := congrArg Fin.val h; dsimp [p0] at this; omega
    simp [ha1, ha_ne0]
  · have ha0 : a = p0 := Fin.ext (by dsimp [p0]; omega)
    by_cases hcs : c = ps
    · simp [ha0, hcs, p0, ps]
    · have hcv1 : 1 ≤ c.val := by omega
      have hcv2 : c.val < g.blocks - 1 := by
        have hne' : c.val ≠ g.blocks - 1 := fun h => hcs (Fin.ext h)
        have hltc := c.isLt
        generalize c.val = cv at hne' hltc ⊢; omega
      simp [ha0, hcs, hcv1, hcv2, p0]

/-- **Construction C1 (`b ≥ 3`, ALL `h ≥ 0`, exact size + `L04` pruned & 1-cross)**:
    For every `g : Cell k n` with `b ≥ 3`, `buildC1Gates g hb` compiles to a target-pruned
    `IsLeafP` exact guard DAG of exact size
    `2 * b^2 + 2 * (m - b) + h + 2 - (if h = 0 ∧ b < m then 1 else 0)`
    having **exactly one** physical join gate in every signed cross bucket `(r1, r2, flip)`. -/
theorem theorem_C1_leafP_b_ge3_exact_upper {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) :
    ∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧
      IsTargetPruned (embed g.rep) d ∧
      (∀ r1 r2 : Fin g.blocks, r1.val < r2.val → ∀ flip : Bool, crossDag (p := 0) g d r1 r2 flip = 1) ∧
      d.size = exactLeafPDagSize g := by
  have pre := c1_pre_spec g hb
  have wf := c1_wf_spec g hb pre
  have ev := c1_eval_spec g hb pre wf
  exact ⟨compileDag (buildC1Gates g hb).1 wf.hwf (buildC1Gates g hb).2 wf.hout,
    ev.hexact,
    compileDag_isLeafP (buildC1Gates g hb).1 wf.hwf wf.hlp (buildC1Gates g hb).2 wf.hout rfl,
    c1_isTargetPruned g hb pre wf ev,
    fun r1 r2 hlt flip => c1_cross1 g hb pre wf ev r1 r2 hlt flip,
    wf.hgs_len⟩

/-- Exact guard semantic identity for Construction C1 (`b ≥ 3`, all `h ≥ 0`). -/
theorem c1GSem_exact {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (x : Word k n) :
    c1GSem g hb x =
      if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot := by
  have pre := c1_pre_spec g hb
  have wf := c1_wf_spec g hb pre
  have ev := c1_eval_spec g hb pre wf
  rw [← ev.hev_out x]; exact ev.hexact x

/-- **Complete Pruned Lower Bound for Theorem J (`p = 0`)**:
    Every target-pruned `IsLeafP` guard `d' : Dag (n + 0)` satisfies `exactLeafPDagSize g ≤ d'.size`. -/
theorem theorem_J_complete_lower_pruned {k n : Nat} (g : Cell k n) (d' : Dag (n + 0))
    (hpr : IsPrunedGuardPin (p := 0) g d') (hlp : d'.IsLeafP) :
    exactLeafPDagSize g ≤ d'.size := by
  have hbpos := g.hblocks_pos
  by_cases hb1 : g.blocks = 1
  · have heq : exactLeafPDagSize g = exactLeafPB1Size g := by
      unfold exactLeafPDagSize exactLeafPB1Size; simp [hb1]
    rw [heq]; exact theorem_J_b1_lower_pruned g d' hpr hlp hb1
  · by_cases hb2 : g.blocks = 2
    · by_cases hh0 : g.hLen = 0
      · have heq : exactLeafPDagSize g = exactLeafPB2H0Size g := by
          unfold exactLeafPDagSize exactLeafPB2H0Size; simp [hb2, hh0]
        rw [heq]; exact lemma_J3_b2_h0_lower_pruned g d' hpr hlp hb2 hh0
      · have hh1 : 1 ≤ g.hLen := by omega
        have heq : exactLeafPDagSize g = 2 * g.mLen + g.hLen + 7 := by
          unfold exactLeafPDagSize; simp [hb2, hh0]
        rw [heq]; exact theorem_E_leafP_b2_mixed_lower_pruned g d' hpr hlp hb2 hh1
    · have hb3 : 3 ≤ g.blocks := by omega
      by_cases hh0 : g.hLen = 0
      · have hlo := theorem_D_leafP_even_b_ge3_lower_pruned g d' hpr hlp hb3 hh0
        unfold exactLeafPDagSize; unfold leafPBaseD0 at hlo
        simp only [hb1, hb2, hh0, ite_false, ite_true] at hlo ⊢
        by_cases hbm : g.blocks < g.mLen <;> simp only [hbm, ite_true, ite_false] at hlo ⊢ <;> omega
      · have hh1 : 1 ≤ g.hLen := by omega
        have hlo := theorem_C_leafP_mixed_lower_pruned g d' hpr hlp (by omega) hh1
        unfold exactLeafPDagSize; unfold leafPBaseD0 at hlo
        simp only [hb1, hb2, hh0, hh1, ite_false, ite_true] at hlo ⊢
        have := g.blocks_le_mLen; omega

/-! ### 9. Complete Exact Theorem J Assembly (`∀ g : Cell k n`) -/

/-- **Complete Exact Theorem J (`S_DAG^{leaf-P}(k, g) = exactLeafPDagSize g` across ALL signatures)**:
    Closes every single open regime of Release 29 Round 1 (`b = 2, h ≥ 1`; `b ≥ 3, h = 0`;
    `b ≥ 3, h ≥ 1`) alongside `b = 1` and `(b = 2, h = 0)`:
    - `b = 1`: `2n - 1` (`h = 0`), `n + 2` (`h ≥ 1, c_0 = 1`), `n + c_0 + 3` (`h ≥ 1, c_0 ≥ 2`);
    - `b = 2, h = 0`: `13` (`m = 2`), `2m + 8` (`m ≥ 3`);
    - `b = 2, h ≥ 1`: `2m + h + 7`;
    - `b ≥ 3, h = 0`: `2b^2 + 2(m - b) + 2 - [m > b]`;
    - `b ≥ 3, h ≥ 1`: `2b^2 + 2(m - b) + h + 2`. -/
theorem theorem_J_complete_exact_leafP {k n : Nat} (g : Cell k n) :
    (∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size = exactLeafPDagSize g) ∧
    (∀ d : Dag n, IsExactGuardDag g d → d.IsLeafP → exactLeafPDagSize g ≤ d.size) := by
  have hbpos := g.hblocks_pos
  by_cases hb1 : g.blocks = 1
  · have ⟨hlo, d, hd, hlp, hsz⟩ := theorem_J_b1_exact g hb1
    have heq : exactLeafPDagSize g = exactLeafPB1Size g := by
      unfold exactLeafPDagSize exactLeafPB1Size; simp [hb1]
    rw [heq]; exact ⟨⟨d, hd, hlp, hsz⟩, hlo⟩
  · by_cases hb2 : g.blocks = 2
    · by_cases hh0 : g.hLen = 0
      · have ⟨hlo, d, hd, hlp, hsz⟩ := theorem_J_b2_h0_exact g hb2 hh0
        have heq : exactLeafPDagSize g = exactLeafPB2H0Size g := by
          unfold exactLeafPDagSize exactLeafPB2H0Size; simp [hb2, hh0]
        rw [heq]; exact ⟨⟨d, hd, hlp, hsz⟩, hlo⟩
      · have hh1 : 1 ≤ g.hLen := by omega
        obtain ⟨d, hd, hlp, _, hsz, _⟩ := theorem_C2_leafP_b2_mixed_upper g hb2 hh1
        have heq : exactLeafPDagSize g = 2 * g.mLen + g.hLen + 7 := by
          unfold exactLeafPDagSize; simp [hb2, hh0]
        rw [heq]; exact ⟨⟨d, hd, hlp, hsz⟩, fun d' hd' hlp' => theorem_E_leafP_b2_mixed_lower g d' hd' hlp' hb2 hh1⟩
    · have hb3 : 3 ≤ g.blocks := by omega
      obtain ⟨d, hd, hlp, _, _, hsz⟩ := theorem_C1_leafP_b_ge3_exact_upper g hb3
      refine ⟨⟨d, hd, hlp, hsz⟩, fun d' hd' hlp' => ?_⟩
      by_cases hh0 : g.hLen = 0
      · have hlo := theorem_D_leafP_even_b_ge3_lower g d' hd' hlp' hb3 hh0
        unfold exactLeafPDagSize; unfold leafPBaseD0 at hlo
        simp only [hb1, hb2, hh0, ite_false, ite_true] at hlo ⊢
        by_cases hbm : g.blocks < g.mLen <;> simp only [hbm, ite_true, ite_false] at hlo ⊢ <;> omega
      · have hh1 : 1 ≤ g.hLen := by omega
        have hlo := theorem_C_leafP_mixed_lower_pin (p := 0) g d' ((isExactGuardDagPin_zero_iff g d').mpr hd') hlp' (by omega) hh1
        unfold exactLeafPDagSize; unfold leafPBaseD0 at hlo
        simp only [hb1, hb2, hh0, hh1, ite_false, ite_true] at hlo ⊢
        have := g.blocks_le_mLen; omega

end OddFlatCircuitComplexity





