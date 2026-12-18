/-
  OddFlatCircuitComplexity.LeafPLower — Lower-bound machinery for leaf-only-P
  (`Dag.IsLeafP`) guard DAGs:
    - Lemma J1: separate-sign occupied-block graphs `G_i^+`, `G_i^-`, proving
      `a_i^+ + d_i ≥ c_i`, `a_i^- + d_i ≥ c_i`, `a_i + 2 d_i ≥ 2 c_i`, with
      equality forcing `d_i = 1` (`d_i ≥ 2 → +1`, and `c_i = 1 → +2`);
    - Base `leaf-P` lower bound `D_0` (`b ≥ 2`) and `h = 0` last-join sharpening
      `D_0 + 1` (reusing `last_join_contradiction`);
    - Lemma J2: `b = 1, h ≥ 1` `↑a_0` filter argument proving `E ≥ 2` and
      `a_B + 2 E ≥ h + 4` (for all `p : Nat`, supporting Theorem K3);
    - Exact `b = 1` `leaf-P` lower bounds (`2n - 1`, `n + 2`, `n + c_0 + 3`);
    - Lemma J3: `b = 2, h = 0` 4 oriented cross joins + exact `13` / `2m + 8`.

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatCircuitComplexity.UnrestrictedLower

namespace OddFlatCircuitComplexity

/-! ### 1. Base `leaf-P` complexity expressions -/

/-- Base `leaf-P` lower-bound expression
    `D_0(b, m, h) = 2 b^2 + 2 (m - b) + h - 1 + 2 [h ≥ 1]`. -/
def leafPBaseD0 {k n : Nat} (g : Cell k n) : Nat :=
  2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) + g.hLen - 1 +
    (if 1 ≤ g.hLen then 2 else 0)

/-- Exact `leaf-P` DAG complexity for `b = 1`:
    `2n - 1` (`h = 0`), `n + 2` (`h ≥ 1, c_0 = 1`), `n + c_0 + 3` (`h ≥ 1, c_0 ≥ 2`). -/
def exactLeafPB1Size {k n : Nat} (g : Cell k n) : Nat :=
  if g.hLen = 0 then 2 * n - 1
  else if g.mLen = 1 then n + 2
  else n + g.mLen + 3

/-- Exact constant-free `leaf-P` DAG complexity for `b = 2, h = 0`:
    `13` (`m = 2`), `2m + 8` (`m ≥ 3`). -/
def exactLeafPB2H0Size {k n : Nat} (g : Cell k n) : Nat :=
  if g.mLen = 2 then 13 else 2 * g.mLen + 8

/-! ### 2. Lemma J1: Separate-sign occupied-block bound (`a_i + 2 d_i ≥ 2 c_i`) -/

/-- Helper: `Mk.inUp c x = true` means `x = c ∨ x = .top`. -/
private theorem inUp_cases {k : Nat} {c x : Mk k} (h : Mk.inUp c x = true) :
    x = c ∨ x = .top := by
  simp only [Mk.inUp, Bool.or_eq_true, decide_eq_true_iff] at h; exact h

/-- Extract the positive-arm and negative-arm block representatives of a surviving internal `r`-join. -/
def intJoinArmRep {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) (r : Fin g.blocks)
    (wantSign : Bool) (q : Fin d.size) : Fin n :=
  let x0 := embed (padNeut p g.rep)
  if evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) = .atom (g.blockOrbit r) wantSign then
    wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q)
  else
    wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.rhs q)

theorem intJoinArmRep_inBlock {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hpr : IsTargetPruned (embed (padNeut p g.rep)) d) (r : Fin g.blocks)
    (q : Fin d.size) (hjq : d.isJoin q = true)
    (hint : isDIntPair r.val
      (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.lhs q))
      (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.rhs q)) = true)
    (wantSign : Bool) :
    g.inBlock r (intJoinArmRep g d r wantSign q) = true := by
  let x0 := embed (padNeut p g.rep)
  unfold intJoinArmRep
  have ⟨hau, hav, _⟩ := hpr.join_atoms q hjq
  cases hl : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) with
  | bot | top => rw [hl] at hau; cases hau
  | neut => rw [hl] at hint; cases hint
  | atom o1 s1 =>
      cases hr : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) with
      | bot | top => rw [hr] at hav; cases hav
      | neut => rw [hl, hr] at hint; cases hint
      | atom o2 s2 =>
          rw [hl, hr] at hint
          simp only [isDIntPair, decide_eq_true_eq] at hint
          have ho1 : o1 = g.blockOrbit r := Fin.ext hint.1
          have ho2 : o2 = g.blockOrbit r := Fin.ext hint.2.1
          subst ho1; subst ho2
          dsimp only [x0] at hl hr
          dsimp only; rw [hl]
          by_cases h1 : Mk.atom (g.blockOrbit r) s1 = .atom (g.blockOrbit r) wantSign
          · simp only [h1, ite_true]
            exact wireRepBlockRef_inBlock g d hpr r (Nat.le_of_lt q.isLt) (d.lhs q) s1 hl
          · simp only [h1, ite_false]
            exact wireRepBlockRef_inBlock g d hpr r (Nat.le_of_lt q.isLt) (d.rhs q) s2 hr

/-- Separate-sign singleton-active test for `IsLeafP` DAGs: given positive-sign equivalence `compP`
    and negative-sign equivalence `compN` respecting `aClsPosDag` and `aClsNegDag` gates
    respectively, every coordinate `j ∈ C_r` hits a surviving internal `r`-join whose `+` arm is
    in `compP j` AND whose `-` arm is in `compN j`. -/
theorem singleton_hits_internal_join_leafP {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hlp : d.IsLeafP) (r : Fin g.blocks)
    (hnondeg : 2 ≤ g.blocks ∨ 2 ≤ g.blockSize r)
    (compP compN : Fin n → Nat)
    (hcompP : ∀ i : Fin d.size,
      isMaaGate (embed (padNeut p g.rep)) d i = true →
      evalDagGate (embed (padNeut p g.rep)) d i.val i.isLt = .atom (g.blockOrbit r) false →
      compP (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)) =
      compP (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)))
    (hcompN : ∀ i : Fin d.size,
      isMaaGate (embed (padNeut p g.rep)) d i = true →
      evalDagGate (embed (padNeut p g.rep)) d i.val i.isLt = .atom (g.blockOrbit r) true →
      compN (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)) =
      compN (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)))
    (j : Fin n) (hj : g.inBlock r j = true) :
    ∃ q : Fin d.size,
      d.isJoin q = true ∧
      isDIntPair r.val
        (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.lhs q))
        (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.rhs q)) = true ∧
      compP (intJoinArmRep g d r false q) = compP j ∧
      compN (intJoinArmRep g d r true q) = compN j := by
  let x0 := embed (padNeut p g.rep)
  let xw := embed (padNeut p (singletonWord g j))
  have hrepj := g.inBlock_rep hj
  have hnd : ¬ g.disjointSupport (singletonWord g j) :=
    not_disjoint_of_supp_some g (g.inBlock_inB_false hj) (by simp [singletonWord, hrepj])
  have hnm : cellOfWord (singletonWord g j) ≠ some g := by
    rcases hnondeg with hb2 | hc2
    · let r' : Fin g.blocks := if r.val = 0 then ⟨1, by omega⟩ else ⟨0, g.hblocks_pos⟩
      have hrne : r' ≠ r := fun h => by
        have := congrArg Fin.val h; dsimp [r'] at this
        by_cases h0 : r.val = 0 <;> simp [h0] at this <;> omega
      have hne_j : g.repCoord r' ≠ j := fun h => by
        have h1 := g.repCoord_val r'; rw [h, hrepj] at h1
        injection h1 with hp; injection hp with ho _
        exact hrne (Fin.ext (by simpa [Cell.blockOrbit] using (congrArg (fun z : Fin k => z.val) ho).symm))
      exact not_match_of_support_diff g (i := g.repCoord r')
        (Or.inl ⟨by simp [singletonWord, hne_j], by rw [g.repCoord_val r']; intro h; cases h⟩)
    · have hex : ∃ j' ∈ g.blockList r, j' ≠ j := by
        rcases all_true_or_false (fun v : Fin n => decide (v = j)) (g.blockList r) with hall | ⟨j', hj', hne⟩
        · exfalso
          have h1 : (g.blockList r).countP (fun v => decide (v = j)) = g.blockSize r := by
            unfold Cell.blockSize; exact List.countP_eq_length.mpr hall
          have hnd_bl : (g.blockList r).Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
          have hm : j ∈ g.blockList r := List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩
          rw [countP_eq_beq_of_mem j _ hnd_bl hm] at h1; omega
        · exact ⟨j', hj', decide_eq_false_iff_not.mp hne⟩
      obtain ⟨j', hj', hne_j⟩ := hex
      have hj'b := (List.mem_filter.mp hj').2
      exact not_match_of_support_diff g (i := j')
        (Or.inl ⟨by simp [singletonWord, hne_j], by rw [g.inBlock_rep hj'b]; intro h; cases h⟩)
  have hbot : evalDag xw d = .bot := hd.bot_off (singletonWord g j) hnm hnd
  let activeFor (s : Bool) (v : Fin n) : Bool :=
    if s then decide (compN v = compN j) else decide (compP v = compP j)
  let goodGate (i : Fin d.size) : Bool :=
    let v0 := evalDagGate x0 d i.val i.isLt
    let vw := evalDagGate xw d i.val i.isLt
    if v0 = .top then Mk.inUp .neut vw
    else match v0 with
      | .atom o s =>
          if o.val = r.val ∧ activeFor s (wireRepBlockGate g d r i.val i.isLt) = true then true
          else decide (vw = .neut)
      | _ => decide (vw = .neut)
  have hfail : ∃ i : Fin d.size, goodGate i = false := by
    obtain ⟨o, fo, ho⟩ := hd.pruned.out_gate
    refine ⟨o, ?_⟩
    have ho0 : evalDagGate x0 d o.val o.isLt = .top := by
      have ht := hd.pruned.eval_top; unfold evalDag at ht; rw [ho] at ht
      exact (Mk.invPBool_eq_top_iff fo _).mp ht
    have how : evalDagGate xw d o.val o.isLt = .bot := by
      unfold evalDag at hbot; rw [ho] at hbot
      exact (Mk.invPBool_eq_bot_iff fo _).mp hbot
    simp [goodGate, ho0, how, Mk.inUp]
  have hmin : ∀ (t : Nat) (ht : t ≤ d.size),
      (∃ i : Fin d.size, i.val < t ∧ goodGate i = false) →
      ∃ q : Fin d.size, q.val < t ∧ goodGate q = false ∧
        ∀ i : Fin d.size, i.val < q.val → goodGate i = true := by
    intro t; induction t with
    | zero => intro _ ⟨i, h, _⟩; exact absurd h (Nat.not_lt_zero _)
    | succ t ih =>
        intro ht hex
        by_cases hprev : (List.finRange d.size).any (fun i => decide (i.val < t) && !goodGate i) = true
        · obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hprev
          simp only [Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true'] at hi
          obtain ⟨q, hqt, hqf, hqmin⟩ := ih (Nat.le_of_lt ht) ⟨i, hi.1, hi.2⟩
          exact ⟨q, Nat.lt_succ_of_lt hqt, hqf, hqmin⟩
        · obtain ⟨i, hilt, hif⟩ := hex
          have heq : i.val = t := by
            by_cases hlt : i.val < t
            · exfalso; exact hprev (List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [hlt, hif]⟩)
            · omega
          refine ⟨i, hilt, hif, fun u hu => ?_⟩
          cases hgu : goodGate u with
          | true => rfl
          | false =>
              exfalso; exact hprev (List.any_eq_true.mpr ⟨u, List.mem_finRange u, by simp [show u.val < t by omega, hgu]⟩)
  obtain ⟨q, _, hqf, hqmin⟩ := hmin d.size (Nat.le_refl _) (by obtain ⟨i, hi⟩ := hfail; exact ⟨i, i.isLt, hi⟩)
  -- Helper: any leaf-P ref `< q` evaluates to `.neut` unless it targets `.top` (in `↑e`) or `(r, s)` with `activeFor s`.
  have href_lp_inv : ∀ (ref : DagRef (n + p) q.val), ref.isLeafP →
      let v0 := evalDagRef x0 d (Nat.le_of_lt q.isLt) ref
      let vw := evalDagRef xw d (Nat.le_of_lt q.isLt) ref
      (v0 = .top → Mk.inUp .neut vw = true) ∧
      (v0 = .neut → vw = .neut) ∧
      (∀ o s, v0 = .atom o s →
        (o.val = r.val ∧ activeFor s (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) ref) = true) ∨ vw = .neut) := by
    intro ref hrlp; cases ref with
    | inp v f =>
        simp only [evalDagRef, x0, xw, embed, padNeut, wireRepBlockRef]
        by_cases hv : v.val < n
        · simp only [hv, dite_true]
          refine ⟨(fun ht => by
            exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (embedAtom_isCarrierAtom (g.rep ⟨v.val, hv⟩))
            rw [ht] at ha; cases ha), ?_, ?_⟩
          · intro hneut
            by_cases hvj : (⟨v.val, hv⟩ : Fin n) = j
            · exfalso; rw [hvj, hrepj, embedAtom, Mk.invPBool_atom] at hneut; cases hneut
            · simp [singletonWord, hvj, embedAtom, Mk.invPBool_neut]
          · intro o s hat
            by_cases hvj : (⟨v.val, hv⟩ : Fin n) = j
            · rw [hvj, hrepj, embedAtom, Mk.invPBool_atom] at hat
              injection hat with ho _
              left; refine ⟨congrArg Fin.val ho.symm, ?_⟩
              rw [hvj]; cases s <;> simp [activeFor]
            · right; simp [singletonWord, hvj, embedAtom, Mk.invPBool_neut]
        · simp only [hv, dite_false, embedAtom, Mk.invPBool_neut]
          exact ⟨(fun h => nomatch h), (fun _ => trivial), (fun _ _ h => nomatch h)⟩
    | gate u f =>
        have hff : f = false := hrlp
        subst hff
        have hgu := hqmin ⟨u.val, Nat.lt_trans u.isLt q.isLt⟩ u.isLt
        dsimp only [goodGate] at hgu
        simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false, wireRepBlockRef]
        cases h0 : evalDagGate x0 d u.val (Nat.lt_trans u.isLt q.isLt) with
        | bot => exact absurd h0 (hd.pruned.no_bot ⟨u.val, Nat.lt_trans u.isLt q.isLt⟩)
        | top =>
            rw [h0] at hgu; simp only [ite_true] at hgu
            exact ⟨(fun _ => hgu), (fun h => nomatch h), (fun _ _ h => nomatch h)⟩
        | neut =>
            rw [h0] at hgu
            have hnt : Mk.neut ≠ (Mk.top : Mk k) := fun h => nomatch h
            simp only [hnt, ite_false, decide_eq_true_iff] at hgu
            exact ⟨(fun h => nomatch h), (fun _ => hgu), (fun _ _ h => nomatch h)⟩
        | atom o s =>
            rw [h0] at hgu
            have hnt : Mk.atom o s ≠ (Mk.top : Mk k) := fun h => nomatch h
            simp only [hnt, ite_false] at hgu
            refine ⟨(fun h => nomatch h), (fun h => nomatch h), fun o' s' hat => ?_⟩
            injection hat with ho hs; subst ho; subst hs
            by_cases hcond : o.val = r.val ∧ activeFor s (wireRepBlockGate g d r u.val (Nat.lt_trans u.isLt q.isLt)) = true
            · exact Or.inl hcond
            · simp only [hcond, ite_false, decide_eq_true_iff] at hgu; exact Or.inr hgu
  have hlu := href_lp_inv (d.lhs q) (hlp.1 q).1
  have hrv := href_lp_inv (d.rhs q) (hlp.1 q).2
  rcases pruned_gate_cases hd.pruned q with ⟨hjq, htq⟩ | ⟨hmtt, htq⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
  · -- Surviving join `q`: both arms evaluate to `≠ .neut` at `xw`, so both are active in block `r` with opposite signs!
    dsimp only [goodGate] at hqf; rw [htq] at hqf; simp only [ite_true] at hqf
    rw [evalDagGate_eq xw d q, hjq] at hqf; simp only [ite_true] at hqf
    have ⟨hnu, hnv⟩ := Mk.inUp_join_false (c := .neut) trivial hqf
    have hu_ne : evalDagRef xw d (Nat.le_of_lt q.isLt) (d.lhs q) ≠ .neut := fun h => by rw [h] at hnu; simp [Mk.inUp] at hnu
    have hv_ne : evalDagRef xw d (Nat.le_of_lt q.isLt) (d.rhs q) ≠ .neut := fun h => by rw [h] at hnv; simp [Mk.inUp] at hnv
    have ⟨hau, hav, hne⟩ := hd.pruned.join_atoms q hjq
    cases hu0 : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) with
    | bot | top => rw [hu0] at hau; cases hau
    | neut => exact absurd (hlu.2.1 hu0) hu_ne
    | atom o1 s1 =>
        cases hv0 : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) with
        | bot | top => rw [hv0] at hav; cases hav
        | neut => exact absurd (hrv.2.1 hv0) hv_ne
        | atom o2 s2 =>
            rcases hlu.2.2 o1 s1 hu0 with ⟨ho1, ha1⟩ | he1
            · rcases hrv.2.2 o2 s2 hv0 with ⟨ho2, ha2⟩ | he2
              · have hsne : s1 ≠ s2 := fun hs => hne (by rw [hu0, hv0, hs]; congr 1; exact Fin.ext (ho1.trans ho2.symm))
                have ho1' : o1 = g.blockOrbit r := Fin.ext ho1
                have ho2' : o2 = g.blockOrbit r := Fin.ext ho2
                subst ho1'; subst ho2'
                refine ⟨q, hjq, ?_, ?_, ?_⟩
                · rw [hu0, hv0]; simp [isDIntPair, Cell.blockOrbit, hsne]
                · dsimp only [x0] at hu0; unfold intJoinArmRep; dsimp only; rw [hu0]
                  cases s1 with
                  | false =>
                      simp only [ite_true]
                      simp only [activeFor, Bool.false_eq_true, ite_false, decide_eq_true_iff] at ha1; exact ha1
                  | true =>
                      have hs2 : s2 = false := by cases s2; rfl; exact absurd rfl hsne
                      subst hs2
                      have hne' : Mk.atom (g.blockOrbit r) true ≠ .atom (g.blockOrbit r) false := fun h => by cases h
                      simp only [hne', ite_false]
                      simp only [activeFor, Bool.false_eq_true, ite_false, decide_eq_true_iff] at ha2; exact ha2
                · dsimp only [x0] at hu0; unfold intJoinArmRep; dsimp only; rw [hu0]
                  cases s1 with
                  | true =>
                      simp only [ite_true]
                      simp only [activeFor, ite_true, decide_eq_true_iff] at ha1; exact ha1
                  | false =>
                      have hs2 : s2 = true := by cases s2; exact absurd rfl hsne; rfl
                      subst hs2
                      have hne' : Mk.atom (g.blockOrbit r) false ≠ .atom (g.blockOrbit r) true := fun h => by cases h
                      simp only [hne', ite_false]
                      simp only [activeFor, ite_true, decide_eq_true_iff] at ha2; exact ha2
              · exact absurd he2 hv_ne
            · exact absurd he1 hu_ne
  · -- `M_tt` impossible
    exfalso
    simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmtt
    dsimp only [goodGate] at hqf; rw [htq] at hqf; simp only [ite_true] at hqf
    rw [evalDagGate_eq xw d q, hmtt.1.1] at hqf; simp only [Bool.false_eq_true, ite_false] at hqf
    rw [Mk.inUp_meet .neut _ _ trivial, hlu.1 hmtt.1.2, hrv.1 hmtt.2] at hqf; cases hqf
  · -- `M_ta` impossible
    exfalso
    simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
    have hq_ev0 : evalDagGate x0 d q.val q.isLt =
        Mk.meet (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q))
                (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q)) := by
      rw [evalDagGate_eq x0 d q, hmta.1]; rfl
    have hq_evw : evalDagGate xw d q.val q.isLt =
        Mk.meet (evalDagRef xw d (Nat.le_of_lt q.isLt) (d.lhs q))
                (evalDagRef xw d (Nat.le_of_lt q.isLt) (d.rhs q)) := by
      rw [evalDagGate_eq xw d q, hmta.1]; rfl
    rcases hmta.2 with ⟨hu_top, hv_at⟩ | ⟨hu_at, hv_top⟩
    · rw [hu_top, Mk.meet_top_left] at hq_ev0
      have htop_w := hlu.1 hu_top
      have hrep_eq : wireRepBlockGate g d r q.val q.isLt = wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.rhs q) := by
        rw [wireRepBlockGate_eq, hu_top]; simp
      have hv_at' := (Mk.isCarrierAtom_iff_bool _).mpr hv_at
      cases hv0 : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) with
      | bot | top => rw [hv0] at hv_at'; cases hv_at'
      | neut =>
          rw [hv0] at hq_ev0
          have hw_e : evalDagGate xw d q.val q.isLt = .neut := by
            rw [hq_evw, hrv.2.1 hv0]
            rcases inUp_cases htop_w with h | h <;> rw [h]
            · exact Mk.meet_self _
            · exact Mk.meet_top_left _
          dsimp only [goodGate] at hqf; rw [hq_ev0, hw_e] at hqf
          have hnt : Mk.neut ≠ (Mk.top : Mk k) := fun h => nomatch h
          simp [hnt] at hqf
      | atom o s =>
          rw [hv0] at hq_ev0
          dsimp only [goodGate] at hqf; rw [hq_ev0, hrep_eq] at hqf
          have hnt : Mk.atom o s ≠ (Mk.top : Mk k) := fun h => nomatch h
          simp only [hnt, ite_false] at hqf
          rcases hrv.2.2 o s hv0 with hact | he
          · simp [hact] at hqf
          · have hw_e : evalDagGate xw d q.val q.isLt = .neut := by
              rw [hq_evw, he]
              rcases inUp_cases htop_w with h | h <;> rw [h]
              · exact Mk.meet_self _
              · exact Mk.meet_top_left _
            by_cases hcond : o.val = r.val ∧ activeFor s (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.rhs q)) = true
            · simp [hcond] at hqf
            · simp [hcond, hw_e] at hqf
    · rw [hv_top, Mk.meet_top_right] at hq_ev0
      have htop_w := hrv.1 hv_top
      have hu_at' := (Mk.isCarrierAtom_iff_bool _).mpr hu_at
      have hu_nt : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) ≠ .top := by
        intro h; rw [h] at hu_at'; cases hu_at'
      have hrep_eq : wireRepBlockGate g d r q.val q.isLt = wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q) := by
        dsimp only [x0] at hu_nt; rw [wireRepBlockGate_eq]; simp [hu_nt]
      cases hu0 : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) with
      | bot | top => rw [hu0] at hu_at'; cases hu_at'
      | neut =>
          rw [hu0] at hq_ev0
          have hw_e : evalDagGate xw d q.val q.isLt = .neut := by
            rw [hq_evw, hlu.2.1 hu0]
            rcases inUp_cases htop_w with h | h <;> rw [h]
            · exact Mk.meet_self _
            · exact Mk.meet_top_right _
          dsimp only [goodGate] at hqf; rw [hq_ev0, hw_e] at hqf
          have hnt : Mk.neut ≠ (Mk.top : Mk k) := fun h => nomatch h
          simp [hnt] at hqf
      | atom o s =>
          rw [hu0] at hq_ev0
          dsimp only [goodGate] at hqf; rw [hq_ev0, hrep_eq] at hqf
          have hnt : Mk.atom o s ≠ (Mk.top : Mk k) := fun h => nomatch h
          simp only [hnt, ite_false] at hqf
          rcases hlu.2.2 o s hu0 with hact | he
          · simp [hact] at hqf
          · have hw_e : evalDagGate xw d q.val q.isLt = .neut := by
              rw [hq_evw, he]
              rcases inUp_cases htop_w with h | h <;> rw [h]
              · exact Mk.meet_self _
              · exact Mk.meet_top_right _
            by_cases hcond : o.val = r.val ∧ activeFor s (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q)) = true
            · simp [hcond] at hqf
            · simp [hcond, hw_e] at hqf
  · -- `M_aa` impossible
    exfalso
    have hmaa0 := hmaa
    simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
    have hq_ev0 : evalDagGate x0 d q.val q.isLt = evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) := by
      rw [evalDagGate_eq x0 d q, hmaa.1.1.1]; simp only [Bool.false_eq_true, ite_false]
      rw [hmaa.2, Mk.meet_self]
    have hq_evw : evalDagGate xw d q.val q.isLt =
        Mk.meet (evalDagRef xw d (Nat.le_of_lt q.isLt) (d.lhs q))
                (evalDagRef xw d (Nat.le_of_lt q.isLt) (d.rhs q)) := by
      rw [evalDagGate_eq xw d q, hmaa.1.1.1]; rfl
    have hv_at' := (Mk.isCarrierAtom_iff_bool _).mpr hmaa.1.2
    have hu_nt : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) ≠ .top := by
      rw [hmaa.2]; intro h; rw [h] at hv_at'; cases hv_at'
    have hrep_eq : wireRepBlockGate g d r q.val q.isLt = wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q) := by
      dsimp only [x0] at hu_nt; rw [wireRepBlockGate_eq]; simp [hu_nt]
    cases hv0 : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) with
    | bot | top => rw [hv0] at hv_at'; cases hv_at'
    | neut =>
        have hu0 : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) = .neut := hmaa.2.trans hv0
        rw [hv0] at hq_ev0
        have hw_e : evalDagGate xw d q.val q.isLt = .neut := by
          rw [hq_evw, hlu.2.1 hu0, hrv.2.1 hv0, Mk.meet_self]
        dsimp only [goodGate] at hqf; rw [hq_ev0, hw_e] at hqf
        have hnt : Mk.neut ≠ (Mk.top : Mk k) := fun h => nomatch h
        simp [hnt] at hqf
    | atom o s =>
        have hu0 : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) = .atom o s := hmaa.2.trans hv0
        rw [hv0] at hq_ev0
        dsimp only [goodGate] at hqf; rw [hq_ev0, hrep_eq] at hqf
        have hnt : Mk.atom o s ≠ (Mk.top : Mk k) := fun h => nomatch h
        simp only [hnt, ite_false] at hqf
        by_cases hcond : o.val = r.val ∧ activeFor s (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q)) = true
        · simp [hcond] at hqf
        · simp only [hcond, ite_false, decide_eq_false_iff_not] at hqf
          have hl_e : evalDagRef xw d (Nat.le_of_lt q.isLt) (d.lhs q) = .neut := by
            rcases hlu.2.2 o s hu0 with hact | he
            · exact absurd hact hcond
            · exact he
          have hr_e : evalDagRef xw d (Nat.le_of_lt q.isLt) (d.rhs q) = .neut := by
            rcases hrv.2.2 o s hv0 with ⟨hor, har⟩ | he
            · exfalso
              have ho_eq : o = g.blockOrbit r := Fin.ext hor
              subst ho_eq
              have hsame : activeFor s (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q)) =
                           activeFor s (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.rhs q)) := by
                cases s with
                | false => simp only [activeFor, Bool.false_eq_true, ite_false, hcompP q hmaa0 hq_ev0]
                | true => simp only [activeFor, ite_true, hcompN q hmaa0 hq_ev0]
              exact hcond ⟨hor, hsame.trans har⟩
            · exact he
          exact hqf (by rw [hq_evw, hl_e, hr_e, Mk.meet_self])

/-- Helper: if a list `L` maps surjectively onto a list of `M` active colors and `L.length = M`,
    then the map is injective on `L`. -/
private theorem surjective_same_len_inj {α : Type} [DecidableEq α] (bound : Nat)
    (V : List α) (comp : α → Nat) (L : List (Fin m)) (f : Fin m → α)
    (hsurj : ∀ c ∈ List.range bound, V.any (fun v => decide (comp v = c)) = true →
      ∃ q ∈ L, comp (f q) = c)
    (hlen : L.length = numActiveColors bound V comp) :
    ∀ q1 ∈ L, ∀ q2 ∈ L, comp (f q1) = comp (f q2) → q1 = q2 := by
  intro q1 hq1 q2 hq2 hceq
  by_cases hne : q1 = q2
  · exact hne
  · exfalso
    -- Every active color is still hit by `L.filter (fun q => decide (q ≠ q2))` (which has length `< L.length`).
    let L' := L.filter (fun q => decide (q ≠ q2))
    have hlt_len : L'.length < L.length := by
      have hle := List.length_filter_le (fun q => decide (q ≠ q2)) L
      -- Removing `q2 ∈ L` strictly decreases length.
      have hrec : ∀ (xs : List (Fin m)), q2 ∈ xs → (xs.filter (fun q => decide (q ≠ q2))).length < xs.length := by
        intro xs hmem; induction xs with
        | nil => cases hmem
        | cons x xs ih =>
            by_cases hx : x = q2
            · subst hx
              have hdec : decide (x ≠ x) = false := decide_eq_false (fun h => h rfl)
              simp only [List.filter_cons, hdec, Bool.false_eq_true, ite_false, List.length_cons]
              have := List.length_filter_le (fun q => decide (q ≠ x)) xs; omega
            · cases hmem with
              | head => exact absurd rfl hx
              | tail _ htl =>
                  have hdec : decide (x ≠ q2) = true := decide_eq_true hx
                  simp only [List.filter_cons, hdec, ite_true, List.length_cons]
                  have := ih htl; omega
      exact hrec L hq2
    -- Count active colors ≤ `L'.length` via `sumNat`.
    have hact_le : numActiveColors bound V comp ≤ L'.length := by
      unfold numActiveColors
      rw [countP_eq_sumNat]
      have h1 : sumNat (fun c => if V.any (fun v => decide (comp v = c)) then 1 else 0) (List.range bound) ≤
          sumNat (fun c => sumNat (fun q => if comp (f q) = c then 1 else 0) L') (List.range bound) := by
        apply sumNat_le; intro c hc
        cases ha : V.any (fun v => decide (comp v = c)) with
        | false => exact Nat.zero_le _
        | true =>
            simp only [ite_true]
            obtain ⟨q, hqL, hqc⟩ := hsurj c hc ha
            have hq' : ∃ q' ∈ L', comp (f q') = c := by
              by_cases hqq2 : q = q2
              · subst hqq2
                exact ⟨q1, List.mem_filter.mpr ⟨hq1, decide_eq_true_iff.mpr hne⟩, hceq.trans hqc⟩
              · exact ⟨q, List.mem_filter.mpr ⟨hqL, decide_eq_true_iff.mpr hqq2⟩, hqc⟩
            obtain ⟨q', hq'm, hq'c⟩ := hq'
            have h1' : 1 = (if comp (f q') = c then 1 else 0) := by simp [hq'c]
            exact Nat.le_trans (Nat.le_of_eq h1') (single_le_sumNat (fun q => if comp (f q) = c then 1 else 0) L' hq'm)
      rw [sumNat_swap] at h1
      have h2 : sumNat (fun q => sumNat (fun c => if comp (f q) = c then 1 else 0) (List.range bound)) L' ≤
          sumNat (fun _ => 1) L' := by
        apply sumNat_le; intro q _
        have hcongr : sumNat (fun c => if comp (f q) = c then 1 else 0) (List.range bound) =
            sumNat (fun c => if c = comp (f q) then 1 else 0) (List.range bound) :=
          sumNat_congr _ _ _ (fun c _ => by
            by_cases h : comp (f q) = c
            · rw [h]
            · have h' : c ≠ comp (f q) := Ne.symm h; simp [h, h'])
        rw [hcongr, sumNat_ite_eq (comp (f q)) 1 _ (nodup_range_cf bound)]
        split <;> omega
      rw [sumNat_const, Nat.one_mul] at h2
      omega
    omega

/-- **Lemma J1 (Separate-Sign Occupied-Block Bound for `IsLeafP` DAGs)**:
    For every occupied block `r` (when `b ≥ 2` or `c_r ≥ 2`),
    - `c_r ≤ a_r^+ + d_r`, `c_r ≤ a_r^- + d_r`, and `2 * c_r ≤ a_r + 2 * d_r`;
    - equality `a_r + 2 * d_r = 2 * c_r` forces `d_r = 1`;
    - `2 ≤ d_r` implies `2 * c_r + 1 ≤ a_r + 2 * d_r` (and `4 ≤ a_r + 2 * d_r` when `c_r = 1`). -/
theorem lemma_J1_block_contrib_leafP {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hlp : d.IsLeafP) (r : Fin g.blocks)
    (hnondeg : 2 ≤ g.blocks ∨ 2 ≤ g.blockSize r) :
    (g.blockSize r ≤ aClsPosDag g d r + dIntDag g d r) ∧
    (g.blockSize r ≤ aClsNegDag g d r + dIntDag g d r) ∧
    (2 * g.blockSize r ≤ aClsDag g d r + 2 * dIntDag g d r) ∧
    (aClsDag g d r + 2 * dIntDag g d r = 2 * g.blockSize r → dIntDag g d r = 1) ∧
    (2 ≤ dIntDag g d r → 2 * g.blockSize r + 1 ≤ aClsDag g d r + 2 * dIntDag g d r) ∧
    (2 ≤ dIntDag g d r → g.blockSize r = 1 → 4 ≤ aClsDag g d r + 2 * dIntDag g d r) := by
  let x0 := embed (padNeut p g.rep)
  let V := g.blockList r
  have hV_nd : V.Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
  let posGates := (List.finRange d.size).filter (fun i =>
    isMaaGate x0 d i && decide (evalDagGate x0 d i.val i.isLt = .atom (g.blockOrbit r) false))
  let negGates := (List.finRange d.size).filter (fun i =>
    isMaaGate x0 d i && decide (evalDagGate x0 d i.val i.isLt = .atom (g.blockOrbit r) true))
  let intJoins := (List.finRange d.size).filter (fun i =>
    d.isJoin i && isDIntPair r.val
      (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
      (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)))
  have hpos_len : posGates.length = aClsPosDag g d r := length_filter_eq_countP _ _
  have hneg_len : negGates.length = aClsNegDag g d r := length_filter_eq_countP _ _
  have hint_len : intJoins.length = dIntDag g d r := length_filter_eq_countP _ _
  let posEdges := posGates.map (fun i =>
    (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i),
     wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)))
  let negEdges := negGates.map (fun i =>
    (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i),
     wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)))
  let compP := ufRun (fun v : Fin n => v.val) posEdges
  let compN := ufRun (fun v : Fin n => v.val) negEdges
  let tP := numActiveColors n V compP
  let tN := numActiveColors n V compN
  have hcr_le_P : g.blockSize r ≤ tP + aClsPosDag g d r := by
    have h1 := ufRun_numActiveColors_le n V posEdges (fun v : Fin n => v.val)
    rw [numActiveColors_init_fin V hV_nd, List.length_map, hpos_len] at h1
    exact h1
  have hcr_le_N : g.blockSize r ≤ tN + aClsNegDag g d r := by
    have h1 := ufRun_numActiveColors_le n V negEdges (fun v : Fin n => v.val)
    rw [numActiveColors_init_fin V hV_nd, List.length_map, hneg_len] at h1
    exact h1
  have hcompP_maa : ∀ i : Fin d.size, isMaaGate x0 d i = true →
      evalDagGate x0 d i.val i.isLt = .atom (g.blockOrbit r) false →
      compP (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)) =
      compP (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)) := by
    intro i hm hev
    have hi : i ∈ posGates := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hm, hev]⟩
    exact ufRun_eq_of_mem posEdges (fun v : Fin n => v.val) _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  have hcompN_maa : ∀ i : Fin d.size, isMaaGate x0 d i = true →
      evalDagGate x0 d i.val i.isLt = .atom (g.blockOrbit r) true →
      compN (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)) =
      compN (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)) := by
    intro i hm hev
    have hi : i ∈ negGates := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hm, hev]⟩
    exact ufRun_eq_of_mem negEdges (fun v : Fin n => v.val) _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  -- Surjectivity of `intJoins` onto active colors of both `compP` and `compN`.
  have hsurjP : ∀ c ∈ List.range n, V.any (fun v => decide (compP v = c)) = true →
      ∃ q ∈ intJoins, compP (intJoinArmRep g d r false q) = c := by
    intro c _ ha
    obtain ⟨j, hjV, hjc⟩ := List.any_eq_true.mp ha
    have hjb := (List.mem_filter.mp hjV).2
    obtain ⟨q, hjq, hint, hP, _⟩ := singleton_hits_internal_join_leafP g d hd hlp r hnondeg compP compN hcompP_maa hcompN_maa j hjb
    exact ⟨q, List.mem_filter.mpr ⟨List.mem_finRange q, by dsimp only [x0]; simp [hjq, hint]⟩, hP.trans (decide_eq_true_iff.mp hjc)⟩
  have hsurjN : ∀ c ∈ List.range n, V.any (fun v => decide (compN v = c)) = true →
      ∃ q ∈ intJoins, compN (intJoinArmRep g d r true q) = c := by
    intro c _ ha
    obtain ⟨j, hjV, hjc⟩ := List.any_eq_true.mp ha
    have hjb := (List.mem_filter.mp hjV).2
    obtain ⟨q, hjq, hint, _, hN⟩ := singleton_hits_internal_join_leafP g d hd hlp r hnondeg compP compN hcompP_maa hcompN_maa j hjb
    exact ⟨q, List.mem_filter.mpr ⟨List.mem_finRange q, by dsimp only [x0]; simp [hjq, hint]⟩, hN.trans (decide_eq_true_iff.mp hjc)⟩
  have hle_of_surj : ∀ (comp : Fin n → Nat) (f : Fin d.size → Fin n),
      (∀ c ∈ List.range n, V.any (fun v => decide (comp v = c)) = true → ∃ q ∈ intJoins, comp (f q) = c) →
      numActiveColors n V comp ≤ dIntDag g d r := by
    intro comp f hsurj
    unfold numActiveColors; rw [countP_eq_sumNat, ← hint_len]
    have h1 : sumNat (fun c => if V.any (fun v => decide (comp v = c)) then 1 else 0) (List.range n) ≤
        sumNat (fun c => sumNat (fun q => if comp (f q) = c then 1 else 0) intJoins) (List.range n) := by
      apply sumNat_le; intro c hc
      cases ha : V.any (fun v => decide (comp v = c)) with
      | false => exact Nat.zero_le _
      | true =>
          simp only [ite_true]
          obtain ⟨q, hqm, hqc⟩ := hsurj c hc ha
          have h1' : 1 = (if comp (f q) = c then 1 else 0) := by simp [hqc]
          exact Nat.le_trans (Nat.le_of_eq h1') (single_le_sumNat (fun q => if comp (f q) = c then 1 else 0) intJoins hqm)
    rw [sumNat_swap] at h1
    have h2 : sumNat (fun q => sumNat (fun c => if comp (f q) = c then 1 else 0) (List.range n)) intJoins ≤
        sumNat (fun _ => 1) intJoins := by
      apply sumNat_le; intro q _
      have hcongr : sumNat (fun c => if comp (f q) = c then 1 else 0) (List.range n) =
          sumNat (fun c => if c = comp (f q) then 1 else 0) (List.range n) :=
        sumNat_congr _ _ _ (fun c _ => by
          by_cases h : comp (f q) = c
          · rw [h]
          · have h' : c ≠ comp (f q) := Ne.symm h; simp [h, h'])
      rw [hcongr, sumNat_ite_eq (comp (f q)) 1 _ (nodup_range_cf n)]
      split <;> omega
    rw [sumNat_const, Nat.one_mul] at h2; omega
  have htP_le_d : tP ≤ dIntDag g d r := hle_of_surj compP (intJoinArmRep g d r false) hsurjP
  have htN_le_d : tN ≤ dIntDag g d r := hle_of_surj compN (intJoinArmRep g d r true) hsurjN
  have htP_pos : 1 ≤ tP := by
    have hne : V ≠ [] := g.blockList_ne_nil r
    exact numActiveColors_pos_of_ne_nil hne compP (fun v _ => ufRun_bound n posEdges (fun v : Fin n => v.val) (fun z => z.isLt) v)
  have ha_eq : aClsDag g d r = aClsPosDag g d r + aClsNegDag g d r := rfl
  have h1 : g.blockSize r ≤ aClsPosDag g d r + dIntDag g d r := by omega
  have h2 : g.blockSize r ≤ aClsNegDag g d r + dIntDag g d r := by omega
  have h3 : 2 * g.blockSize r ≤ aClsDag g d r + 2 * dIntDag g d r := by omega
  have heq_d1 : aClsDag g d r + 2 * dIntDag g d r = 2 * g.blockSize r → dIntDag g d r = 1 := by
    intro heq
    have htP_eq : tP = dIntDag g d r := by omega
    have htN_eq : tN = dIntDag g d r := by omega
    by_cases hd1 : dIntDag g d r = 1
    · exact hd1
    · exfalso
      have hd2 : 2 ≤ dIntDag g d r := by omega
      have hinjP := surjective_same_len_inj n V compP intJoins (intJoinArmRep g d r false) hsurjP (hint_len.trans htP_eq.symm)
      have hinjN := surjective_same_len_inj n V compN intJoins (intJoinArmRep g d r true) hsurjN (hint_len.trans htN_eq.symm)
      -- Pick two distinct joins `q0 ≠ q1` in `intJoins`.
      have hlen_ge2 : 2 ≤ intJoins.length := by rw [hint_len]; exact hd2
      cases hIJ : intJoins with
      | nil => rw [hIJ] at hlen_ge2; simp at hlen_ge2
      | cons q0 rest =>
          cases hR : rest with
          | nil => rw [hIJ, hR] at hlen_ge2; simp at hlen_ge2
          | cons q1 _ =>
              have hq0m : q0 ∈ intJoins := by rw [hIJ]; exact List.Mem.head _
              have hq1m : q1 ∈ intJoins := by rw [hIJ, hR]; exact List.Mem.tail _ (List.Mem.head _)
              have hnd_ij : intJoins.Nodup := List.Pairwise.filter _ (List.nodup_finRange d.size)
              have hq01 : q0 ≠ q1 := by
                rw [hIJ, hR] at hnd_ij
                cases hnd_ij with
                | cons hnot _ => intro he; subst he; exact hnot q0 (List.Mem.head _) rfl
              let inU (v : Fin n) : Bool := decide (compP v = compP (intJoinArmRep g d r false q0))
              -- For every `v ∈ C_r`, `inU v = decide (compN v = compN (intJoinArmRep g d r true q0))`!
              have hPN_equiv : ∀ v : Fin n, g.inBlock r v = true →
                  inU v = decide (compN v = compN (intJoinArmRep g d r true q0)) := by
                intro v hvb
                obtain ⟨q, hjq, hint, hP, hN⟩ := singleton_hits_internal_join_leafP g d hd hlp r hnondeg compP compN hcompP_maa hcompN_maa v hvb
                have hqm : q ∈ intJoins := List.mem_filter.mpr ⟨List.mem_finRange q, by dsimp only [x0]; simp [hjq, hint]⟩
                dsimp only [inU]
                by_cases hqq0 : q = q0
                · subst hqq0; simp [← hP, ← hN]
                · have hneP : compP v ≠ compP (intJoinArmRep g d r false q0) := fun h =>
                    hqq0 (hinjP q hqm q0 hq0m (hP.trans h))
                  have hneN : compN v ≠ compN (intJoinArmRep g d r true q0) := fun h =>
                    hqq0 (hinjN q hqm q0 hq0m (hN.trans h))
                  simp [hneP, hneN]
              -- Apply `sign_flip_contradiction` on `inU`!
              have hq0_spec := (List.mem_filter.mp hq0m).2
              simp only [Bool.and_eq_true] at hq0_spec
              have hq1_spec := (List.mem_filter.mp hq1m).2
              simp only [Bool.and_eq_true] at hq1_spec
              have hj1m : intJoinArmRep g d r false q0 ∈ g.blockList r :=
                List.mem_filter.mpr ⟨List.mem_finRange _, intJoinArmRep_inBlock g d hd.pruned r q0 hq0_spec.1 hq0_spec.2 false⟩
              have hj2m : intJoinArmRep g d r false q1 ∈ g.blockList r :=
                List.mem_filter.mpr ⟨List.mem_finRange _, intJoinArmRep_inBlock g d hd.pruned r q1 hq1_spec.1 hq1_spec.2 false⟩
              have hU1 : inU (intJoinArmRep g d r false q0) = true := by simp [inU]
              have hU2 : inU (intJoinArmRep g d r false q1) = false := by
                simp only [inU, decide_eq_false_iff_not]
                intro h; exact hq01 (hinjP q1 hq1m q0 hq0m h).symm
              apply sign_flip_contradiction g d hd r inU ⟨_, hj1m, hU1⟩ ⟨_, hj2m, hU2⟩
              · intro i hm ⟨s, hev⟩
                have hm' := hm
                simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hm'
                have hlv : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) = .atom (g.blockOrbit r) s := by
                  rw [evalDagGate_eq x0 d i, hm'.1.1.1] at hev; simp only [Bool.false_eq_true, ite_false] at hev
                  rw [hm'.2, Mk.meet_self] at hev; exact hm'.2.trans hev
                have hrv' : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) = .atom (g.blockOrbit r) s := by
                  rw [← hm'.2]; exact hlv
                have hlb := wireRepBlockRef_inBlock g d hd.pruned r (Nat.le_of_lt i.isLt) (d.lhs i) s hlv
                have hrb := wireRepBlockRef_inBlock g d hd.pruned r (Nat.le_of_lt i.isLt) (d.rhs i) s hrv'
                cases s with
                | false => simp only [inU, hcompP_maa i hm hev]
                | true =>
                    rw [hPN_equiv _ hlb, hPN_equiv _ hrb, hcompN_maa i hm hev]
              · intro i hji hint
                have him : i ∈ intJoins := List.mem_filter.mpr ⟨List.mem_finRange i, by dsimp only [x0]; simp [hji, hint]⟩
                have ⟨hau, hav, _⟩ := hd.pruned.join_atoms i hji
                cases hl : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) with
                | bot | top => rw [hl] at hau; cases hau
                | neut => rw [hl] at hint; cases hint
                | atom o1 s1 =>
                    cases hr : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) with
                    | bot | top => rw [hr] at hav; cases hav
                    | neut => rw [hl, hr] at hint; cases hint
                    | atom o2 s2 =>
                        rw [hl, hr] at hint; simp only [isDIntPair, decide_eq_true_eq] at hint
                        have ho1 : o1 = g.blockOrbit r := Fin.ext hint.1
                        have ho2 : o2 = g.blockOrbit r := Fin.ext hint.2.1
                        subst ho1; subst ho2
                        have hlb := wireRepBlockRef_inBlock g d hd.pruned r (Nat.le_of_lt i.isLt) (d.lhs i) s1 hl
                        have hrb := wireRepBlockRef_inBlock g d hd.pruned r (Nat.le_of_lt i.isLt) (d.rhs i) s2 hr
                        -- One arm is `intJoinArmRep ... false i`, the other is `intJoinArmRep ... true i`.
                        cases s1 with
                        | false =>
                            have hs2 : s2 = true := by cases s2; exact absurd rfl hint.2.2; rfl
                            subst hs2
                            have h1p : intJoinArmRep g d r false i = wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i) := by
                              dsimp only [x0] at hl; unfold intJoinArmRep; dsimp only; rw [hl]; simp
                            have h1n : intJoinArmRep g d r true i = wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i) := by
                              dsimp only [x0] at hl; unfold intJoinArmRep; dsimp only; rw [hl]
                              have hne : Mk.atom (g.blockOrbit r) false ≠ .atom (g.blockOrbit r) true := fun h => by cases h
                              simp [hne]
                            rw [hPN_equiv _ hrb, ← h1p, ← h1n]; dsimp only [inU]
                            by_cases hi0 : i = q0
                            · subst hi0; simp
                            · have hp : compP (intJoinArmRep g d r false i) ≠ compP (intJoinArmRep g d r false q0) := fun h => hi0 (hinjP i him q0 hq0m h)
                              have hn : compN (intJoinArmRep g d r true i) ≠ compN (intJoinArmRep g d r true q0) := fun h => hi0 (hinjN i him q0 hq0m h)
                              simp [hp, hn]
                        | true =>
                            have hs2 : s2 = false := by cases s2; rfl; exact absurd rfl hint.2.2
                            subst hs2
                            have h1n : intJoinArmRep g d r true i = wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i) := by
                              dsimp only [x0] at hl; unfold intJoinArmRep; dsimp only; rw [hl]; simp
                            have h1p : intJoinArmRep g d r false i = wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i) := by
                              dsimp only [x0] at hl; unfold intJoinArmRep; dsimp only; rw [hl]
                              have hne : Mk.atom (g.blockOrbit r) true ≠ .atom (g.blockOrbit r) false := fun h => by cases h
                              simp [hne]
                            rw [hPN_equiv _ hlb, ← h1p, ← h1n]; dsimp only [inU]
                            by_cases hi0 : i = q0
                            · subst hi0; simp
                            · have hp : compP (intJoinArmRep g d r false i) ≠ compP (intJoinArmRep g d r false q0) := fun h => hi0 (hinjP i him q0 hq0m h)
                              have hn : compN (intJoinArmRep g d r true i) ≠ compN (intJoinArmRep g d r true q0) := fun h => hi0 (hinjN i him q0 hq0m h)
                              simp [hp, hn]
  refine ⟨h1, h2, h3, heq_d1, ?_, ?_⟩
  · intro hd2
    by_cases heq : aClsDag g d r + 2 * dIntDag g d r = 2 * g.blockSize r
    · have := heq_d1 heq; omega
    · omega
  · intro hd2 _
    omega

/-! ### 3. Base `leaf-P` lower bound (`D_0`) and `h = 0` sharpening (`D_0 + 1`) -/

/-- Base `leaf-P` lower bound for `b ≥ 2`: `leafPBaseD0 g ≤ d.size` (all `p : Nat`). -/
theorem leafP_base_lower_b_ge2 {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hlp : d.IsLeafP) (hb : 2 ≤ g.blocks) :
    leafPBaseD0 g ≤ d.size := by
  let x0 := embed (padNeut p g.rep)
  have hx0 : ∀ v, Mk.isCarrierAtom (x0 v) := fun _ => embedAtom_isCarrierAtom _
  obtain ⟨o, fo, ho⟩ := hd.pruned.out_gate
  have ⟨_, hsz⟩ := lemma_I2_top_gate_accounting hx0 hd.pruned ho
  dsimp only [x0] at hsz
  have hJ := pruned_J_decomp g d hd.pruned
  have hA := pruned_A_decomp g d
  have hJpos := pruned_joins_pos hx0 hd.pruned
  have hcr := lemma_I5_cross_joins_ge g d hd
  have hblks : 2 * g.mLen ≤ sumNat (aClsDag g d) (List.finRange g.blocks) +
      2 * sumNat (dIntDag g d) (List.finRange g.blocks) := by
    rw [← g.sum_blockSize, ← sumNat_mul_left, ← sumNat_mul_left, ← sumNat_add]
    apply sumNat_le; intro r _
    exact (lemma_J1_block_contrib_leafP g d hd hlp r (Or.inl hb)).2.2.1
  have hmb : g.blocks ≤ g.mLen := g.blocks_le_mLen
  have hmul : g.blocks * (g.blocks - 1) + g.blocks = g.blocks * g.blocks := by
    calc g.blocks * (g.blocks - 1) + g.blocks = g.blocks * (g.blocks - 1) + g.blocks * 1 := by simp
      _ = g.blocks * ((g.blocks - 1) + 1) := (Nat.mul_add _ _ _).symm
      _ = g.blocks * g.blocks := by rw [Nat.sub_add_cancel g.hblocks_pos]
  have h2b : 2 * g.blocks * g.blocks = 2 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
  have hb2 : 1 ≤ g.blocks * g.blocks := by
    have : 2 * 2 ≤ g.blocks * g.blocks := Nat.mul_le_mul hb hb; omega
  unfold leafPBaseD0
  by_cases hh : g.hLen = 0
  · simp only [hh, Nat.not_le_of_lt (Nat.zero_lt_one), ite_false]; omega
  · have hh1 : 1 ≤ g.hLen := by omega
    simp only [hh1, ite_true]
    have hneut := (lemma_I4_neutral_contrib g d hd hh1).1
    omega

/-- `h = 0` last-join sharpening for `leaf-P` DAGs with `b ≥ 2`: `leafPBaseD0 g + 1 ≤ d.size` (all `p`). -/
theorem leafP_h0_lower_b_ge2 {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hlp : d.IsLeafP) (hb : 2 ≤ g.blocks) (hh : g.hLen = 0) :
    leafPBaseD0 g + 1 ≤ d.size := by
  let x0 := embed (padNeut p g.rep)
  have hx0 : ∀ v, Mk.isCarrierAtom (x0 v) := fun _ => embedAtom_isCarrierAtom _
  obtain ⟨o, fo, ho⟩ := hd.pruned.out_gate
  have ⟨_, hsz⟩ := lemma_I2_top_gate_accounting hx0 hd.pruned ho
  dsimp only [x0] at hsz
  have hJ := pruned_J_decomp g d hd.pruned
  have hA := pruned_A_decomp g d
  have hJpos := pruned_joins_pos hx0 hd.pruned
  have hcr := lemma_I5_cross_joins_ge g d hd
  have hblks : 2 * g.mLen ≤ sumNat (aClsDag g d) (List.finRange g.blocks) +
      2 * sumNat (dIntDag g d) (List.finRange g.blocks) := by
    rw [← g.sum_blockSize, ← sumNat_mul_left, ← sumNat_mul_left, ← sumNat_add]
    apply sumNat_le; intro r _
    exact (lemma_J1_block_contrib_leafP g d hd hlp r (Or.inl hb)).2.2.1
  have hmb : g.blocks ≤ g.mLen := g.blocks_le_mLen
  have hmul : g.blocks * (g.blocks - 1) + g.blocks = g.blocks * g.blocks := by
    calc g.blocks * (g.blocks - 1) + g.blocks = g.blocks * (g.blocks - 1) + g.blocks * 1 := by simp
      _ = g.blocks * ((g.blocks - 1) + 1) := (Nat.mul_add _ _ _).symm
      _ = g.blocks * g.blocks := by rw [Nat.sub_add_cancel g.hblocks_pos]
  have h2b : 2 * g.blocks * g.blocks = 2 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
  have hD0 : leafPBaseD0 g = 2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) - 1 := by
    unfold leafPBaseD0; simp [hh]
  by_cases he : eBDag g d = 0
  · by_cases heq : d.size = leafPBaseD0 g
    · exfalso
      have hF0 : excessTopFanout (embed (padNeut p g.rep)) d o = 0 := by omega
      have hblks_eq : sumNat (aClsDag g d) (List.finRange g.blocks) +
          2 * sumNat (dIntDag g d) (List.finRange g.blocks) = 2 * g.mLen := by omega
      have hcr_eq : totalCrossJoins g d = g.blocks * (g.blocks - 1) := by omega
      have hd1 : ∀ r : Fin g.blocks, dIntDag g d r = 1 := by
        intro r
        have hsum_le : sumNat (fun r' => aClsDag g d r' + 2 * dIntDag g d r') (List.finRange g.blocks) =
            sumNat (fun r' => 2 * g.blockSize r') (List.finRange g.blocks) := by
          rw [sumNat_add, sumNat_mul_left, sumNat_mul_left, g.sum_blockSize]; exact hblks_eq
        have hpeq : aClsDag g d r + 2 * dIntDag g d r = 2 * g.blockSize r := by
          have hge := (lemma_J1_block_contrib_leafP g d hd hlp r (Or.inl hb)).2.2.1
          by_cases hgt : 2 * g.blockSize r < aClsDag g d r + 2 * dIntDag g d r
          · exfalso
            have h1 := sumNat_le (fun r' => 2 * g.blockSize r' + if r' = r then 1 else 0)
              (fun r' => aClsDag g d r' + 2 * dIntDag g d r') (List.finRange g.blocks)
              (fun r' _ => by
                by_cases hrr' : r' = r
                · subst hrr'; simp; omega
                · simp only [hrr', ite_false, Nat.add_zero]
                  exact (lemma_J1_block_contrib_leafP g d hd hlp r' (Or.inl hb)).2.2.1)
            rw [sumNat_add, sumNat_ite_eq r 1 _ (List.nodup_finRange _)] at h1
            simp only [List.mem_finRange, ite_true] at h1; omega
          · omega
        exact (lemma_J1_block_contrib_leafP g d hd hlp r (Or.inl hb)).2.2.2.1 hpeq
      have hcr1 : ∀ r1 r2 : Fin g.blocks, r1.val < r2.val → ∀ flip : Bool, crossDag g d r1 r2 flip = 1 := by
        intro r1 r2 hlt flip
        have hgeF := lemma_I5_cross_bucket_ge_one g d hd r1 r2 hlt false
        have hgeT := lemma_I5_cross_bucket_ge_one g d hd r1 r2 hlt true
        let q0 : Fin g.blocks × Fin g.blocks := (r1, r2)
        have hq0m : q0 ∈ allPairs (List.finRange g.blocks) :=
          mem_allPairs_of_lt (List.finRange g.blocks) (finRange_pairwise g.blocks)
            (List.mem_finRange r1) (List.mem_finRange r2) hlt
        have hnd := allPairs_nodup_of_pairwise (List.finRange g.blocks) (finRange_pairwise g.blocks)
        have hle_sum : crossDag g d r1 r2 false + crossDag g d r1 r2 true ≤ 2 := by
          have h1 := sumNat_le
            (fun q => if q = q0 then crossDag g d r1 r2 false + crossDag g d r1 r2 true else 2)
            (fun q => crossDag g d q.1 q.2 false + crossDag g d q.1 q.2 true)
            (allPairs (List.finRange g.blocks))
            (fun q hq => by
              by_cases h : q = q0
              · subst h; simp only [ite_true]; exact Nat.le_refl _
              · simp only [h, ite_false]
                have hqlt := allPairs_lt_of_pairwise (List.finRange g.blocks) (finRange_pairwise g.blocks) hq
                have := lemma_I5_cross_bucket_ge_one g d hd q.1 q.2 hqlt false
                have := lemma_I5_cross_bucket_ge_one g d hd q.1 q.2 hqlt true
                omega)
          have h2 : sumNat (fun q => if q = q0 then crossDag g d r1 r2 false + crossDag g d r1 r2 true else 2)
              (allPairs (List.finRange g.blocks)) + 2 =
              crossDag g d r1 r2 false + crossDag g d r1 r2 true + g.blocks * (g.blocks - 1) := by
            have h3 := sumNat_ite_eq q0 (crossDag g d r1 r2 false + crossDag g d r1 r2 true)
              (allPairs (List.finRange g.blocks)) hnd
            have h4 := sumNat_ite_eq q0 2 (allPairs (List.finRange g.blocks)) hnd
            simp only [hq0m, ite_true] at h3 h4
            conv => lhs; rhs; rw [← h4]
            rw [← sumNat_add]
            have h5 : sumNat (fun q => (if q = q0 then crossDag g d r1 r2 false + crossDag g d r1 r2 true else 2) +
                (if q = q0 then 2 else 0)) (allPairs (List.finRange g.blocks)) =
              sumNat (fun q => (if q = q0 then crossDag g d r1 r2 false + crossDag g d r1 r2 true else 0) + 2)
                (allPairs (List.finRange g.blocks)) :=
              sumNat_congr _ _ _ (fun q _ => by by_cases h : q = q0 <;> simp [h])
            rw [h5, sumNat_add, h3, sumNat_const, allPairs_length, List.length_finRange, choose_two_mul_two]
          unfold totalCrossJoins at hcr_eq; omega
        cases flip <;> omega
      exact last_join_contradiction g d hd hb he ho hF0 hd1 hcr1
    · have := leafP_base_lower_b_ge2 g d hd hlp hb; omega
  · omega

/-! ### 4. Lemma J2: `b = 1, h ≥ 1` leaf-only neutral bound (`E ≥ 2`, `a_B + 2 E ≥ h + 4`) -/

def isEBSignPair {k : Nat} (o : Fin k) (s : Bool) : Mk k → Mk k → Bool
  | .neut, .atom o' s' => decide (o' = o ∧ s' = s)
  | .atom o' s', .neut => decide (o' = o ∧ s' = s)
  | _, _ => false

def eBSignDag {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) (o : Fin k) (s : Bool) : Nat :=
  let x0 := embed (padNeut p g.rep)
  (List.finRange d.size).countP (fun i =>
    d.isJoin i && isEBSignPair o s
      (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
      (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)))

theorem eBDag_eq_sign_sum_b1 {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hb : g.blocks = 1) :
    let o0 := g.blockOrbit ⟨0, g.hblocks_pos⟩
    eBDag g d = eBSignDag g d o0 false + eBSignDag g d o0 true := by
  intro o0
  let x0 := embed (padNeut p g.rep)
  unfold eBDag eBSignDag
  rw [countP_eq_sumNat, countP_eq_sumNat, countP_eq_sumNat, ← sumNat_add]
  apply sumNat_congr; intro i _
  cases hji : d.isJoin i with
  | false => simp
  | true =>
      simp only [Bool.true_and]
      have hlu := dag_inRgExt_pin g d (Nat.le_of_lt i.isLt) (d.lhs i)
      have hrv := dag_inRgExt_pin g d (Nat.le_of_lt i.isLt) (d.rhs i)
      generalize evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) = u at hlu ⊢
      generalize evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) = v at hrv ⊢
      cases u with
      | bot | top => simp [isEBPair, isEBSignPair]
      | neut =>
          cases v with
          | bot | top | neut => simp [isEBPair, isEBSignPair]
          | atom o s =>
              dsimp only [InRgExt] at hrv
              have ho : o = o0 := Fin.ext (by dsimp [o0, Cell.blockOrbit]; omega)
              subst ho; cases s <;> simp [isEBPair, isEBSignPair]
      | atom o s =>
          cases v with
          | bot | top | atom _ _ => simp [isEBPair, isEBSignPair]
          | neut =>
              dsimp only [InRgExt] at hlu
              have ho : o = o0 := Fin.ext (by dsimp [o0, Cell.blockOrbit]; omega)
              subst ho; cases s <;> simp [isEBPair, isEBSignPair]

/-- For `b = 1, h ≥ 1`, `IsLeafP` forces at least one neutral join partnering with `a_0`
    and at least one partnering with `P a_0` (`eBSignDag g d o0 s ≥ 1` for both `s`), for all `p : Nat`. -/
theorem lemma_J2_eBSign_pos {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hlp : d.IsLeafP) (hb : g.blocks = 1) (hh : 1 ≤ g.hLen) (s : Bool) :
    1 ≤ eBSignDag g d (g.blockOrbit ⟨0, g.hblocks_pos⟩) s := by
  let o0 := g.blockOrbit ⟨0, g.hblocks_pos⟩
  let x0 := embed (padNeut p g.rep)
  by_cases hz : eBSignDag g d o0 s = 0
  · exfalso
    have hnone : ∀ i : Fin d.size,
        (d.isJoin i && isEBSignPair o0 s
          (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
          (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i))) = false :=
      fun i => (countP_eq_zero_iff _ _).mp hz i (List.mem_finRange i)
    -- Evaluate at `x'`: `g.rep` on `C_0`, and `atom o0 (!s)` on `B`.
    let c : Mk k := .atom o0 (!s)
    let x' : Word k n := fun v => if g.inB v then some (o0, !s) else g.rep v
    let xf := embed (padNeut p x')
    -- `x'` is required `.bot`: its support strictly contains `supp g` (since `h ≥ 1`).
    have ⟨v0, hv0m⟩ : ∃ v0 : Fin n, g.inB v0 = true := by
      have hpos : 0 < g.neutralList.length := hh
      cases hnl : g.neutralList with
      | nil => rw [hnl] at hpos; simp at hpos
      | cons v0 _ =>
          have hmem0 : v0 ∈ g.neutralList := by rw [hnl]; exact List.Mem.head _
          exact ⟨v0, (List.mem_filter.mp hmem0).2⟩
    have hnd : ¬ g.disjointSupport x' :=
      not_disjoint_of_supp_some g (g.repCoord_inB_false ⟨0, g.hblocks_pos⟩)
        (by simp [x', g.repCoord_inB_false ⟨0, g.hblocks_pos⟩, g.repCoord_val ⟨0, g.hblocks_pos⟩])
    have hnm : cellOfWord x' ≠ some g :=
      not_match_of_support_diff g (i := v0) (Or.inr ⟨by simp [x', hv0m], g.embed_inB_true hv0m⟩)
    have hbot : evalDag xf d = .bot := hd.bot_off x' hnm hnd
    -- Induction: every target-`c` gate evaluates to `c`, and every target-`⊤` gate stays in `↑c`.
    have hgate : ∀ (m : Nat) (hm : m < d.size),
        (evalDagGate x0 d m hm = .top → Mk.inUp c (evalDagGate xf d m hm) = true) ∧
        (evalDagGate x0 d m hm = c → evalDagGate xf d m hm = c) := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ih =>
          intro hm
          have href : ∀ (ref : DagRef (n + p) m), ref.isLeafP →
              (evalDagRef x0 d (Nat.le_of_lt hm) ref = .top → Mk.inUp c (evalDagRef xf d (Nat.le_of_lt hm) ref) = true) ∧
              (evalDagRef x0 d (Nat.le_of_lt hm) ref = c → evalDagRef xf d (Nat.le_of_lt hm) ref = c) := by
            intro ref hrlp; cases ref with
            | inp v f =>
                simp only [evalDagRef, x0, xf, embed, padNeut]
                by_cases hv : v.val < n
                · simp only [hv, dite_true]
                  refine ⟨(fun ht => by
                    exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (embedAtom_isCarrierAtom (g.rep ⟨v.val, hv⟩))
                    rw [ht] at ha; cases ha), fun hc => ?_⟩
                  have hnb : g.inB ⟨v.val, hv⟩ = false := by
                    cases hb' : g.inB ⟨v.val, hv⟩ with
                    | false => rfl
                    | true =>
                        dsimp only [c] at hc; rw [g.embed_inB_true hb', embedAtom, Mk.invPBool_neut] at hc; cases hc
                  simp [x', hnb, hc]
                · simp only [hv, dite_false, embedAtom, Mk.invPBool_neut]
                  exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
            | gate u f =>
                have hff : f = false := hrlp; subst hff
                simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false]
                exact ih u.val u.isLt (Nat.lt_trans u.isLt hm)
          let i : Fin d.size := ⟨m, hm⟩
          have hlu := href (d.lhs i) (hlp.1 i).1
          have hrv := href (d.rhs i) (hlp.1 i).2
          rcases pruned_gate_cases hd.pruned i with ⟨hji, hti⟩ | ⟨hmtt, hti⟩ | ⟨hmta, ha⟩ | ⟨hmaa, ha⟩
          · -- Surviving join: one arm must target `c`!
            refine ⟨fun _ => ?_, (fun hc => by rw [hti] at hc; exact nomatch hc)⟩
            rw [evalDagGate_eq xf d i, hji]; simp only [ite_true]
            have ⟨hau, hav, hne⟩ := hd.pruned.join_atoms i hji
            have hru := dag_inRgExt_pin g d (Nat.le_of_lt hm) (d.lhs i)
            have hrv_r := dag_inRgExt_pin g d (Nat.le_of_lt hm) (d.rhs i)
            have hneb := hnone i; rw [hji, Bool.true_and] at hneb
            have hca : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs i) = c ∨
                       evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs i) = c := by
              cases hu0 : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs i) with
              | bot | top => rw [hu0] at hau; cases hau
              | neut =>
                  cases hv0 : evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs i) with
                  | bot | top => rw [hv0] at hav; cases hav
                  | neut => exact absurd (hu0.trans hv0.symm) hne
                  | atom o2 s2 =>
                      have ho2 : o2 = o0 := Fin.ext (by rw [hv0] at hrv_r; dsimp [InRgExt, o0, Cell.blockOrbit] at hrv_r ⊢; omega)
                      subst ho2
                      by_cases hs2 : s2 = s
                      · subst hs2; rw [hu0, hv0] at hneb; simp [isEBSignPair] at hneb
                      · right; dsimp only [c]; cases s <;> cases s2 <;> first | rfl | exact absurd rfl hs2
              | atom o1 s1 =>
                  have ho1 : o1 = o0 := Fin.ext (by rw [hu0] at hru; dsimp [InRgExt, o0, Cell.blockOrbit] at hru ⊢; omega)
                  subst ho1
                  cases hv0 : evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs i) with
                  | bot | top => rw [hv0] at hav; cases hav
                  | neut =>
                      by_cases hs1 : s1 = s
                      · subst hs1; rw [hu0, hv0] at hneb; simp [isEBSignPair] at hneb
                      · left; dsimp only [c]; cases s <;> cases s1 <;> first | rfl | exact absurd rfl hs1
                  | atom o2 s2 =>
                      have ho2 : o2 = o0 := Fin.ext (by rw [hv0] at hrv_r; dsimp [InRgExt, o0, Cell.blockOrbit] at hrv_r ⊢; omega)
                      subst ho2
                      have hsne : s1 ≠ s2 := fun hs => hne (by rw [hu0, hv0, hs])
                      cases s <;> cases s1 <;> cases s2 <;>
                        first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hsne
            rcases hca with hl | hr
            · rw [hlu.2 hl]; exact Mk.inUp_join_of_left c _ _ trivial (by simp [Mk.inUp])
            · rw [hrv.2 hr]; exact Mk.inUp_join_of_right c _ _ trivial (by simp [Mk.inUp])
          · -- `M_tt`
            simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmtt
            refine ⟨fun _ => ?_, (fun hc => by rw [hti] at hc; exact nomatch hc)⟩
            rw [evalDagGate_eq xf d i, hmtt.1.1]; simp only [Bool.false_eq_true, ite_false]
            rw [Mk.inUp_meet c _ _ trivial, hlu.1 hmtt.1.2, hrv.1 hmtt.2]; rfl
          · -- `M_ta`
            simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
            refine ⟨(fun ht => by rw [ht] at ha; cases ha), fun hc => ?_⟩
            rw [evalDagGate_eq x0 d i, hmta.1] at hc; simp only [Bool.false_eq_true, ite_false] at hc
            rw [evalDagGate_eq xf d i, hmta.1]; simp only [Bool.false_eq_true, ite_false]
            rcases hmta.2 with ⟨hu, _⟩ | ⟨_, hv⟩
            · rw [hu, Mk.meet_top_left] at hc
              rw [hrv.2 hc]
              rcases inUp_cases (hlu.1 hu) with h | h <;> rw [h]
              · exact Mk.meet_self c
              · exact Mk.meet_top_left c
            · rw [hv, Mk.meet_top_right] at hc
              rw [hlu.2 hc]
              rcases inUp_cases (hrv.1 hv) with h | h <;> rw [h]
              · exact Mk.meet_self c
              · exact Mk.meet_top_right c
          · -- `M_aa`
            simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
            refine ⟨(fun ht => by rw [ht] at ha; cases ha), fun hc => ?_⟩
            rw [evalDagGate_eq x0 d i, hmaa.1.1.1] at hc; simp only [Bool.false_eq_true, ite_false] at hc
            rw [hmaa.2, Mk.meet_self] at hc
            rw [evalDagGate_eq xf d i, hmaa.1.1.1]; simp only [Bool.false_eq_true, ite_false]
            rw [hlu.2 (hmaa.2.trans hc), hrv.2 hc, Mk.meet_self]
    obtain ⟨o, fo, ho⟩ := hd.pruned.out_gate
    have hfo : fo = false := by have := hlp.2; rw [ho] at this; exact this
    subst hfo
    have hot : evalDagGate x0 d o.val o.isLt = .top := by
      have ht := hd.pruned.eval_top; unfold evalDag at ht; rw [ho] at ht; exact ht
    have hup := (hgate o.val o.isLt).1 hot
    have hob : evalDagGate xf d o.val o.isLt = .bot := by
      unfold evalDag at hbot; rw [ho] at hbot; exact hbot
    rw [hob] at hup; simp [Mk.inUp] at hup
  · dsimp only [o0] at hz; omega

/-- **Lemma J2 (`b = 1, h ≥ 1` Leaf-Only Neutral Bound)**:
    In a target-pruned `IsLeafP` guard DAG with `b = 1, h ≥ 1`, `E ≥ 2` and `h + 4 ≤ a_B + 2 * E`
    (holds for ALL `p : Nat`, supporting Theorem K3). -/
theorem lemma_J2_b1_neutral_leafP {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hlp : d.IsLeafP) (hb : g.blocks = 1) (hh : 1 ≤ g.hLen) :
    2 ≤ eBDag g d ∧ g.hLen + 4 ≤ aBDag g d + 2 * eBDag g d := by
  let o0 := g.blockOrbit ⟨0, g.hblocks_pos⟩
  let x0 := embed (padNeut p g.rep)
  have heP := lemma_J2_eBSign_pos g d hd hlp hb hh false
  have heN := lemma_J2_eBSign_pos g d hd hlp hb hh true
  have heSum := eBDag_eq_sign_sum_b1 g d hb
  have he2 : 2 ≤ eBDag g d := by omega
  refine ⟨he2, ?_⟩
  let V := (List.finRange (n + p)).filter (fun v => (padNeut p g.rep v).isNone)
  let st := neutralSignedUF g d
  obtain ⟨hgood_le, h2br_le, hgood_unpin, hinv_maa⟩ := neutral_graph_decomp g d hd
  change g.hLen ≤ numGood V st + aBDag g d at hgood_le
  change 2 * g.blocks * numGood V st ≤ eBDag g d at h2br_le
  change eBDag g d = eBSignDag g d o0 false + eBSignDag g d o0 true at heSum
  change 1 ≤ eBSignDag g d o0 false at heP
  change 1 ≤ eBSignDag g d o0 true at heN
  let r := numGood V st
  by_cases hr0 : r = 0
  · dsimp only [r] at hr0; omega
  · by_cases hr2 : 2 ≤ r
    · dsimp only [r] at hr2; rw [hb] at h2br_le; omega
    · have hr1 : r = 1 := by omega
      by_cases he3 : 3 ≤ eBDag g d
      · dsimp only [r] at hr1; omega
      · -- Exclude `r = 1, E = 2` (`eBSignDag false = 1, eBSignDag true = 1`).
        exfalso
        have he_eq2 : eBDag g d = 2 := by omega
        have heP1 : eBSignDag g d o0 false = 1 := by omega
        have heN1 : eBSignDag g d o0 true = 1 := by omega
        -- Extract the unique good color `cK`.
        have hpos_r : 0 < numGood V st := by omega
        obtain ⟨cK, hcK_range, hcK_act⟩ := (countP_pos_iff_exists _ _).mp hpos_r
        simp only [Bool.and_eq_true] at hcK_act
        obtain ⟨hgoodK, hanyK⟩ := hcK_act
        obtain ⟨vK, hvK_mem, hvK_c⟩ := List.any_eq_true.mp hanyK
        have hvK_comp : st.comp vK = cK := decide_eq_true_iff.mp hvK_c
        -- By `good_comp_hits_neutral_join` (at `false` and `true`), `cK` hits two distinct neutral joins `q1 ≠ q2`.
        -- Since `eBDag = 2`, the unique `qN` with `isEBSignPair o0 true` MUST be one of `{q1, q2}`, so its neutral arm is in `cK`!
        obtain ⟨qN, hqN_j, hqN_pair, hqN_K⟩ : ∃ q : Fin d.size, d.isJoin q = true ∧
            isEBSignPair o0 true (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q))
                                 (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q)) = true ∧
            ((evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) = .neut ∧
              st.comp (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.lhs q)).1 = cK) ∨
             (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) = .neut ∧
              st.comp (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.rhs q)).1 = cK)) := by
          obtain ⟨q1, hq1j, hq1⟩ := good_comp_hits_neutral_join g d hd st
            hgood_unpin hinv_maa cK hgoodK ⟨vK, (List.mem_filter.mp hvK_mem).2, hvK_comp⟩ ⟨0, g.hblocks_pos⟩ false
          obtain ⟨q2, hq2j, hq2⟩ := good_comp_hits_neutral_join g d hd st
            hgood_unpin hinv_maa cK hgoodK ⟨vK, (List.mem_filter.mp hvK_mem).2, hvK_comp⟩ ⟨0, g.hblocks_pos⟩ true
          have hq1_eb : isEBPair (evalDagRef x0 d (Nat.le_of_lt q1.isLt) (d.lhs q1))
                                 (evalDagRef x0 d (Nat.le_of_lt q1.isLt) (d.rhs q1)) = true := by
            dsimp only [x0]
            rcases hq1 with ⟨hln, _, hra⟩ | ⟨hrn, _, hla⟩
            · rw [hln, hra]; simp [isEBPair]
            · rw [hrn, hla]; simp [isEBPair]
          have hq2_eb : isEBPair (evalDagRef x0 d (Nat.le_of_lt q2.isLt) (d.lhs q2))
                                 (evalDagRef x0 d (Nat.le_of_lt q2.isLt) (d.rhs q2)) = true := by
            dsimp only [x0]
            rcases hq2 with ⟨hln, _, hra⟩ | ⟨hrn, _, hla⟩
            · rw [hln, hra]; simp [isEBPair]
            · rw [hrn, hla]; simp [isEBPair]
          have hq12 : q1 ≠ q2 := by
            intro heq; subst heq
            rcases hq1 with ⟨hln1, _, hra1⟩ | ⟨hrn1, _, hla1⟩
            · rcases hq2 with ⟨_, _, hra2⟩ | ⟨hrn2, _, _⟩
              · rw [hra1] at hra2; injection hra2 with _ hs
                revert hs; generalize (wireRepNeutRef g d (Nat.le_of_lt q1.isLt) (d.lhs q1)).2 = f
                generalize st.sign (wireRepNeutRef g d (Nat.le_of_lt q1.isLt) (d.lhs q1)).1 = sg
                cases f <;> cases sg <;> decide
              · rw [hra1] at hrn2; cases hrn2
            · rcases hq2 with ⟨hln2, _, _⟩ | ⟨_, _, hla2⟩
              · rw [hla1] at hln2; cases hln2
              · rw [hla1] at hla2; injection hla2 with _ hs
                revert hs; generalize (wireRepNeutRef g d (Nat.le_of_lt q1.isLt) (d.rhs q1)).2 = f
                generalize st.sign (wireRepNeutRef g d (Nat.le_of_lt q1.isLt) (d.rhs q1)).1 = sg
                cases f <;> cases sg <;> decide
          have hposN : 0 < eBSignDag g d o0 true := by omega
          obtain ⟨qN, _, hqN_cond⟩ := (countP_pos_iff_exists _ _).mp hposN
          simp only [Bool.and_eq_true] at hqN_cond
          obtain ⟨hqNj, hqNp⟩ := hqN_cond
          have hqN_eb : isEBPair (evalDagRef x0 d (Nat.le_of_lt qN.isLt) (d.lhs qN))
                                 (evalDagRef x0 d (Nat.le_of_lt qN.isLt) (d.rhs qN)) = true := by
            cases hl : evalDagRef x0 d (Nat.le_of_lt qN.isLt) (d.lhs qN) <;>
            cases hr : evalDagRef x0 d (Nat.le_of_lt qN.isLt) (d.rhs qN) <;>
            rw [hl, hr] at hqNp <;> simp [isEBSignPair, isEBPair] at hqNp ⊢
          have hqN_in : qN = q1 ∨ qN = q2 := by
            by_cases h1 : qN = q1; exact Or.inl h1
            by_cases h2 : qN = q2; exact Or.inr h2
            exfalso
            have hge3 : 3 ≤ eBDag g d := by
              unfold eBDag; rw [countP_eq_sumNat]
              have hle := sumNat_le
                (fun j : Fin d.size => (if j = q1 then 1 else 0) + (if j = q2 then 1 else 0) + (if j = qN then 1 else 0))
                (fun j : Fin d.size => if d.isJoin j && isEBPair
                  (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j))
                  (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) then 1 else 0)
                (List.finRange d.size)
                (fun j _ => by
                  by_cases ja : j = q1
                  · subst ja; simp [hq12, Ne.symm h1, hq1j, hq1_eb]
                  · by_cases jb : j = q2
                    · subst jb; simp [ja, Ne.symm h2, hq2j, hq2_eb]
                    · by_cases jc : j = qN
                      · subst jc; simp [ja, jb, hqNj, hqN_eb]
                      · simp [ja, jb, jc])
              rw [sumNat_add, sumNat_add, sumNat_ite_eq q1 1 _ (List.nodup_finRange _),
                  sumNat_ite_eq q2 1 _ (List.nodup_finRange _), sumNat_ite_eq qN 1 _ (List.nodup_finRange _)] at hle
              simp only [List.mem_finRange, ite_true] at hle; omega
            omega
          refine ⟨qN, hqNj, hqNp, ?_⟩
          rcases hqN_in with rfl | rfl
          · rcases hq1 with ⟨hln, hc, _⟩ | ⟨hrn, hc, _⟩
            · exact Or.inl ⟨hln, hc⟩
            · exact Or.inr ⟨hrn, hc⟩
          · rcases hq2 with ⟨hln, hc, _⟩ | ⟨hrn, hc, _⟩
            · exact Or.inl ⟨hln, hc⟩
            · exact Or.inr ⟨hrn, hc⟩
        -- Choose `β : Bool` so that `qN`'s neutral arm `(uN, fN)` has parity `false` (`a_0`).
        let pN : Fin (n + p) × Bool :=
          if evalDagRef x0 d (Nat.le_of_lt qN.isLt) (d.lhs qN) = .neut then
            wireRepNeutRef g d (Nat.le_of_lt qN.isLt) (d.lhs qN)
          else
            wireRepNeutRef g d (Nat.le_of_lt qN.isLt) (d.rhs qN)
        have hpN_comp : st.comp pN.1 = cK := by
          dsimp only [pN]
          rcases hqN_K with ⟨hln, hc⟩ | ⟨hrn, hc⟩
          · simp [hln, hc]
          · by_cases hln : evalDagRef x0 d (Nat.le_of_lt qN.isLt) (d.lhs qN) = .neut
            · exfalso; rw [hln, hrn] at hqN_pair; cases hqN_pair
            · simp [hln, hc]
        let beta : Bool := xor (st.sign pN.1) pN.2
        let x' : Word k n := fun v =>
          if g.inB v then
            if st.comp ⟨v.val, by omega⟩ = cK then some (o0, xor (st.sign ⟨v.val, by omega⟩) beta)
            else none
          else g.rep v
        let xf := embed (padNeut p x')
        -- Verify `x'` is required `.bot`: `vK` has `vK.val < n`, `g.inB vK = true`, and `x' vK ≠ none`.
        have hvK_lt : vK.val < n := hgood_unpin vK (by rw [hvK_comp]; exact hgoodK)
        let vK' : Fin n := ⟨vK.val, hvK_lt⟩
        have hvK_inB : g.inB vK' = true := by
          have hn := (List.mem_filter.mp hvK_mem).2
          simp only [padNeut, hvK_lt, dite_true] at hn; exact hn
        have hvK_fin : (⟨vK'.val, by omega⟩ : Fin (n + p)) = vK := Fin.ext rfl
        have hnd : ¬ g.disjointSupport x' :=
          not_disjoint_of_supp_some g (g.repCoord_inB_false ⟨0, g.hblocks_pos⟩)
            (by simp [x', g.repCoord_inB_false ⟨0, g.hblocks_pos⟩, g.repCoord_val ⟨0, g.hblocks_pos⟩])
        have hnm : cellOfWord x' ≠ some g :=
          not_match_of_support_diff g (i := vK')
            (Or.inr ⟨by simp [x', hvK_inB, hvK_fin, hvK_comp], g.embed_inB_true hvK_inB⟩)
        have hbot : evalDag xf d = .bot := hd.bot_off x' hnm hnd
        -- Unique `qN`: any gate `i` with `d.isJoin i && isEBSignPair o0 true` equals `qN`!
        have hqN_uniq : ∀ i : Fin d.size, d.isJoin i = true →
            isEBSignPair o0 true
              (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
              (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) = true → i = qN := by
          intro i hji hp
          by_cases he : i = qN
          · exact he
          · exfalso
            have hge2 : 2 ≤ eBSignDag g d o0 true := by
              unfold eBSignDag; rw [countP_eq_sumNat]
              have h1 := sumNat_le (fun j : Fin d.size => (if j = i then 1 else 0) + (if j = qN then 1 else 0))
                (fun j : Fin d.size => if d.isJoin j && isEBSignPair o0 true
                  (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j))
                  (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) then 1 else 0)
                (List.finRange d.size)
                (fun j _ => by
                  by_cases h1 : j = i
                  · subst h1; simp [he, hji, hp]
                  · by_cases h2 : j = qN
                    · subst h2; simp [h1, hqN_j, hqN_pair]
                    · simp [h1, h2])
              rw [sumNat_add, sumNat_ite_eq i 1 _ (List.nodup_finRange _),
                  sumNat_ite_eq qN 1 _ (List.nodup_finRange _)] at h1
              simp only [List.mem_finRange, ite_true] at h1; omega
            omega
        -- 3-part induction for `c = .atom o0 false`!
        let c : Mk k := .atom o0 false
        let par (pr : Fin (n + p) × Bool) : Bool := xor (xor (st.sign pr.1) beta) pr.2
        have hpN_par : par pN = false := by
          dsimp only [par, beta]
          cases st.sign pN.1 <;> cases pN.2 <;> rfl
        have hgate : ∀ (m : Nat) (hm : m < d.size),
            (evalDagGate x0 d m hm = .top → Mk.inUp c (evalDagGate xf d m hm) = true) ∧
            (evalDagGate x0 d m hm = c → evalDagGate xf d m hm = c) ∧
            (evalDagGate x0 d m hm = .neut →
              st.comp (wireRepNeutGate g d m hm).1 = cK →
              par (wireRepNeutGate g d m hm) = false →
              evalDagGate xf d m hm = c) := by
          intro m; induction m using Nat.strongRecOn with
          | ind m ih =>
              intro hm
              have href : ∀ (ref : DagRef (n + p) m), ref.isLeafP →
                  (evalDagRef x0 d (Nat.le_of_lt hm) ref = .top → Mk.inUp c (evalDagRef xf d (Nat.le_of_lt hm) ref) = true) ∧
                  (evalDagRef x0 d (Nat.le_of_lt hm) ref = c → evalDagRef xf d (Nat.le_of_lt hm) ref = c) ∧
                  (evalDagRef x0 d (Nat.le_of_lt hm) ref = .neut →
                    st.comp (wireRepNeutRef g d (Nat.le_of_lt hm) ref).1 = cK →
                    par (wireRepNeutRef g d (Nat.le_of_lt hm) ref) = false →
                    evalDagRef xf d (Nat.le_of_lt hm) ref = c) := by
                intro ref hrlp; cases ref with
                | inp v f =>
                    simp only [evalDagRef, x0, xf, embed, padNeut, wireRepNeutRef]
                    by_cases hv : v.val < n
                    · simp only [hv, dite_true]
                      refine ⟨(fun ht => by
                        exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (embedAtom_isCarrierAtom (g.rep ⟨v.val, hv⟩))
                        rw [ht] at ha; cases ha), fun hc => ?_, fun hneut hcomp hpar => ?_⟩
                      · have hnb : g.inB ⟨v.val, hv⟩ = false := by
                          cases hb' : g.inB ⟨v.val, hv⟩ with
                          | false => rfl
                          | true => dsimp only [c] at hc; rw [g.embed_inB_true hb', embedAtom, Mk.invPBool_neut] at hc; cases hc
                        simp [x', hnb, hc]
                      · have hinB : g.inB ⟨v.val, hv⟩ = true := by
                          cases hb' : g.inB ⟨v.val, hv⟩ with
                          | true => rfl
                          | false =>
                              exfalso; simp only [Mk.invPBool_eq_neut_iff] at hneut
                              cases hrv : g.rep ⟨v.val, hv⟩ with
                              | none => unfold Cell.inB at hb'; rw [hrv] at hb'; cases hb'
                              | some _ => rw [hrv] at hneut; cases hneut
                        have hfin : (⟨v.val, by omega⟩ : Fin (n + p)) = v := Fin.ext rfl
                        simp only [x', hinB, hfin, hcomp, ite_true, embedAtom, Mk.invPBool_atom]
                        dsimp only [par] at hpar; rw [Bool.xor_comm, hpar]
                    · simp only [hv, dite_false, embedAtom, Mk.invPBool_neut]
                      refine ⟨(fun h => nomatch h), (fun h => nomatch h), fun _ hcomp _ => ?_⟩
                      exfalso; have := hgood_unpin v (by rw [hcomp]; exact hgoodK); omega
                | gate u f =>
                    have hff : f = false := hrlp; subst hff
                    simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false, wireRepNeutRef, Bool.false_xor]
                    exact ih u.val u.isLt (Nat.lt_trans u.isLt hm)
              let i : Fin d.size := ⟨m, hm⟩
              have hlu := href (d.lhs i) (hlp.1 i).1
              have hrv := href (d.rhs i) (hlp.1 i).2
              rcases pruned_gate_cases hd.pruned i with ⟨hji, hti⟩ | ⟨hmtt, hti⟩ | ⟨hmta, ha⟩ | ⟨hmaa, ha⟩
              · -- Surviving join
                refine ⟨fun _ => ?_, (fun hc => by rw [hti] at hc; exact nomatch hc), (fun hn _ _ => by rw [hti] at hn; cases hn)⟩
                rw [evalDagGate_eq xf d i, hji]; simp only [ite_true]
                have ⟨hau, hav, hne⟩ := hd.pruned.join_atoms i hji
                have hru := dag_inRgExt_pin g d (Nat.le_of_lt hm) (d.lhs i)
                have hrv_r := dag_inRgExt_pin g d (Nat.le_of_lt hm) (d.rhs i)
                cases hu0 : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs i) with
                | bot | top => rw [hu0] at hau; cases hau
                | neut =>
                    cases hv0 : evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs i) with
                    | bot | top => rw [hv0] at hav; cases hav
                    | neut => exact absurd (hu0.trans hv0.symm) hne
                    | atom o2 s2 =>
                        have ho2 : o2 = o0 := Fin.ext (by rw [hv0] at hrv_r; dsimp [InRgExt, o0, Cell.blockOrbit] at hrv_r ⊢; omega)
                        subst ho2
                        cases s2 with
                        | false => rw [hrv.2.1 hv0]; exact Mk.inUp_join_of_right c _ _ trivial (by simp [Mk.inUp])
                        | true =>
                            have hi_eq : i = qN := hqN_uniq i hji (by rw [hu0, hv0]; simp [isEBSignPair])
                            subst hi_eq
                            have hp_eq : wireRepNeutRef g d (Nat.le_of_lt i.isLt) (d.lhs i) = pN := by
                              dsimp only [pN]; simp [hu0]
                            rw [hlu.2.2 hu0 (by rw [hp_eq]; exact hpN_comp) (by rw [hp_eq]; exact hpN_par)]
                            exact Mk.inUp_join_of_left c _ _ trivial (by simp [Mk.inUp])
                | atom o1 s1 =>
                    have ho1 : o1 = o0 := Fin.ext (by rw [hu0] at hru; dsimp [InRgExt, o0, Cell.blockOrbit] at hru ⊢; omega)
                    subst ho1
                    cases hv0 : evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs i) with
                    | bot | top => rw [hv0] at hav; cases hav
                    | neut =>
                        cases s1 with
                        | false => rw [hlu.2.1 hu0]; exact Mk.inUp_join_of_left c _ _ trivial (by simp [Mk.inUp])
                        | true =>
                            have hi_eq : i = qN := hqN_uniq i hji (by rw [hu0, hv0]; simp [isEBSignPair])
                            subst hi_eq
                            have hp_eq : wireRepNeutRef g d (Nat.le_of_lt i.isLt) (d.rhs i) = pN := by
                              dsimp only [pN]
                              have hnl : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) ≠ .neut := by rw [hu0]; exact fun h => nomatch h
                              simp [hnl]
                            rw [hrv.2.2 hv0 (by rw [hp_eq]; exact hpN_comp) (by rw [hp_eq]; exact hpN_par)]
                            exact Mk.inUp_join_of_right c _ _ trivial (by simp [Mk.inUp])
                    | atom o2 s2 =>
                        have ho2 : o2 = o0 := Fin.ext (by rw [hv0] at hrv_r; dsimp [InRgExt, o0, Cell.blockOrbit] at hrv_r ⊢; omega)
                        subst ho2
                        have hsne : s1 ≠ s2 := fun hs => hne (by rw [hu0, hv0, hs])
                        cases s1 with
                        | false => rw [hlu.2.1 hu0]; exact Mk.inUp_join_of_left c _ _ trivial (by simp [Mk.inUp])
                        | true =>
                            have hs2 : s2 = false := by cases s2; rfl; exact absurd rfl hsne
                            subst hs2; rw [hrv.2.1 hv0]; exact Mk.inUp_join_of_right c _ _ trivial (by simp [Mk.inUp])
              · -- `M_tt`
                simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmtt
                refine ⟨fun _ => ?_, (fun hc => by rw [hti] at hc; exact nomatch hc), (fun hn _ _ => by rw [hti] at hn; cases hn)⟩
                rw [evalDagGate_eq xf d i, hmtt.1.1]; simp only [Bool.false_eq_true, ite_false]
                rw [Mk.inUp_meet c _ _ trivial, hlu.1 hmtt.1.2, hrv.1 hmtt.2]; rfl
              · -- `M_ta`
                simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
                refine ⟨(fun ht => by rw [ht] at ha; cases ha), fun hc => ?_, fun hneut hcomp hpar => ?_⟩
                · rw [evalDagGate_eq x0 d i, hmta.1] at hc; simp only [Bool.false_eq_true, ite_false] at hc
                  rw [evalDagGate_eq xf d i, hmta.1]; simp only [Bool.false_eq_true, ite_false]
                  rcases hmta.2 with ⟨hu, _⟩ | ⟨_, hv⟩
                  · rw [hu, Mk.meet_top_left] at hc; rw [hrv.2.1 hc]
                    rcases inUp_cases (hlu.1 hu) with h | h <;> rw [h]
                    · exact Mk.meet_self c
                    · exact Mk.meet_top_left c
                  · rw [hv, Mk.meet_top_right] at hc; rw [hlu.2.1 hc]
                    rcases inUp_cases (hrv.1 hv) with h | h <;> rw [h]
                    · exact Mk.meet_self c
                    · exact Mk.meet_top_right c
                · rw [evalDagGate_eq x0 d i, hmta.1] at hneut; simp only [Bool.false_eq_true, ite_false] at hneut
                  rw [evalDagGate_eq xf d i, hmta.1]; simp only [Bool.false_eq_true, ite_false]
                  rw [wireRepNeutGate_eq g d i] at hcomp hpar
                  rcases hmta.2 with ⟨hu, _⟩ | ⟨_, hv⟩
                  · simp only [hu, ite_true] at hcomp hpar
                    rw [hu, Mk.meet_top_left] at hneut
                    rw [hrv.2.2 hneut hcomp hpar]
                    rcases inUp_cases (hlu.1 hu) with h | h <;> rw [h]
                    · exact Mk.meet_self c
                    · exact Mk.meet_top_left c
                  · rw [hv, Mk.meet_top_right] at hneut
                    have hunt : evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt hm) (d.lhs i) ≠ .top := by rw [hneut]; exact fun h => nomatch h
                    simp only [hunt, ite_false] at hcomp hpar
                    rw [hlu.2.2 hneut hcomp hpar]
                    rcases inUp_cases (hrv.1 hv) with h | h <;> rw [h]
                    · exact Mk.meet_self c
                    · exact Mk.meet_top_right c
              · -- `M_aa`
                have hmaa0 := hmaa
                simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
                refine ⟨(fun ht => by rw [ht] at ha; cases ha), fun hc => ?_, fun hneut hcomp hpar => ?_⟩
                · rw [evalDagGate_eq x0 d i, hmaa.1.1.1] at hc; simp only [Bool.false_eq_true, ite_false] at hc
                  rw [hmaa.2, Mk.meet_self] at hc
                  rw [evalDagGate_eq xf d i, hmaa.1.1.1]; simp only [Bool.false_eq_true, ite_false]
                  rw [hlu.2.1 (hmaa.2.trans hc), hrv.2.1 hc, Mk.meet_self]
                · have hneut0 := hneut
                  rw [evalDagGate_eq x0 d i, hmaa.1.1.1] at hneut; simp only [Bool.false_eq_true, ite_false] at hneut
                  rw [hmaa.2, Mk.meet_self] at hneut
                  have hu_neut : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs i) = .neut := hmaa.2.trans hneut
                  have hunt : evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt hm) (d.lhs i) ≠ .top := by rw [hu_neut]; exact fun h => nomatch h
                  rw [wireRepNeutGate_eq g d i] at hcomp hpar
                  simp only [hunt, ite_false] at hcomp hpar
                  have ⟨hce, hse⟩ := hinv_maa i hmaa0 hneut0
                  have hcomp_r : st.comp (wireRepNeutRef g d (Nat.le_of_lt hm) (d.rhs i)).1 = cK := hce.symm.trans hcomp
                  have hsig := hse (by rw [hcomp]; exact hgoodK)
                  have hpar_r : par (wireRepNeutRef g d (Nat.le_of_lt hm) (d.rhs i)) = false := by
                    dsimp only [par] at hpar ⊢
                    revert hpar hsig
                    generalize st.sign (wireRepNeutRef g d (Nat.le_of_lt hm) (d.lhs i)).1 = s1
                    generalize st.sign (wireRepNeutRef g d (Nat.le_of_lt hm) (d.rhs i)).1 = s2
                    generalize (wireRepNeutRef g d (Nat.le_of_lt hm) (d.lhs i)).2 = f1
                    generalize (wireRepNeutRef g d (Nat.le_of_lt hm) (d.rhs i)).2 = f2
                    generalize beta = bv
                    cases s1 <;> cases s2 <;> cases f1 <;> cases f2 <;> cases bv <;> decide
                  rw [evalDagGate_eq xf d i, hmaa.1.1.1]; simp only [Bool.false_eq_true, ite_false]
                  rw [hlu.2.2 hu_neut hcomp hpar, hrv.2.2 hneut hcomp_r hpar_r, Mk.meet_self]
        obtain ⟨o, fo, ho⟩ := hd.pruned.out_gate
        have hfo : fo = false := by have := hlp.2; rw [ho] at this; exact this
        subst hfo
        have hot : evalDagGate x0 d o.val o.isLt = .top := by
          have ht := hd.pruned.eval_top; unfold evalDag at ht; rw [ho] at ht; exact ht
        have hup := (hgate o.val o.isLt).1 hot
        have hob : evalDagGate xf d o.val o.isLt = .bot := by
          unfold evalDag at hbot; rw [ho] at hbot; exact hbot
        rw [hob] at hup; simp [Mk.inUp] at hup

/-- **Theorem J(1) pruned lower bound (all `p : Nat`)**:
    For `b = 1`, every target-pruned `IsLeafP` guard `d'` satisfies `exactLeafPB1Size g ≤ d'.size`. -/
theorem theorem_J_b1_lower_pruned {k n p : Nat} (g : Cell k n) (d' : Dag (n + p))
    (hd' : IsPrunedGuardPin g d') (hlp_d' : d'.IsLeafP) (hb : g.blocks = 1) :
    exactLeafPB1Size g ≤ d'.size := by
  let x0 := embed (padNeut p g.rep)
  have hx0 : ∀ v, Mk.isCarrierAtom (x0 v) := fun _ => embedAtom_isCarrierAtom _
  obtain ⟨o, fo, ho⟩ := hd'.pruned.out_gate
  have ⟨_, hsz⟩ := lemma_I2_top_gate_accounting hx0 hd'.pruned ho
  dsimp only [x0] at hsz
  have hJ := pruned_J_decomp g d' hd'.pruned
  have hA := pruned_A_decomp g d'
  have hJpos := pruned_joins_pos hx0 hd'.pruned
  have hmh : g.hLen + g.mLen = n := g.hLen_add_mLen
  have hm_eq : g.mLen = g.blockSize ⟨0, g.hblocks_pos⟩ := by
    have h1 := g.sum_blockSize
    have hfr : List.finRange g.blocks = [⟨0, g.hblocks_pos⟩] := by
      have hlen : (List.finRange g.blocks).length = 1 := by simp [hb]
      cases hf : List.finRange g.blocks with
      | nil => rw [hf] at hlen; simp at hlen
      | cons a tl =>
          cases tl with
          | cons _ _ => rw [hf] at hlen; simp only [List.length_cons] at hlen; omega
          | nil => congr 1; exact Fin.ext (by have := a.isLt; omega)
    rw [hfr] at h1; simp [sumNat] at h1; exact h1.symm
  have hd_sum : sumNat (dIntDag g d') (List.finRange g.blocks) = dIntDag g d' ⟨0, g.hblocks_pos⟩ := by
    have hfr : List.finRange g.blocks = [⟨0, g.hblocks_pos⟩] := by
      have hlen : (List.finRange g.blocks).length = 1 := by simp [hb]
      cases hf : List.finRange g.blocks with
      | nil => rw [hf] at hlen; simp at hlen
      | cons a tl =>
          cases tl with
          | cons _ _ => rw [hf] at hlen; simp only [List.length_cons] at hlen; omega
          | nil => congr 1; exact Fin.ext (by have := a.isLt; omega)
    rw [hfr]; simp [sumNat]
  have ha_sum : sumNat (aClsDag g d') (List.finRange g.blocks) = aClsDag g d' ⟨0, g.hblocks_pos⟩ := by
    have hfr : List.finRange g.blocks = [⟨0, g.hblocks_pos⟩] := by
      have hlen : (List.finRange g.blocks).length = 1 := by simp [hb]
      cases hf : List.finRange g.blocks with
      | nil => rw [hf] at hlen; simp at hlen
      | cons a tl =>
          cases tl with
          | cons _ _ => rw [hf] at hlen; simp only [List.length_cons] at hlen; omega
          | nil => congr 1; exact Fin.ext (by have := a.isLt; omega)
    rw [hfr]; simp [sumNat]
  have hcr0 : totalCrossJoins g d' = 0 := by
    unfold totalCrossJoins
    have : allPairs (List.finRange g.blocks) = [] := by
      have hlen : (allPairs (List.finRange g.blocks)).length = 0 := by
        rw [allPairs_length, List.length_finRange, hb]; rfl
      exact List.eq_nil_of_length_eq_zero hlen
    rw [this]; rfl
  unfold exactLeafPB1Size
  by_cases hh : g.hLen = 0
  · simp only [hh, ite_true]
    by_cases hm1 : g.mLen = 1
    · omega
    · have hm2 : 2 ≤ g.blockSize ⟨0, g.hblocks_pos⟩ := by have := g.blockSize_pos ⟨0, g.hblocks_pos⟩; omega
      have hblk := (lemma_J1_block_contrib_leafP g d' hd' hlp_d' ⟨0, g.hblocks_pos⟩ (Or.inr hm2)).2.2.1
      omega
  · simp only [hh, ite_false]
    have hh1 : 1 ≤ g.hLen := by omega
    have ⟨_, hneut⟩ := lemma_J2_b1_neutral_leafP g d' hd' hlp_d' hb hh1
    by_cases hm1 : g.mLen = 1
    · simp only [hm1, ite_true]; omega
    · simp only [hm1, ite_false]
      have hm2 : 2 ≤ g.blockSize ⟨0, g.hblocks_pos⟩ := by have := g.blockSize_pos ⟨0, g.hblocks_pos⟩; omega
      have hblk := (lemma_J1_block_contrib_leafP g d' hd' hlp_d' ⟨0, g.hblocks_pos⟩ (Or.inr hm2)).2.2.1
      omega

/-- **Theorem J(1) lower bound (all `p : Nat`, supporting Theorem K3 `b = 1` `leaf-P` invariance)**:
    For `b = 1`, `exactLeafPB1Size g ≤ d.size` (`2n - 1`, `n + 2`, `n + c_0 + 3`). -/
theorem theorem_J_b1_lower_pin {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsExactGuardDagPin g p d) (hlp : d.IsLeafP) (hb : g.blocks = 1) :
    exactLeafPB1Size g ≤ d.size := by
  obtain ⟨d', hsz_le, hlp', hd'⟩ := prune_exact_guard_pin g d hd
  exact Nat.le_trans (theorem_J_b1_lower_pruned g d' hd' (hlp' hlp) hb) hsz_le

/-! ### 5. Lemma J3: Exact `b = 2, h = 0` constant-free `leaf-P` lower bound (`13` / `2m + 8`) -/

def isOrientCrossPair {k : Nat} (o0 o1 : Fin k) (s0 s1 : Bool) : Mk k → Mk k → Bool
  | .atom oa sa, .atom ob sb =>
      decide ((oa = o0 ∧ sa = s0 ∧ ob = o1 ∧ sb = s1) ∨
              (oa = o1 ∧ sa = s1 ∧ ob = o0 ∧ sb = s0))
  | _, _ => false

def crossOrientDag {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) (o0 o1 : Fin k) (s0 s1 : Bool) : Nat :=
  let x0 := embed (padNeut p g.rep)
  (List.finRange d.size).countP (fun i =>
    d.isJoin i && isOrientCrossPair o0 o1 s0 s1
      (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
      (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)))

/-- **Lemma J3 (4 oriented cross joins)**: For `b = 2, h = 0` (`p = 0`), a target-pruned `IsLeafP`
    guard DAG contains at least one surviving join in each of the 4 oriented cross-join types
    `{a_0, a_1}`, `{P a_0, P a_1}`, `{a_0, P a_1}`, `{P a_0, a_1}` (hence `totalCrossJoins ≥ 4`). -/
theorem lemma_J3_four_oriented_cross {k n : Nat} (g : Cell k n) (d : Dag (n + 0))
    (hd : IsPrunedGuardPin (p := 0) g d) (hlp : d.IsLeafP) (hb : g.blocks = 2) (hh : g.hLen = 0) :
    let r0 : Fin g.blocks := ⟨0, by omega⟩
    let r1 : Fin g.blocks := ⟨1, by omega⟩
    (∀ s0 s1 : Bool, 1 ≤ crossOrientDag g d (g.blockOrbit r0) (g.blockOrbit r1) s0 s1) ∧
    4 ≤ totalCrossJoins g d := by
  intro r0 r1
  let o0 := g.blockOrbit r0
  let o1 := g.blockOrbit r1
  let x0 := embed (padNeut 0 g.rep)
  have hne_o : o0 ≠ o1 := fun h => by have := congrArg Fin.val h; dsimp [o0, o1, Cell.blockOrbit, r0, r1] at this; omega
  have hne_r : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
  -- Since `h = 0` and `p = 0`, `eBDag g d = 0` (no wire in `d` can evaluate to `.neut`!).
  have hno_neut_in : ∀ v : Fin (n + 0), x0 v ≠ .neut := by
    intro v; have hvlt : v.val < n := v.isLt; simp only [x0, embed, padNeut, hvlt, dite_true]
    have hnb : g.inB ⟨v.val, hvlt⟩ = false := by
      cases hb' : g.inB ⟨v.val, hvlt⟩ with
      | false => rfl
      | true =>
          exfalso
          have hmem : (⟨v.val, hvlt⟩ : Fin n) ∈ g.neutralList := List.mem_filter.mpr ⟨List.mem_finRange _, hb'⟩
          have hpos : 0 < g.hLen := List.length_pos_of_mem hmem
          omega
    cases hr : g.rep ⟨v.val, hvlt⟩ with
    | none => unfold Cell.inB at hnb; rw [hr] at hnb; cases hnb
    | some _ => simp only [embedAtom]; exact fun h => nomatch h
  have hno_neut_gate : ∀ (m : Nat) (hm : m < d.size), evalDagGate x0 d m hm ≠ .neut := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm hneut
        have href_nn : ∀ (ref : DagRef (n + 0) m), evalDagRef x0 d (Nat.le_of_lt hm) ref ≠ .neut := by
          intro ref; cases ref with
          | inp v f => simp only [evalDagRef]; intro h; exact hno_neut_in v ((Mk.invPBool_eq_neut_iff f _).mp h)
          | gate u f => simp only [evalDagRef]; intro h; exact ih u.val u.isLt (Nat.lt_trans u.isLt hm) ((Mk.invPBool_eq_neut_iff f _).mp h)
        let i : Fin d.size := ⟨m, hm⟩
        rcases pruned_gate_cases hd.pruned i with ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
        · rw [ht] at hneut; cases hneut
        · rw [ht] at hneut; cases hneut
        · simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
          rw [evalDagGate_eq x0 d i, hmta.1] at hneut; simp only [Bool.false_eq_true, ite_false] at hneut
          rcases hmta.2 with ⟨hu, _⟩ | ⟨_, hv⟩
          · rw [hu, Mk.meet_top_left] at hneut; exact href_nn (d.rhs i) hneut
          · rw [hv, Mk.meet_top_right] at hneut; exact href_nn (d.lhs i) hneut
        · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
          rw [evalDagGate_eq x0 d i, hmaa.1.1.1] at hneut; simp only [Bool.false_eq_true, ite_false] at hneut
          rw [hmaa.2, Mk.meet_self] at hneut; exact href_nn (d.rhs i) hneut
  have hno_neut_ref : ∀ (i : Fin d.size),
      evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) ≠ .neut ∧
      evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) ≠ .neut := by
    intro i; constructor
    · cases h : d.lhs i with
      | inp v f => simp only [evalDagRef]; intro hn; exact hno_neut_in v ((Mk.invPBool_eq_neut_iff f _).mp hn)
      | gate u f => simp only [evalDagRef]; intro hn; exact hno_neut_gate u.val (Nat.lt_trans u.isLt i.isLt) ((Mk.invPBool_eq_neut_iff f _).mp hn)
    · cases h : d.rhs i with
      | inp v f => simp only [evalDagRef]; intro hn; exact hno_neut_in v ((Mk.invPBool_eq_neut_iff f _).mp hn)
      | gate u f => simp only [evalDagRef]; intro hn; exact hno_neut_gate u.val (Nat.lt_trans u.isLt i.isLt) ((Mk.invPBool_eq_neut_iff f _).mp hn)
  have h1 : ∀ s0 s1 : Bool, 1 ≤ crossOrientDag g d o0 o1 s0 s1 := by
    intro s0 s1
    by_cases hz : crossOrientDag g d o0 o1 s0 s1 = 0
    · exfalso
      have hnone : ∀ i : Fin d.size,
          (d.isJoin i && isOrientCrossPair o0 o1 s0 s1
            (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
            (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i))) = false :=
        fun i => (countP_eq_zero_iff _ _).mp hz i (List.mem_finRange i)
      -- Merge `o1` into `o0` with `flip := xor s0 s1` so both `(o0, !s0)` and `(o1, !s1)` map to `c = .atom o0 (!s0)`!
      let flip : Bool := xor s0 s1
      let c : Mk k := .atom o0 (!s0)
      let x' : Word k n := fun v => mergeAtomMap o1 o0 flip (g.rep v)
      let xf := embed (padNeut 0 x')
      have hxi : x' (g.repCoord r1) = some (o0, xor false flip) := by
        simp [x', g.repCoord_val r1, mergeAtomMap, o1, r1, Cell.blockOrbit]
      have hxj : x' (g.repCoord r0) = some (o0, false) := by
        dsimp only [x']; rw [g.repCoord_val r0]; simp only [mergeAtomMap]
        change (if o0 = o1 then some (o0, xor false flip) else some (o0, false)) = some (o0, false)
        simp [hne_o]
      have hnm := not_match_of_orbit_merge g hne_r.symm (g.repCoord_inBlock r1) (g.repCoord_inBlock r0) hxi hxj
      have hnd := not_disjoint_of_supp_some g (x := x') (g.repCoord_inB_false r0) (by rw [hxj]; intro h; cases h)
      have hbot : evalDag xf d = .bot := hd.bot_off x' hnm hnd
      -- Induction: target `⊤` stays in `↑c`, target `(o0, !s0)` or `(o1, !s1)` evaluates to `c`!
      have hgate : ∀ (m : Nat) (hm : m < d.size),
          (evalDagGate x0 d m hm = .top → Mk.inUp c (evalDagGate xf d m hm) = true) ∧
          ((evalDagGate x0 d m hm = .atom o0 (!s0) ∨ evalDagGate x0 d m hm = .atom o1 (!s1)) →
            evalDagGate xf d m hm = c) := by
        intro m; induction m using Nat.strongRecOn with
        | ind m ih =>
            intro hm
            have href : ∀ (ref : DagRef (n + 0) m), ref.isLeafP →
                (evalDagRef x0 d (Nat.le_of_lt hm) ref = .top → Mk.inUp c (evalDagRef xf d (Nat.le_of_lt hm) ref) = true) ∧
                ((evalDagRef x0 d (Nat.le_of_lt hm) ref = .atom o0 (!s0) ∨
                  evalDagRef x0 d (Nat.le_of_lt hm) ref = .atom o1 (!s1)) →
                  evalDagRef xf d (Nat.le_of_lt hm) ref = c) := by
              intro ref hrlp; cases ref with
              | inp v f =>
                  have hvlt : v.val < n := v.isLt
                  simp only [evalDagRef, x0, xf, embed, padNeut, hvlt, dite_true]
                  have hmap : Mk.invPBool f (embedAtom (x' ⟨v.val, hvlt⟩)) =
                      mergeMkMap o1 o0 flip (Mk.invPBool f (embedAtom (g.rep ⟨v.val, hvlt⟩))) := by
                    rw [mergeMkMap_invPBool, mergeMkMap_embedAtom]
                  rw [hmap]
                  refine ⟨(fun ht => by
                    exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (embedAtom_isCarrierAtom (g.rep ⟨v.val, hvlt⟩))
                    rw [ht] at ha; cases ha), fun hor => ?_⟩
                  rcases hor with h0 | h1'
                  · rw [h0]; simp [mergeMkMap, hne_o, c]
                  · rw [h1']; simp only [mergeMkMap, ite_true, c, flip]
                    congr 1; cases s0 <;> cases s1 <;> rfl
              | gate u f =>
                  have hff : f = false := hrlp; subst hff
                  simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false]
                  exact ih u.val u.isLt (Nat.lt_trans u.isLt hm)
            let i : Fin d.size := ⟨m, hm⟩
            have hlu := href (d.lhs i) (hlp.1 i).1
            have hrv := href (d.rhs i) (hlp.1 i).2
            rcases pruned_gate_cases hd.pruned i with ⟨hji, hti⟩ | ⟨hmtt, hti⟩ | ⟨hmta, ha⟩ | ⟨hmaa, ha⟩
            · -- Surviving join: since no `.neut` and not `(o0, s0) ∨ (o1, s1)`, one arm is `(o0, !s0)` or `(o1, !s1)`!
              refine ⟨fun _ => ?_, (fun hor => by rcases hor with h | h <;> (rw [hti] at h; cases h))⟩
              rw [evalDagGate_eq xf d i, hji]; simp only [ite_true]
              have ⟨hau, hav, hne⟩ := hd.pruned.join_atoms i hji
              have hru := dag_inRgExt_pin g d (Nat.le_of_lt hm) (d.lhs i)
              have hrv_r := dag_inRgExt_pin g d (Nat.le_of_lt hm) (d.rhs i)
              have hnn := hno_neut_ref i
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
                        by_cases h0 : oa.val = 0
                        · exact Or.inl (Fin.ext h0)
                        · exact Or.inr (Fin.ext (by dsimp [o1, r1, Cell.blockOrbit]; omega))
                      have hob : ob = o0 ∨ ob = o1 := by
                        by_cases h0 : ob.val = 0
                        · exact Or.inl (Fin.ext h0)
                        · exact Or.inr (Fin.ext (by dsimp [o1, r1, Cell.blockOrbit]; omega))
                      rcases hoa with rfl | rfl <;> rcases hob with rfl | rfl
                      · -- internal `o0` join: `sa ≠ sb`, one is `!s0`
                        have hsne : sa ≠ sb := fun hs => hne (by rw [hu0, hv0, hs])
                        by_cases hsa : sa = !s0
                        · rw [hlu.2 (Or.inl (by rw [hu0, hsa]))]; exact Mk.inUp_join_of_left c _ _ trivial (by simp [Mk.inUp])
                        · have hsb : sb = !s0 := by cases s0 <;> cases sa <;> cases sb <;> first | rfl | exact absurd rfl hsne | exact absurd rfl hsa
                          rw [hrv.2 (Or.inl (by rw [hv0, hsb]))]; exact Mk.inUp_join_of_right c _ _ trivial (by simp [Mk.inUp])
                      · -- cross `(o0, sa)` and `(o1, sb)`
                        by_cases hsa : sa = !s0
                        · rw [hlu.2 (Or.inl (by rw [hu0, hsa]))]; exact Mk.inUp_join_of_left c _ _ trivial (by simp [Mk.inUp])
                        · by_cases hsb : sb = !s1
                          · rw [hrv.2 (Or.inr (by rw [hv0, hsb]))]; exact Mk.inUp_join_of_right c _ _ trivial (by simp [Mk.inUp])
                          · exfalso
                            have ha' : sa = s0 := by cases s0 <;> cases sa <;> first | rfl | exact absurd rfl hsa
                            have hb' : sb = s1 := by cases s1 <;> cases sb <;> first | rfl | exact absurd rfl hsb
                            rw [hu0, hv0, ha', hb'] at hnc; simp [isOrientCrossPair] at hnc
                      · -- cross `(o1, sa)` and `(o0, sb)`
                        by_cases hsa : sa = !s1
                        · rw [hlu.2 (Or.inr (by rw [hu0, hsa]))]; exact Mk.inUp_join_of_left c _ _ trivial (by simp [Mk.inUp])
                        · by_cases hsb : sb = !s0
                          · rw [hrv.2 (Or.inl (by rw [hv0, hsb]))]; exact Mk.inUp_join_of_right c _ _ trivial (by simp [Mk.inUp])
                          · exfalso
                            have ha' : sa = s1 := by cases s1 <;> cases sa <;> first | rfl | exact absurd rfl hsa
                            have hb' : sb = s0 := by cases s0 <;> cases sb <;> first | rfl | exact absurd rfl hsb
                            rw [hu0, hv0, ha', hb'] at hnc; simp [isOrientCrossPair] at hnc
                      · -- internal `o1` join: `sa ≠ sb`, one is `!s1`
                        have hsne : sa ≠ sb := fun hs => hne (by rw [hu0, hv0, hs])
                        by_cases hsa : sa = !s1
                        · rw [hlu.2 (Or.inr (by rw [hu0, hsa]))]; exact Mk.inUp_join_of_left c _ _ trivial (by simp [Mk.inUp])
                        · have hsb : sb = !s1 := by cases s1 <;> cases sa <;> cases sb <;> first | rfl | exact absurd rfl hsne | exact absurd rfl hsa
                          rw [hrv.2 (Or.inr (by rw [hv0, hsb]))]; exact Mk.inUp_join_of_right c _ _ trivial (by simp [Mk.inUp])
            · -- `M_tt`
              simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmtt
              refine ⟨fun _ => ?_, (fun hor => by rcases hor with h | h <;> (rw [hti] at h; cases h))⟩
              rw [evalDagGate_eq xf d i, hmtt.1.1]; simp only [Bool.false_eq_true, ite_false]
              rw [Mk.inUp_meet c _ _ trivial, hlu.1 hmtt.1.2, hrv.1 hmtt.2]; rfl
            · -- `M_ta`
              simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
              refine ⟨(fun ht => by rw [ht] at ha; cases ha), fun hor => ?_⟩
              rw [evalDagGate_eq x0 d i, hmta.1] at hor; simp only [Bool.false_eq_true, ite_false] at hor
              rw [evalDagGate_eq xf d i, hmta.1]; simp only [Bool.false_eq_true, ite_false]
              rcases hmta.2 with ⟨hu, _⟩ | ⟨_, hv⟩
              · rw [hu, Mk.meet_top_left] at hor; rw [hrv.2 hor]
                rcases inUp_cases (hlu.1 hu) with h | h <;> rw [h]
                · exact Mk.meet_self c
                · exact Mk.meet_top_left c
              · rw [hv, Mk.meet_top_right] at hor; rw [hlu.2 hor]
                rcases inUp_cases (hrv.1 hv) with h | h <;> rw [h]
                · exact Mk.meet_self c
                · exact Mk.meet_top_right c
            · -- `M_aa`
              simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
              refine ⟨(fun ht => by rw [ht] at ha; cases ha), fun hor => ?_⟩
              rw [evalDagGate_eq x0 d i, hmaa.1.1.1] at hor; simp only [Bool.false_eq_true, ite_false] at hor
              rw [hmaa.2, Mk.meet_self] at hor
              rw [evalDagGate_eq xf d i, hmaa.1.1.1]; simp only [Bool.false_eq_true, ite_false]
              have hor_l : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs i) = .atom o0 (!s0) ∨
                           evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs i) = .atom o1 (!s1) := by
                rw [hmaa.2]; exact hor
              rw [hlu.2 hor_l, hrv.2 hor, Mk.meet_self]
      obtain ⟨o, fo, ho⟩ := hd.pruned.out_gate
      have hfo : fo = false := by have := hlp.2; rw [ho] at this; exact this
      subst hfo
      have hot : evalDagGate x0 d o.val o.isLt = .top := by
        have ht := hd.pruned.eval_top; unfold evalDag at ht; rw [ho] at ht; exact ht
      have hup := (hgate o.val o.isLt).1 hot
      have hob : evalDagGate xf d o.val o.isLt = .bot := by
        unfold evalDag at hbot; rw [ho] at hbot; exact hbot
      rw [hob] at hup; simp [Mk.inUp] at hup
    · omega
  refine ⟨h1, ?_⟩
  -- Sum the 4 disjoint oriented cross buckets to obtain `4 ≤ totalCrossJoins g d`.
  have hcr_eq : totalCrossJoins g d = crossDag g d r0 r1 false + crossDag g d r0 r1 true := by
    unfold totalCrossJoins
    have hp : allPairs (List.finRange g.blocks) = [(r0, r1)] := by
      have hnd := allPairs_nodup_of_pairwise (List.finRange g.blocks) (finRange_pairwise g.blocks)
      have hlen : (allPairs (List.finRange g.blocks)).length = 1 := by
        rw [allPairs_length, List.length_finRange, hb]; rfl
      have hmem := mem_allPairs_of_lt (List.finRange g.blocks) (finRange_pairwise g.blocks)
        (List.mem_finRange r0) (List.mem_finRange r1) (by dsimp [r0, r1]; omega)
      cases hap : allPairs (List.finRange g.blocks) with
      | nil => rw [hap] at hlen; simp at hlen
      | cons a tl =>
          cases tl with
          | cons _ _ => rw [hap] at hlen; simp only [List.length_cons] at hlen; omega
          | nil =>
              rw [hap] at hmem; cases hmem with
              | head => rfl
              | tail _ h => cases h
    rw [hp]; simp [sumNat]
  have hsplit_F : crossDag g d r0 r1 false = crossOrientDag g d o0 o1 false false + crossOrientDag g d o0 o1 true true := by
    unfold crossDag crossOrientDag; rw [countP_eq_sumNat, countP_eq_sumNat, countP_eq_sumNat, ← sumNat_add]
    apply sumNat_congr; intro i _
    cases d.isJoin i with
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
  have hsplit_T : crossDag g d r0 r1 true = crossOrientDag g d o0 o1 false true + crossOrientDag g d o0 o1 true false := by
    unfold crossDag crossOrientDag; rw [countP_eq_sumNat, countP_eq_sumNat, countP_eq_sumNat, ← sumNat_add]
    apply sumNat_congr; intro i _
    cases d.isJoin i with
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
  have := h1 false false; have := h1 true true; have := h1 false true; have := h1 true false
  omega

/-- **Lemma J3 pruned core (`b = 2, h = 0`, `p = 0`)**:
    Every target-pruned `IsLeafP` guard `d' : Dag (n + 0)` satisfies `exactLeafPB2H0Size g ≤ d'.size`. -/
theorem lemma_J3_b2_h0_lower_pruned {k n : Nat} (g : Cell k n) (d' : Dag (n + 0))
    (hd' : IsPrunedGuardPin (p := 0) g d') (hlp_d' : d'.IsLeafP) (hb : g.blocks = 2) (hh : g.hLen = 0) :
    exactLeafPB2H0Size g ≤ d'.size := by
  let x0 := embed (padNeut 0 g.rep)
  have hx0 : ∀ v, Mk.isCarrierAtom (x0 v) := fun _ => embedAtom_isCarrierAtom _
  obtain ⟨o, fo, ho⟩ := hd'.pruned.out_gate
  have ⟨_, hsz⟩ := lemma_I2_top_gate_accounting hx0 hd'.pruned ho
  dsimp only [x0] at hsz
  have hJ := pruned_J_decomp g d' hd'.pruned
  have hA := pruned_A_decomp g d'
  have hJpos := pruned_joins_pos hx0 hd'.pruned
  have ⟨_, hcr4⟩ := lemma_J3_four_oriented_cross g d' hd' hlp_d' hb hh
  -- Since `h = 0` and `p = 0`, `eBDag g d' = 0`.
  have heB0 : eBDag g d' = 0 := by
    have hno_neut_in : ∀ v : Fin (n + 0), x0 v ≠ .neut := by
      intro v; have hvlt : v.val < n := v.isLt; simp only [x0, embed, padNeut, hvlt, dite_true]
      have hnb : g.inB ⟨v.val, hvlt⟩ = false := by
        cases hb' : g.inB ⟨v.val, hvlt⟩ with
        | false => rfl
        | true =>
            exfalso; have hpos : 0 < g.hLen := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange _, hb'⟩); omega
      cases hr : g.rep ⟨v.val, hvlt⟩ with
      | none => unfold Cell.inB at hnb; rw [hr] at hnb; cases hnb
      | some _ => simp only [embedAtom]; exact fun h => nomatch h
    have hnn_g : ∀ (m : Nat) (hm : m < d'.size), evalDagGate x0 d' m hm ≠ .neut := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ih =>
          intro hm hneut
          have hr_nn : ∀ (ref : DagRef (n + 0) m), evalDagRef x0 d' (Nat.le_of_lt hm) ref ≠ .neut := by
            intro ref; cases ref with
            | inp v f => simp only [evalDagRef]; intro h; exact hno_neut_in v ((Mk.invPBool_eq_neut_iff f _).mp h)
            | gate u f => simp only [evalDagRef]; intro h; exact ih u.val u.isLt (Nat.lt_trans u.isLt hm) ((Mk.invPBool_eq_neut_iff f _).mp h)
          let i : Fin d'.size := ⟨m, hm⟩
          rcases pruned_gate_cases hd'.pruned i with ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
          · rw [ht] at hneut; cases hneut
          · rw [ht] at hneut; cases hneut
          · simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
            rw [evalDagGate_eq x0 d' i, hmta.1] at hneut; simp only [Bool.false_eq_true, ite_false] at hneut
            rcases hmta.2 with ⟨hu, _⟩ | ⟨_, hv⟩
            · rw [hu, Mk.meet_top_left] at hneut; exact hr_nn (d'.rhs i) hneut
            · rw [hv, Mk.meet_top_right] at hneut; exact hr_nn (d'.lhs i) hneut
          · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
            rw [evalDagGate_eq x0 d' i, hmaa.1.1.1] at hneut; simp only [Bool.false_eq_true, ite_false] at hneut
            rw [hmaa.2, Mk.meet_self] at hneut; exact hr_nn (d'.rhs i) hneut
    exact (countP_eq_zero_iff _ _).mpr (fun i _ => by
      have hnl : evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.lhs i) ≠ .neut := by
        cases h : d'.lhs i with
        | inp v f => simp only [evalDagRef]; intro hn; exact hno_neut_in v ((Mk.invPBool_eq_neut_iff f _).mp hn)
        | gate u f => simp only [evalDagRef]; intro hn; exact hnn_g u.val (Nat.lt_trans u.isLt i.isLt) ((Mk.invPBool_eq_neut_iff f _).mp hn)
      have hnr : evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i) ≠ .neut := by
        cases h : d'.rhs i with
        | inp v f => simp only [evalDagRef]; intro hn; exact hno_neut_in v ((Mk.invPBool_eq_neut_iff f _).mp hn)
        | gate u f => simp only [evalDagRef]; intro hn; exact hnn_g u.val (Nat.lt_trans u.isLt i.isLt) ((Mk.invPBool_eq_neut_iff f _).mp hn)
      cases hji : d'.isJoin i with
      | false => rfl
      | true =>
          simp only [Bool.true_and]
          cases hl : evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.lhs i) with
          | bot | top | atom _ _ =>
              cases hr : evalDagRef x0 d' (Nat.le_of_lt i.isLt) (d'.rhs i) with
              | bot | top | atom _ _ => rfl
              | neut => exact absurd hr hnr
          | neut => exact absurd hl hnl)
  -- By Lemma I6(2), some block `r_star` has `dIntDag g d' r_star ≥ 2`.
  obtain ⟨r_star, hr_star⟩ := lemma_I6_first_internal_join_b2_h0 g d' hd' hb heB0
  let r0 : Fin g.blocks := ⟨0, by omega⟩
  let r1 : Fin g.blocks := ⟨1, by omega⟩
  have hblks_sum : ∀ f : Fin g.blocks → Nat, sumNat f (List.finRange g.blocks) = f r0 + f r1 := by
    intro f
    have hfr : List.finRange g.blocks = [r0, r1] := by
      have hlen : (List.finRange g.blocks).length = 2 := by simp [hb]
      refine List.ext_getElem (by simp [hlen]) fun j h1 h2 => ?_
      have hj : j = 0 ∨ j = 1 := by simp at h2; omega
      rcases hj with rfl | rfl <;> apply Fin.ext <;> simp [r0, r1]
    rw [hfr]; simp [sumNat]
  have hm_eq : g.mLen = g.blockSize r0 + g.blockSize r1 := by
    rw [← g.sum_blockSize, hblks_sum]
  have hc0_pos := g.blockSize_pos r0
  have hc1_pos := g.blockSize_pos r1
  have hJ1_0 := lemma_J1_block_contrib_leafP g d' hd' hlp_d' r0 (Or.inl (by omega))
  have hJ1_1 := lemma_J1_block_contrib_leafP g d' hd' hlp_d' r1 (Or.inl (by omega))
  have hr_cases : r_star = r0 ∨ r_star = r1 := by
    by_cases h0 : r_star.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by have := r_star.isLt; dsimp [r1]; omega))
  unfold exactLeafPB2H0Size
  by_cases hm2 : g.mLen = 2
  · simp only [hm2, ite_true]
    have hc0 : g.blockSize r0 = 1 := by omega
    have hc1 : g.blockSize r1 = 1 := by omega
    rcases hr_cases with hr_eq | hr_eq
    · rw [hr_eq] at hr_star
      have h0_ex := hJ1_0.2.2.2.2.2 hr_star hc0
      have h1_base := hJ1_1.2.2.1
      clear hJ1_0 hJ1_1
      rw [hblks_sum] at hJ; rw [hblks_sum] at hA; omega
    · rw [hr_eq] at hr_star
      have h1_ex := hJ1_1.2.2.2.2.2 hr_star hc1
      have h0_base := hJ1_0.2.2.1
      clear hJ1_0 hJ1_1
      rw [hblks_sum] at hJ; rw [hblks_sum] at hA; omega
  · simp only [hm2, ite_false]
    rcases hr_cases with hr_eq | hr_eq
    · rw [hr_eq] at hr_star
      have h0_ex := hJ1_0.2.2.2.2.1 hr_star
      have h1_base := hJ1_1.2.2.1
      clear hJ1_0 hJ1_1
      rw [hblks_sum] at hJ; rw [hblks_sum] at hA; omega
    · rw [hr_eq] at hr_star
      have h1_ex := hJ1_1.2.2.2.2.1 hr_star
      have h0_base := hJ1_0.2.2.1
      clear hJ1_0 hJ1_1
      rw [hblks_sum] at hJ; rw [hblks_sum] at hA; omega

/-- **Lemma J3 / Theorem J(2) lower bound**: Exact constant-free `leaf-P` lower bound
    `13` (`m = 2`) and `2m + 8` (`m ≥ 3`) for `b = 2, h = 0`. -/
theorem lemma_J3_b2_h0_lower {k n : Nat} (g : Cell k n) (d : Dag n)
    (hd : IsExactGuardDag g d) (hlp : d.IsLeafP) (hb : g.blocks = 2) (hh : g.hLen = 0) :
    exactLeafPB2H0Size g ≤ d.size := by
  obtain ⟨d', hsz_le, hlp', hd'⟩ := prune_exact_guard_pin (p := 0) g d ((isExactGuardDagPin_zero_iff g d).mpr hd)
  exact Nat.le_trans (lemma_J3_b2_h0_lower_pruned g d' hd' (hlp' hlp) hb hh) hsz_le

/-! ### 6. Unpruned wrappers for Theorem J(3)–(5) lower bounds -/

/-- **Theorem J(3) lower bound** (`b = 2, h ≥ 1`): `2 * m + h + 5 ≤ d.size` (`= D_0`). -/
theorem theorem_J_b2_h_ge1_lower {k n : Nat} (g : Cell k n) (d : Dag n)
    (hd : IsExactGuardDag g d) (hlp : d.IsLeafP) (hb : g.blocks = 2) (hh : 1 ≤ g.hLen) :
    2 * g.mLen + g.hLen + 5 ≤ d.size := by
  obtain ⟨d', hsz_le, hlp', hd'⟩ := prune_exact_guard_pin (p := 0) g d ((isExactGuardDagPin_zero_iff g d).mpr hd)
  have h1 := leafP_base_lower_b_ge2 g d' hd' (hlp' hlp) (by omega)
  have hmb := g.blocks_le_mLen
  unfold leafPBaseD0 at h1; simp only [hb, hh, ite_true] at h1; omega

/-- **Theorem J(4) lower bound** (`b ≥ 3, h = 0`): `2 * b^2 + 2 * (m - b) ≤ d.size` (`= D_0 + 1`). -/
theorem theorem_J_b_ge3_h0_lower {k n : Nat} (g : Cell k n) (d : Dag n)
    (hd : IsExactGuardDag g d) (hlp : d.IsLeafP) (hb : 3 ≤ g.blocks) (hh : g.hLen = 0) :
    2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) ≤ d.size := by
  obtain ⟨d', hsz_le, hlp', hd'⟩ := prune_exact_guard_pin (p := 0) g d ((isExactGuardDagPin_zero_iff g d).mpr hd)
  have h1 := leafP_h0_lower_b_ge2 g d' hd' (hlp' hlp) (by omega) hh
  have hb2 : 1 ≤ g.blocks * g.blocks := by
    have : 3 * 3 ≤ g.blocks * g.blocks := Nat.mul_le_mul hb hb; omega
  unfold leafPBaseD0 at h1; simp only [hh, Nat.not_le_of_lt (Nat.zero_lt_one), ite_false] at h1; omega

/-- **Theorem J(5) lower bound** (`b ≥ 3, h ≥ 1`): `2 * b^2 + 2 * (m - b) + h + 1 ≤ d.size` (`= D_0`). -/
theorem theorem_J_b_ge3_h_ge1_lower {k n : Nat} (g : Cell k n) (d : Dag n)
    (hd : IsExactGuardDag g d) (hlp : d.IsLeafP) (hb : 3 ≤ g.blocks) (hh : 1 ≤ g.hLen) :
    2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) + g.hLen + 1 ≤ d.size := by
  obtain ⟨d', hsz_le, hlp', hd'⟩ := prune_exact_guard_pin (p := 0) g d ((isExactGuardDagPin_zero_iff g d).mpr hd)
  have h1 := leafP_base_lower_b_ge2 g d' hd' (hlp' hlp) (by omega)
  have hb2 : 1 ≤ g.blocks * g.blocks := by
    have : 3 * 3 ≤ g.blocks * g.blocks := Nat.mul_le_mul hb hb; omega
  unfold leafPBaseD0 at h1; simp only [hh, ite_true] at h1; omega

end OddFlatCircuitComplexity
