/-
  OddFlatCircuitComplexity.UnrestrictedLower — Finite unsigned and signed
  union-find component machinery, Lemma I3 (occupied-block contribution
  `a_i + 2 d_i ≥ c_i + 1`, `d_i ≥ 2 → +3`), Lemma I4 (neutral contribution
  `a_B + 2 E ≥ h + 2` with pinned-`e` support), base lower bound (I.5),
  Lemma I6(1) (last-join `h = 0` `+1` sharpening), Lemma I6(2) (first-internal-join
  `b = 2, h = 0` `+2` sharpening), Lemma I6(3) (`b = 1` all 3 regimes), and
  complete Theorem I lower bound `theorem_I_lower_pin` / `theorem_I_lower`.

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatCircuitComplexity.TargetPruning

namespace OddFlatCircuitComplexity

/-! ### 1. Choice-free unsigned and signed finite union-find -/

/-- Number of active colors `< bound` hit by a finite vertex list `V`. -/
def numActiveColors {α : Type} (bound : Nat) (V : List α) (comp : α → Nat) : Nat :=
  (List.range bound).countP (fun c => V.any (fun v => decide (comp v = c)))

def ufStep {α : Type} (comp : α → Nat) (u w : α) : α → Nat :=
  let c1 := comp u
  let c2 := comp w
  fun z => if comp z = c2 then c1 else comp z

def ufRun {α : Type} (comp : α → Nat) : List (α × α) → (α → Nat)
  | [] => comp
  | (u, w) :: es => ufRun (ufStep comp u w) es

theorem ufStep_eq_self {α : Type} (comp : α → Nat) (u w : α) :
    ufStep comp u w u = ufStep comp u w w := by
  unfold ufStep; by_cases h : comp u = comp w <;> simp [h]

theorem ufStep_preserves_eq {α : Type} (comp : α → Nat) (u w x y : α)
    (h : comp x = comp y) : ufStep comp u w x = ufStep comp u w y := by
  simp [ufStep, h]

theorem ufRun_preserves_eq {α : Type} :
    (es : List (α × α)) → (comp : α → Nat) → ∀ x y, comp x = comp y →
      ufRun comp es x = ufRun comp es y
  | [], _, _, _, h => h
  | (u, w) :: es, comp, x, y, h =>
      ufRun_preserves_eq es (ufStep comp u w) x y (ufStep_preserves_eq comp u w x y h)

theorem ufRun_eq_of_mem {α : Type} :
    (es : List (α × α)) → (comp : α → Nat) → ∀ p ∈ es,
      ufRun comp es p.1 = ufRun comp es p.2
  | [], _, _, h => by cases h
  | (u, w) :: es, comp, p, hp => by
      cases hp with
      | head => exact ufRun_preserves_eq es (ufStep comp u w) u w (ufStep_eq_self comp u w)
      | tail _ hm => exact ufRun_eq_of_mem es (ufStep comp u w) p hm

theorem ufStep_numActiveColors_le {α : Type} (bound : Nat) (V : List α)
    (comp : α → Nat) (u w : α) :
    numActiveColors bound V comp ≤ numActiveColors bound V (ufStep comp u w) + 1 := by
  let c1 := comp u; let c2 := comp w
  by_cases heq : c1 = c2
  · have hsame : ufStep comp u w = comp := by
      funext z; unfold ufStep; dsimp only [c1, c2] at heq; by_cases h : comp z = comp w <;> simp [h, heq]
    rw [hsame]; omega
  · unfold numActiveColors
    rw [countP_eq_sumNat, countP_eq_sumNat]
    have hle := sumNat_le
      (fun c => if V.any (fun v => decide (comp v = c)) then 1 else 0)
      (fun c => (if V.any (fun v => decide (ufStep comp u w v = c)) then 1 else 0) +
                (if c = c2 then 1 else 0))
      (List.range bound)
      (fun c _ => by
        by_cases hc : c = c2
        · subst hc; simp only [ite_true]; split <;> omega
        · simp only [hc, ite_false, Nat.add_zero]
          cases h1 : V.any (fun v => decide (comp v = c)) with
          | false => exact Nat.zero_le _
          | true =>
              obtain ⟨v, hv, hvc⟩ := List.any_eq_true.mp h1
              have hcv : comp v = c := decide_eq_true_iff.mp hvc
              have hne : comp v ≠ comp w := by rw [hcv]; exact hc
              have h2 : V.any (fun v => decide (ufStep comp u w v = c)) = true :=
                List.any_eq_true.mpr ⟨v, hv, decide_eq_true_iff.mpr (by unfold ufStep; rw [ite_eq_right hne]; exact hcv)⟩
              simp [h2])
    rw [sumNat_add, sumNat_ite_eq c2 1 (List.range bound) (nodup_range_cf bound)] at hle
    by_cases hmem : c2 ∈ List.range bound <;> simp only [hmem, ite_true, ite_false] at hle <;> omega

theorem ufRun_numActiveColors_le {α : Type} (bound : Nat) (V : List α) :
    (es : List (α × α)) → (comp : α → Nat) →
    numActiveColors bound V comp ≤ numActiveColors bound V (ufRun comp es) + es.length
  | [], _ => by simp [ufRun]
  | (u, w) :: es, comp => by
      have h1 := ufStep_numActiveColors_le bound V comp u w
      have h2 := ufRun_numActiveColors_le bound V es (ufStep comp u w)
      simp only [ufRun, List.length_cons]; omega

theorem numActiveColors_init_fin {N : Nat} (V : List (Fin N)) (hnd : V.Nodup) :
    numActiveColors N V (fun v : Fin N => v.val) = V.length := by
  unfold numActiveColors
  have hcongr : (List.range N).countP (fun c => V.any (fun v : Fin N => decide (v.val = c))) =
      (List.finRange N).countP (fun v : Fin N => memDecList v V) := by
    have hmap : List.range N = (List.finRange N).map Fin.val := by
      have hlen : (List.range N).length = ((List.finRange N).map Fin.val).length := by simp
      refine List.ext_getElem hlen fun i h1 h2 => by simp
    rw [hmap, List.countP_map]
    rw [countP_eq_sumNat, countP_eq_sumNat]
    apply sumNat_congr; intro v _
    have heq : V.any (fun u : Fin N => decide (u.val = v.val)) = memDecList v V := by
      cases hm : memDecList v V with
      | true =>
          have hmem := (memDecList_eq_true v V).mp hm
          exact List.any_eq_true.mpr ⟨v, hmem, decide_eq_true_iff.mpr rfl⟩
      | false =>
          have hnot := (memDecList_eq_false v V).mp hm
          rw [List.any_eq_false]; intro u hu hdec
          exact hnot (by rw [← Fin.ext (decide_eq_true_iff.mp hdec)]; exact hu)
    simp [Function.comp, heq]
  rw [hcongr, ← length_filter_eq_countP,
      length_filter_memDecList V hnd (List.finRange N) (List.nodup_finRange N) (fun x _ => List.mem_finRange x)]

theorem numActiveColors_pos_of_ne_nil {α : Type} {bound : Nat} {V : List α}
    (hne : V ≠ []) (comp : α → Nat) (hb : ∀ v ∈ V, comp v < bound) :
    1 ≤ numActiveColors bound V comp := by
  cases V with
  | nil => exact absurd rfl hne
  | cons v0 rest =>
      have hv0 : v0 ∈ v0 :: rest := List.Mem.head _
      have hpos : 0 < numActiveColors bound (v0 :: rest) comp :=
        (countP_pos_iff_exists _ _).mpr
          ⟨comp v0, List.mem_range.mpr (hb v0 hv0), List.any_eq_true.mpr ⟨v0, hv0, decide_eq_true_iff.mpr rfl⟩⟩
      omega

theorem ufRun_bound {α : Type} (bound : Nat) :
    (es : List (α × α)) → (comp : α → Nat) →
    (∀ x, comp x < bound) → ∀ x, ufRun comp es x < bound
  | [], _, hb, x => hb x
  | (u, w) :: es, comp, hb, x =>
      ufRun_bound bound es (ufStep comp u w)
        (fun z => by unfold ufStep; split; exact hb u; exact hb z) x

/-- Signed union-find with unpinned-tree tracking (`good : Nat → Bool`). -/
structure SignedUF (N : Nat) where
  comp : Fin N → Nat
  sign : Fin N → Bool
  good : Nat → Bool

def sufInit (n p : Nat) : SignedUF (n + p) where
  comp v := v.val
  sign _ := false
  good c := decide (c < n)

def sufStep {N : Nat} (st : SignedUF N) (u w : Fin N) (δ : Bool) : SignedUF N :=
  let c1 := st.comp u
  let c2 := st.comp w
  if c1 = c2 then
    { comp := st.comp, sign := st.sign, good := fun c => if c = c1 then false else st.good c }
  else
    let flip := xor (xor (st.sign u) (st.sign w)) δ
    { comp := fun z => if st.comp z = c2 then c1 else st.comp z
      sign := fun z => if st.comp z = c2 then xor (st.sign z) flip else st.sign z
      good := fun c => if c = c1 then st.good c1 && st.good c2
                       else if c = c2 then false else st.good c }

def sufRun {N : Nat} (st : SignedUF N) : List (Fin N × Fin N × Bool) → SignedUF N
  | [] => st
  | (u, w, δ) :: es => sufRun (sufStep st u w δ) es

def numGood {N : Nat} (V : List (Fin N)) (st : SignedUF N) : Nat :=
  (List.range N).countP (fun c => st.good c && V.any (fun v => decide (st.comp v = c)))

/-- Invariant maintained by `sufStep` / `sufRun` on neutral vertex set `V`. -/
structure SignedUFInv (n p : Nat) (V : List (Fin (n + p)))
    (edges : List (Fin (n + p) × Fin (n + p) × Bool)) (st : SignedUF (n + p)) : Prop where
  comp_lt : ∀ v : Fin (n + p), st.comp v < n + p
  good_unpinned : ∀ v : Fin (n + p), st.good (st.comp v) = true → v.val < n
  edges_same_comp : ∀ e ∈ edges, st.comp e.1 = st.comp e.2.1
  good_sign_consistent : ∀ e ∈ edges, st.good (st.comp e.1) = true →
    xor (st.sign e.1) (st.sign e.2.1) = e.2.2

theorem sufInit_inv (n p : Nat) (V : List (Fin (n + p))) :
    SignedUFInv n p V [] (sufInit n p) :=
  ⟨fun v => v.isLt, fun v hg => decide_eq_true_iff.mp hg,
   (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem sufStep_inv (n p : Nat) (V : List (Fin (n + p)))
    (edges : List (Fin (n + p) × Fin (n + p) × Bool)) (st : SignedUF (n + p))
    (hinv : SignedUFInv n p V edges st) (u w : Fin (n + p)) (δ : Bool) :
    SignedUFInv n p V ((u, w, δ) :: edges) (sufStep st u w δ) := by
  dsimp only [sufStep]
  by_cases heq : st.comp u = st.comp w
  · rw [ite_eq_left heq]
    refine ⟨hinv.comp_lt, ?_, ?_, ?_⟩
    · intro v hg; dsimp only at hg
      have hne : st.comp v ≠ st.comp u := fun h => by rw [ite_eq_left h] at hg; cases hg
      rw [ite_eq_right hne] at hg
      exact hinv.good_unpinned v hg
    · intro e he; cases he with
      | head => exact heq
      | tail _ hm => exact hinv.edges_same_comp e hm
    · intro e he hg; dsimp only at hg ⊢; cases he with
      | head => rw [ite_eq_left rfl] at hg; cases hg
      | tail _ hm =>
          have hne : st.comp e.1 ≠ st.comp u := fun h => by rw [ite_eq_left h] at hg; cases hg
          rw [ite_eq_right hne] at hg
          exact hinv.good_sign_consistent e hm hg
  · rw [ite_eq_right heq]
    let flip := xor (xor (st.sign u) (st.sign w)) δ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v; dsimp only; split
      · exact hinv.comp_lt u
      · exact hinv.comp_lt v
    · intro v hg; dsimp only at hg
      by_cases hv2 : st.comp v = st.comp w
      · simp only [hv2, ite_true, Bool.and_eq_true] at hg
        exact hinv.good_unpinned v (by rw [hv2]; exact hg.2)
      · simp only [hv2, ite_false] at hg
        by_cases hv1 : st.comp v = st.comp u
        · simp only [hv1, ite_true, Bool.and_eq_true] at hg
          exact hinv.good_unpinned v (by rw [hv1]; exact hg.1)
        · simp only [hv1, ite_false] at hg
          exact hinv.good_unpinned v hg
    · intro e he; dsimp only; cases he with
      | head => simp [heq]
      | tail _ hm =>
          have hs := hinv.edges_same_comp e hm
          simp only [hs]
    · intro e he hg; dsimp only at hg ⊢; cases he with
      | head =>
          simp only [heq, ite_false, ite_true]
          cases st.sign u <;> cases st.sign w <;> cases δ <;> rfl
      | tail _ hm =>
          have hs := hinv.edges_same_comp e hm
          have hgood_old : st.good (st.comp e.1) = true := by
            by_cases h2 : st.comp e.1 = st.comp w
            · simp only [h2, ite_true, Bool.and_eq_true] at hg; rw [h2]; exact hg.2
            · simp only [h2, ite_false] at hg
              by_cases h1 : st.comp e.1 = st.comp u
              · simp only [h1, ite_true, Bool.and_eq_true] at hg; rw [h1]; exact hg.1
              · simp only [h1, ite_false] at hg; exact hg
          have hcons := hinv.good_sign_consistent e hm hgood_old
          by_cases h2 : st.comp e.1 = st.comp w
          · have h2' : st.comp e.2.1 = st.comp w := hs.symm.trans h2
            simp only [h2, h2', ite_true]
            cases hsu : st.sign e.1 <;> cases hsw : st.sign e.2.1 <;> cases flip <;> simp_all
          · have h2' : st.comp e.2.1 ≠ st.comp w := fun h => h2 (hs.trans h)
            simp only [h2, h2', ite_false]; exact hcons

theorem sufStep_numGood_le {N : Nat} (V : List (Fin N)) (st : SignedUF N)
    (u w : Fin N) (hu : u ∈ V) (δ : Bool) :
    numGood V st ≤ numGood V (sufStep st u w δ) + 1 := by
  dsimp only [numGood, sufStep]
  rw [countP_eq_sumNat, countP_eq_sumNat]
  by_cases heq : st.comp u = st.comp w
  · clear hu
    rw [ite_eq_left heq]
    have hle := sumNat_le
      (fun c => if st.good c && V.any (fun v => decide (st.comp v = c)) then 1 else 0)
      (fun c => (if (if c = st.comp u then false else st.good c) && V.any (fun v => decide (st.comp v = c)) then 1 else 0) +
                (if c = st.comp u then 1 else 0))
      (List.range N)
      (fun c _ => by
        by_cases hc : c = st.comp u
        · subst hc; simp only [ite_true, Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_add]; split <;> omega
        · simp only [hc, ite_false, Nat.add_zero, Nat.le_refl])
    rw [sumNat_add, sumNat_ite_eq (st.comp u) 1 _ (nodup_range_cf N)] at hle
    dsimp only at hle ⊢
    by_cases hmem : st.comp u ∈ List.range N <;> simp only [hmem, ite_true, ite_false] at hle <;> omega
  · rw [ite_eq_right heq]
    have hu_act : V.any (fun v => decide ((if st.comp v = st.comp w then st.comp u else st.comp v) = st.comp u)) = true :=
      List.any_eq_true.mpr ⟨u, hu, decide_eq_true_iff.mpr (by rw [ite_eq_right heq])⟩
    clear hu
    let lost := if st.good (st.comp u) && !st.good (st.comp w) then st.comp u else st.comp w
    have hle := sumNat_le
      (fun c => if st.good c && V.any (fun v => decide (st.comp v = c)) then 1 else 0)
      (fun c =>
        (if (if c = st.comp u then st.good (st.comp u) && st.good (st.comp w)
             else if c = st.comp w then false else st.good c) &&
            V.any (fun v => decide ((if st.comp v = st.comp w then st.comp u else st.comp v) = c)) then 1 else 0) +
        (if c = lost then 1 else 0))
      (List.range N)
      (fun c _ => by
        by_cases h1 : c = st.comp u
        · subst h1
          rw [hu_act]
          cases hgu : st.good (st.comp u) <;> cases hgw : st.good (st.comp w) <;>
          cases V.any (fun v => decide (st.comp v = st.comp u)) <;>
            simp only [lost, heq, hgu, hgw, ite_true, ite_false, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, Nat.add_zero, Nat.zero_add, Nat.le_refl] <;> omega
        · by_cases h2 : c = st.comp w
          · subst h2
            cases hgu : st.good (st.comp u) <;> cases hgw : st.good (st.comp w) <;>
            cases V.any (fun v => decide (st.comp v = st.comp w)) <;>
              simp only [lost, h1, hgu, hgw, ite_true, ite_false, Bool.false_and, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, Nat.add_zero, Nat.zero_add, Nat.le_refl] <;> omega
          · simp only [h1, h2, ite_false]
            cases hg : st.good c with
            | false => simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_le]
            | true =>
                cases ha : V.any (fun v => decide (st.comp v = c)) with
                | false => simp only [Bool.and_false, Bool.false_eq_true, ite_false, Nat.zero_le]
                | true =>
                    obtain ⟨v, hv, hvc⟩ := List.any_eq_true.mp ha
                    have hcv : st.comp v = c := decide_eq_true_iff.mp hvc
                    have hvnw : st.comp v ≠ st.comp w := by rw [hcv]; exact h2
                    have ha' : V.any (fun v => decide ((if st.comp v = st.comp w then st.comp u else st.comp v) = c)) = true :=
                      List.any_eq_true.mpr ⟨v, hv, decide_eq_true_iff.mpr (by rw [ite_eq_right hvnw]; exact hcv)⟩
                    clear hv
                    simp only [Bool.true_and, ha', ite_true, Nat.le_add_right])
    rw [sumNat_add, sumNat_ite_eq lost 1 _ (nodup_range_cf N)] at hle
    dsimp only at hle ⊢
    by_cases hmem : lost ∈ List.range N <;>
      simp only [hmem, ite_true, ite_false] at hle <;> omega

theorem sufRun_spec (n p : Nat) (V : List (Fin (n + p))) :
    (es : List (Fin (n + p) × Fin (n + p) × Bool)) →
    (acc : List (Fin (n + p) × Fin (n + p) × Bool)) →
    (st : SignedUF (n + p)) →
    SignedUFInv n p V acc st →
    (∀ e ∈ es, e.1 ∈ V) →
    SignedUFInv n p V (es.reverse ++ acc) (sufRun st es) ∧
    numGood V st ≤ numGood V (sufRun st es) + es.length
  | [], _, st, hinv, _ => ⟨hinv, by simp [sufRun]⟩
  | (u, w, δ) :: es, acc, st, hinv, hin => by
      have hu := hin (u, w, δ) (List.Mem.head _)
      have hinv1 := sufStep_inv n p V acc st hinv u w δ
      have hle1 := sufStep_numGood_le V st u w hu δ
      obtain ⟨hinv2, hle2⟩ := sufRun_spec n p V es ((u, w, δ) :: acc) (sufStep st u w δ) hinv1
        (fun e he => hin e (List.Mem.tail _ he))
      refine ⟨?_, by simp only [sufRun, List.length_cons]; omega⟩
      rw [List.reverse_cons, List.append_assoc]; exact hinv2

theorem sufInit_numGood {k n p : Nat} (g : Cell k n) :
    let V := (List.finRange (n + p)).filter (fun v => (padNeut p g.rep v).isNone)
    numGood V (sufInit n p) = g.hLen := by
  intro V
  unfold numGood sufInit Cell.hLen Cell.neutralList
  rw [length_filter_eq_countP, countP_eq_sumNat, countP_eq_sumNat]
  have hsplit : List.range (n + p) = List.range n ++ (List.range p).map (fun j => n + j) := by
    have hlen : (List.range (n + p)).length = (List.range n ++ (List.range p).map (fun j => n + j)).length := by simp
    refine List.ext_getElem hlen fun i h1 h2 => ?_
    by_cases hi : i < n
    · simp [List.getElem_append_left (by simp; omega : i < (List.range n).length)]
    · rw [List.getElem_append_right (by simp; omega : (List.range n).length ≤ i)]
      simp; omega
  rw [hsplit, sumNat_append]
  have hz : sumNat (fun c => if decide (c < n) && V.any (fun v => decide (v.val = c)) then 1 else 0)
      ((List.range p).map (fun j => n + j)) = 0 :=
    (sumNat_eq_zero_iff _ _).mpr fun c hc => by
      rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
      simp [show ¬ (n + j < n) by omega]
  rw [hz, Nat.add_zero]
  have hmap : List.range n = (List.finRange n).map Fin.val := by
    have hlen : (List.range n).length = ((List.finRange n).map Fin.val).length := by simp
    refine List.ext_getElem hlen fun i h1 h2 => by simp
  rw [hmap, sumNat_map]
  apply sumNat_congr; intro v _
  have hvlt : v.val < n := v.isLt
  have hany : V.any (fun u => decide (u.val = v.val)) = g.inB v := by
    cases hb : g.inB v with
    | true =>
        let v' : Fin (n + p) := ⟨v.val, by omega⟩
        have hv' : v' ∈ V := List.mem_filter.mpr ⟨List.mem_finRange v', by
          simp only [padNeut, hvlt, dite_true, v']; exact hb⟩
        exact List.any_eq_true.mpr ⟨v', hv', decide_eq_true_iff.mpr rfl⟩
    | false =>
        rw [List.any_eq_false]; intro u hu hdec
        have huv : u.val = v.val := decide_eq_true_iff.mp hdec
        have hnone := (List.mem_filter.mp hu).2
        simp only [padNeut, huv, hvlt, dite_true] at hnone
        have : (g.rep v).isNone = true := hnone
        unfold Cell.inB at hb; rw [hb] at this; cases this
  simp [hvlt, hany]

/-! ### 2. Wire representatives on target-pruned DAGs -/

/-- Block representative coordinate `j ∈ C_r` assigned to every wire targeting `{a_r, P a_r}`. -/
def wireRepBlockGate {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) (r : Fin g.blocks) :
    (i : Nat) → i < d.size → Fin n
  | i, hi =>
      let x0 := embed (padNeut p g.rep)
      let getR {m : Nat} (hm : m ≤ i) : DagRef (n + p) m → Fin n
        | .inp v _ => if h : v.val < n then ⟨v.val, h⟩ else g.repCoord r
        | .gate j _ => wireRepBlockGate g d r j.val (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le j.isLt hm) (Nat.le_of_lt hi))
      let u := evalDagRef x0 d (Nat.le_of_lt hi) (d.lhs ⟨i, hi⟩)
      let _v := evalDagRef x0 d (Nat.le_of_lt hi) (d.rhs ⟨i, hi⟩)
      if u = .top then getR (Nat.le_refl i) (d.rhs ⟨i, hi⟩)
      else getR (Nat.le_refl i) (d.lhs ⟨i, hi⟩)
termination_by i => i

def wireRepBlockRef {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) (r : Fin g.blocks)
    {m : Nat} (hm : m ≤ d.size) : DagRef (n + p) m → Fin n
  | .inp v _ => if h : v.val < n then ⟨v.val, h⟩ else g.repCoord r
  | .gate j _ => wireRepBlockGate g d r j.val (Nat.lt_of_lt_of_le j.isLt hm)

theorem wireRepBlockGate_eq {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) (r : Fin g.blocks)
    (i : Fin d.size) :
    wireRepBlockGate g d r i.val i.isLt =
      if evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt i.isLt) (d.lhs i) = .top then
        wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)
      else
        wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i) := by
  conv => lhs; unfold wireRepBlockGate
  cases d.lhs i <;> cases d.rhs i <;> rfl

theorem wireRepBlockRef_inBlock {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hpr : IsTargetPruned (embed (padNeut p g.rep)) d) (r : Fin g.blocks) :
    ∀ {m : Nat} (hm : m ≤ d.size) (ref : DagRef (n + p) m) (s : Bool),
      evalDagRef (embed (padNeut p g.rep)) d hm ref = .atom (g.blockOrbit r) s →
      g.inBlock r (wireRepBlockRef g d r hm ref) = true := by
  let x0 := embed (padNeut p g.rep)
  have hgate : ∀ (i : Nat) (hi : i < d.size) (s : Bool),
      evalDagGate x0 d i hi = .atom (g.blockOrbit r) s →
      g.inBlock r (wireRepBlockGate g d r i hi) = true := by
    intro i; induction i using Nat.strongRecOn with
    | ind i ih =>
        intro hi s hev
        have href : ∀ (ref : DagRef (n + p) i) (s' : Bool),
            evalDagRef x0 d (Nat.le_of_lt hi) ref = .atom (g.blockOrbit r) s' →
            g.inBlock r (wireRepBlockRef g d r (Nat.le_of_lt hi) ref) = true := by
          intro ref s' href_ev; cases ref with
          | inp v f =>
              simp only [evalDagRef, x0, embed, padNeut] at href_ev
              simp only [wireRepBlockRef]
              by_cases hv : v.val < n
              · simp only [hv, dite_true] at href_ev ⊢
                cases hrv : g.rep ⟨v.val, hv⟩ with
                | none => rw [hrv, embedAtom, Mk.invPBool_neut] at href_ev; cases href_ev
                | some ob =>
                    rw [hrv, embedAtom, Mk.invPBool_atom] at href_ev
                    injection href_ev with ho _
                    simp [Cell.inBlock, hrv, ho, Cell.blockOrbit]
              · simp only [hv, dite_false, embedAtom, Mk.invPBool_neut] at href_ev; cases href_ev
          | gate j f =>
              simp only [evalDagRef] at href_ev
              cases hjv : evalDagGate x0 d j.val (Nat.lt_trans j.isLt hi) with
              | bot | top | neut => rw [hjv] at href_ev; cases f <;> cases href_ev
              | atom o' sb =>
                  rw [hjv, Mk.invPBool_atom] at href_ev
                  injection href_ev with ho _; subst ho
                  exact ih j.val j.isLt (Nat.lt_trans j.isLt hi) sb hjv
        rw [wireRepBlockGate_eq g d r ⟨i, hi⟩]
        rcases pruned_gate_cases hpr ⟨i, hi⟩ with ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
        · rw [ht] at hev; cases hev
        · rw [ht] at hev; cases hev
        · simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
          rw [evalDagGate_eq x0 d ⟨i, hi⟩, hmta.1] at hev; simp only [Bool.false_eq_true, ite_false] at hev
          rcases hmta.2 with ⟨hu, _⟩ | ⟨_, hv⟩
          · simp only [hu, ite_true]; rw [hu, Mk.meet_top_left] at hev; exact href _ s hev
          · have hut : evalDagRef x0 d (Nat.le_of_lt hi) (d.lhs ⟨i, hi⟩) ≠ .top := by
              rw [hv, Mk.meet_top_right] at hev; rw [hev]; exact fun h => nomatch h
            dsimp only [x0] at hut; simp only [hut, ite_false]; rw [hv, Mk.meet_top_right] at hev; exact href (d.lhs ⟨i, hi⟩) s hev
        · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
          rw [evalDagGate_eq x0 d ⟨i, hi⟩, hmaa.1.1.1] at hev; simp only [Bool.false_eq_true, ite_false] at hev
          rw [hmaa.2, Mk.meet_self] at hev
          have hut : evalDagRef x0 d (Nat.le_of_lt hi) (d.lhs ⟨i, hi⟩) ≠ .top := by
            rw [hmaa.2, hev]; exact fun h => nomatch h
          dsimp only [x0] at hut; simp only [hut, ite_false]; exact href (d.lhs ⟨i, hi⟩) s (hmaa.2.trans hev)
  intro m hm ref s href_ev; cases ref with
  | inp v f =>
      simp only [evalDagRef, embed, padNeut] at href_ev
      simp only [wireRepBlockRef]
      by_cases hv : v.val < n
      · simp only [hv, dite_true] at href_ev ⊢
        cases hrv : g.rep ⟨v.val, hv⟩ with
        | none => rw [hrv, embedAtom, Mk.invPBool_neut] at href_ev; cases href_ev
        | some ob =>
            rw [hrv, embedAtom, Mk.invPBool_atom] at href_ev
            injection href_ev with ho _
            simp [Cell.inBlock, hrv, ho, Cell.blockOrbit]
      · simp only [hv, dite_false, embedAtom, Mk.invPBool_neut] at href_ev; cases href_ev
  | gate j f =>
      simp only [evalDagRef] at href_ev
      cases hjv : evalDagGate x0 d j.val (Nat.lt_of_lt_of_le j.isLt hm) with
      | bot | top | neut => rw [hjv] at href_ev; cases f <;> cases href_ev
      | atom o' sb =>
          rw [hjv, Mk.invPBool_atom] at href_ev
          injection href_ev with ho _; subst ho
          exact hgate j.val (Nat.lt_of_lt_of_le j.isLt hm) sb hjv

/-- Signed neutral representative `(v, s)` assigned to every wire targeting `.neut`. -/
def wireRepNeutGate {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) :
    (i : Nat) → i < d.size → Fin (n + p) × Bool
  | i, hi =>
      let x0 := embed (padNeut p g.rep)
      let getR {m : Nat} (hm : m ≤ i) : DagRef (n + p) m → Fin (n + p) × Bool
        | .inp v f => (v, f)
        | .gate j f =>
            let p' := wireRepNeutGate g d j.val (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le j.isLt hm) (Nat.le_of_lt hi))
            (p'.1, xor f p'.2)
      if evalDagRef x0 d (Nat.le_of_lt hi) (d.lhs ⟨i, hi⟩) = .top then
        getR (Nat.le_refl i) (d.rhs ⟨i, hi⟩)
      else
        getR (Nat.le_refl i) (d.lhs ⟨i, hi⟩)
termination_by i => i

def wireRepNeutRef {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    {m : Nat} (hm : m ≤ d.size) : DagRef (n + p) m → Fin (n + p) × Bool
  | .inp v f => (v, f)
  | .gate j f =>
      let p' := wireRepNeutGate g d j.val (Nat.lt_of_lt_of_le j.isLt hm)
      (p'.1, xor f p'.2)

theorem wireRepNeutGate_eq {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) (i : Fin d.size) :
    wireRepNeutGate g d i.val i.isLt =
      if evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt i.isLt) (d.lhs i) = .top then
        wireRepNeutRef g d (Nat.le_of_lt i.isLt) (d.rhs i)
      else
        wireRepNeutRef g d (Nat.le_of_lt i.isLt) (d.lhs i) := by
  conv => lhs; unfold wireRepNeutGate
  cases d.lhs i <;> cases d.rhs i <;> rfl

theorem wireRepNeutRef_isNone {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hpr : IsTargetPruned (embed (padNeut p g.rep)) d) :
    ∀ {m : Nat} (hm : m ≤ d.size) (ref : DagRef (n + p) m),
      evalDagRef (embed (padNeut p g.rep)) d hm ref = .neut →
      (padNeut p g.rep (wireRepNeutRef g d hm ref).1).isNone = true := by
  let x0 := embed (padNeut p g.rep)
  have hgate : ∀ (i : Nat) (hi : i < d.size),
      evalDagGate x0 d i hi = .neut →
      (padNeut p g.rep (wireRepNeutGate g d i hi).1).isNone = true := by
    intro i; induction i using Nat.strongRecOn with
    | ind i ih =>
        intro hi hev
        have href : ∀ (ref : DagRef (n + p) i),
            evalDagRef x0 d (Nat.le_of_lt hi) ref = .neut →
            (padNeut p g.rep (wireRepNeutRef g d (Nat.le_of_lt hi) ref).1).isNone = true := by
          intro ref href_ev; cases ref with
          | inp v f =>
              simp only [evalDagRef, Mk.invPBool_eq_neut_iff, x0, embed] at href_ev
              cases hv : padNeut p g.rep v with
              | none => simp [wireRepNeutRef, hv]
              | some _ => rw [hv] at href_ev; cases href_ev
          | gate j f =>
              simp only [evalDagRef, Mk.invPBool_eq_neut_iff] at href_ev
              exact ih j.val j.isLt (Nat.lt_trans j.isLt hi) href_ev
        rw [wireRepNeutGate_eq g d ⟨i, hi⟩]
        rcases pruned_gate_cases hpr ⟨i, hi⟩ with ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
        · rw [ht] at hev; cases hev
        · rw [ht] at hev; cases hev
        · simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
          rw [evalDagGate_eq x0 d ⟨i, hi⟩, hmta.1] at hev; simp only [Bool.false_eq_true, ite_false] at hev
          rcases hmta.2 with ⟨hu, _⟩ | ⟨_, hv⟩
          · simp only [hu, ite_true]; rw [hu, Mk.meet_top_left] at hev; exact href _ hev
          · have hut : evalDagRef x0 d (Nat.le_of_lt hi) (d.lhs ⟨i, hi⟩) ≠ .top := by
              rw [hv, Mk.meet_top_right] at hev; rw [hev]; exact fun h => nomatch h
            dsimp only [x0] at hut; simp only [hut, ite_false]; rw [hv, Mk.meet_top_right] at hev; exact href (d.lhs ⟨i, hi⟩) hev
        · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
          rw [evalDagGate_eq x0 d ⟨i, hi⟩, hmaa.1.1.1] at hev; simp only [Bool.false_eq_true, ite_false] at hev
          rw [hmaa.2, Mk.meet_self] at hev
          have hut : evalDagRef x0 d (Nat.le_of_lt hi) (d.lhs ⟨i, hi⟩) ≠ .top := by
            rw [hmaa.2, hev]; exact fun h => nomatch h
          dsimp only [x0] at hut; simp only [hut, ite_false]; exact href (d.lhs ⟨i, hi⟩) (hmaa.2.trans hev)
  intro m hm ref href_ev; cases ref with
  | inp v f =>
      simp only [evalDagRef, Mk.invPBool_eq_neut_iff, embed] at href_ev
      cases hv : padNeut p g.rep v with
      | none => simp [wireRepNeutRef, hv]
      | some _ => rw [hv] at href_ev; cases href_ev
  | gate j f =>
      simp only [evalDagRef, Mk.invPBool_eq_neut_iff] at href_ev
      exact hgate j.val (Nat.lt_of_lt_of_le j.isLt hm) href_ev

/-! ### 3. Lemma I3: Occupied-block contribution (`a_i + 2 d_i ≥ c_i + 1`) -/

/-- Singleton-active probe word `w^{(j)}`: retains `g.rep j` at `j` and sets all other entries to `e`. -/
def singletonWord {k n : Nat} (g : Cell k n) (j : Fin n) : Word k n :=
  fun v => if v = j then g.rep j else none

/-- Given any singleton-active word `w^{(j)}` (`j ∈ C_r`) with `b ≥ 2` or `c_r ≥ 2`,
    there exists a surviving internal `r`-join whose two arms have block-`r` representatives
    in the same `M_aa` component as `j`. -/
theorem singleton_hits_internal_join {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (r : Fin g.blocks)
    (hnondeg : 2 ≤ g.blocks ∨ 2 ≤ g.blockSize r)
    (comp : Fin n → Nat)
    (hcomp_maa : ∀ i : Fin d.size,
      isMaaGate (embed (padNeut p g.rep)) d i = true →
      (∃ s : Bool, evalDagGate (embed (padNeut p g.rep)) d i.val i.isLt = .atom (g.blockOrbit r) s) →
      comp (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)) =
      comp (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)))
    (j : Fin n) (hj : g.inBlock r j = true) :
    ∃ q : Fin d.size,
      d.isJoin q = true ∧
      isDIntPair r.val
        (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.lhs q))
        (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.rhs q)) = true ∧
      comp (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q)) = comp j ∧
      comp (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.rhs q)) = comp j := by
  let x0 := embed (padNeut p g.rep)
  let xw := embed (padNeut p (singletonWord g j))
  -- First verify `singletonWord g j` is a required bottom word.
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
        exact hrne (Fin.ext (by simpa [Cell.blockOrbit] using (congrArg Fin.val ho).symm))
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
  -- Find the first gate in topological order failing the invariant.
  let goodGate (i : Fin d.size) : Bool :=
    let v0 := evalDagGate x0 d i.val i.isLt
    let vw := evalDagGate xw d i.val i.isLt
    if v0 = .top then Mk.inUp .neut vw
    else match v0 with
      | .atom o _ =>
          if o.val = r.val ∧ comp (wireRepBlockGate g d r i.val i.isLt) = comp j then true
          else decide (vw = .neut)
      | _ => decide (vw = .neut)
  -- Some gate must fail `goodGate`, because `o` has `v0 = .top` and `vw = .bot`.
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
  -- Pick the minimal index `q` failing `goodGate`.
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
  -- Helper: every wire ref `< q` satisfies the wire invariant.
  have href_inv : ∀ (ref : DagRef (n + p) q.val),
      let v0 := evalDagRef x0 d (Nat.le_of_lt q.isLt) ref
      let vw := evalDagRef xw d (Nat.le_of_lt q.isLt) ref
      (v0 = .top → Mk.inUp .neut vw = true) ∧
      (Mk.isCarrierAtom v0 →
        (∀ o s, v0 = .atom o s → o.val = r.val → comp (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) ref) = comp j) ∨
        vw = .neut) := by
    intro ref; cases ref with
    | inp v f =>
        simp only [evalDagRef, x0, xw, embed, padNeut, wireRepBlockRef]
        by_cases hv : v.val < n
        · simp only [hv, dite_true]
          refine ⟨(fun ht => by
            exfalso; have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (embedAtom_isCarrierAtom (g.rep ⟨v.val, hv⟩))
            rw [ht] at ha; cases ha), (fun _ => ?_)⟩
          by_cases hvj : (⟨v.val, hv⟩ : Fin n) = j
          · left; intro _ _ _ _; rw [hvj]
          · right; simp [singletonWord, hvj, embedAtom, Mk.invPBool_neut]
        · simp only [hv, dite_false, embedAtom, Mk.invPBool_neut]
          exact ⟨(fun h => nomatch h), (fun _ => Or.inr trivial)⟩
    | gate u f =>
        have hgu := hqmin ⟨u.val, Nat.lt_trans u.isLt q.isLt⟩ u.isLt
        dsimp only [goodGate] at hgu
        simp only [evalDagRef, wireRepBlockRef]
        cases h0 : evalDagGate x0 d u.val (Nat.lt_trans u.isLt q.isLt) with
        | bot => exact absurd h0 (hd.pruned.no_bot ⟨u.val, Nat.lt_trans u.isLt q.isLt⟩)
        | top =>
            rw [h0] at hgu; simp only [ite_true] at hgu
            exact ⟨(fun _ => by rw [Mk.inUp_neut_invPBool]; exact hgu), (fun ha => by rw [Mk.invPBool_top] at ha; cases ha)⟩
        | neut =>
            rw [h0] at hgu
            have hnt : Mk.neut ≠ (Mk.top : Mk k) := fun h => nomatch h
            simp only [hnt, ite_false, decide_eq_true_iff] at hgu
            exact ⟨(fun h => by rw [Mk.invPBool_neut] at h; cases h), (fun _ => Or.inr (by rw [hgu, Mk.invPBool_neut]))⟩
        | atom o s =>
            rw [h0] at hgu
            have hnt : Mk.atom o s ≠ (Mk.top : Mk k) := fun h => nomatch h
            simp only [hnt, ite_false] at hgu
            constructor
            · intro ht; rw [Mk.invPBool_atom] at ht; cases ht
            · intro _
              by_cases hcond : o.val = r.val ∧ comp (wireRepBlockGate g d r u.val (Nat.lt_trans u.isLt q.isLt)) = comp j
              · left; intro o' s' hat _; exact hcond.2
              · simp only [hcond, ite_false, decide_eq_true_iff] at hgu
                right; rw [hgu, Mk.invPBool_neut]
  -- Now classify gate `q`: cannot be `M_tt`, `M_ta`, or `M_aa`, so it MUST be a join!
  have hlu := href_inv (d.lhs q); have hrv := href_inv (d.rhs q)
  rcases pruned_gate_cases hd.pruned q with ⟨hjq, htq⟩ | ⟨hmtt, htq⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
  · -- `q` is a surviving join! Since `goodGate q = false` and `v0 = .top`, `vw ∉ ↑e`.
    dsimp only [goodGate] at hqf; rw [htq] at hqf; simp only [ite_true] at hqf
    rw [evalDagGate_eq xw d q, hjq] at hqf; simp only [ite_true] at hqf
    have ⟨hnu, hnv⟩ := Mk.inUp_join_false (c := .neut) trivial hqf
    have hu_ne_e : evalDagRef xw d (Nat.le_of_lt q.isLt) (d.lhs q) ≠ .neut := fun h => by rw [h] at hnu; simp [Mk.inUp] at hnu
    have hv_ne_e : evalDagRef xw d (Nat.le_of_lt q.isLt) (d.rhs q) ≠ .neut := fun h => by rw [h] at hnv; simp [Mk.inUp] at hnv
    have ⟨hau, hav, hne⟩ := hd.pruned.join_atoms q hjq
    have hlu' := hlu.2 hau; have hrv' := hrv.2 hav
    rcases hlu' with hl_blk | hl_e
    · rcases hrv' with hr_blk | hr_e
      · -- Both `lhs q` and `rhs q` cannot be `.neut` (else `vw = .neut` — wait: check `v0 = .neut`!).
        cases hu0 : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) with
        | bot | top => rw [hu0] at hau; cases hau
        | neut =>
            -- If `u0 = .neut`, wait: `hl_blk` vacuously holds! Let's check why `u0 = .neut` gives `uw = .neut`!
            -- Wait: look at `href_inv`: for `.inp`, if `v = j`, `g.rep j ≠ none`, so `v0 ≠ .neut`!
            -- Let's prove directly that any `.neut`-target ref `< q` evaluates to `.neut` at `xw`!
            exfalso
            have hneut_e : ∀ (ref : DagRef (n + p) q.val),
                evalDagRef x0 d (Nat.le_of_lt q.isLt) ref = .neut →
                evalDagRef xw d (Nat.le_of_lt q.isLt) ref = .neut := by
              intro ref href0; cases ref with
              | inp v f =>
                  simp only [evalDagRef, Mk.invPBool_eq_neut_iff, x0, xw, embed, padNeut] at href0 ⊢
                  by_cases hv : v.val < n
                  · simp only [hv, dite_true] at href0 ⊢
                    have hne_vj : (⟨v.val, hv⟩ : Fin n) ≠ j := fun h => by
                      rw [h, hrepj] at href0; cases href0
                    simp [singletonWord, hne_vj, embedAtom]
                  · simp only [hv, dite_false, embedAtom]
              | gate u f =>
                  have hgu := hqmin ⟨u.val, Nat.lt_trans u.isLt q.isLt⟩ u.isLt
                  simp only [evalDagRef, Mk.invPBool_eq_neut_iff] at href0
                  dsimp only [goodGate] at hgu; rw [href0] at hgu
                  have hnt' : Mk.neut ≠ (Mk.top : Mk k) := fun h => nomatch h
                  simp only [hnt', ite_false, decide_eq_true_iff] at hgu
                  simp [evalDagRef, hgu, Mk.invPBool_neut]
            exact hu_ne_e (hneut_e (d.lhs q) hu0)
        | atom o1 s1 =>
            cases hv0 : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) with
            | bot | top => rw [hv0] at hav; cases hav
            | neut =>
                exfalso
                have hneut_e : ∀ (ref : DagRef (n + p) q.val),
                    evalDagRef x0 d (Nat.le_of_lt q.isLt) ref = .neut →
                    evalDagRef xw d (Nat.le_of_lt q.isLt) ref = .neut := by
                  intro ref href0; cases ref with
                  | inp v f =>
                      simp only [evalDagRef, Mk.invPBool_eq_neut_iff, x0, xw, embed, padNeut] at href0 ⊢
                      by_cases hv : v.val < n
                      · simp only [hv, dite_true] at href0 ⊢
                        have hne_vj : (⟨v.val, hv⟩ : Fin n) ≠ j := fun h => by
                          rw [h, hrepj] at href0; cases href0
                        simp [singletonWord, hne_vj, embedAtom]
                      · simp only [hv, dite_false, embedAtom]
                  | gate u f =>
                      have hgu := hqmin ⟨u.val, Nat.lt_trans u.isLt q.isLt⟩ u.isLt
                      simp only [evalDagRef, Mk.invPBool_eq_neut_iff] at href0
                      dsimp only [goodGate] at hgu; rw [href0] at hgu
                      have hnt' : Mk.neut ≠ (Mk.top : Mk k) := fun h => nomatch h
                      simp only [hnt', ite_false, decide_eq_true_iff] at hgu
                      simp [evalDagRef, hgu, Mk.invPBool_neut]
                exact hv_ne_e (hneut_e (d.rhs q) hv0)
            | atom o2 s2 =>
                -- Check both `o1.val = r.val` and `o2.val = r.val`!
                have hblk_of_ne : ∀ (ref : DagRef (n + p) q.val) (o : Fin k) (s : Bool),
                    evalDagRef x0 d (Nat.le_of_lt q.isLt) ref = .atom o s →
                    evalDagRef xw d (Nat.le_of_lt q.isLt) ref ≠ .neut →
                    o.val = r.val ∧ comp (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) ref) = comp j := by
                  intro ref o s h0 hne_e; cases ref with
                  | inp v f =>
                      simp only [evalDagRef, x0, xw, embed, padNeut] at h0 hne_e
                      by_cases hv : v.val < n
                      · simp only [hv, dite_true] at h0 hne_e
                        by_cases hvj : (⟨v.val, hv⟩ : Fin n) = j
                        · rw [hvj, hrepj, embedAtom, Mk.invPBool_atom] at h0
                          injection h0 with ho _; subst ho
                          exact ⟨rfl, by simp [wireRepBlockRef, hv, hvj]⟩
                        · exfalso; apply hne_e; simp [singletonWord, hvj, embedAtom, Mk.invPBool_neut]
                      · simp only [hv, dite_false, embedAtom, Mk.invPBool_neut] at h0; cases h0
                  | gate u f =>
                      have hgu := hqmin ⟨u.val, Nat.lt_trans u.isLt q.isLt⟩ u.isLt
                      simp only [evalDagRef] at h0 hne_e
                      cases hu_g : evalDagGate x0 d u.val (Nat.lt_trans u.isLt q.isLt) with
                      | bot | top | neut => rw [hu_g] at h0; cases f <;> cases h0
                      | atom o' sb =>
                          rw [hu_g, Mk.invPBool_atom] at h0; injection h0 with ho _; subst ho
                          dsimp only [goodGate] at hgu; rw [hu_g] at hgu
                          have hnt' : Mk.atom o' sb ≠ (Mk.top : Mk k) := fun h => nomatch h
                          simp only [hnt', ite_false] at hgu
                          by_cases hcond : o'.val = r.val ∧ comp (wireRepBlockGate g d r u.val (Nat.lt_trans u.isLt q.isLt)) = comp j
                          · exact hcond
                          · simp only [hcond, ite_false, decide_eq_true_iff] at hgu
                            exfalso; exact hne_e (by rw [hgu, Mk.invPBool_neut])
                have ⟨ho1, hc1⟩ := hblk_of_ne (d.lhs q) o1 s1 hu0 hu_ne_e
                have ⟨ho2, hc2⟩ := hblk_of_ne (d.rhs q) o2 s2 hv0 hv_ne_e
                have hne_s : s1 ≠ s2 := fun hs => by
                  rw [hu0, hv0] at hne; exact hne (by congr 1; exact Fin.ext (ho1.trans ho2.symm))
                exact ⟨q, hjq, by rw [hu0, hv0]; simp [isDIntPair, ho1, ho2, hne_s], hc1, hc2⟩
      · exact absurd hr_e hv_ne_e
    · exact absurd hl_e hu_ne_e
  · -- `M_tt` impossible: `inUp .neut (meet u v) = inUp .neut u && inUp .neut v = true`.
    exfalso; dsimp only [goodGate] at hqf; rw [htq] at hqf; simp only [ite_true] at hqf
    simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmtt
    rw [evalDagGate_eq xw d q, hmtt.1.1] at hqf; simp only [Bool.false_eq_true, ite_false] at hqf
    rw [Mk.inUp_meet .neut _ _ trivial, hlu.1 hmtt.1.2, hrv.1 hmtt.2] at hqf; cases hqf
  · -- `M_ta` impossible: meet of `↑e` with `e` is `e`.
    exfalso
    simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
    have hmeet_e : ∀ w : Mk k, Mk.inUp .neut w = true → Mk.meet w .neut = .neut := by
      intro w hw; simp only [Mk.inUp, Bool.or_eq_true, decide_eq_true_iff] at hw
      rcases hw with rfl | rfl; exact Mk.meet_self .neut; exact Mk.meet_top_left .neut
    dsimp only [goodGate] at hqf
    rw [evalDagGate_eq x0 d q, evalDagGate_eq xw d q, hmta.1] at hqf
    simp only [Bool.false_eq_true, ite_false] at hqf
    rcases hmta.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, Mk.meet_top_left] at hqf
      have hnt : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) ≠ .top := by
        have := (Mk.isCarrierAtom_iff_bool _).mpr hv; intro h; rw [h] at this; cases this
      simp only [hnt, ite_false] at hqf
      cases hv0 : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) with
      | bot | top => rw [hv0] at hv; cases hv
      | neut =>
          rw [hv0] at hqf; simp only [decide_eq_false_iff_not] at hqf
          have hve : evalDagRef xw d (Nat.le_of_lt q.isLt) (d.rhs q) = .neut := by
            rcases hrv.2 (by rw [hv0]; trivial) with hblk | he
            · -- Check directly for `.neut` ref `< q`
              cases href : d.rhs q with
              | inp v f =>
                  rw [href] at hv0; simp only [evalDagRef, Mk.invPBool_eq_neut_iff, x0, xw, embed, padNeut] at hv0 ⊢
                  by_cases hvn : v.val < n
                  · simp only [hvn, dite_true] at hv0 ⊢
                    have hne_vj : (⟨v.val, hvn⟩ : Fin n) ≠ j := fun h => by rw [h, hrepj] at hv0; cases hv0
                    simp [singletonWord, hne_vj, embedAtom]
                  · simp [hvn, embedAtom]
              | gate u f =>
                  have hgu := hqmin ⟨u.val, Nat.lt_trans u.isLt q.isLt⟩ u.isLt
                  rw [href] at hv0; simp only [evalDagRef, Mk.invPBool_eq_neut_iff] at hv0
                  dsimp only [goodGate] at hgu; rw [hv0] at hgu
                  have hnt' : Mk.neut ≠ (Mk.top : Mk k) := fun h => nomatch h
                  simp only [hnt', ite_false, decide_eq_true_iff] at hgu
                  simp [evalDagRef, hgu, Mk.invPBool_neut]
            · exact he
          exact hqf (by rw [hve]; exact hmeet_e _ (hlu.1 hu))
      | atom o s =>
          rw [hv0] at hqf
          by_cases hcond : o.val = r.val ∧ comp (wireRepBlockGate g d r q.val q.isLt) = comp j
          · simp [hcond] at hqf
          · simp only [hcond, ite_false, decide_eq_false_iff_not] at hqf
            have hcond' : ¬ (o.val = r.val ∧ comp (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.rhs q)) = comp j) := by
              rw [wireRepBlockGate_eq g d r q, hu] at hcond; simpa using hcond
            have hve : evalDagRef xw d (Nat.le_of_lt q.isLt) (d.rhs q) = .neut := by
              cases href : d.rhs q with
              | inp v f =>
                  rw [href] at hv0 hcond'; simp only [evalDagRef, x0, xw, embed, padNeut] at hv0 ⊢
                  by_cases hvn : v.val < n
                  · simp only [hvn, dite_true] at hv0 ⊢
                    by_cases hvj : (⟨v.val, hvn⟩ : Fin n) = j
                    · exfalso; apply hcond'
                      rw [hvj, hrepj, embedAtom, Mk.invPBool_atom] at hv0; injection hv0 with ho _; subst ho
                      exact ⟨rfl, by simp [wireRepBlockRef, hvn, hvj]⟩
                    · simp [singletonWord, hvj, embedAtom, Mk.invPBool_neut]
                  · simp [hvn, embedAtom, Mk.invPBool_neut]
              | gate u f =>
                  have hgu := hqmin ⟨u.val, Nat.lt_trans u.isLt q.isLt⟩ u.isLt
                  rw [href] at hv0 hcond'; simp only [evalDagRef] at hv0
                  cases hug : evalDagGate x0 d u.val (Nat.lt_trans u.isLt q.isLt) with
                  | bot | top | neut => rw [hug] at hv0; cases f <;> cases hv0
                  | atom o' sb =>
                      rw [hug, Mk.invPBool_atom] at hv0; injection hv0 with ho _; subst ho
                      dsimp only [goodGate] at hgu; rw [hug] at hgu
                      have hnt' : Mk.atom o' sb ≠ (Mk.top : Mk k) := fun h => nomatch h
                      simp only [hnt', ite_false] at hgu
                      simp only [wireRepBlockRef] at hcond'
                      simp only [hcond', ite_false, decide_eq_true_iff] at hgu
                      simp [evalDagRef, hgu, Mk.invPBool_neut]
            exact hqf (by rw [hve]; exact hmeet_e _ (hlu.1 hu))
    · rw [hv, Mk.meet_top_right] at hqf
      have hnt : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) ≠ .top := by
        have := (Mk.isCarrierAtom_iff_bool _).mpr hu; intro h; rw [h] at this; cases this
      simp only [hnt, ite_false] at hqf
      cases hu0 : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) with
      | bot | top => rw [hu0] at hu; cases hu
      | neut =>
          rw [hu0] at hqf; simp only [decide_eq_false_iff_not] at hqf
          have hue : evalDagRef xw d (Nat.le_of_lt q.isLt) (d.lhs q) = .neut := by
            cases href : d.lhs q with
            | inp v f =>
                rw [href] at hu0; simp only [evalDagRef, Mk.invPBool_eq_neut_iff, x0, xw, embed, padNeut] at hu0 ⊢
                by_cases hvn : v.val < n
                · simp only [hvn, dite_true] at hu0 ⊢
                  have hne_vj : (⟨v.val, hvn⟩ : Fin n) ≠ j := fun h => by rw [h, hrepj] at hu0; cases hu0
                  simp [singletonWord, hne_vj, embedAtom]
                · simp only [hvn, dite_false, embedAtom]
            | gate u f =>
                have hgu := hqmin ⟨u.val, Nat.lt_trans u.isLt q.isLt⟩ u.isLt
                rw [href] at hu0; simp only [evalDagRef, Mk.invPBool_eq_neut_iff] at hu0
                dsimp only [goodGate] at hgu; rw [hu0] at hgu
                have hnt' : Mk.neut ≠ (Mk.top : Mk k) := fun h => nomatch h
                simp only [hnt', ite_false, decide_eq_true_iff] at hgu
                simp [evalDagRef, hgu, Mk.invPBool_neut]
          exact hqf (by rw [hue, Mk.meet_comm]; exact hmeet_e _ (hrv.1 hv))
      | atom o s =>
          rw [hu0] at hqf
          by_cases hcond : o.val = r.val ∧ comp (wireRepBlockGate g d r q.val q.isLt) = comp j
          · simp [hcond] at hqf
          · simp only [hcond, ite_false, decide_eq_false_iff_not] at hqf
            have hcond' : ¬ (o.val = r.val ∧ comp (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q)) = comp j) := by
              rw [wireRepBlockGate_eq g d r q] at hcond; dsimp only [x0] at hnt; simp only [hnt, ite_false] at hcond; exact hcond
            have hue : evalDagRef xw d (Nat.le_of_lt q.isLt) (d.lhs q) = .neut := by
              cases href : d.lhs q with
              | inp v f =>
                  rw [href] at hu0 hcond'; simp only [evalDagRef, x0, xw, embed, padNeut] at hu0 ⊢
                  by_cases hvn : v.val < n
                  · simp only [hvn, dite_true] at hu0 ⊢
                    by_cases hvj : (⟨v.val, hvn⟩ : Fin n) = j
                    · exfalso; apply hcond'
                      rw [hvj, hrepj, embedAtom, Mk.invPBool_atom] at hu0; injection hu0 with ho _; subst ho
                      exact ⟨rfl, by simp [wireRepBlockRef, hvn, hvj]⟩
                    · simp [singletonWord, hvj, embedAtom, Mk.invPBool_neut]
                  · simp only [hvn, dite_false, embedAtom, Mk.invPBool_neut]
              | gate u f =>
                  have hgu := hqmin ⟨u.val, Nat.lt_trans u.isLt q.isLt⟩ u.isLt
                  rw [href] at hu0 hcond'; simp only [evalDagRef] at hu0
                  cases hug : evalDagGate x0 d u.val (Nat.lt_trans u.isLt q.isLt) with
                  | bot | top | neut => rw [hug] at hu0; cases f <;> cases hu0
                  | atom o' sb =>
                      rw [hug, Mk.invPBool_atom] at hu0; injection hu0 with ho _; subst ho
                      dsimp only [goodGate] at hgu; rw [hug] at hgu
                      have hnt' : Mk.atom o' sb ≠ (Mk.top : Mk k) := fun h => nomatch h
                      simp only [hnt', ite_false] at hgu
                      simp only [wireRepBlockRef] at hcond'
                      simp only [hcond', ite_false, decide_eq_true_iff] at hgu
                      simp [evalDagRef, hgu, Mk.invPBool_neut]
            exact hqf (by rw [hue, Mk.meet_comm]; exact hmeet_e _ (hrv.1 hv))
  · -- `M_aa` impossible: if `rep(q) ∉ comp(j)`, then `rep(lhs q) = rep(q)` and by `hcomp_maa` `rep(rhs q)` also `∉ comp(j)`, so both are `.neut`!
    exfalso
    simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
    have ⟨⟨⟨hnj, hau⟩, hav⟩, huv_eq⟩ := hmaa
    dsimp only [goodGate] at hqf
    rw [evalDagGate_eq x0 d q, evalDagGate_eq xw d q, hnj] at hqf
    simp only [Bool.false_eq_true, ite_false] at hqf
    dsimp only [x0] at hqf
    rw [huv_eq, Mk.meet_self] at hqf
    have hnt : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) ≠ .top := by
      have := (Mk.isCarrierAtom_iff_bool _).mpr hav; intro h; rw [h] at this; cases this
    dsimp only [x0] at hnt
    simp only [hnt, ite_false] at hqf
    cases hv0 : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) with
    | bot | top => rw [hv0] at hav; cases hav
    | neut =>
        rw [hv0] at hqf; simp only [decide_eq_false_iff_not] at hqf
        have hneut_e : ∀ (ref : DagRef (n + p) q.val),
            evalDagRef x0 d (Nat.le_of_lt q.isLt) ref = .neut →
            evalDagRef xw d (Nat.le_of_lt q.isLt) ref = .neut := by
          intro ref href0; cases ref with
          | inp v f =>
              simp only [evalDagRef, Mk.invPBool_eq_neut_iff, x0, xw, embed, padNeut] at href0 ⊢
              by_cases hvn : v.val < n
              · simp only [hvn, dite_true] at href0 ⊢
                have hne_vj : (⟨v.val, hvn⟩ : Fin n) ≠ j := fun h => by rw [h, hrepj] at href0; cases href0
                simp [singletonWord, hne_vj, embedAtom]
              · simp [hvn, embedAtom]
          | gate u f =>
              have hgu := hqmin ⟨u.val, Nat.lt_trans u.isLt q.isLt⟩ u.isLt
              simp only [evalDagRef, Mk.invPBool_eq_neut_iff] at href0
              dsimp only [goodGate] at hgu; rw [href0] at hgu
              have hnt' : Mk.neut ≠ (Mk.top : Mk k) := fun h => nomatch h
              simp only [hnt', ite_false, decide_eq_true_iff] at hgu
              simp [evalDagRef, hgu, Mk.invPBool_neut]
        have hu0 : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) = .neut := huv_eq.trans hv0
        exact hqf (by rw [hneut_e _ hu0, hneut_e _ hv0, Mk.meet_self])
    | atom o s =>
        rw [hv0] at hqf
        by_cases hcond : o.val = r.val ∧ comp (wireRepBlockGate g d r q.val q.isLt) = comp j
        · simp [hcond] at hqf
        · simp only [hcond, ite_false, decide_eq_false_iff_not] at hqf
          have hnt_l : evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.lhs q) ≠ .top := by rw [huv_eq]; exact hnt
          have hrep_l : wireRepBlockGate g d r q.val q.isLt = wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q) := by
            rw [wireRepBlockGate_eq g d r q]; simp [hnt_l]
          rw [hrep_l] at hcond
          have hcond_r : ¬ (o.val = r.val ∧ comp (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.rhs q)) = comp j) := by
            intro ⟨hor, hcr⟩; apply hcond; refine ⟨hor, ?_⟩
            have hq_ev : evalDagGate (embed (padNeut p g.rep)) d q.val q.isLt = .atom (g.blockOrbit r) s := by
              rw [evalDagGate_eq _ d q, hnj]; simp only [Bool.false_eq_true, ite_false]
              rw [huv_eq, hv0, Mk.meet_self]; congr 1; exact Fin.ext hor
            have hmaa_q : isMaaGate (embed (padNeut p g.rep)) d q = true := by simp [isMaaGate, hnj, hav, huv_eq]
            exact (hcomp_maa q hmaa_q ⟨s, hq_ev⟩).trans hcr
          have hat_e : ∀ (ref : DagRef (n + p) q.val),
              evalDagRef x0 d (Nat.le_of_lt q.isLt) ref = .atom o s →
              ¬ (o.val = r.val ∧ comp (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) ref) = comp j) →
              evalDagRef xw d (Nat.le_of_lt q.isLt) ref = .neut := by
            intro ref href0 hnc; cases ref with
            | inp v f =>
                simp only [evalDagRef, x0, xw, embed, padNeut] at href0 ⊢
                by_cases hvn : v.val < n
                · simp only [hvn, dite_true] at href0 ⊢
                  by_cases hvj : (⟨v.val, hvn⟩ : Fin n) = j
                  · exfalso; apply hnc
                    rw [hvj, hrepj, embedAtom, Mk.invPBool_atom] at href0; injection href0 with ho _; subst ho
                    exact ⟨rfl, by simp [wireRepBlockRef, hvn, hvj]⟩
                  · simp [singletonWord, hvj, embedAtom, Mk.invPBool_neut]
                · simp [hvn, embedAtom, Mk.invPBool_neut]
            | gate u f =>
                have hgu := hqmin ⟨u.val, Nat.lt_trans u.isLt q.isLt⟩ u.isLt
                simp only [evalDagRef] at href0
                cases hug : evalDagGate x0 d u.val (Nat.lt_trans u.isLt q.isLt) with
                | bot | top | neut => rw [hug] at href0; cases f <;> cases href0
                | atom o' sb =>
                    rw [hug, Mk.invPBool_atom] at href0; injection href0 with ho _; subst ho
                    dsimp only [goodGate] at hgu; rw [hug] at hgu
                    have hnt' : Mk.atom o' sb ≠ (Mk.top : Mk k) := fun h => nomatch h
                    simp only [hnt', ite_false] at hgu
                    simp only [wireRepBlockRef] at hnc
                    simp only [hnc, ite_false, decide_eq_true_iff] at hgu
                    simp [evalDagRef, hgu, Mk.invPBool_neut]
          exact hqf (by rw [hat_e (d.lhs q) (huv_eq.trans hv0) hcond, hat_e (d.rhs q) hv0 hcond_r, Mk.meet_self])

/-- Sign-flipping a nonempty proper subset `U ⊂ C_r` that has no `M_aa` edge and no internal
    `r`-join crossing between `U` and `C_r \ U` preserves all gate evaluations up to `P` on `U`,
    contradicting required `.bot`. -/
theorem sign_flip_contradiction {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (r : Fin g.blocks) (inU : Fin n → Bool)
    (hU_nonempty : ∃ j1 ∈ g.blockList r, inU j1 = true)
    (hV_nonempty : ∃ j2 ∈ g.blockList r, inU j2 = false)
    (hno_maa : ∀ i : Fin d.size,
      isMaaGate (embed (padNeut p g.rep)) d i = true →
      (∃ s : Bool, evalDagGate (embed (padNeut p g.rep)) d i.val i.isLt = .atom (g.blockOrbit r) s) →
      inU (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)) =
      inU (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)))
    (hno_join : ∀ i : Fin d.size,
      d.isJoin i = true →
      isDIntPair r.val
        (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt i.isLt) (d.lhs i))
        (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt i.isLt) (d.rhs i)) = true →
      inU (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)) =
      inU (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i))) : False := by
  let x0 := embed (padNeut p g.rep)
  let x' : Word k n := fun v => if g.inBlock r v && inU v then invPRAtom (g.rep v) else g.rep v
  let xf := embed (padNeut p x')
  -- `x'` makes block `r` inconsistent (and is not disjoint-support), so `evalDag xf d = .bot`.
  obtain ⟨j1, hj1m, hj1u⟩ := hU_nonempty
  obtain ⟨j2, hj2m, hj2v⟩ := hV_nonempty
  have hj1b := (List.mem_filter.mp hj1m).2
  have hj2b := (List.mem_filter.mp hj2m).2
  have hnd : ¬ g.disjointSupport x' :=
    not_disjoint_of_supp_some g (g.inBlock_inB_false hj2b) (by simp [x', hj2b, hj2v, g.inBlock_rep hj2b])
  have hnm : cellOfWord x' ≠ some g := by
    apply not_match_of_block_inconsistent g hj1b hj2b
    simp only [embed, x', hj1b, hj2b, hj1u, hj2v, Bool.and_true, Bool.and_false, ite_true, ite_false,
               Bool.false_eq_true, g.inBlock_rep hj1b, g.inBlock_rep hj2b, invPRAtom, embedAtom, Mk.invPBool_atom]
    intro h; injection h with _ hs; cases g.coordSign j1 <;> cases g.coordSign j2 <;> simp at hs
  have hbot : evalDag xf d = .bot := hd.bot_off x' hnm hnd
  -- Topological induction: every gate `i` evaluates to `invP (v0)` if block-`r` atom in `U`, else `v0`.
  let targetFlip (v0 : Mk k) (rep : Fin n) : Bool :=
    match v0 with
    | .atom o _ => decide (o.val = r.val) && inU rep
    | _ => false
  have hind : ∀ (m : Nat) (hm : m < d.size),
      evalDagGate xf d m hm =
        Mk.invPBool (targetFlip (evalDagGate x0 d m hm) (wireRepBlockGate g d r m hm))
                    (evalDagGate x0 d m hm) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm
        have href : ∀ (ref : DagRef (n + p) m),
            evalDagRef xf d (Nat.le_of_lt hm) ref =
              Mk.invPBool (targetFlip (evalDagRef x0 d (Nat.le_of_lt hm) ref)
                                      (wireRepBlockRef g d r (Nat.le_of_lt hm) ref))
                          (evalDagRef x0 d (Nat.le_of_lt hm) ref) := by
          intro ref; cases ref with
          | inp v f =>
              simp only [evalDagRef, x0, xf, embed, padNeut, wireRepBlockRef]
              by_cases hv : v.val < n
              · simp only [hv, dite_true, x']
                cases hrv : g.rep ⟨v.val, hv⟩ with
                | none => simp [Cell.inBlock, hrv, embedAtom, Mk.invPBool_neut, targetFlip]
                | some ob =>
                    rcases ob with ⟨o, s⟩
                    simp only [Cell.inBlock, hrv, embedAtom, Mk.invPBool_atom, targetFlip]
                    by_cases hor : o.val = r.val
                    · cases hu : inU ⟨v.val, hv⟩ <;> simp [hor, invPRAtom, Mk.invPBool_atom] <;>
                        cases f <;> cases s <;> rfl
                    · simp [hor, Mk.invPBool_atom]
              · simp [hv, embedAtom, Mk.invPBool_neut, targetFlip]
          | gate j f =>
              simp only [evalDagRef, wireRepBlockRef]
              rw [ih j.val j.isLt (Nat.lt_trans j.isLt hm), Mk.invPBool_invPBool, Mk.invPBool_invPBool]
              have htf : targetFlip (Mk.invPBool f (evalDagGate x0 d j.val (Nat.lt_trans j.isLt hm)))
                           (wireRepBlockGate g d r j.val (Nat.lt_trans j.isLt hm)) =
                         targetFlip (evalDagGate x0 d j.val (Nat.lt_trans j.isLt hm))
                           (wireRepBlockGate g d r j.val (Nat.lt_trans j.isLt hm)) := by
                cases evalDagGate x0 d j.val (Nat.lt_trans j.isLt hm) <;> cases f <;> rfl
              rw [htf, Bool.xor_comm]
        let i : Fin d.size := ⟨m, hm⟩
        have hl := href (d.lhs i); have hr := href (d.rhs i)
        rcases pruned_gate_cases hd.pruned i with ⟨hji, ht⟩ | ⟨hmtt, ht⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
        · -- Join gate: `v0 = .top`, so targetFlip is `false`, need `evalDagGate xf d m hm = .top`.
          rw [ht]; simp only [targetFlip, Mk.invPBool, Bool.false_eq_true, ite_false]
          rw [evalDagGate_eq xf d i, hji]; simp only [ite_true, hl, hr]
          have ⟨hau, hav, hne⟩ := hd.pruned.join_atoms i hji
          apply Mk.join_ne_atoms _ _
            ((Mk.isCarrierAtom_invPBool_iff _ _).mpr hau)
            ((Mk.isCarrierAtom_invPBool_iff _ _).mpr hav)
          -- Show the two flipped atoms stay distinct!
          intro heq
          generalize hu0 : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs i) = u0 at hau hne heq
          generalize hv0 : evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs i) = v0 at hav hne heq
          cases u0 with
          | bot | top => cases hau
          | neut =>
              simp only [targetFlip, Mk.invPBool_neut] at heq
              cases v0 with
              | bot | top => cases hav
              | neut => exact hne rfl
              | atom _ _ => simp only [Mk.invPBool_atom] at heq; cases heq
          | atom o1 s1 =>
              cases v0 with
              | bot | top => cases hav
              | neut => simp only [targetFlip, Mk.invPBool_neut, Mk.invPBool_atom] at heq; cases heq
              | atom o2 s2 =>
                  simp only [Mk.invPBool_atom] at heq
                  injection heq with ho hs
                  subst ho
                  have hns : s1 ≠ s2 := fun h => hne (congrArg (Mk.atom o1) h)
                  by_cases hor : o1.val = r.val
                  · have hdi : isDIntPair r.val (evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs i))
                                                (evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs i)) = true := by
                      rw [hu0, hv0]; simp [isDIntPair, hor, hns]
                    have hsame := hno_join i hji hdi
                    simp only [targetFlip, hor, decide_true, Bool.true_and, hsame] at hs
                    cases inU (wireRepBlockRef g d r (Nat.le_of_lt hm) (d.rhs i)) <;>
                      cases s1 <;> cases s2 <;> simp_all
                  · simp only [targetFlip, hor, decide_false, Bool.false_and, Bool.false_xor] at hs
                    exact hns hs
          all_goals simp_all
        · -- `M_tt` gate: both inputs `.top`, output `.top`.
          rw [ht]; simp only [targetFlip, Mk.invPBool, Bool.false_eq_true, ite_false]
          simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmtt
          dsimp only [x0] at hl hr ⊢
          rw [evalDagGate_eq xf d i, hmtt.1.1]; simp only [Bool.false_eq_true, ite_false, hl, hr, hmtt.1.2, hmtt.2, targetFlip, Mk.invPBool, Mk.meet_self]
        · -- `M_ta` gate: inherits the non-top child's flip.
          simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
          rw [evalDagGate_eq xf d i, evalDagGate_eq x0 d i, hmta.1, wireRepBlockGate_eq g d r i]
          dsimp only [x0] at hl hr ⊢
          simp only [Bool.false_eq_true, ite_false, hl, hr]
          rcases hmta.2 with ⟨hu, _⟩ | ⟨hu, hv⟩
          · rw [hu]; simp [targetFlip, Mk.meet_top_left, Mk.invPBool]
          · have hut : evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt hm) (d.lhs i) ≠ .top := by
              have := (Mk.isCarrierAtom_iff_bool _).mpr hu; intro h; rw [h] at this; cases this
            rw [hv]; simp [hut, targetFlip, Mk.meet_top_right, Mk.invPBool]
        · -- `M_aa` gate: if block `r`, both inputs have the same `inU` by `hno_maa`.
          have hmaa0 := hmaa
          simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
          have ⟨⟨⟨hnj, hau⟩, hav⟩, huv_eq⟩ := hmaa
          have hnt_l : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs i) ≠ .top := by
            have := (Mk.isCarrierAtom_iff_bool _).mpr hau; intro h; rw [h] at this; cases this
          rw [evalDagGate_eq xf d i, evalDagGate_eq x0 d i, hnj, wireRepBlockGate_eq g d r i]
          dsimp only [x0] at hl hr hnt_l huv_eq ⊢
          simp only [Bool.false_eq_true, ite_false, hl, hr, hnt_l]
          rw [huv_eq, Mk.meet_self]
          have htf_eq :
              targetFlip (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt hm) (d.rhs i)) (wireRepBlockRef g d r (Nat.le_of_lt hm) (d.lhs i)) =
              targetFlip (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt hm) (d.rhs i)) (wireRepBlockRef g d r (Nat.le_of_lt hm) (d.rhs i)) := by
            cases hv0 : evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt hm) (d.rhs i) with
            | bot | top | neut => rfl
            | atom o s =>
                simp only [targetFlip]
                by_cases hor : o.val = r.val
                · have hq_ev : evalDagGate (embed (padNeut p g.rep)) d m hm = .atom (g.blockOrbit r) s := by
                    rw [evalDagGate_eq _ d i, hnj]; simp only [Bool.false_eq_true, ite_false]
                    rw [huv_eq, hv0, Mk.meet_self]; congr 1; exact Fin.ext hor
                  simp [hor, hno_maa i hmaa0 ⟨s, hq_ev⟩]
                · simp [hor]
          rw [htf_eq, Mk.meet_self]
  obtain ⟨o, fo, hoo⟩ := hd.pruned.out_gate
  have ho0 : evalDagGate x0 d o.val o.isLt = .top := by
    have ht := hd.pruned.eval_top; unfold evalDag at ht; rw [hoo] at ht
    exact (Mk.invPBool_eq_top_iff fo _).mp ht
  have hof : evalDagGate xf d o.val o.isLt = .top := by
    have h := hind o.val o.isLt; rw [ho0] at h; exact h
  have htop_f : evalDag xf d = .top := by
    unfold evalDag; rw [hoo]; simp [evalDagRef, hof, Mk.invPBool_top]
  rw [hbot] at htop_f; cases htop_f

/-- Canonical number of connected components `t_r` of the occupied-block `M_aa` graph `G_r`
    on `g.blockList r` induced by the block-`r` atomic meet gates of `d`. -/
def blockComponentCount {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) (r : Fin g.blocks) : Nat :=
  let x0 := embed (padNeut p g.rep)
  let isBlkMaa (i : Fin d.size) : Bool :=
    isMaaGate x0 d i &&
    (decide (evalDagGate x0 d i.val i.isLt = .atom (g.blockOrbit r) false) ||
     decide (evalDagGate x0 d i.val i.isLt = .atom (g.blockOrbit r) true))
  let maaEdges : List (Fin n × Fin n) :=
    ((List.finRange d.size).filter isBlkMaa).map
      (fun i => (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i),
                 wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)))
  numActiveColors n (g.blockList r) (ufRun (fun v : Fin n => v.val) maaEdges)

/-- **Lemma I3 (Occupied-Block Contribution)**:
    Whenever `b ≥ 2` or `c_r ≥ 2`, the canonical component count `t_r = blockComponentCount g d r`
    satisfies `1 ≤ t_r`, `c_r ≤ a_r + t_r`, and `2 * t_r - 1 ≤ d_r`, hence
    `a_r + 2 * d_r ≥ c_r + 1` (equality forces `d_r = 1`, `a_r = c_r - 1`, and `t_r = 1`;
    `d_r ≥ 2` forces `a_r + 2 * d_r ≥ c_r + 3`). -/
theorem lemma_I3_block_contrib {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (r : Fin g.blocks)
    (hnondeg : 2 ≤ g.blocks ∨ 2 ≤ g.blockSize r) :
    (1 ≤ blockComponentCount g d r ∧
      g.blockSize r ≤ aClsDag g d r + blockComponentCount g d r ∧
      2 * blockComponentCount g d r - 1 ≤ dIntDag g d r) ∧
    g.blockSize r + 1 ≤ aClsDag g d r + 2 * dIntDag g d r ∧
    (aClsDag g d r + 2 * dIntDag g d r = g.blockSize r + 1 →
      dIntDag g d r = 1 ∧ aClsDag g d r = g.blockSize r - 1 ∧ blockComponentCount g d r = 1) ∧
    (2 ≤ dIntDag g d r → g.blockSize r + 3 ≤ aClsDag g d r + 2 * dIntDag g d r) := by
  let x0 := embed (padNeut p g.rep)
  -- Collect the `a_r` block-`r` `M_aa` gates as edges on `Fin n`.
  let isBlkMaa (i : Fin d.size) : Bool :=
    isMaaGate x0 d i &&
    (decide (evalDagGate x0 d i.val i.isLt = .atom (g.blockOrbit r) false) ||
     decide (evalDagGate x0 d i.val i.isLt = .atom (g.blockOrbit r) true))
  let maaGates := (List.finRange d.size).filter isBlkMaa
  have hmaa_len : maaGates.length = aClsDag g d r := by
    unfold aClsDag aClsPosDag aClsNegDag
    rw [show maaGates.length = (List.finRange d.size).countP isBlkMaa from length_filter_eq_countP _ _]
    rw [countP_eq_sumNat, countP_eq_sumNat, countP_eq_sumNat, ← sumNat_add]
    apply sumNat_congr; intro i _
    simp only [isBlkMaa, x0]
    by_cases hm : isMaaGate (embed (padNeut p g.rep)) d i = true
    · simp only [hm, Bool.true_and]
      cases evalDagGate (embed (padNeut p g.rep)) d i.val i.isLt with
      | bot | top | neut => simp
      | atom o s =>
          by_cases ho : o = g.blockOrbit r
          · subst ho; cases s <;> simp
          · simp [ho]
    · have hmf : isMaaGate (embed (padNeut p g.rep)) d i = false := Bool.eq_false_iff.mpr hm
      simp [hmf]
  let maaEdges : List (Fin n × Fin n) :=
    maaGates.map (fun i => (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i),
                            wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)))
  let comp1 := ufRun (fun v : Fin n => v.val) maaEdges
  let t := numActiveColors n (g.blockList r) comp1
  have ht_pos : 1 ≤ t :=
    numActiveColors_pos_of_ne_nil (g.blockList_ne_nil r) comp1
      (fun v _ => ufRun_bound n maaEdges (fun z : Fin n => z.val) (fun z => z.isLt) v)
  have hcr_le : g.blockSize r ≤ aClsDag g d r + t := by
    have h1 := ufRun_numActiveColors_le n (g.blockList r) maaEdges (fun v : Fin n => v.val)
    rw [numActiveColors_init_fin (g.blockList r) (List.Pairwise.filter _ (List.nodup_finRange n))] at h1
    change g.blockSize r ≤ t + maaEdges.length at h1
    rw [List.length_map, hmaa_len] at h1; omega
  have hcomp1_maa : ∀ i : Fin d.size, isMaaGate x0 d i = true →
      (∃ s : Bool, evalDagGate x0 d i.val i.isLt = .atom (g.blockOrbit r) s) →
      comp1 (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)) =
      comp1 (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)) := by
    intro i hm ⟨s, hs⟩
    have hi_in : i ∈ maaGates := List.mem_filter.mpr ⟨List.mem_finRange i, by cases s <;> simp [isBlkMaa, hm, hs]⟩
    exact ufRun_eq_of_mem maaEdges _ _ (List.mem_map.mpr ⟨i, hi_in, rfl⟩)
  -- Partition the `d_r` internal `r`-joins into intra-component and inter-component.
  let isIntJoin (i : Fin d.size) : Bool :=
    d.isJoin i && isDIntPair r.val
      (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
      (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i))
  let isIntra (i : Fin d.size) : Bool :=
    isIntJoin i && decide (comp1 (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)) =
                           comp1 (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)))
  let isInter (i : Fin d.size) : Bool :=
    isIntJoin i && !decide (comp1 (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)) =
                            comp1 (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)))
  have hd_split : dIntDag g d r = (List.finRange d.size).countP isIntra + (List.finRange d.size).countP isInter := by
    unfold dIntDag; rw [countP_eq_sumNat, countP_eq_sumNat, countP_eq_sumNat, ← sumNat_add]
    apply sumNat_congr; intro i _
    simp only [isIntra, isInter, isIntJoin, x0]
    by_cases h1 : (d.isJoin i && isDIntPair r.val (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt i.isLt) (d.lhs i))
                                                  (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt i.isLt) (d.rhs i))) = true
    · by_cases h2 : decide (comp1 (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)) =
                            comp1 (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i))) = true
      · simp [h1, h2]
      · have h2f := Bool.eq_false_iff.mpr h2; simp [h1, h2f]
    · have h1f := Bool.eq_false_iff.mpr h1; simp [h1f]
  -- Part 1: `t ≤ countP isIntra`.
  have hintra_ge : t ≤ (List.finRange d.size).countP isIntra := by
    -- Every active color `c` is hit by an intra-component join!
    have hhit : ∀ c ∈ List.range n, (g.blockList r).any (fun v => decide (comp1 v = c)) = true →
        ∃ q : Fin d.size, isIntra q = true ∧
          comp1 (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q)) = c := by
      intro c _ hc
      obtain ⟨j, hjm, hjc⟩ := List.any_eq_true.mp hc
      have hjb := (List.mem_filter.mp hjm).2
      have hcj : comp1 j = c := decide_eq_true_iff.mp hjc
      obtain ⟨q, hjq, hdi, hcl, hcr⟩ := singleton_hits_internal_join g d hd r hnondeg comp1 hcomp1_maa j hjb
      exact ⟨q, by dsimp only [isIntra, isIntJoin, x0]; simp [hjq, hdi, hcl, hcr], hcl.trans hcj⟩
    -- Pigeonhole: distinct active colors map to distinct intra-component joins.
    have hpig : ∀ l : List Nat, l.Nodup →
        (∀ c ∈ l, ∃ q : Fin d.size, isIntra q = true ∧
          comp1 (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q)) = c) →
        l.length ≤ (List.finRange d.size).countP (fun q =>
          isIntra q && memDecList (comp1 (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q))) l) := by
      intro l; induction l with
      | nil => intro _ _; exact Nat.zero_le _
      | cons c cs ih =>
          intro hnd hh
          rcases List.pairwise_cons.mp hnd with ⟨hnc, hncs⟩
          have ihm := ih hncs (fun c' hc' => hh c' (List.Mem.tail _ hc'))
          obtain ⟨qc, hqc_in, hqc_c⟩ := hh c (List.Mem.head _)
          have hadd := sumNat_le
            (fun q : Fin d.size =>
              (if isIntra q && memDecList (comp1 (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q))) cs then 1 else 0) +
              (if q = qc then 1 else 0))
            (fun q : Fin d.size =>
              if isIntra q && memDecList (comp1 (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q))) (c :: cs) then 1 else 0)
            (List.finRange d.size)
            (fun q _ => by
              by_cases hq : q = qc
              · subst hq
                have hnf : memDecList c cs = false := (memDecList_eq_false c cs).mpr (fun hm => hnc c hm rfl)
                simp [hqc_in, hqc_c, hnf, memDecList]
              · simp only [hq, ite_false, Nat.add_zero]
                cases isIntra q <;> cases hm : memDecList (comp1 (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q))) cs <;> simp [memDecList, hm])
          rw [sumNat_add, ← countP_eq_sumNat, ← countP_eq_sumNat,
              sumNat_ite_eq qc 1 _ (List.nodup_finRange _), ite_eq_left (List.mem_finRange qc)] at hadd
          simp only [List.length_cons]; omega
    let actColors := (List.range n).filter (fun c => (g.blockList r).any (fun v => decide (comp1 v = c)))
    have hact_len : actColors.length = t := length_filter_eq_countP _ _
    have h1 := hpig actColors (List.Pairwise.filter _ (nodup_range_cf n))
      (fun c hc => let ⟨hm, ha⟩ := List.mem_filter.mp hc; hhit c hm ha)
    have h2 := countP_le_of_imp
      (fun q : Fin d.size => isIntra q && memDecList (comp1 (wireRepBlockRef g d r (Nat.le_of_lt q.isLt) (d.lhs q))) actColors)
      isIntra (List.finRange d.size) (fun q _ h => (Bool.and_eq_true _ _).mp h |>.1)
    omega
  -- Part 2: `t - 1 ≤ countP isInter` via `sign_flip_contradiction`.
  let interGates := (List.finRange d.size).filter isInter
  have hinter_len : interGates.length = (List.finRange d.size).countP isInter := length_filter_eq_countP _ _
  let interEdges : List (Fin n × Fin n) :=
    interGates.map (fun i => (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i),
                              wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i)))
  let comp2 := ufRun comp1 interEdges
  have hcomp2_le1 : numActiveColors n (g.blockList r) comp2 ≤ 1 := by
    by_cases hge2 : 2 ≤ numActiveColors n (g.blockList r) comp2
    · exfalso
      -- Pick any active color `c0` of `comp2` and set `inU v := decide (comp2 v = c0)`.
      have hpos2 : 0 < numActiveColors n (g.blockList r) comp2 := by omega
      obtain ⟨c0, hc0_rng, hc0_act⟩ := (countP_pos_iff_exists _ _).mp hpos2
      obtain ⟨j1, hj1m, hj1c⟩ := List.any_eq_true.mp hc0_act
      have hc0_eq : comp2 j1 = c0 := decide_eq_true_iff.mp hj1c
      -- There must be a second active color `c1 ≠ c0`.
      have hex_c1 : ∃ c1 ∈ List.range n, c1 ≠ c0 ∧ (g.blockList r).any (fun v => decide (comp2 v = c1)) = true := by
        rcases all_true_or_false (fun c => decide (c = c0) || !((g.blockList r).any (fun v => decide (comp2 v = c)))) (List.range n) with hall | ⟨c1, hc1m, hc1f⟩
        · exfalso
          have hle1 : numActiveColors n (g.blockList r) comp2 ≤ (List.range n).countP (fun c => decide (c = c0)) := by
            unfold numActiveColors; apply countP_le_of_imp; intro c hc hact
            have h := hall c hc; rw [hact] at h; simpa using h
          rw [countP_eq_beq c0 _ (nodup_range_cf n), ite_eq_left hc0_rng] at hle1; omega
        · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at hc1f
          exact ⟨c1, hc1m, hc1f.1, hc1f.2⟩
      obtain ⟨c1, _, hc1ne, hc1_act⟩ := hex_c1
      obtain ⟨j2, hj2m, hj2c⟩ := List.any_eq_true.mp hc1_act
      have hc1_eq : comp2 j2 = c1 := decide_eq_true_iff.mp hj2c
      apply sign_flip_contradiction g d hd r (fun v => decide (comp2 v = c0))
        ⟨j1, hj1m, decide_eq_true_iff.mpr hc0_eq⟩
        ⟨j2, hj2m, decide_eq_false_iff_not.mpr (by rw [hc1_eq]; exact hc1ne)⟩
      · intro i hm hs
        have h1 := hcomp1_maa i hm hs
        exact congrArg (fun c => decide (c = c0)) (ufRun_preserves_eq interEdges comp1 _ _ h1)
      · intro i hji hdi
        by_cases hsame : comp1 (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.lhs i)) =
                         comp1 (wireRepBlockRef g d r (Nat.le_of_lt i.isLt) (d.rhs i))
        · exact congrArg (fun c => decide (c = c0)) (ufRun_preserves_eq interEdges comp1 _ _ hsame)
        · have hi_in : i ∈ interGates := List.mem_filter.mpr ⟨List.mem_finRange i, by dsimp only [isInter, isIntJoin, x0]; simp [hji, hdi, hsame]⟩
          have h2 := ufRun_eq_of_mem interEdges comp1 _ (List.mem_map.mpr ⟨i, hi_in, rfl⟩)
          exact congrArg (fun c => decide (c = c0)) h2
    · omega
  have hinter_ge : t - 1 ≤ (List.finRange d.size).countP isInter := by
    have h1 := ufRun_numActiveColors_le n (g.blockList r) interEdges comp1
    change t ≤ numActiveColors n (g.blockList r) comp2 + interEdges.length at h1
    rw [List.length_map, hinter_len] at h1; omega
  have hd_ge : 2 * t - 1 ≤ dIntDag g d r := by omega
  change (1 ≤ t ∧ g.blockSize r ≤ aClsDag g d r + t ∧ 2 * t - 1 ≤ dIntDag g d r) ∧
    g.blockSize r + 1 ≤ aClsDag g d r + 2 * dIntDag g d r ∧
    (aClsDag g d r + 2 * dIntDag g d r = g.blockSize r + 1 →
      dIntDag g d r = 1 ∧ aClsDag g d r = g.blockSize r - 1 ∧ t = 1) ∧
    (2 ≤ dIntDag g d r → g.blockSize r + 3 ≤ aClsDag g d r + 2 * dIntDag g d r)
  refine ⟨⟨ht_pos, hcr_le, hd_ge⟩, by omega, ?_, ?_⟩
  · intro heq; exact ⟨by omega, by omega, by omega⟩
  · intro hd2; omega

/-! ### 4. Lemma I4: Neutral contribution (`a_B + 2 E ≥ h + 2`) -/

/-- Every good (unpinned tree) component `c` of `G_B` requires at least `2b` neutral joins:
    one matching each nonfixed target atom `α ∈ {a_0, P a_0, ..., a_{b-1}, P a_{b-1}}`. -/
theorem good_comp_hits_neutral_join {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (st : SignedUF (n + p))
    (hinv_unpin : ∀ v : Fin (n + p), st.good (st.comp v) = true → v.val < n)
    (hinv_maa : ∀ i : Fin d.size,
      isMaaGate (embed (padNeut p g.rep)) d i = true →
      evalDagGate (embed (padNeut p g.rep)) d i.val i.isLt = .neut →
      let p1 := wireRepNeutRef g d (Nat.le_of_lt i.isLt) (d.lhs i)
      let p2 := wireRepNeutRef g d (Nat.le_of_lt i.isLt) (d.rhs i)
      st.comp p1.1 = st.comp p2.1 ∧
      (st.good (st.comp p1.1) = true → xor (st.sign p1.1) (st.sign p2.1) = xor p1.2 p2.2))
    (c : Nat) (hgc : st.good c = true)
    (hc_nonempty : ∃ v : Fin (n + p), (padNeut p g.rep v).isNone = true ∧ st.comp v = c)
    (r : Fin g.blocks) (s : Bool) :
    ∃ q : Fin d.size,
      d.isJoin q = true ∧
      ((evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.lhs q) = .neut ∧
        st.comp (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.lhs q)).1 = c ∧
        evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.rhs q) =
          .atom (g.blockOrbit r) (xor (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.lhs q)).2
                                      (xor (st.sign (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.lhs q)).1) s))) ∨
       (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.rhs q) = .neut ∧
        st.comp (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.rhs q)).1 = c ∧
        evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt q.isLt) (d.lhs q) =
          .atom (g.blockOrbit r) (xor (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.rhs q)).2
                                      (xor (st.sign (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.rhs q)).1) s)))) := by
  let x0 := embed (padNeut p g.rep)
  let α : Mk k := .atom (g.blockOrbit r) s
  let matchQ (q : Fin d.size) : Bool :=
    d.isJoin q &&
    ((decide (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) = .neut) &&
      decide (st.comp (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.lhs q)).1 = c) &&
      decide (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) =
        .atom (g.blockOrbit r) (xor (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.lhs q)).2
                                    (xor (st.sign (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.lhs q)).1) s)))) ||
     (decide (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) = .neut) &&
      decide (st.comp (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.rhs q)).1 = c) &&
      decide (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) =
        .atom (g.blockOrbit r) (xor (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.rhs q)).2
                                    (xor (st.sign (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.rhs q)).1) s)))))
  by_cases hex : (List.finRange d.size).any matchQ = true
  · obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hex
    simp only [matchQ, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff] at hq
    exact ⟨q, hq.1, by rcases hq.2 with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩; exact Or.inl ⟨h1, h2, h3⟩; exact Or.inr ⟨h1, h2, h3⟩⟩
  · exfalso
    have hnone : ∀ q : Fin d.size, matchQ q = false := fun q => by
      cases h : matchQ q; rfl; exfalso; exact hex (List.any_eq_true.mpr ⟨q, List.mem_finRange q, h⟩)
    -- Construct `x'` assigning `P^{sign v}(α)` on `v ∈ B` with `comp v = c`, and `g.rep v` elsewhere.
    let x' : Word k n := fun v =>
      let v' : Fin (n + p) := ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n p)⟩
      if g.inB v && decide (st.comp v' = c) then some (g.blockOrbit r, xor (st.sign v') s)
      else g.rep v
    let xf := embed (padNeut p x')
    -- Verify `x'` is a required bottom word.
    obtain ⟨v0, hv0_none, hv0_c⟩ := hc_nonempty
    have hv0_lt : v0.val < n := hinv_unpin v0 (hv0_c.symm ▸ hgc)
    let v0n : Fin n := ⟨v0.val, hv0_lt⟩
    have hv0_inB : g.inB v0n = true := by
      simp only [padNeut, hv0_lt, dite_true] at hv0_none; exact hv0_none
    have hnm : cellOfWord x' ≠ some g :=
      not_match_of_support_diff g (i := v0n) (Or.inr ⟨by
        have heq : (⟨v0n.val, Nat.lt_of_lt_of_le v0n.isLt (Nat.le_add_right n p)⟩ : Fin (n + p)) = v0 := Fin.ext rfl
        simp [x', hv0_inB, heq, hv0_c], g.embed_inB_true hv0_inB⟩)
    have hnd : ¬ g.disjointSupport x' :=
      not_disjoint_of_supp_some g g.hj0 (by
        simp only [x', g.hj0]; rw [Cell.j0, g.repCoord_val]; intro h; nomatch h)
    have hbot : evalDag xf d = .bot := hd.bot_off x' hnm hnd
    -- Topological induction: every gate `i` keeps `v0` unless `v0 = .neut` with `comp = c`, where it becomes `P^{s_u ⊕ sign v_u}(α)`.
    let valAt (v0 : Mk k) (pr : Fin (n + p) × Bool) : Mk k :=
      if v0 = .neut ∧ st.comp pr.1 = c then
        .atom (g.blockOrbit r) (xor pr.2 (xor (st.sign pr.1) s))
      else v0
    have hind : ∀ (m : Nat) (hm : m < d.size),
        evalDagGate xf d m hm = valAt (evalDagGate x0 d m hm) (wireRepNeutGate g d m hm) := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ih =>
          intro hm
          have href : ∀ (ref : DagRef (n + p) m),
              evalDagRef xf d (Nat.le_of_lt hm) ref =
                valAt (evalDagRef x0 d (Nat.le_of_lt hm) ref) (wireRepNeutRef g d (Nat.le_of_lt hm) ref) := by
            intro ref; cases ref with
            | inp v f =>
                simp only [evalDagRef, x0, xf, embed, padNeut, wireRepNeutRef, valAt]
                by_cases hv : v.val < n
                · simp only [hv, dite_true, x']
                  have heqv : (⟨v.val, Nat.lt_of_lt_of_le hv (Nat.le_add_right n p)⟩ : Fin (n + p)) = v := Fin.ext rfl
                  cases hrv : g.rep ⟨v.val, hv⟩ with
                  | none =>
                      have hinB : g.inB ⟨v.val, hv⟩ = true := by simp [Cell.inB, hrv]
                      by_cases hvc : st.comp v = c
                      · simp [hinB, heqv, hvc, embedAtom, Mk.invPBool_atom, Mk.invPBool_neut]
                      · simp [hinB, heqv, hvc, embedAtom, Mk.invPBool_neut]
                  | some ob =>
                      have hinB : g.inB ⟨v.val, hv⟩ = false := by simp [Cell.inB, hrv]
                      simp [hinB, embedAtom, Mk.invPBool_atom]
                · simp only [hv, dite_false, embedAtom, Mk.invPBool_neut]
                  have hnc : st.comp v ≠ c := fun h => hv (hinv_unpin v (h.symm ▸ hgc))
                  simp [hnc]
            | gate j f =>
                simp only [evalDagRef, wireRepNeutRef, valAt]
                rw [ih j.val j.isLt (Nat.lt_trans j.isLt hm)]
                dsimp only [valAt]
                by_cases hcond : evalDagGate x0 d j.val (Nat.lt_trans j.isLt hm) = .neut ∧
                                 st.comp (wireRepNeutGate g d j.val (Nat.lt_trans j.isLt hm)).1 = c
                · simp only [hcond, and_self, ite_true, Mk.invPBool_atom, Mk.invPBool_neut]
                  congr 1; cases f <;> cases (wireRepNeutGate g d j.val (Nat.lt_trans j.isLt hm)).2 <;>
                    cases st.sign (wireRepNeutGate g d j.val (Nat.lt_trans j.isLt hm)).1 <;> cases s <;> rfl
                · have hcond' : ¬ (Mk.invPBool f (evalDagGate x0 d j.val (Nat.lt_trans j.isLt hm)) = .neut ∧
                                   st.comp (wireRepNeutGate g d j.val (Nat.lt_trans j.isLt hm)).1 = c) := by
                    rw [Mk.invPBool_eq_neut_iff]; exact hcond
                  simp [hcond, hcond']
          let i : Fin d.size := ⟨m, hm⟩
          have hl := href (d.lhs i); have hr := href (d.rhs i)
          rcases pruned_gate_cases hd.pruned i with ⟨hji, ht⟩ | ⟨hmtt, ht⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
          · -- Join gate: `v0 = .top`, must stay `.top`.
            have htn : Mk.top ≠ (Mk.neut : Mk k) := fun h => nomatch h
            rw [ht]; simp only [valAt, htn, false_and, ite_false]
            rw [evalDagGate_eq xf d i, hji]; simp only [ite_true, hl, hr]
            have ⟨hau, hav, hne⟩ := hd.pruned.join_atoms i hji
            have hval_atom : ∀ w pr, Mk.isCarrierAtom w → Mk.isCarrierAtom (valAt w pr) := fun w pr hw => by
              unfold valAt; split; trivial; exact hw
            apply Mk.join_ne_atoms _ _ (hval_atom _ _ hau) (hval_atom _ _ hav)
            have hni := hnone i; simp only [matchQ, hji, Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hni
            intro heq; unfold valAt at heq; dsimp only [x0] at hni heq ⊢
            by_cases h1 : evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt hm) (d.lhs i) = .neut ∧
                          st.comp (wireRepNeutRef g d (Nat.le_of_lt hm) (d.lhs i)).1 = c
            · by_cases h2 : evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt hm) (d.rhs i) = .neut ∧
                            st.comp (wireRepNeutRef g d (Nat.le_of_lt hm) (d.rhs i)).1 = c
              · exact hne (h1.1.trans h2.1.symm)
              · simp only [h1, h2, ite_false] at heq
                rcases hni.1 with (h1a | h1b) | h1c
                · exact h1a h1.1
                · exact h1b h1.2
                · exact h1c heq.symm
            · by_cases h2 : evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt hm) (d.rhs i) = .neut ∧
                            st.comp (wireRepNeutRef g d (Nat.le_of_lt hm) (d.rhs i)).1 = c
              · simp only [h1, h2, ite_false] at heq
                rcases hni.2 with (h2a | h2b) | h2c
                · exact h2a h2.1
                · exact h2b h2.2
                · exact h2c heq
              · simp only [h1, h2, ite_false] at heq; exact hne heq
          · -- `M_tt`
            have htn : Mk.top ≠ (Mk.neut : Mk k) := fun h => nomatch h
            rw [ht]; simp only [valAt, htn, false_and, ite_false]
            simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmtt
            dsimp only [x0] at hl hr ⊢
            rw [evalDagGate_eq xf d i, hmtt.1.1]; simp only [Bool.false_eq_true, ite_false, hl, hr, hmtt.1.2, hmtt.2, valAt, htn, false_and, Mk.meet_self]
          · -- `M_ta`
            have htn : Mk.top ≠ (Mk.neut : Mk k) := fun h => nomatch h
            simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
            rw [evalDagGate_eq xf d i, evalDagGate_eq x0 d i, hmta.1, wireRepNeutGate_eq g d i]
            simp only [Bool.false_eq_true, ite_false, hl, hr]
            rcases hmta.2 with ⟨hu, _⟩ | ⟨hu, hv⟩
            · dsimp only [x0] at hu ⊢; rw [hu]; simp [valAt, htn, Mk.meet_top_left]
            · have hut : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs i) ≠ .top := by
                have := (Mk.isCarrierAtom_iff_bool _).mpr hu; intro h; rw [h] at this; cases this
              dsimp only [x0] at hv hut ⊢; rw [hv]; simp [hut, valAt, htn, Mk.meet_top_right]
          · -- `M_aa`: if `.neut` with `comp = c`, sign-consistency guarantees both arms evaluate to the SAME atom!
            have hmaa0 := hmaa
            simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
            have ⟨⟨⟨hnj, hau⟩, hav⟩, huv_eq⟩ := hmaa
            have hnt_l : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs i) ≠ .top := by
              have := (Mk.isCarrierAtom_iff_bool _).mpr hau; intro h; rw [h] at this; cases this
            rw [evalDagGate_eq xf d i, evalDagGate_eq x0 d i, hnj, wireRepNeutGate_eq g d i]
            dsimp only [x0] at hl hr hnt_l huv_eq ⊢
            simp only [Bool.false_eq_true, ite_false, hl, hr, huv_eq, Mk.meet_self]
            by_cases hneut : evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt hm) (d.rhs i) = .neut
            · have hi_ev : evalDagGate (embed (padNeut p g.rep)) d m hm = .neut := by
                rw [evalDagGate_eq _ d i, hnj]; simp only [Bool.false_eq_true, ite_false]
                rw [huv_eq, hneut, Mk.meet_self]
              have ⟨hcomp_eq, hsign_eq⟩ := hinv_maa i hmaa0 hi_ev
              have hnt_n : Mk.neut ≠ (Mk.top : Mk k) := fun h => nomatch h
              simp only [valAt, hneut, hnt_n, ite_false, true_and, hcomp_eq]
              by_cases hcc : st.comp (wireRepNeutRef g d (Nat.le_of_lt hm) (d.rhs i)).1 = c
              · simp only [hcc, ite_true]
                have hsg : xor (st.sign (wireRepNeutRef g d (Nat.le_of_lt hm) (d.lhs i)).1)
                               (st.sign (wireRepNeutRef g d (Nat.le_of_lt hm) (d.rhs i)).1) =
                           xor (wireRepNeutRef g d (Nat.le_of_lt hm) (d.lhs i)).2
                               (wireRepNeutRef g d (Nat.le_of_lt hm) (d.rhs i)).2 :=
                  hsign_eq (by rw [hcomp_eq, hcc]; exact hgc)
                have hbit : xor (wireRepNeutRef g d (Nat.le_of_lt hm) (d.lhs i)).2
                                (xor (st.sign (wireRepNeutRef g d (Nat.le_of_lt hm) (d.lhs i)).1) s) =
                            xor (wireRepNeutRef g d (Nat.le_of_lt hm) (d.rhs i)).2
                                (xor (st.sign (wireRepNeutRef g d (Nat.le_of_lt hm) (d.rhs i)).1) s) := by
                  cases h1 : st.sign (wireRepNeutRef g d (Nat.le_of_lt hm) (d.lhs i)).1 <;>
                  cases h2 : st.sign (wireRepNeutRef g d (Nat.le_of_lt hm) (d.rhs i)).1 <;>
                  cases h3 : (wireRepNeutRef g d (Nat.le_of_lt hm) (d.lhs i)).2 <;>
                  cases h4 : (wireRepNeutRef g d (Nat.le_of_lt hm) (d.rhs i)).2 <;>
                  cases s <;> simp_all
                rw [hbit, Mk.meet_self]
              · simp [hcc, Mk.meet_self]
            · simp [valAt, hneut, Mk.meet_self]
    obtain ⟨o, fo, hoo⟩ := hd.pruned.out_gate
    have ho0 : evalDagGate x0 d o.val o.isLt = .top := by
      have ht := hd.pruned.eval_top; unfold evalDag at ht; rw [hoo] at ht
      exact (Mk.invPBool_eq_top_iff fo _).mp ht
    have hof : evalDagGate xf d o.val o.isLt = .top := by
      have h := hind o.val o.isLt; rw [ho0] at h; exact h
    have htop_f : evalDag xf d = .top := by
      unfold evalDag; rw [hoo]; simp [evalDagRef, hof, Mk.invPBool_top]
    rw [hbot] at htop_f; cases htop_f

/-- Canonical signed union-find state of the neutral `M_aa` graph `G_B` for `(g, d)`. -/
def neutralSignedUF {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) : SignedUF (n + p) :=
  let x0 := embed (padNeut p g.rep)
  let isNeutMaa (i : Fin d.size) : Bool :=
    isMaaGate x0 d i && decide (evalDagGate x0 d i.val i.isLt = .neut)
  let maaEdges : List (Fin (n + p) × Fin (n + p) × Bool) :=
    ((List.finRange d.size).filter isNeutMaa).map (fun i =>
      let p1 := wireRepNeutRef g d (Nat.le_of_lt i.isLt) (d.lhs i)
      let p2 := wireRepNeutRef g d (Nat.le_of_lt i.isLt) (d.rhs i)
      (p1.1, p2.1, xor p1.2 p2.2))
  sufRun (sufInit n p) maaEdges

/-- Canonical count `r` of good (unpinned tree) components of the neutral signed graph `G_B`. -/
def neutralTreeComponentCount {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) : Nat :=
  let V := (List.finRange (n + p)).filter (fun v => (padNeut p g.rep v).isNone)
  numGood V (neutralSignedUF g d)

/-- Build the signed neutral graph `G_B` and prove `h ≤ r + a_B` and `2 * b * r ≤ E` for the
    canonical state `neutralSignedUF g d` (reused by Lemma I4 & J2). -/
theorem neutral_graph_decomp {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) :
    let st := neutralSignedUF g d
    g.hLen ≤ neutralTreeComponentCount g d + aBDag g d ∧
    2 * g.blocks * neutralTreeComponentCount g d ≤ eBDag g d ∧
    (∀ v : Fin (n + p), st.good (st.comp v) = true → v.val < n) ∧
    (∀ i : Fin d.size,
      isMaaGate (embed (padNeut p g.rep)) d i = true →
      evalDagGate (embed (padNeut p g.rep)) d i.val i.isLt = .neut →
      let p1 := wireRepNeutRef g d (Nat.le_of_lt i.isLt) (d.lhs i)
      let p2 := wireRepNeutRef g d (Nat.le_of_lt i.isLt) (d.rhs i)
      st.comp p1.1 = st.comp p2.1 ∧
      (st.good (st.comp p1.1) = true → xor (st.sign p1.1) (st.sign p2.1) = xor p1.2 p2.2)) := by
  intro st
  let V := (List.finRange (n + p)).filter (fun v => (padNeut p g.rep v).isNone)
  let x0 := embed (padNeut p g.rep)
  let isNeutMaa (i : Fin d.size) : Bool :=
    isMaaGate x0 d i && decide (evalDagGate x0 d i.val i.isLt = .neut)
  let maaGates := (List.finRange d.size).filter isNeutMaa
  have hmaa_len : maaGates.length = aBDag g d := length_filter_eq_countP _ _
  let maaEdges : List (Fin (n + p) × Fin (n + p) × Bool) :=
    maaGates.map (fun i =>
      let p1 := wireRepNeutRef g d (Nat.le_of_lt i.isLt) (d.lhs i)
      let p2 := wireRepNeutRef g d (Nat.le_of_lt i.isLt) (d.rhs i)
      (p1.1, p2.1, xor p1.2 p2.2))
  have hm_in : ∀ e ∈ maaEdges, e.1 ∈ V := by
    intro e he
    rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
    have hm := (List.mem_filter.mp hi).2
    simp only [isNeutMaa, isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hm
    have hl_neut : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) = .neut := by
      have hev := hm.2; rw [evalDagGate_eq x0 d i, hm.1.1.1.1] at hev
      simp only [Bool.false_eq_true, ite_false] at hev
      rw [hm.1.2, Mk.meet_self] at hev; exact hm.1.2.trans hev
    exact List.mem_filter.mpr ⟨List.mem_finRange _, wireRepNeutRef_isNone g d hd.pruned (Nat.le_of_lt i.isLt) (d.lhs i) hl_neut⟩
  obtain ⟨hinv, hgood_le⟩ := sufRun_spec n p V maaEdges [] (sufInit n p) (sufInit_inv n p V) hm_in
  have hst_eq : st = sufRun (sufInit n p) maaEdges := rfl
  rw [← hst_eq] at hinv hgood_le
  rw [sufInit_numGood g, List.length_map, hmaa_len] at hgood_le
  have hinv_maa : ∀ i : Fin d.size, isMaaGate x0 d i = true → evalDagGate x0 d i.val i.isLt = .neut →
      let p1 := wireRepNeutRef g d (Nat.le_of_lt i.isLt) (d.lhs i)
      let p2 := wireRepNeutRef g d (Nat.le_of_lt i.isLt) (d.rhs i)
      st.comp p1.1 = st.comp p2.1 ∧
      (st.good (st.comp p1.1) = true → xor (st.sign p1.1) (st.sign p2.1) = xor p1.2 p2.2) := by
    intro i hm hn
    have hi_in : i ∈ maaGates := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [isNeutMaa, hm, hn]⟩
    have he_in : (let p1 := wireRepNeutRef g d (Nat.le_of_lt i.isLt) (d.lhs i);
                  let p2 := wireRepNeutRef g d (Nat.le_of_lt i.isLt) (d.rhs i);
                  (p1.1, p2.1, xor p1.2 p2.2)) ∈ maaEdges.reverse ++ [] := by
      simp only [List.append_nil, List.mem_reverse]; exact List.mem_map.mpr ⟨i, hi_in, rfl⟩
    exact ⟨hinv.edges_same_comp _ he_in, hinv.good_sign_consistent _ he_in⟩
  -- Tag each neutral join `q` by `(comp of neutral arm, effective atom on nonfixed arm)`!
  -- Specifically, for a neutral join `q` with neutral arm `(v_u, s_u)` and other arm `.atom o s_a`,
  -- define `tag q = some (st.comp v_u, o.val, xor s_u (xor (st.sign v_u) s_a))`.
  -- Then `good_comp_hits_neutral_join` shows every `(c, r.val, s)` with `c` good-active, `r : Fin b`, `s : Bool`
  -- is hit by some neutral join `q`!
  let tagOf (q : Fin d.size) : Option (Nat × Nat × Bool) :=
    if d.isJoin q then
      match evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q),
            evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) with
      | .neut, .atom o sa =>
          let pr := wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.lhs q)
          some (st.comp pr.1, o.val, xor pr.2 (xor (st.sign pr.1) sa))
      | .atom o sa, .neut =>
          let pr := wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.rhs q)
          some (st.comp pr.1, o.val, xor pr.2 (xor (st.sign pr.1) sa))
      | _, _ => none
    else none
  have htag_eb : ∀ q : Fin d.size, ∀ t, tagOf q = some t →
      (d.isJoin q && isEBPair (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q))
                              (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q))) = true := by
    intro q t ht; unfold tagOf at ht
    cases hj : d.isJoin q <;> simp only [hj, Bool.false_eq_true, ite_true, ite_false] at ht ⊢
    · cases ht
    · cases hl : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) <;>
      cases hr : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) <;> simp [hl, hr, isEBPair] at ht ⊢
  let goodColors := (List.range (n + p)).filter (fun c => st.good c && V.any (fun v => decide (st.comp v = c)))
  let triples : List (Nat × Nat × Bool) :=
    goodColors.flatMap (fun c => (List.finRange g.blocks).flatMap (fun r => [(c, r.val, false), (c, r.val, true)]))
  have htriples_len : triples.length = 2 * g.blocks * numGood V st := by
    have h1 : ∀ l : List (Fin g.blocks), (l.flatMap (fun r => [(0, r.val, false), (0, r.val, true)])).length = 2 * l.length := by
      intro l; induction l with | nil => rfl | cons _ ls ih => simp [List.flatMap_cons, ih]; omega
    have h2 : ∀ (c : Nat) (l : List (Fin g.blocks)),
        (l.flatMap (fun r => [(c, r.val, false), (c, r.val, true)])).length = 2 * l.length := by
      intro c l; induction l with | nil => rfl | cons _ ls ih => simp [List.flatMap_cons, ih]; omega
    have h3 : ∀ (cs : List Nat),
        (cs.flatMap (fun c => (List.finRange g.blocks).flatMap (fun r => [(c, r.val, false), (c, r.val, true)]))).length =
        2 * g.blocks * cs.length := by
      intro cs; induction cs with
      | nil => simp
      | cons c cs ih =>
          simp only [List.flatMap_cons, List.length_append, h2, List.length_finRange, ih, List.length_cons]
          rw [Nat.mul_succ]; omega
    rw [h3, show goodColors.length = numGood V st from length_filter_eq_countP _ _]
  have htriples_nd : triples.Nodup := by
    have hinner : ∀ (c : Nat) (l : List (Fin g.blocks)), l.Nodup →
        (l.flatMap (fun r => [(c, r.val, false), (c, r.val, true)])).Nodup := by
      intro c l; induction l with
      | nil => intro _; exact List.Pairwise.nil
      | cons r rs ih =>
          intro hl; rcases List.pairwise_cons.mp hl with ⟨hnr, hnrs⟩
          simp only [List.flatMap_cons]
          refine List.pairwise_append.mpr ⟨by simp, ih hnrs, fun a ha b hb he => ?_⟩
          subst he
          rcases List.mem_flatMap.mp hb with ⟨r', hr', hb'⟩
          have heq_r : r.val = r'.val := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb'
                                            rcases ha with rfl | rfl <;> rcases hb' with h | h <;> injection h with _ h2 <;> injection h2
          exact hnr r' hr' (Fin.ext heq_r)
    have houter : ∀ (cs : List Nat), cs.Nodup →
        (cs.flatMap (fun c => (List.finRange g.blocks).flatMap (fun r => [(c, r.val, false), (c, r.val, true)]))).Nodup := by
      intro cs; induction cs with
      | nil => intro _; exact List.Pairwise.nil
      | cons c cs ih =>
          intro hcs; rcases List.pairwise_cons.mp hcs with ⟨hnc, hncs⟩
          simp only [List.flatMap_cons]
          refine List.pairwise_append.mpr ⟨hinner c _ (List.nodup_finRange _), ih hncs, fun a ha b hb he => ?_⟩
          subst he
          rcases List.mem_flatMap.mp ha with ⟨_, _, ha'⟩
          rcases List.mem_flatMap.mp hb with ⟨c', hc', hb1⟩
          rcases List.mem_flatMap.mp hb1 with ⟨_, _, hb'⟩
          have heq_c : c = c' := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' hb'
            rcases ha' with rfl | rfl <;> rcases hb' with h | h <;> injection h
          exact hnc c' hc' heq_c
    exact houter goodColors (List.Pairwise.filter _ (nodup_range_cf _))
  have htriples_hit : ∀ t ∈ triples, ∃ q : Fin d.size, tagOf q = some t := by
    intro t ht
    rcases List.mem_flatMap.mp ht with ⟨c, hcm, ht1⟩
    rcases List.mem_flatMap.mp ht1 with ⟨r, _, ht2⟩
    have hc_f := (List.mem_filter.mp hcm).2
    simp only [Bool.and_eq_true] at hc_f
    obtain ⟨v0, hv0m, hv0c⟩ := List.any_eq_true.mp hc_f.2
    have hv0_none := (List.mem_filter.mp hv0m).2
    have hhit_s : ∀ s : Bool, ∃ q : Fin d.size, tagOf q = some (c, r.val, s) := by
      intro s
      obtain ⟨q, hjq, hlr⟩ := good_comp_hits_neutral_join g d hd st hinv.good_unpinned hinv_maa c hc_f.1
        ⟨v0, hv0_none, decide_eq_true_iff.mp hv0c⟩ r s
      refine ⟨q, ?_⟩
      unfold tagOf; simp only [hjq, ite_true]
      rcases hlr with ⟨hl, hc1, hr⟩ | ⟨hr, hc1, hl⟩
      · rw [hl, hr]; simp only [hc1]; congr 2; exact Prod.ext rfl (by
          cases (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.lhs q)).2 <;>
          cases st.sign (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.lhs q)).1 <;> cases s <;> rfl)
      · rw [hl, hr]; simp only [hc1]; congr 2; exact Prod.ext rfl (by
          cases (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.rhs q)).2 <;>
          cases st.sign (wireRepNeutRef g d (Nat.le_of_lt q.isLt) (d.rhs q)).1 <;> cases s <;> rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht2
    rcases ht2 with rfl | rfl
    · exact hhit_s false
    · exact hhit_s true
  -- Pigeonhole on `triples` → `2 * b * numGood ≤ eBDag g d`.
  have hpig : ∀ l : List (Nat × Nat × Bool), l.Nodup →
      (∀ t ∈ l, ∃ q : Fin d.size, tagOf q = some t) →
      l.length ≤ (List.finRange d.size).countP (fun q => match tagOf q with | some t => memDecList t l | none => false) := by
    intro l; induction l with
    | nil => intro _ _; exact Nat.zero_le _
    | cons t ts ih =>
        intro hnd hh
        rcases List.pairwise_cons.mp hnd with ⟨hnt, hnts⟩
        have ihm := ih hnts (fun t' ht' => hh t' (List.Mem.tail _ ht'))
        obtain ⟨qt, hqt⟩ := hh t (List.Mem.head _)
        have hadd := sumNat_le
          (fun q : Fin d.size =>
            (if (match tagOf q with | some u => memDecList u ts | none => false) then 1 else 0) +
            (if q = qt then 1 else 0))
          (fun q : Fin d.size =>
            if (match tagOf q with | some u => memDecList u (t :: ts) | none => false) then 1 else 0)
          (List.finRange d.size)
          (fun q _ => by
            by_cases hq : q = qt
            · subst hq; rw [hqt]
              have hnf : memDecList t ts = false := (memDecList_eq_false t ts).mpr (fun hm => hnt t hm rfl)
              simp [hnf, memDecList]
            · simp only [hq, ite_false, Nat.add_zero]
              cases tagOf q with
              | none => simp
              | some u => cases hm : memDecList u ts <;> simp [memDecList, hm])
        rw [sumNat_add, ← countP_eq_sumNat, ← countP_eq_sumNat,
            sumNat_ite_eq qt 1 _ (List.nodup_finRange _), ite_eq_left (List.mem_finRange qt)] at hadd
        simp only [List.length_cons]; omega
  have hle_eb : triples.length ≤ eBDag g d := Nat.le_trans (hpig triples htriples_nd htriples_hit)
    (countP_le_of_imp _ (fun q => d.isJoin q && isEBPair (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q))
      (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q))) (List.finRange d.size) (fun q _ h => by
      cases hq : tagOf q with
      | none => simp only [hq] at h; cases h
      | some t => exact htag_eb q t hq))
  rw [htriples_len] at hle_eb
  exact ⟨hgood_le, hle_eb, hinv.good_unpinned, hinv_maa⟩

/-- Whenever `1 ≤ g.hLen`, at least one neutral join must survive (`1 ≤ eBDag g d`). -/
theorem eBDag_pos_of_hLen_pos {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hh : 1 ≤ g.hLen) : 1 ≤ eBDag g d := by
  by_cases hz : eBDag g d = 0
  · exfalso
    have ⟨hgnn, hrnn⟩ := no_neut_wire_of_eB_zero g d hd.pruned hz
    obtain ⟨v0, hv0⟩ := g.exists_neutral_of_hLen_pos hh
    let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
    let x' : Word k n := fun v => if g.inB v then some (g.blockOrbit r0, false) else g.rep v
    have hnm : cellOfWord x' ≠ some g :=
      not_match_of_support_diff g (i := v0) (Or.inr ⟨by simp [x', hv0], g.embed_inB_true hv0⟩)
    have hnd : ¬ g.disjointSupport x' :=
      not_disjoint_of_supp_some g g.hj0 (by
        simp only [x', g.hj0, Bool.false_eq_true, ite_false]; rw [Cell.j0, g.repCoord_val]; intro h; nomatch h)
    have hbot := hd.bot_off x' hnm hnd
    -- Every gate in `d` evaluates identically at `x'` and `g.rep`, since no gate input is `.neut` at `g.rep`!
    let x0 := embed (padNeut p g.rep)
    let xf := embed (padNeut p x')
    have hsame : ∀ (m : Nat) (hm : m < d.size), evalDagGate xf d m hm = evalDagGate x0 d m hm := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ih =>
          intro hm
          have href : ∀ (ref : DagRef (n + p) m),
              evalDagRef x0 d (Nat.le_of_lt hm) ref ≠ .neut →
              evalDagRef xf d (Nat.le_of_lt hm) ref = evalDagRef x0 d (Nat.le_of_lt hm) ref := by
            intro ref hnn; cases ref with
            | inp v f =>
                simp only [evalDagRef, x0, xf, embed, padNeut] at hnn ⊢
                by_cases hv : v.val < n
                · simp only [hv, dite_true] at hnn ⊢
                  have hnb : g.inB ⟨v.val, hv⟩ = false := by
                    cases hb : g.inB ⟨v.val, hv⟩
                    · rfl
                    · exfalso; exact hnn (by rw [g.embed_inB_true hb, embedAtom, Mk.invPBool_neut])
                  simp [x', hnb]
                · exfalso; simp only [hv, dite_false, embedAtom, Mk.invPBool_neut] at hnn; exact hnn rfl
            | gate j f => simp [evalDagRef, ih j.val j.isLt (Nat.lt_trans j.isLt hm)]
          have ⟨hln, hrn⟩ := hrnn ⟨m, hm⟩
          rw [evalDagGate_eq xf d ⟨m, hm⟩, evalDagGate_eq x0 d ⟨m, hm⟩, href _ hln, href _ hrn]
    obtain ⟨o, fo, hoo⟩ := hd.pruned.out_gate
    have heq : evalDag xf d = evalDag x0 d := by
      unfold evalDag; rw [hoo]; simp [evalDagRef, hsame o.val o.isLt]
    rw [hbot, hd.pruned.eval_top] at heq; cases heq
  · omega

/-- **Lemma I4 (Neutral Contribution)**: For `1 ≤ g.hLen`, `a_B + 2 E ≥ h + 2`,
    and equality forces `a_B = h`, `E = 1`, and `neutralTreeComponentCount g d = 0` (`r = 0`). -/
theorem lemma_I4_neutral_contrib {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hh : 1 ≤ g.hLen) :
    g.hLen + 2 ≤ aBDag g d + 2 * eBDag g d ∧
    (aBDag g d + 2 * eBDag g d = g.hLen + 2 →
      aBDag g d = g.hLen ∧ eBDag g d = 1 ∧ neutralTreeComponentCount g d = 0) := by
  obtain ⟨h1, h2, _, _⟩ := neutral_graph_decomp g d hd
  have he_pos := eBDag_pos_of_hLen_pos g d hd hh
  have hb_pos := g.hblocks_pos
  by_cases hr : neutralTreeComponentCount g d = 0
  · rw [hr, Nat.zero_add] at h1
    exact ⟨by omega, fun heq => ⟨by omega, by omega, hr⟩⟩
  · have hr1 : 1 ≤ neutralTreeComponentCount g d := by omega
    have h4 : 4 * neutralTreeComponentCount g d ≤ 2 * (2 * g.blocks * neutralTreeComponentCount g d) := by
      have : 2 * 1 * neutralTreeComponentCount g d ≤ 2 * g.blocks * neutralTreeComponentCount g d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hb_pos)
      omega
    have h4e : 4 * neutralTreeComponentCount g d ≤ 2 * eBDag g d :=
      Nat.le_trans h4 (Nat.mul_le_mul_left 2 h2)
    exact ⟨by omega, fun heq => ⟨by omega, by omega, by omega⟩⟩

/-! ### 5. Base lower bound (I.5) and Lemma I6 sharpenings -/

/-- Base lower bound (I.5) for `b ≥ 2`:
    `2b^2 + n - b - 1 + (if h = 0 then 2 * E else 2) + F_top ≤ d.size`. -/
theorem base_lower_bound_b_ge2 {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hb : 2 ≤ g.blocks)
    {o : Fin d.size} {fo : Bool} (ho : d.out = .gate o fo) :
    2 * g.blocks * g.blocks + n - g.blocks - 1 +
      (if g.hLen = 0 then 2 * eBDag g d else 2) +
      excessTopFanout (embed (padNeut p g.rep)) d o ≤ d.size := by
  have hx0 : ∀ v : Fin (n + p), Mk.isCarrierAtom (embed (padNeut p g.rep) v) :=
    fun v => embedAtom_isCarrierAtom _
  have ⟨_, hacc⟩ := lemma_I2_top_gate_accounting hx0 hd.pruned ho
  have hj := pruned_J_decomp g d hd.pruned
  have ha := pruned_A_decomp g d
  have hcr := lemma_I5_cross_joins_ge g d hd
  have hblk : g.mLen + g.blocks ≤ sumNat (aClsDag g d) (List.finRange g.blocks) +
      2 * sumNat (dIntDag g d) (List.finRange g.blocks) := by
    rw [← sumNat_mul_left, ← sumNat_add]
    have hle := sumNat_le (fun r : Fin g.blocks => g.blockSize r + 1)
      (fun r => aClsDag g d r + 2 * dIntDag g d r) (List.finRange g.blocks)
      (fun r _ => (lemma_I3_block_contrib g d hd r (Or.inl hb)).2.1)
    rw [sumNat_add, g.sum_blockSize, sumNat_const, List.length_finRange, Nat.one_mul] at hle
    exact hle
  have hmn := g.hLen_add_mLen
  have hbm := g.blocks_le_mLen
  have hjpos := pruned_joins_pos hx0 hd.pruned
  have hmul : g.blocks * (g.blocks - 1) + g.blocks = g.blocks * g.blocks := by
    calc g.blocks * (g.blocks - 1) + g.blocks = g.blocks * (g.blocks - 1) + g.blocks * 1 := by simp
      _ = g.blocks * ((g.blocks - 1) + 1) := (Nat.mul_add _ _ _).symm
      _ = g.blocks * g.blocks := by rw [Nat.sub_add_cancel g.hblocks_pos]
  have h2b : 2 * g.blocks * g.blocks = 2 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
  by_cases hh : g.hLen = 0
  · simp only [hh, ite_true]; omega
  · simp only [hh, ite_false]
    have hneut := (lemma_I4_neutral_contrib g d hd (by omega)).1
    omega

/-- **Last-join contradiction (shared by Lemma I6(1) and Lemma J1 `h = 0`)**:
    In a target-pruned guard DAG with `h = 0`, `E = 0`, `F_top = 0`, `d_r = 1` for all `r`,
    and `crossDag r1 r2 flip = 1` for all cross buckets `(r1 < r2, flip)` is IMPOSSIBLE. -/
theorem last_join_contradiction {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hb : 2 ≤ g.blocks) (heB : eBDag g d = 0)
    {o : Fin d.size} {fo : Bool} (ho : d.out = .gate o fo)
    (hF0 : excessTopFanout (embed (padNeut p g.rep)) d o = 0)
    (hd1 : ∀ r : Fin g.blocks, dIntDag g d r = 1)
    (hcr1 : ∀ r1 r2 : Fin g.blocks, r1.val < r2.val → ∀ flip : Bool, crossDag g d r1 r2 flip = 1) :
    False := by
  let x0 := embed (padNeut p g.rep)
  have hx0 : ∀ v : Fin (n + p), Mk.isCarrierAtom (x0 v) := fun v => embedAtom_isCarrierAtom _
  have ⟨ho_deg0, hall_deg1⟩ := (lemma_I2_excess_zero_iff hd.pruned ho).mp hF0
  have ⟨hgnn, hrnn⟩ := no_neut_wire_of_eB_zero g d hd.pruned heB
  -- Pick the LAST surviving join `q` in topological order (`∀ j > q, d.isJoin j = false`).
  have hjpos := pruned_joins_pos hx0 hd.pruned
  have hex_j : ∃ i : Fin d.size, d.isJoin i = true := by
    obtain ⟨i, _, hi⟩ := (countP_pos_iff_exists _ _).mp (by omega : 0 < countJoins d); exact ⟨i, hi⟩
  have hmax : ∀ (rem : Nat), (∃ i : Fin d.size, d.size - 1 - i.val ≤ rem ∧ d.isJoin i = true) →
      ∃ q : Fin d.size, d.isJoin q = true ∧ ∀ j : Fin d.size, q.val < j.val → d.isJoin j = false := by
    intro rem; induction rem with
    | zero =>
        intro ⟨i, hi, hj⟩
        refine ⟨i, hj, fun j hlt => by exfalso; have := j.isLt; omega⟩
    | succ rem ih =>
        intro ⟨i, hi, hj⟩
        by_cases hhi : (List.finRange d.size).any (fun j => decide (d.size - 1 - j.val ≤ rem) && d.isJoin j) = true
        · obtain ⟨j, _, hjm⟩ := List.any_eq_true.mp hhi
          simp only [Bool.and_eq_true, decide_eq_true_iff] at hjm
          exact ih ⟨j, hjm.1, hjm.2⟩
        · refine ⟨i, hj, fun j hlt => ?_⟩
          cases hjj : d.isJoin j with
          | false => rfl
          | true =>
              exfalso; exact hhi (List.any_eq_true.mpr ⟨j, List.mem_finRange j, by simp [show d.size - 1 - j.val ≤ rem by omega, hjj]⟩)
  obtain ⟨q, hq_join, hq_last⟩ := hmax d.size (by obtain ⟨i, hi⟩ := hex_j; exact ⟨i, by omega, hi⟩)
  -- Every gate `j > q` is an `M_tt` gate (so `evalDagGate x0 d j = .top`).
  have hafter_mtt : ∀ j : Fin d.size, q.val < j.val →
      isMttGate x0 d j = true ∧ evalDagGate x0 d j.val j.isLt = .top := by
    have hdown : ∀ (rem : Nat) (j : Fin d.size), d.size - j.val ≤ rem → q.val < j.val →
        isMttGate x0 d j = true ∧ evalDagGate x0 d j.val j.isLt = .top := by
      intro rem; induction rem with
      | zero => intro j h _; exfalso; have := j.isLt; omega
      | succ rem ih =>
          intro j hrem hgt
          have hnj := hq_last j hgt
          rcases pruned_gate_cases hd.pruned j with ⟨hc, _⟩ | ⟨hmtt, ht⟩ | ⟨_, ha⟩ | ⟨_, ha⟩
          · rw [hnj] at hc; cases hc
          · exact ⟨hmtt, ht⟩
          · exfalso
            have hjo : j ≠ o := fun h => by
              subst h; have ht : evalDagGate x0 d j.val j.isLt = .top := by
                have h1 := hd.pruned.eval_top; unfold evalDag at h1; rw [ho] at h1
                exact (Mk.invPBool_eq_top_iff fo _).mp h1
              rw [ht] at ha; cases ha
            have hpos := hd.pruned.outdeg_pos o fo ho j hjo
            obtain ⟨u, hu⟩ : ∃ u : Fin d.size, 1 ≤ refUsesGate j.val (d.lhs u) + refUsesGate j.val (d.rhs u) := by
              rcases all_true_or_false (fun u : Fin d.size => decide (refUsesGate j.val (d.lhs u) + refUsesGate j.val (d.rhs u) = 0)) (List.finRange d.size) with hall | ⟨u, _, hu⟩
              · exfalso; have hz : outdeg d j = 0 := (sumNat_eq_zero_iff _ _).mpr (fun u hu => decide_eq_true_iff.mp (hall u hu)); omega
              · exact ⟨u, by have := decide_eq_false_iff_not.mp hu; omega⟩
            have hju : j.val < u.val ∧
                (Mk.isCarrierAtom (evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.lhs u)) ∨
                 Mk.isCarrierAtom (evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.rhs u))) := by
              by_cases hl : 1 ≤ refUsesGate j.val (d.lhs u)
              · cases hlu : d.lhs u with
                | inp _ _ => rw [hlu] at hl; simp [refUsesGate] at hl
                | gate g' f =>
                    rw [hlu] at hl; simp only [refUsesGate] at hl
                    have hgj : g'.val = j.val := by by_cases h : g'.val = j.val; exact h; simp [h] at hl
                    exact ⟨by have := g'.isLt; omega, Or.inl (by simp only [evalDagRef, hgj]; exact (Mk.isCarrierAtom_invPBool_iff f _).mpr ha)⟩
              · have hr : 1 ≤ refUsesGate j.val (d.rhs u) := by omega
                cases hru : d.rhs u with
                | inp _ _ => rw [hru] at hr; simp [refUsesGate] at hr
                | gate g' f =>
                    rw [hru] at hr; simp only [refUsesGate] at hr
                    have hgj : g'.val = j.val := by by_cases h : g'.val = j.val; exact h; simp [h] at hr
                    exact ⟨by have := g'.isLt; omega, Or.inr (by simp only [evalDagRef, hgj]; exact (Mk.isCarrierAtom_invPBool_iff f _).mpr ha)⟩
            have hmtt_u := (ih u (by omega) (by omega)).1
            simp only [isMttGate, Bool.and_eq_true, decide_eq_true_iff] at hmtt_u
            rcases hju.2 with h1 | h2
            · rw [hmtt_u.1.2] at h1; cases h1
            · rw [hmtt_u.2] at h2; cases h2
          · exfalso
            have hjo : j ≠ o := fun h => by
              subst h; have ht : evalDagGate x0 d j.val j.isLt = .top := by
                have h1 := hd.pruned.eval_top; unfold evalDag at h1; rw [ho] at h1
                exact (Mk.invPBool_eq_top_iff fo _).mp h1
              rw [ht] at ha; cases ha
            have hpos := hd.pruned.outdeg_pos o fo ho j hjo
            obtain ⟨u, hu⟩ : ∃ u : Fin d.size, 1 ≤ refUsesGate j.val (d.lhs u) + refUsesGate j.val (d.rhs u) := by
              rcases all_true_or_false (fun u : Fin d.size => decide (refUsesGate j.val (d.lhs u) + refUsesGate j.val (d.rhs u) = 0)) (List.finRange d.size) with hall | ⟨u, _, hu⟩
              · exfalso; have hz : outdeg d j = 0 := (sumNat_eq_zero_iff _ _).mpr (fun u hu => decide_eq_true_iff.mp (hall u hu)); omega
              · exact ⟨u, by have := decide_eq_false_iff_not.mp hu; omega⟩
            have hju : j.val < u.val ∧
                (Mk.isCarrierAtom (evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.lhs u)) ∨
                 Mk.isCarrierAtom (evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.rhs u))) := by
              by_cases hl : 1 ≤ refUsesGate j.val (d.lhs u)
              · cases hlu : d.lhs u with
                | inp _ _ => rw [hlu] at hl; simp [refUsesGate] at hl
                | gate g' f =>
                    rw [hlu] at hl; simp only [refUsesGate] at hl
                    have hgj : g'.val = j.val := by by_cases h : g'.val = j.val; exact h; simp [h] at hl
                    exact ⟨by have := g'.isLt; omega, Or.inl (by simp only [evalDagRef, hgj]; exact (Mk.isCarrierAtom_invPBool_iff f _).mpr ha)⟩
              · have hr : 1 ≤ refUsesGate j.val (d.rhs u) := by omega
                cases hru : d.rhs u with
                | inp _ _ => rw [hru] at hr; simp [refUsesGate] at hr
                | gate g' f =>
                    rw [hru] at hr; simp only [refUsesGate] at hr
                    have hgj : g'.val = j.val := by by_cases h : g'.val = j.val; exact h; simp [h] at hr
                    exact ⟨by have := g'.isLt; omega, Or.inr (by simp only [evalDagRef, hgj]; exact (Mk.isCarrierAtom_invPBool_iff f _).mpr ha)⟩
            have hmtt_u := (ih u (by omega) (by omega)).1
            simp only [isMttGate, Bool.and_eq_true, decide_eq_true_iff] at hmtt_u
            rcases hju.2 with h1 | h2
            · rw [hmtt_u.1.2] at h1; cases h1
            · rw [hmtt_u.2] at h2; cases h2
    exact fun j hgt => hdown d.size j (Nat.sub_le _ _) hgt
  -- Define `depQ i : Bool` = gate `i` depends on `q` (`i = q` or `i > q` using a gate in `depQ`).
  let depQ_rec : (m : Nat) → m < d.size → Bool :=
    WellFounded.fix Nat.lt_wfRel.wf fun m ih => fun hm =>
      if m = q.val then true
      else
        let chk {len : Nat} (hle : len ≤ m) : DagRef (n + p) len → Bool
          | .inp _ _ => false
          | .gate j _ => ih j.val (Nat.lt_of_lt_of_le j.isLt hle) (Nat.lt_trans (Nat.lt_of_lt_of_le j.isLt hle) hm)
        chk (Nat.le_refl m) (d.lhs ⟨m, hm⟩) || chk (Nat.le_refl m) (d.rhs ⟨m, hm⟩)
  let depQ (i : Fin d.size) : Bool := depQ_rec i.val i.isLt
  let depQRef {m : Nat} (hm : m ≤ d.size) : DagRef (n + p) m → Bool
    | .inp _ _ => false
    | .gate j _ => depQ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
  have hdepQ_eq : ∀ i : Fin d.size, depQ i =
      if i.val = q.val then true
      else depQRef (Nat.le_of_lt i.isLt) (d.lhs i) || depQRef (Nat.le_of_lt i.isLt) (d.rhs i) := by
    intro i; unfold depQ depQ_rec; rw [WellFounded.fix_eq]
  have hdepQ_ge : ∀ i : Fin d.size, depQ i = true → q.val ≤ i.val := by
    have hgen : ∀ (m : Nat) (hm : m < d.size), depQ ⟨m, hm⟩ = true → q.val ≤ m := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ih =>
          intro hm hdq; rw [hdepQ_eq] at hdq
          by_cases heq : m = q.val
          · omega
          · simp only [heq, ite_false, Bool.or_eq_true] at hdq
            rcases hdq with h | h
            · cases hl : d.lhs ⟨m, hm⟩ with
              | inp _ _ => rw [hl] at h; cases h
              | gate j _ => rw [hl] at h; simp only [depQRef] at h; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih j.val j.isLt (Nat.lt_trans j.isLt hm) h) j.isLt)
            · cases hr : d.rhs ⟨m, hm⟩ with
              | inp _ _ => rw [hr] at h; cases h
              | gate j _ => rw [hr] at h; simp only [depQRef] at h; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih j.val j.isLt (Nat.lt_trans j.isLt hm) h) j.isLt)
    exact fun i h => hgen i.val i.isLt h
  have hdepQ_q : depQ q = true := by rw [hdepQ_eq]; simp
  have hdepQ_top : ∀ i : Fin d.size, depQ i = true → evalDagGate x0 d i.val i.isLt = .top := by
    intro i hi
    have hge := hdepQ_ge i hi
    by_cases heq : i.val = q.val
    · have hiq : i = q := Fin.ext heq; subst hiq
      rcases pruned_gate_cases hd.pruned i with ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
      · exact ht
      · exact ht
      · simp [isMtaGate, hq_join] at hmta
      · simp [isMaaGate, hq_join] at hmaa
    · exact (hafter_mtt i (by omega)).2
  -- Show `depQ o = true` by walking up from `q` (since any maximal `m` in `depQ` has `outdeg = 0`, hence `m = o`).
  have hdepQ_o : depQ o = true := by
    have hwalk : ∀ (rem : Nat) (i : Fin d.size), d.size - i.val ≤ rem → depQ i = true → depQ o = true := by
      intro rem; induction rem with
      | zero => intro i h _; exfalso; have := i.isLt; omega
      | succ rem ih =>
          intro i hrem hdi
          by_cases hio : i = o
          · subst hio; exact hdi
          · have hpos := hd.pruned.outdeg_pos o fo ho i hio
            obtain ⟨u, hu⟩ : ∃ u : Fin d.size, 1 ≤ refUsesGate i.val (d.lhs u) + refUsesGate i.val (d.rhs u) := by
              rcases all_true_or_false (fun u : Fin d.size => decide (refUsesGate i.val (d.lhs u) + refUsesGate i.val (d.rhs u) = 0)) (List.finRange d.size) with hall | ⟨u, _, hu⟩
              · exfalso; have hz : outdeg d i = 0 := (sumNat_eq_zero_iff _ _).mpr (fun u hu => decide_eq_true_iff.mp (hall u hu)); omega
              · exact ⟨u, by have := decide_eq_false_iff_not.mp hu; omega⟩
            have hiu : i.val < u.val ∧ depQ u = true := by
              rw [hdepQ_eq u]
              by_cases hl : 1 ≤ refUsesGate i.val (d.lhs u)
              · cases hlu : d.lhs u with
                | inp _ _ => rw [hlu] at hl; simp [refUsesGate] at hl
                | gate g' f =>
                    rw [hlu] at hl; simp only [refUsesGate] at hl
                    have hgi : g'.val = i.val := by by_cases h : g'.val = i.val; exact h; simp [h] at hl
                    have hgt : i.val < u.val := by have := g'.isLt; omega
                    have hge_q := hdepQ_ge i hdi
                    refine ⟨hgt, ?_⟩
                    simp only [show u.val ≠ q.val by omega, ite_false, Bool.or_eq_true]
                    left; simp only [depQRef]; exact (Fin.ext hgi : (⟨g'.val, _⟩ : Fin d.size) = i) ▸ hdi
              · have hr : 1 ≤ refUsesGate i.val (d.rhs u) := by omega
                cases hru : d.rhs u with
                | inp _ _ => rw [hru] at hr; simp [refUsesGate] at hr
                | gate g' f =>
                    rw [hru] at hr; simp only [refUsesGate] at hr
                    have hgi : g'.val = i.val := by by_cases h : g'.val = i.val; exact h; simp [h] at hr
                    have hgt : i.val < u.val := by have := g'.isLt; omega
                    have hge_q := hdepQ_ge i hdi
                    refine ⟨hgt, ?_⟩
                    simp only [show u.val ≠ q.val by omega, ite_false, Bool.or_eq_true]
                    right; simp only [depQRef]; exact (Fin.ext hgi : (⟨g'.val, _⟩ : Fin d.size) = i) ▸ hdi
            exact ih u (by omega) hiu.2
    exact hwalk d.size q (Nat.sub_le _ _) hdepQ_q
  -- Key counting lemma: every `u ∈ S \ {q}` has AT MOST ONE child in `S` (no diamond!).
  have hno_diamond : ∀ u : Fin d.size, depQ u = true → u ≠ q →
      ¬ (depQRef (Nat.le_of_lt u.isLt) (d.lhs u) = true ∧ depQRef (Nat.le_of_lt u.isLt) (d.rhs u) = true) := by
    -- Double-count edges leaving `S = {i | depQ i = true}`!
    let cardS := (List.finRange d.size).countP depQ
    have hsum_outS : sumNat (fun i : Fin d.size => if depQ i then outdeg d i else 0) (List.finRange d.size) + 1 = cardS := by
      have h1 : sumNat (fun i : Fin d.size => if depQ i then outdeg d i else 0) (List.finRange d.size) =
          sumNat (fun i : Fin d.size => if depQ i && decide (i ≠ o) then 1 else 0) (List.finRange d.size) := by
        apply sumNat_congr; intro i _
        by_cases hdi : depQ i = true
        · by_cases hio : i = o
          · subst hio; simp [hdi, ho_deg0]
          · simp [hdi, hio, hall_deg1 i hio (hdepQ_top i hdi)]
        · simp [hdi]
      rw [h1]
      have h2 : cardS = sumNat (fun i : Fin d.size => if depQ i && decide (i ≠ o) then 1 else 0) (List.finRange d.size) +
          sumNat (fun i : Fin d.size => if i = o then 1 else 0) (List.finRange d.size) := by
        rw [← sumNat_add]; unfold cardS; rw [countP_eq_sumNat]
        apply sumNat_congr; intro i _
        by_cases hio : i = o
        · subst hio; simp [hdepQ_o]
        · cases depQ i <;> simp [hio]
      rw [sumNat_ite_eq o 1 _ (List.nodup_finRange _), ite_eq_left (List.mem_finRange o)] at h2
      omega
    have href_sum : ∀ {m : Nat} (hm : m ≤ d.size) (r : DagRef (n + p) m),
        sumNat (fun i : Fin d.size => if depQ i then refUsesGate i.val r else 0) (List.finRange d.size) =
        if depQRef hm r then 1 else 0 := by
      intro m hm r; cases r with
      | inp _ _ =>
          simp only [refUsesGate, depQRef, Bool.false_eq_true, ite_false]
          exact (sumNat_eq_zero_iff _ _).mpr (fun _ _ => by split <;> rfl)
      | gate j _ =>
          let j' : Fin d.size := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
          rw [sumNat_congr _ (fun i : Fin d.size => if i = j' then (if depQ j' then 1 else 0) else 0) _ (fun i _ => by
            simp only [refUsesGate]
            by_cases hij : i = j'
            · subst hij; simp [j']
            · simp [hij, show j.val ≠ i.val from fun h => hij (Fin.ext h.symm)])]
          rw [sumNat_ite_eq j' _ _ (List.nodup_finRange _)]
          simp [List.mem_finRange, depQRef, j']
    have hsum_inS : sumNat (fun i : Fin d.size => if depQ i then outdeg d i else 0) (List.finRange d.size) =
        sumNat (fun u : Fin d.size =>
          (if depQRef (Nat.le_of_lt u.isLt) (d.lhs u) then 1 else 0) +
          (if depQRef (Nat.le_of_lt u.isLt) (d.rhs u) then 1 else 0)) (List.finRange d.size) := by
      have h1 : sumNat (fun i : Fin d.size => if depQ i then outdeg d i else 0) (List.finRange d.size) =
          sumNat (fun i : Fin d.size => sumNat (fun u : Fin d.size =>
            (if depQ i then refUsesGate i.val (d.lhs u) else 0) +
            (if depQ i then refUsesGate i.val (d.rhs u) else 0)) (List.finRange d.size)) (List.finRange d.size) := by
        apply sumNat_congr; intro i _
        cases hdi : depQ i
        · simp only [Bool.false_eq_true, ite_false]; exact ((sumNat_eq_zero_iff _ _).mpr (fun _ _ => rfl)).symm
        · simp only [ite_true, outdeg]
      rw [h1, sumNat_swap]; apply sumNat_congr; intro u _
      rw [sumNat_add, href_sum (Nat.le_of_lt u.isLt) (d.lhs u), href_sum (Nat.le_of_lt u.isLt) (d.rhs u)]
    intro u hdu huq ⟨hl, hr⟩
    have hge := sumNat_le
      (fun v : Fin d.size => (if depQ v && decide (v ≠ q) then 1 else 0) + (if v = u then 1 else 0))
      (fun v : Fin d.size =>
        (if depQRef (Nat.le_of_lt v.isLt) (d.lhs v) then 1 else 0) +
        (if depQRef (Nat.le_of_lt v.isLt) (d.rhs v) then 1 else 0))
      (List.finRange d.size)
      (fun v _ => by
        by_cases hvu : v = u
        · subst hvu; simp [hdu, huq, hl, hr]
        · simp only [hvu, ite_false, Nat.add_zero]
          by_cases hdv : depQ v = true ∧ v ≠ q
          · simp only [hdv.1, hdv.2, ne_eq, not_false_eq_true, decide_true, Bool.and_self, ite_true]
            have heqv := hdepQ_eq v
            rw [hdv.1, ite_eq_right (fun h => hdv.2 (Fin.ext h))] at heqv
            rcases (Bool.or_eq_true _ _).mp heqv.symm with h1 | h2
            · simp [h1]
            · simp [h2]
          · cases h1 : depQ v <;> by_cases h2 : v = q <;> simp_all)
    rw [sumNat_add, sumNat_ite_eq u 1 _ (List.nodup_finRange _), ite_eq_left (List.mem_finRange u)] at hge
    have hcs : cardS = sumNat (fun v : Fin d.size => if depQ v && decide (v ≠ q) then 1 else 0) (List.finRange d.size) + 1 := by
      have hq1 : 1 = sumNat (fun v : Fin d.size => if v = q then 1 else 0) (List.finRange d.size) := by
        rw [sumNat_ite_eq q 1 _ (List.nodup_finRange _), ite_eq_left (List.mem_finRange q)]
      conv => rhs; rhs; rw [hq1]
      rw [← sumNat_add]; unfold cardS; rw [countP_eq_sumNat]
      apply sumNat_congr; intro v _
      by_cases hvq : v = q
      · subst hvq; simp [hdepQ_q]
      · cases depQ v <;> simp [hvq]
    omega
  -- Generic propagation lemma: if `φ` is a homomorphism on all gates `i ≠ q`, `φ (evalDagGate x0 d q) = .top`,
  -- while `evalDagGate y d q = w` (for some non-`.bot` `w` with `P w ≠ .bot`), then `evalDag y d ∈ {w, P w} ≠ .bot`!
  have hprop : ∀ (φ : Mk k → Mk k) (hP : ∀ f u, φ (Mk.invPBool f u) = Mk.invPBool f (φ u))
      (hφ_top : φ .top = .top)
      (y : Fin (n + p) → Mk k) (hxy : ∀ v, φ (x0 v) = y v)
      (hnonq : ∀ i : Fin d.size, i ≠ q →
        let u := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i)
        let v := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)
        if d.isJoin i then φ (Mk.join u v) = Mk.join (φ u) (φ v)
        else φ (Mk.meet u v) = Mk.meet (φ u) (φ v))
      (w : Mk k) (hw_nb : w ≠ .bot)
      (hq_val : evalDagGate y d q.val q.isLt = w),
      evalDag y d ≠ .bot := by
    intro φ hP hφ_top y hxy hnonq w hw_nb hq_val
    have hind : ∀ (m : Nat) (hm : m < d.size),
        if depQ ⟨m, hm⟩ then
          evalDagGate y d m hm = w ∨ evalDagGate y d m hm = Mk.invP w
        else
          evalDagGate y d m hm = φ (evalDagGate x0 d m hm) := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ih =>
          intro hm
          let i : Fin d.size := ⟨m, hm⟩
          have href_nd : ∀ (ref : DagRef (n + p) m), depQRef (Nat.le_of_lt hm) ref = false →
              evalDagRef y d (Nat.le_of_lt hm) ref = φ (evalDagRef x0 d (Nat.le_of_lt hm) ref) := by
            intro ref hnd; cases ref with
            | inp v f => simp [evalDagRef, hP, hxy]
            | gate j f =>
                have h := ih j.val j.isLt (Nat.lt_trans j.isLt hm)
                simp only [depQRef] at hnd; simp only [hnd, Bool.false_eq_true, ite_false] at h
                simp [evalDagRef, hP, h]
          have href_d : ∀ (ref : DagRef (n + p) m), depQRef (Nat.le_of_lt hm) ref = true →
              evalDagRef y d (Nat.le_of_lt hm) ref = w ∨ evalDagRef y d (Nat.le_of_lt hm) ref = Mk.invP w := by
            intro ref hd'; cases ref with
            | inp _ _ => cases hd'
            | gate j f =>
                have h := ih j.val j.isLt (Nat.lt_trans j.isLt hm)
                simp only [depQRef] at hd'; simp only [hd', ite_true] at h
                simp only [evalDagRef]
                rcases h with h1 | h2
                · rw [h1]; cases f <;> simp [Mk.invPBool]
                · rw [h2]; cases f <;> simp [Mk.invPBool, Mk.invP_invP]
          by_cases hiq : i = q
          · have hmeq : m = q.val := congrArg Fin.val hiq
            subst hmeq; simp only [hdepQ_q, ite_true]; exact Or.inl hq_val
          · cases hdi : depQ i with
            | false =>
                simp only [Bool.false_eq_true, ite_false]
                have hno_l : depQRef (Nat.le_of_lt hm) (d.lhs i) = false := by
                  have := hdepQ_eq i; rw [hdi, ite_eq_right (fun h => hiq (Fin.ext h))] at this
                  exact (Bool.or_eq_false_iff.mp this.symm).1
                have hno_r : depQRef (Nat.le_of_lt hm) (d.rhs i) = false := by
                  have := hdepQ_eq i; rw [hdi, ite_eq_right (fun h => hiq (Fin.ext h))] at this
                  exact (Bool.or_eq_false_iff.mp this.symm).2
                rw [evalDagGate_eq y d i, evalDagGate_eq x0 d i, href_nd _ hno_l, href_nd _ hno_r]
                have hnq := hnonq i hiq; dsimp only at hnq
                cases hj : d.isJoin i <;> simp only [hj, Bool.false_eq_true, ite_true, ite_false] at hnq ⊢ <;> exact hnq.symm
            | true =>
                simp only [ite_true]
                have hgt : q.val < i.val := by have := hdepQ_ge i hdi; have : i.val ≠ q.val := fun h => hiq (Fin.ext h); omega
                have hmtt := (hafter_mtt i hgt).1
                simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmtt
                have hnd_pair := hno_diamond i hdi hiq
                have hor := hdepQ_eq i; rw [hdi, ite_eq_right (fun h => hiq (Fin.ext h))] at hor
                rw [evalDagGate_eq y d i, hmtt.1.1]; simp only [Bool.false_eq_true, ite_false]
                rcases Bool.or_eq_true _ _ |>.mp hor.symm with hl | hr
                · have hnr : depQRef (Nat.le_of_lt hm) (d.rhs i) = false := by
                    cases h : depQRef (Nat.le_of_lt hm) (d.rhs i); rfl; exact absurd ⟨hl, h⟩ hnd_pair
                  rw [href_nd _ hnr, hmtt.2, hφ_top, Mk.meet_top_right]
                  exact href_d _ hl
                · have hnl : depQRef (Nat.le_of_lt hm) (d.lhs i) = false := by
                    cases h : depQRef (Nat.le_of_lt hm) (d.lhs i); rfl; exact absurd ⟨h, hr⟩ hnd_pair
                  rw [href_nd _ hnl, hmtt.1.2, hφ_top, Mk.meet_top_left]
                  exact href_d _ hr
    have ho_res := hind o.val o.isLt
    simp only [hdepQ_o, ite_true] at ho_res
    unfold evalDag; rw [ho]; simp only [evalDagRef]
    rcases ho_res with h1 | h2
    · rw [h1]; intro hc; exact hw_nb ((Mk.invPBool_eq_bot_iff fo w).mp hc)
    · rw [h2]; intro hc; exact hw_nb ((Mk.invPBool_eq_bot_iff true w).mp ((Mk.invPBool_eq_bot_iff fo _).mp hc))
  -- Now inspect the last join `q`! Since `eBDag = 0`, `q` is either an internal join or a cross join!
  have ⟨hau, hav, hne⟩ := hd.pruned.join_atoms q hq_join
  have hru := dag_inRgExt_pin g d (Nat.le_of_lt q.isLt) (d.lhs q)
  have hrv := dag_inRgExt_pin g d (Nat.le_of_lt q.isLt) (d.rhs q)
  have ⟨hln, hrn⟩ := hrnn q
  cases hu0 : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q) with
  | bot | top => rw [hu0] at hau; cases hau
  | neut => exact hln hu0
  | atom o1 s1 =>
      cases hv0 : evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q) with
      | bot | top => rw [hv0] at hav; cases hav
      | neut => exact hrn hv0
      | atom o2 s2 =>
          rw [hu0] at hru hne; rw [hv0] at hrv hne
          by_cases ho12 : o1.val = o2.val
          · -- `q` is the UNIQUE internal join of block `r = ⟨o1.val, hru⟩`: apply `eraseMkMap`!
            let r : Fin g.blocks := ⟨o1.val, hru⟩
            let oi := g.blockOrbit r
            let x' : Word k n := fun v => eraseAtomMap oi (g.rep v)
            have hnm : cellOfWord x' ≠ some g :=
              not_match_of_support_diff g (i := g.repCoord r)
                (Or.inl ⟨by simp [x', g.repCoord_val r, eraseAtomMap, oi, Cell.blockOrbit],
                         by rw [g.repCoord_val r]; intro h; cases h⟩)
            let r' : Fin g.blocks := if r.val = 0 then ⟨1, by omega⟩ else ⟨0, g.hblocks_pos⟩
            have hrne : r' ≠ r := fun h => by
              have := congrArg Fin.val h; dsimp [r'] at this
              by_cases h0 : r.val = 0 <;> simp [h0] at this <;> omega
            have hnd : ¬ g.disjointSupport x' :=
              not_disjoint_of_supp_some g (g.repCoord_inB_false r') (by
                simp only [x', g.repCoord_val r', eraseAtomMap, oi]
                have hne_o : (⟨r'.val, Nat.lt_of_lt_of_le r'.isLt (nonfixed_block_count_le g)⟩ : Fin k) ≠ g.blockOrbit r :=
                  fun h => hrne (Fin.ext (congrArg (fun z : Fin k => z.val) h))
                simp [hne_o])
            have hbot := hd.bot_off x' hnm hnd
            -- Verify `eraseMkMap oi` is a homomorphism on every gate `i ≠ q`.
            have huniq : ∀ i : Fin d.size, i ≠ q → d.isJoin i = true →
                isDIntPair r.val (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
                                 (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) = false := by
              intro i hiq hji
              cases hdi : isDIntPair r.val (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
                                           (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i))
              · rfl
              · exfalso
                have hq_di : isDIntPair r.val (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q))
                                              (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q)) = true := by
                  rw [hu0, hv0]; have hs : s1 ≠ s2 := fun h => hne (by congr 1; exact Fin.ext ho12)
                  simp [isDIntPair, r, ho12, hs]
                have hge2 : 2 ≤ dIntDag g d r := by
                  unfold dIntDag; rw [countP_eq_sumNat]
                  have hle := sumNat_le (fun j : Fin d.size => (if j = i then 1 else 0) + (if j = q then 1 else 0))
                    (fun j => if d.isJoin j && isDIntPair r.val (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j))
                                                                (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) then 1 else 0)
                    (List.finRange d.size)
                    (fun j _ => by
                      by_cases h1 : j = i
                      · subst h1; simp [hiq, hji, hdi]
                      · by_cases h2 : j = q
                        · subst h2; simp [h1, hq_join, hq_di]
                        · simp [h1, h2])
                  rw [sumNat_add, sumNat_ite_eq i 1 _ (List.nodup_finRange _),
                      sumNat_ite_eq q 1 _ (List.nodup_finRange _),
                      ite_eq_left (List.mem_finRange i), ite_eq_left (List.mem_finRange q)] at hle; omega
                have := hd1 r; omega
            -- Evaluate `q` under `eraseMkMap oi` (every gate `< q` is not `q`, so `depQ = false`, hence `eval = eraseMkMap oi`).
            have hnonq : ∀ i : Fin d.size, i ≠ q →
                let u := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i)
                let v := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)
                if d.isJoin i then eraseMkMap oi (Mk.join u v) = Mk.join (eraseMkMap oi u) (eraseMkMap oi v)
                else eraseMkMap oi (Mk.meet u v) = Mk.meet (eraseMkMap oi u) (eraseMkMap oi v) := by
              intro i hiq
              dsimp only [x0]
              have ⟨hln_i, hrn_i⟩ := hrnn i
              rcases pruned_gate_cases hd.pruned i with ⟨hji, _⟩ | ⟨hmtt, _⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
              · simp only [hji, ite_true]
                have ⟨ha1, ha2, hne_i⟩ := hd.pruned.join_atoms i hji
                have hnd_i := huniq i hiq hji; dsimp only [x0] at hnd_i
                generalize evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt i.isLt) (d.lhs i) = u at hln_i ha1 hne_i hnd_i ⊢
                generalize evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt i.isLt) (d.rhs i) = v at hrn_i ha2 hne_i hnd_i ⊢
                cases u with
                | bot | top => cases ha1
                | neut => exact absurd rfl hln_i
                | atom oa sa =>
                    cases v with
                    | bot | top => cases ha2
                    | neut => exact absurd rfl hrn_i
                    | atom ob sb =>
                        rw [Mk.join_ne_atoms (.atom oa sa) (.atom ob sb) trivial trivial hne_i]
                        have hne_er : eraseMkMap oi (.atom oa sa) ≠ eraseMkMap oi (.atom ob sb) := by
                          intro h; simp only [eraseMkMap] at h
                          by_cases h1 : oa = oi <;> by_cases h2 : ob = oi
                          · subst h1; subst h2
                            have hs : sa ≠ sb := fun hs => hne_i (congrArg (Mk.atom oi) hs)
                            simp [isDIntPair, r, oi, Cell.blockOrbit, hs] at hnd_i
                          · simp [h1, h2] at h
                          · simp [h1, h2] at h
                          · simp [h1, h2] at h; exact hne_i (by rw [h.1, h.2])
                        exact (Mk.join_ne_atoms _ _ (eraseMkMap_isCarrierAtom oi (u := .atom oa sa) trivial) (eraseMkMap_isCarrierAtom oi (u := .atom ob sb) trivial) hne_er).symm
              · simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmtt
                simp [hmtt.1.1, hmtt.1.2, hmtt.2, eraseMkMap, Mk.meet_self]
              · simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
                simp only [hmta.1, Bool.false_eq_true, ite_false]
                rcases hmta.2 with ⟨hu, _⟩ | ⟨_, hv⟩
                · simp [hu, eraseMkMap, Mk.meet_top_left]
                · simp [hv, eraseMkMap, Mk.meet_top_right]
              · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
                simp [hmaa.1.1.1, hmaa.2, Mk.meet_self]
            have hlt_q : ∀ (m : Nat) (hm : m < q.val),
                evalDagGate (embed (padNeut p x')) d m (Nat.lt_trans hm q.isLt) =
                eraseMkMap oi (evalDagGate x0 d m (Nat.lt_trans hm q.isLt)) := by
              intro m; induction m using Nat.strongRecOn with
              | ind m ih =>
                  intro hm
                  have hlt_d := Nat.lt_trans hm q.isLt
                  have href : ∀ (ref : DagRef (n + p) m),
                      evalDagRef (embed (padNeut p x')) d (Nat.le_of_lt hlt_d) ref =
                      eraseMkMap oi (evalDagRef x0 d (Nat.le_of_lt hlt_d) ref) := by
                    intro ref; cases ref with
                    | inp v f =>
                        simp only [evalDagRef, x0, embed, padNeut, eraseMkMap_invPBool]
                        congr 1; split; exact (eraseMkMap_embedAtom oi _).symm; rfl
                    | gate j f => simp [evalDagRef, eraseMkMap_invPBool, ih j.val j.isLt (Nat.lt_trans j.isLt hm)]
                  rw [evalDagGate_eq _ d ⟨m, hlt_d⟩, evalDagGate_eq x0 d ⟨m, hlt_d⟩, href, href]
                  have hnq := hnonq ⟨m, hlt_d⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                  dsimp only at hnq
                  cases hj : d.isJoin ⟨m, hlt_d⟩ <;> simp only [hj, Bool.false_eq_true, ite_true, ite_false] at hnq ⊢ <;> exact hnq.symm
            have hq_ev : evalDagGate (embed (padNeut p x')) d q.val q.isLt = .neut := by
              have href : ∀ (ref : DagRef (n + p) q.val),
                  evalDagRef (embed (padNeut p x')) d (Nat.le_of_lt q.isLt) ref =
                  eraseMkMap oi (evalDagRef x0 d (Nat.le_of_lt q.isLt) ref) := by
                intro ref; cases ref with
                | inp v f =>
                    simp only [evalDagRef, x0, embed, padNeut, eraseMkMap_invPBool]
                    congr 1; split; exact (eraseMkMap_embedAtom oi _).symm; rfl
                | gate j f => simp [evalDagRef, eraseMkMap_invPBool, hlt_q j.val j.isLt]
              rw [evalDagGate_eq _ d q, hq_join]; simp only [ite_true, href, hu0, hv0]
              have ho1_eq : o1 = oi := Fin.ext rfl
              have ho2_eq : o2 = oi := Fin.ext ho12.symm
              simp [eraseMkMap, ho1_eq, ho2_eq, Mk.join_self]
            exact hprop (eraseMkMap oi) (eraseMkMap_invPBool oi) rfl (embed (padNeut p x'))
              (fun v => by simp only [x0, embed, padNeut]; split; exact eraseMkMap_embedAtom oi _; rfl)
              hnonq .neut (fun h => by cases h) hq_ev hbot
          · -- `q` is the UNIQUE cross join in bucket `(r1, r2, flip)`: apply `mergeMkMap`!
            let r1 : Fin g.blocks := if o1.val < o2.val then ⟨o1.val, hru⟩ else ⟨o2.val, hrv⟩
            let r2 : Fin g.blocks := if o1.val < o2.val then ⟨o2.val, hrv⟩ else ⟨o1.val, hru⟩
            have hr12_lt : r1.val < r2.val := by
              dsimp [r1, r2]; by_cases h : o1.val < o2.val <;> simp [h] <;> omega
            let oi := g.blockOrbit r1
            let oj := g.blockOrbit r2
            have hne_o : oi ≠ oj := fun h => by have := congrArg Fin.val h; dsimp [oi, oj, Cell.blockOrbit] at this; omega
            have hne_r : r1 ≠ r2 := fun h => by have := congrArg Fin.val h; omega
            let flip := xor s1 s2
            let x' : Word k n := fun v => mergeAtomMap oi oj flip (g.rep v)
            have hxi : x' (g.repCoord r1) = some (oj, xor false flip) := by
              simp [x', g.repCoord_val r1, mergeAtomMap, oi, Cell.blockOrbit]
            have hxj : x' (g.repCoord r2) = some (oj, false) := by
              dsimp only [x']; rw [g.repCoord_val r2]; simp only [mergeAtomMap]
              change (if oj = oi then some (oj, false ^^ flip) else some (oj, false)) = some (oj, false)
              simp [hne_o.symm]
            have hnm := not_match_of_orbit_merge g hne_r (g.repCoord_inBlock r1) (g.repCoord_inBlock r2) hxi hxj
            have hnd := not_disjoint_of_supp_some g (x := x') (g.repCoord_inB_false r2) (by rw [hxj]; intro h; nomatch h)
            have hbot := hd.bot_off x' hnm hnd
            have hq_cr : isDCrossPair r1.val r2.val flip
                (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.lhs q))
                (evalDagRef x0 d (Nat.le_of_lt q.isLt) (d.rhs q)) = true := by
              rw [hu0, hv0]; simp only [isDCrossPair, flip, decide_eq_true_eq, and_true]
              dsimp [r1, r2]; by_cases h : o1.val < o2.val <;> simp [h]
            have hnonq : ∀ i : Fin d.size, i ≠ q →
                let u := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i)
                let v := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)
                if d.isJoin i then mergeMkMap oi oj flip (Mk.join u v) = Mk.join (mergeMkMap oi oj flip u) (mergeMkMap oi oj flip v)
                else mergeMkMap oi oj flip (Mk.meet u v) = Mk.meet (mergeMkMap oi oj flip u) (mergeMkMap oi oj flip v) := by
              intro i hiq
              have hnc : isDCrossPair oi.val oj.val flip
                  (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
                  (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) = false := by
                cases hji : d.isJoin i with
                | true =>
                    cases hci : isDCrossPair r1.val r2.val flip
                        (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
                        (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i))
                    · exact hci
                    · exfalso
                      have hge2 : 2 ≤ crossDag g d r1 r2 flip := by
                        unfold crossDag; rw [countP_eq_sumNat]
                        have hle := sumNat_le (fun j : Fin d.size => (if j = i then 1 else 0) + (if j = q then 1 else 0))
                          (fun j => if d.isJoin j && isDCrossPair r1.val r2.val flip
                            (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j))
                            (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) then 1 else 0)
                          (List.finRange d.size)
                          (fun j _ => by
                            by_cases h1 : j = i
                            · subst h1; simp [hiq, hji, hci]
                            · by_cases h2 : j = q
                              · subst h2; simp [h1, hq_join, hq_cr]
                              · simp [h1, h2])
                        rw [sumNat_add, sumNat_ite_eq i 1 _ (List.nodup_finRange _),
                            sumNat_ite_eq q 1 _ (List.nodup_finRange _),
                            ite_eq_left (List.mem_finRange i), ite_eq_left (List.mem_finRange q)] at hle; omega
                      have := hcr1 r1 r2 hr12_lt flip; omega
                | false =>
                    rcases pruned_gate_cases hd.pruned i with ⟨hc, _⟩ | ⟨hmtt, _⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
                    · rw [hji] at hc; cases hc
                    · simp only [isMttGate, Bool.and_eq_true, decide_eq_true_iff] at hmtt; rw [hmtt.1.2, hmtt.2]; rfl
                    · simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff] at hmta
                      rcases hmta.2 with ⟨hu, _⟩ | ⟨_, hv⟩
                      · rw [hu]; rfl
                      · rw [hv]; cases evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) <;> rfl
                    · simp only [isMaaGate, Bool.and_eq_true, decide_eq_true_iff] at hmaa
                      dsimp only [x0]; rw [hmaa.2]
                      cases evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt i.isLt) (d.rhs i) with
                      | bot | top | neut => rfl
                      | atom oa sa =>
                          have hne_ov : oi.val ≠ oj.val := fun h => hne_o (Fin.ext h)
                          simp only [isDCrossPair, decide_eq_false_iff_not]
                          intro h; rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                          · exact hne_ov (h1.symm.trans h2)
                          · exact hne_ov (h2.symm.trans h1)
              have h := mergeMkMap_eq_of_not_cross hne_o flip _ _ hnc
              cases d.isJoin i <;> simp [h]
            have hlt_q : ∀ (m : Nat) (hm : m < q.val),
                evalDagGate (embed (padNeut p x')) d m (Nat.lt_trans hm q.isLt) =
                mergeMkMap oi oj flip (evalDagGate x0 d m (Nat.lt_trans hm q.isLt)) := by
              intro m; induction m using Nat.strongRecOn with
              | ind m ih =>
                  intro hm
                  have hlt_d := Nat.lt_trans hm q.isLt
                  have href : ∀ (ref : DagRef (n + p) m),
                      evalDagRef (embed (padNeut p x')) d (Nat.le_of_lt hlt_d) ref =
                      mergeMkMap oi oj flip (evalDagRef x0 d (Nat.le_of_lt hlt_d) ref) := by
                    intro ref; cases ref with
                    | inp v f =>
                        simp only [evalDagRef, x0, embed, padNeut, mergeMkMap_invPBool]
                        congr 1; split; exact (mergeMkMap_embedAtom oi oj flip _).symm; rfl
                    | gate j f => simp [evalDagRef, mergeMkMap_invPBool, ih j.val j.isLt (Nat.lt_trans j.isLt hm)]
                  rw [evalDagGate_eq _ d ⟨m, hlt_d⟩, evalDagGate_eq x0 d ⟨m, hlt_d⟩, href, href]
                  have hnq := hnonq ⟨m, hlt_d⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                  dsimp only at hnq
                  cases hj : d.isJoin ⟨m, hlt_d⟩ <;> simp only [hj, Bool.false_eq_true, ite_true, ite_false] at hnq ⊢ <;> exact hnq.symm
            have hq_ev : evalDagGate (embed (padNeut p x')) d q.val q.isLt =
                Mk.atom oj (if o1.val < o2.val then s2 else s1) := by
              have href : ∀ (ref : DagRef (n + p) q.val),
                  evalDagRef (embed (padNeut p x')) d (Nat.le_of_lt q.isLt) ref =
                  mergeMkMap oi oj flip (evalDagRef x0 d (Nat.le_of_lt q.isLt) ref) := by
                intro ref; cases ref with
                | inp v f =>
                    simp only [evalDagRef, x0, embed, padNeut, mergeMkMap_invPBool]
                    congr 1; split; exact (mergeMkMap_embedAtom oi oj flip _).symm; rfl
                | gate j f => simp [evalDagRef, mergeMkMap_invPBool, hlt_q j.val j.isLt]
              rw [evalDagGate_eq _ d q, hq_join]; simp only [ite_true, href, hu0, hv0, mergeMkMap]
              by_cases hlt : o1.val < o2.val
              · simp only [hlt, ite_true]
                have h1 : o1 = oi := Fin.ext (by simp [oi, Cell.blockOrbit, r1, hlt])
                have h2 : o2 = oj := Fin.ext (by simp [oj, Cell.blockOrbit, r2, hlt])
                have hxf : xor s1 flip = s2 := by cases s1 <;> cases s2 <;> rfl
                rw [h1, h2]; simp [hne_o.symm, hxf, Mk.join_self]
              · simp only [hlt, ite_false]
                have h1 : o1 = oj := Fin.ext (by simp [oj, Cell.blockOrbit, r2, hlt])
                have h2 : o2 = oi := Fin.ext (by simp [oi, Cell.blockOrbit, r1, hlt])
                have hxf : xor s2 flip = s1 := by cases s1 <;> cases s2 <;> rfl
                rw [h1, h2]; simp [hne_o.symm, hxf, Mk.join_self]
            exact hprop (mergeMkMap oi oj flip) (mergeMkMap_invPBool oi oj flip) rfl (embed (padNeut p x'))
              (fun v => by simp only [x0, embed, padNeut]; split; exact mergeMkMap_embedAtom oi oj flip _; rfl)
              hnonq _ (fun h => by cases h) hq_ev hbot

/-- **Lemma I6(1)**: Last-join sharpening for `b ≥ 2, h = 0`: `2b^2 + n - b ≤ d.size`. -/
theorem lemma_I6_last_join_h0 {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hb : 2 ≤ g.blocks) (hh : g.hLen = 0) :
    2 * g.blocks * g.blocks + n - g.blocks ≤ d.size := by
  obtain ⟨o, fo, ho⟩ := hd.pruned.out_gate
  have hbase := base_lower_bound_b_ge2 g d hd hb ho
  simp only [hh, ite_true] at hbase
  by_cases he : eBDag g d = 0
  · by_cases hlt : d.size < 2 * g.blocks * g.blocks + n - g.blocks
    · exfalso
      have hF0 : excessTopFanout (embed (padNeut p g.rep)) d o = 0 := by omega
      -- Deduce `dIntDag g d r = 1` for all `r` and `crossDag g d r1 r2 flip = 1` for all `r1 < r2, flip`.
      have hx0 : ∀ v : Fin (n + p), Mk.isCarrierAtom (embed (padNeut p g.rep) v) := fun v => embedAtom_isCarrierAtom _
      have ⟨_, hacc⟩ := lemma_I2_top_gate_accounting hx0 hd.pruned ho
      have hj := pruned_J_decomp g d hd.pruned
      have ha := pruned_A_decomp g d
      have hjpos := pruned_joins_pos hx0 hd.pruned
      have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
      have hmul : g.blocks * (g.blocks - 1) + g.blocks = g.blocks * g.blocks := by
        calc g.blocks * (g.blocks - 1) + g.blocks = g.blocks * (g.blocks - 1) + g.blocks * 1 := by simp
          _ = g.blocks * ((g.blocks - 1) + 1) := (Nat.mul_add _ _ _).symm
          _ = g.blocks * g.blocks := by rw [Nat.sub_add_cancel g.hblocks_pos]
      have h2b : 2 * g.blocks * g.blocks = 2 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
      have hcr_ge := lemma_I5_cross_joins_ge g d hd
      have hblk_sum : g.mLen + g.blocks ≤ sumNat (fun r => aClsDag g d r + 2 * dIntDag g d r) (List.finRange g.blocks) := by
        have h := sumNat_le (fun r => g.blockSize r + 1) (fun r => aClsDag g d r + 2 * dIntDag g d r)
          (List.finRange g.blocks) (fun r _ => (lemma_I3_block_contrib g d hd r (Or.inl hb)).2.1)
        rw [sumNat_add, g.sum_blockSize, sumNat_const, List.length_finRange, Nat.one_mul] at h; exact h
      rw [sumNat_add, sumNat_mul_left] at hblk_sum
      have hblk_eq : sumNat (fun r => aClsDag g d r + 2 * dIntDag g d r) (List.finRange g.blocks) = g.mLen + g.blocks := by
        rw [sumNat_add, sumNat_mul_left]; omega
      have hcr_eq : totalCrossJoins g d = g.blocks * (g.blocks - 1) := by omega
      have hd1 : ∀ r : Fin g.blocks, dIntDag g d r = 1 := by
        intro r
        have hle_r := (lemma_I3_block_contrib g d hd r (Or.inl hb)).2.1
        have hsum_split : (aClsDag g d r + 2 * dIntDag g d r) +
            sumNat (fun r' => if r' = r then 0 else aClsDag g d r' + 2 * dIntDag g d r') (List.finRange g.blocks) =
            sumNat (fun r' => aClsDag g d r' + 2 * dIntDag g d r') (List.finRange g.blocks) := by
          have hr1 := sumNat_ite_pair_eq r (fun r' => aClsDag g d r' + 2 * dIntDag g d r') (List.finRange g.blocks) (List.nodup_finRange _) (List.mem_finRange r)
          rw [← hr1, ← sumNat_add]; apply sumNat_congr; intro r' _; by_cases h : r' = r <;> simp [h]
        have hrest : sumNat (fun r' => if r' = r then 0 else g.blockSize r' + 1) (List.finRange g.blocks) ≤
            sumNat (fun r' => if r' = r then 0 else aClsDag g d r' + 2 * dIntDag g d r') (List.finRange g.blocks) :=
          sumNat_le _ _ _ (fun r' _ => by by_cases h : r' = r; simp [h]; simp [h, (lemma_I3_block_contrib g d hd r' (Or.inl hb)).2.1])
        have hrest_eq : (g.blockSize r + 1) + sumNat (fun r' => if r' = r then 0 else g.blockSize r' + 1) (List.finRange g.blocks) = g.mLen + g.blocks := by
          have hr1 := sumNat_ite_pair_eq r (fun r' => g.blockSize r' + 1) (List.finRange g.blocks) (List.nodup_finRange _) (List.mem_finRange r)
          rw [← hr1, ← sumNat_add]
          rw [sumNat_congr _ (fun r' => g.blockSize r' + 1) _ (fun r' _ => by by_cases h : r' = r <;> simp [h]),
              sumNat_add, g.sum_blockSize, sumNat_const, List.length_finRange, Nat.one_mul]
        exact ((lemma_I3_block_contrib g d hd r (Or.inl hb)).2.2.1 (by omega)).1
      have hcr1 : ∀ r1 r2 : Fin g.blocks, r1.val < r2.val → ∀ flip : Bool, crossDag g d r1 r2 flip = 1 := by
        intro r1 r2 hlt12 flip
        let q0 : Fin g.blocks × Fin g.blocks := (r1, r2)
        have hnd := allPairs_nodup_of_pairwise (List.finRange g.blocks) (finRange_pairwise g.blocks)
        have hmem := mem_allPairs_of_lt (List.finRange g.blocks) (finRange_pairwise g.blocks) (List.mem_finRange r1) (List.mem_finRange r2) hlt12
        have hpos_f := lemma_I5_cross_bucket_ge_one g d hd r1 r2 hlt12 false
        have hpos_t := lemma_I5_cross_bucket_ge_one g d hd r1 r2 hlt12 true
        have hq_split : (crossDag g d r1 r2 false + crossDag g d r1 r2 true) +
            sumNat (fun q => if q = q0 then 0 else crossDag g d q.1 q.2 false + crossDag g d q.1 q.2 true)
              (allPairs (List.finRange g.blocks)) = totalCrossJoins g d := by
          have h1 := sumNat_ite_pair_eq q0 (fun q => crossDag g d q.1 q.2 false + crossDag g d q.1 q.2 true) _ hnd hmem
          rw [← h1, ← sumNat_add]; unfold totalCrossJoins; apply sumNat_congr; intro q _; by_cases h : q = q0 <;> simp [h]
        have hrest : sumNat (fun q => if q = q0 then 0 else 2) (allPairs (List.finRange g.blocks)) ≤
            sumNat (fun q => if q = q0 then 0 else crossDag g d q.1 q.2 false + crossDag g d q.1 q.2 true)
              (allPairs (List.finRange g.blocks)) :=
          sumNat_le _ _ _ (fun q hq => by
            by_cases h : q = q0
            · simp [h]
            · simp only [h, ite_false]
              have hltq := allPairs_lt_of_pairwise _ (finRange_pairwise g.blocks) hq
              have := lemma_I5_cross_bucket_ge_one g d hd q.1 q.2 hltq false
              have := lemma_I5_cross_bucket_ge_one g d hd q.1 q.2 hltq true; omega)
        have hrest_eq : 2 + sumNat (fun q => if q = q0 then 0 else 2) (allPairs (List.finRange g.blocks)) = g.blocks * (g.blocks - 1) := by
          have h1 := sumNat_ite_eq q0 2 (allPairs (List.finRange g.blocks)) hnd; rw [ite_eq_left hmem] at h1
          conv => lhs; lhs; rw [← h1]
          rw [← sumNat_add, sumNat_congr _ (fun _ => 2) _ (fun q _ => by by_cases h : q = q0 <;> simp [h]),
              sumNat_const, allPairs_length, List.length_finRange, choose_two_mul_two]
        cases flip <;> omega
      exact last_join_contradiction g d hd hb he ho hF0 hd1 hcr1
    · omega
  · omega

/-- **Lemma I6(2) core**: For `b = 2, h = 0` with `eBDag g d = 0`, there exists a repeated
    internal-join block (`∃ r, 2 ≤ dIntDag g d r`); the proof takes the block of the first
    internal join in topological order as its witness (reused by Theorem I and Lemma J3). -/
theorem lemma_I6_first_internal_join_b2_h0 {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hb : g.blocks = 2) (heB : eBDag g d = 0) :
    ∃ r : Fin g.blocks, 2 ≤ dIntDag g d r := by
  let x0 := embed (padNeut p g.rep)
  have ⟨hgnn, hrnn⟩ := no_neut_wire_of_eB_zero g d hd.pruned heB
  -- At least one internal join exists (since `dIntDag g d 0 ≥ 1`).
  have hd0_pos : 1 ≤ dIntDag g d ⟨0, g.hblocks_pos⟩ := by
    have ⟨ht1, _, hdt⟩ := (lemma_I3_block_contrib g d hd ⟨0, g.hblocks_pos⟩ (Or.inl (by omega))).1
    omega
  let isAnyInt (i : Fin d.size) : Bool :=
    d.isJoin i && (List.finRange g.blocks).any (fun r =>
      isDIntPair r.val (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
                       (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)))
  have hex_int : ∃ i : Fin d.size, isAnyInt i = true := by
    obtain ⟨i, _, hi⟩ := (countP_pos_iff_exists _ _).mp (by omega : 0 < dIntDag g d ⟨0, g.hblocks_pos⟩)
    simp only [Bool.and_eq_true] at hi
    exact ⟨i, by simp [isAnyInt, hi.1]; exact ⟨⟨0, g.hblocks_pos⟩, hi.2⟩⟩
  -- Find the FIRST internal join `q` in topological order.
  have hmin : ∀ (t : Nat) (ht : t ≤ d.size), (∃ i : Fin d.size, i.val < t ∧ isAnyInt i = true) →
      ∃ q : Fin d.size, q.val < t ∧ isAnyInt q = true ∧ ∀ i : Fin d.size, i.val < q.val → isAnyInt i = false := by
    intro t; induction t with
    | zero => intro _ ⟨i, h, _⟩; exact absurd h (Nat.not_lt_zero _)
    | succ t ih =>
        intro ht hex
        by_cases hprev : (List.finRange d.size).any (fun i => decide (i.val < t) && isAnyInt i) = true
        · obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hprev
          simp only [Bool.and_eq_true, decide_eq_true_iff] at hi
          obtain ⟨q, hqt, hqi, hqmin⟩ := ih (Nat.le_of_lt ht) ⟨i, hi.1, hi.2⟩
          exact ⟨q, Nat.lt_succ_of_lt hqt, hqi, hqmin⟩
        · obtain ⟨i, hilt, hii⟩ := hex
          have heq : i.val = t := by
            by_cases hlt : i.val < t
            · exfalso; exact hprev (List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [hlt, hii]⟩)
            · omega
          refine ⟨i, hilt, hii, fun u hu => ?_⟩
          cases hiu : isAnyInt u with
          | false => rfl
          | true => exfalso; exact hprev (List.any_eq_true.mpr ⟨u, List.mem_finRange u, by simp [show u.val < t by omega, hiu]⟩)
  obtain ⟨q, _, hq_int, hq_first⟩ := hmin d.size (Nat.le_refl _) (by obtain ⟨i, hi⟩ := hex_int; exact ⟨i, i.isLt, hi⟩)
  simp only [isAnyInt, Bool.and_eq_true] at hq_int
  obtain ⟨r0, _, hq_r0⟩ := List.any_eq_true.mp hq_int.2
  refine ⟨r0, ?_⟩
  by_cases hge2 : 2 ≤ dIntDag g d r0
  · exact hge2
  · exfalso
    -- Since `dIntDag g d r0 ≤ 1` and `q` is already an internal `r0`-join, NO gate `i ≠ q` is an internal `r0`-join!
    have hno_other : ∀ i : Fin d.size, i ≠ q → d.isJoin i = true →
        isDIntPair r0.val (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
                          (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) = false := by
      intro i hiq hji
      cases hdi : isDIntPair r0.val (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
                                    (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i))
      · rfl
      · exfalso
        have h2 : 2 ≤ dIntDag g d r0 := by
          unfold dIntDag; rw [countP_eq_sumNat]
          have hle := sumNat_le (fun j : Fin d.size => (if j = i then 1 else 0) + (if j = q then 1 else 0))
            (fun j => if d.isJoin j && isDIntPair r0.val (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j))
                                                         (evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j)) then 1 else 0)
            (List.finRange d.size)
            (fun j _ => by
              by_cases h1 : j = i
              · subst h1; simp [hiq, hji, hdi]
              · by_cases h2 : j = q
                · subst h2; simp [h1, hq_int.1, hq_r0]
                · simp [h1, h2])
          rw [sumNat_add, sumNat_ite_eq i 1 _ (List.nodup_finRange _),
              sumNat_ite_eq q 1 _ (List.nodup_finRange _),
              ite_eq_left (List.mem_finRange i), ite_eq_left (List.mem_finRange q)] at hle; omega
        omega
    -- Erase the OTHER block `r1 ≠ r0` to `e`!
    let r1 : Fin g.blocks := if r0.val = 0 then ⟨1, by omega⟩ else ⟨0, g.hblocks_pos⟩
    have hrne : r1 ≠ r0 := fun h => by
      have := congrArg Fin.val h; dsimp [r1] at this
      by_cases h0 : r0.val = 0 <;> simp [h0] at this <;> omega
    have hr_exhaust : ∀ o : Fin k, o.val < g.blocks → o.val = r0.val ∨ o.val = r1.val := by
      intro o ho; dsimp [r1]; by_cases h0 : r0.val = 0 <;> simp [h0] <;> omega
    let o1 := g.blockOrbit r1
    let x' : Word k n := fun v => eraseAtomMap o1 (g.rep v)
    let xe := embed (padNeut p x')
    have hnm : cellOfWord x' ≠ some g :=
      not_match_of_support_diff g (i := g.repCoord r1)
        (Or.inl ⟨by simp [x', g.repCoord_val r1, eraseAtomMap, o1, Cell.blockOrbit],
                 by rw [g.repCoord_val r1]; intro h; cases h⟩)
    have hnd : ¬ g.disjointSupport x' :=
      not_disjoint_of_supp_some g (g.repCoord_inB_false r0) (by
        simp only [x', g.repCoord_val r0, eraseAtomMap, o1]
        have hne_o : (⟨r0.val, Nat.lt_of_lt_of_le r0.isLt (nonfixed_block_count_le g)⟩ : Fin k) ≠ g.blockOrbit r1 :=
          fun h => hrne (Fin.ext (congrArg (fun z : Fin k => z.val) h).symm)
        simp [hne_o])
    have hbot := hd.bot_off x' hnm hnd
    -- Verify the `↑e` invariant across the entire DAG!
    -- For `m ≤ q.val`: `evalDagGate xe d m = eraseMkMap o1 (evalDagGate x0 d m)` (actually `m < q.val`, and at `q`: `.top`!).
    have hlt_q : ∀ (m : Nat) (hm : m < q.val),
        evalDagGate xe d m (Nat.lt_trans hm q.isLt) = eraseMkMap o1 (evalDagGate x0 d m (Nat.lt_trans hm q.isLt)) := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ih =>
          intro hm
          have hlt_d := Nat.lt_trans hm q.isLt
          let i : Fin d.size := ⟨m, hlt_d⟩
          have href : ∀ (ref : DagRef (n + p) m),
              evalDagRef xe d (Nat.le_of_lt hlt_d) ref = eraseMkMap o1 (evalDagRef x0 d (Nat.le_of_lt hlt_d) ref) := by
            intro ref; cases ref with
            | inp v f =>
                simp only [evalDagRef, x0, xe, embed, padNeut, eraseMkMap_invPBool]
                congr 1; split; exact (eraseMkMap_embedAtom o1 _).symm; rfl
            | gate j f => simp [evalDagRef, eraseMkMap_invPBool, ih j.val j.isLt (Nat.lt_trans j.isLt hm)]
          rw [evalDagGate_eq xe d i, evalDagGate_eq x0 d i, href, href]
          dsimp only [x0]
          have ⟨hln_i, hrn_i⟩ := hrnn i
          rcases pruned_gate_cases hd.pruned i with ⟨hji, _⟩ | ⟨hmtt, _⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
          · simp only [hji, ite_true]
            have hni := hq_first i hm; simp only [isAnyInt, hji, Bool.true_and, List.any_eq_false] at hni; dsimp only [x0] at hni
            have ⟨ha1, ha2, hne_i⟩ := hd.pruned.join_atoms i hji
            generalize hu0 : evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt hlt_d) (d.lhs i) = u at hln_i ha1 hne_i hni ⊢
            generalize hv0 : evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt hlt_d) (d.rhs i) = v at hrn_i ha2 hne_i hni ⊢
            cases u with
            | bot | top => cases ha1
            | neut => exact absurd rfl hln_i
            | atom oa sa =>
                cases v with
                | bot | top => cases ha2
                | neut => exact absurd rfl hrn_i
                | atom ob sb =>
                    rw [Mk.join_ne_atoms (.atom oa sa) (.atom ob sb) trivial trivial hne_i]
                    have hne_er : eraseMkMap o1 (.atom oa sa) ≠ eraseMkMap o1 (.atom ob sb) := by
                      intro h; simp only [eraseMkMap] at h
                      by_cases h1 : oa = o1 <;> by_cases h2 : ob = o1
                      · subst h1; subst h2
                        have hs : sa ≠ sb := fun hs => hne_i (congrArg (Mk.atom o1) hs)
                        have hbad := hni r1 (List.mem_finRange r1)
                        simp [isDIntPair, o1, Cell.blockOrbit, hs] at hbad
                      · simp [h1, h2] at h
                      · simp [h1, h2] at h
                      · simp [h1, h2] at h; exact hne_i (by rw [h.1, h.2])
                    exact Mk.join_ne_atoms _ _ (eraseMkMap_isCarrierAtom o1 (u := .atom oa sa) trivial) (eraseMkMap_isCarrierAtom o1 (u := .atom ob sb) trivial) hne_er
          · simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmtt
            simp [hmtt.1.1, hmtt.1.2, hmtt.2, eraseMkMap, Mk.meet_self]
          · simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
            simp only [hmta.1, Bool.false_eq_true, ite_false]
            rcases hmta.2 with ⟨hu, _⟩ | ⟨_, hv⟩
            · simp [hu, eraseMkMap, Mk.meet_top_left]
            · simp [hv, eraseMkMap, Mk.meet_top_right]
          · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
            simp [hmaa.1.1.1, hmaa.2, Mk.meet_self]
    -- Full-DAG invariant:
    -- (a) `v0 = .top → Mk.inUp .neut ve = true`
    -- (b) `v0 = .atom o s` with `o = o1 → ve = .neut`
    -- (c) `v0 = .atom o s` with `o ≠ o1 → ve = v0 ∨ ve = .bot`
    have hind : ∀ (m : Nat) (hm : m < d.size),
        let v0 := evalDagGate x0 d m hm
        let ve := evalDagGate xe d m hm
        (v0 = .top → Mk.inUp .neut ve = true) ∧
        (∀ o s, v0 = .atom o s → if o = o1 then ve = .neut else ve = .atom o s ∨ ve = .bot) := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ih =>
          intro hm
          let i : Fin d.size := ⟨m, hm⟩
          have href : ∀ (ref : DagRef (n + p) m),
              let v0 := evalDagRef x0 d (Nat.le_of_lt hm) ref
              let ve := evalDagRef xe d (Nat.le_of_lt hm) ref
              (v0 = .top → Mk.inUp .neut ve = true) ∧
              (∀ o s, v0 = .atom o s → if o = o1 then ve = .neut else ve = .atom o s ∨ ve = .bot) := by
            intro ref; cases ref with
            | inp v f =>
                simp only [evalDagRef, x0, xe, embed, padNeut]
                constructor
                · intro ht; exfalso
                  have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (embedAtom_isCarrierAtom (padNeut p g.rep v))
                  simp only [padNeut] at ha; rw [ht] at ha; cases ha
                · intro o s hat
                  by_cases hv : v.val < n
                  · simp only [hv, dite_true, x'] at hat ⊢
                    cases hrv : g.rep ⟨v.val, hv⟩ with
                    | none => rw [hrv, embedAtom, Mk.invPBool_neut] at hat; cases hat
                    | some ob =>
                        rw [hrv, embedAtom, Mk.invPBool_atom] at hat
                        injection hat with ho hs; subst ho; subst hs
                        by_cases he : ob.1 = o1
                        · simp [he, eraseAtomMap, embedAtom, Mk.invPBool_neut]
                        · simp [he, eraseAtomMap, embedAtom, Mk.invPBool_atom]
                  · simp only [hv, dite_false, embedAtom, Mk.invPBool_neut] at hat; cases hat
            | gate j f =>
                have ⟨h1, h2⟩ := ih j.val j.isLt (Nat.lt_trans j.isLt hm)
                simp only [evalDagRef]
                constructor
                · intro ht; rw [Mk.inUp_neut_invPBool]; exact h1 ((Mk.invPBool_eq_top_iff f _).mp ht)
                · intro o s hat
                  cases hjv : evalDagGate x0 d j.val (Nat.lt_trans j.isLt hm) with
                  | bot | top | neut => rw [hjv] at hat; cases f <;> cases hat
                  | atom o' sb =>
                      rw [hjv, Mk.invPBool_atom] at hat; injection hat with ho hs; subst ho; subst hs
                      have h := h2 o' sb hjv
                      by_cases he : o' = o1
                      · simp only [he, ite_true] at h ⊢; rw [h, Mk.invPBool_neut]
                      · simp only [he, ite_false] at h ⊢
                        rcases h with h' | h'
                        · left; rw [h', Mk.invPBool_atom]
                        · right; rw [h', Mk.invPBool_bot]
          have hrl := href (d.lhs i); have hrr := href (d.rhs i)
          have hmeet_up_e : ∀ w : Mk k, Mk.inUp .neut w = true → Mk.meet w .neut = .neut := by
            intro w hw; simp only [Mk.inUp, Bool.or_eq_true, decide_eq_true_iff] at hw
            rcases hw with rfl | rfl; exact Mk.meet_self .neut; exact Mk.meet_top_left .neut
          have hmeet_up_a : ∀ (w a : Mk k), Mk.inUp .neut w = true → (a = .bot ∨ Mk.isCarrierAtom a) →
              Mk.meet w a = a ∨ Mk.meet w a = .bot := by
            intro w a hw ha; simp only [Mk.inUp, Bool.or_eq_true, decide_eq_true_iff] at hw
            rcases hw with rfl | rfl
            · rcases ha with rfl | hca
              · right; exact Mk.meet_bot_right .neut
              · by_cases h : a = .neut
                · left; rw [h, Mk.meet_self]
                · right; exact Mk.meet_ne_atoms .neut a trivial hca (Ne.symm h)
            · left; exact Mk.meet_top_left a
          rcases pruned_gate_cases hd.pruned i with ⟨hji, ht⟩ | ⟨hmtt, ht⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
          · -- Join gate!
            rw [ht]; refine ⟨fun _ => ?_, fun _ _ h => by cases h⟩
            by_cases hiq : i = q
            · subst hiq
              -- At `q`, both inputs are `< q`, so `hlt_q` gives exact `eraseMkMap o1`, and `q` is an `r0`-join!
              have hrefq : ∀ (ref : DagRef (n + p) i.val),
                  evalDagRef xe d (Nat.le_of_lt i.isLt) ref = eraseMkMap o1 (evalDagRef x0 d (Nat.le_of_lt i.isLt) ref) := by
                intro ref; cases ref with
                | inp v f =>
                    simp only [evalDagRef, x0, xe, embed, padNeut, eraseMkMap_invPBool]
                    congr 1; split; exact (eraseMkMap_embedAtom o1 _).symm; rfl
                | gate j f => simp [evalDagRef, eraseMkMap_invPBool, hlt_q j.val j.isLt]
              rw [evalDagGate_eq xe d i, hji]; simp only [ite_true, hrefq]
              have ⟨ha1, ha2, hne_q⟩ := hd.pruned.join_atoms i hji
              cases hu : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) with
              | bot | top | neut => rw [hu] at hq_r0; cases hq_r0
              | atom oa sa =>
                  cases hv : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) with
                  | bot | top | neut => rw [hu, hv] at hq_r0; cases hq_r0
                  | atom ob sb =>
                      rw [hu, hv] at hq_r0; simp only [isDIntPair, decide_eq_true_eq] at hq_r0
                      have hne1 : oa ≠ o1 := fun h => hrne (Fin.ext (by rw [← hq_r0.1]; exact congrArg Fin.val h.symm))
                      have hne2 : ob ≠ o1 := fun h => hrne (Fin.ext (by rw [← hq_r0.2.1]; exact congrArg Fin.val h.symm))
                      simp only [eraseMkMap, hne1, hne2, ite_false]
                      rw [Mk.join_ne_atoms (.atom oa sa) (.atom ob sb) trivial trivial (fun h => hq_r0.2.2 (by injection h))]; rfl
            · -- Join gate `i ≠ q`: since `eBDag = 0` and `i` is NOT an internal `r0`-join, at least ONE arm has orbit `o1` (evaluates to `.neut` at `xe`)!
              have ⟨hln_i, hrn_i⟩ := hrnn i
              have ⟨ha1, ha2, hne_i⟩ := hd.pruned.join_atoms i hji
              have hrg1 := dag_inRgExt_pin g d (Nat.le_of_lt hm) (d.lhs i)
              have hrg2 := dag_inRgExt_pin g d (Nat.le_of_lt hm) (d.rhs i)
              have hno_r0 := hno_other i hiq hji
              rw [evalDagGate_eq xe d i, hji]; simp only [ite_true]
              cases hu : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs i) with
              | bot | top => rw [hu] at ha1; cases ha1
              | neut => exact absurd hu hln_i
              | atom oa sa =>
                  cases hv : evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs i) with
                  | bot | top => rw [hv] at ha2; cases ha2
                  | neut => exact absurd hv hrn_i
                  | atom ob sb =>
                      rw [hu] at hrg1; rw [hv] at hrg2
                      by_cases h1 : oa = o1
                      · have he1 : evalDagRef xe d (Nat.le_of_lt hm) (d.lhs i) = .neut := by
                          have := hrl.2 oa sa hu; simp [h1] at this; exact this
                        exact Mk.inUp_join_of_left .neut _ _ trivial (by simp [he1, Mk.inUp])
                      · by_cases h2 : ob = o1
                        · have he2 : evalDagRef xe d (Nat.le_of_lt hm) (d.rhs i) = .neut := by
                            have := hrr.2 ob sb hv; simp [h2] at this; exact this
                          exact Mk.inUp_join_of_right .neut _ _ trivial (by simp [he2, Mk.inUp])
                        · exfalso
                          have hoa : oa.val = r0.val := by
                            rcases hr_exhaust oa hrg1 with h | h; exact h; exact absurd (Fin.ext h) h1
                          have hob : ob.val = r0.val := by
                            rcases hr_exhaust ob hrg2 with h | h; exact h; exact absurd (Fin.ext h) h2
                          have hs : sa ≠ sb := fun h => by
                            rw [hu, hv] at hne_i; exact hne_i (by congr 1; exact Fin.ext (hoa.trans hob.symm))
                          rw [hu, hv] at hno_r0; simp [isDIntPair, hoa, hob, hs] at hno_r0
          · -- `M_tt`
            rw [ht]; refine ⟨fun _ => ?_, fun _ _ h => by cases h⟩
            simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmtt
            rw [evalDagGate_eq xe d i, hmtt.1.1]; simp only [Bool.false_eq_true, ite_false]
            rw [Mk.inUp_meet .neut _ _ trivial, hrl.1 hmtt.1.2, hrr.1 hmtt.2]; rfl
          · -- `M_ta`
            simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
            rw [evalDagGate_eq x0 d i, evalDagGate_eq xe d i, hmta.1]; simp only [Bool.false_eq_true, ite_false]
            rcases hmta.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · rw [hu, Mk.meet_top_left]
              refine ⟨(fun ht => by have := (Mk.isCarrierAtom_iff_bool _).mpr hv; rw [ht] at this; cases this),
                fun o s hat => ?_⟩
              have h := hrr.2 o s hat
              by_cases ho : o = o1
              · simp only [ho, ite_true] at h ⊢; rw [h]; exact hmeet_up_e _ (hrl.1 hu)
              · simp only [ho, ite_false] at h ⊢
                rcases h with h1 | h1
                · rw [h1]; exact hmeet_up_a _ _ (hrl.1 hu) (Or.inr trivial)
                · right; rw [h1, Mk.meet_bot_right]
            · rw [hv, Mk.meet_top_right]
              refine ⟨(fun ht => by have := (Mk.isCarrierAtom_iff_bool _).mpr hu; rw [ht] at this; cases this),
                fun o s hat => ?_⟩
              have h := hrl.2 o s hat
              by_cases ho : o = o1
              · simp only [ho, ite_true] at h ⊢; rw [h, Mk.meet_comm]; exact hmeet_up_e _ (hrr.1 hv)
              · simp only [ho, ite_false] at h ⊢
                rcases h with h1 | h1
                · rw [h1, Mk.meet_comm]; exact hmeet_up_a _ _ (hrr.1 hv) (Or.inr trivial)
                · right; rw [h1, Mk.meet_bot_left]
          · -- `M_aa`
            simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
            have ⟨⟨⟨hnj, _⟩, hav⟩, huv_eq⟩ := hmaa
            rw [evalDagGate_eq x0 d i, evalDagGate_eq xe d i, hnj]; simp only [Bool.false_eq_true, ite_false]
            rw [huv_eq, Mk.meet_self]
            refine ⟨(fun ht => by have := (Mk.isCarrierAtom_iff_bool _).mpr hav; rw [ht] at this; cases this),
              fun o s hat => ?_⟩
            have h1 := hrl.2 o s (huv_eq.trans hat); have h2 := hrr.2 o s hat
            by_cases ho : o = o1
            · simp only [ho, ite_true] at h1 h2 ⊢; rw [h1, h2, Mk.meet_self]
            · simp only [ho, ite_false] at h1 h2 ⊢
              rcases h1 with e1 | b1 <;> rcases h2 with e2 | b2
              · left; rw [e1, e2, Mk.meet_self]
              · right; rw [b2, Mk.meet_bot_right]
              · right; rw [b1, Mk.meet_bot_left]
              · right; rw [b1, Mk.meet_bot_left]
    obtain ⟨o, fo, hoo⟩ := hd.pruned.out_gate
    have ho0 : evalDagGate x0 d o.val o.isLt = .top := by
      have ht := hd.pruned.eval_top; unfold evalDag at ht; rw [hoo] at ht
      exact (Mk.invPBool_eq_top_iff fo _).mp ht
    have hup := (hind o.val o.isLt).1 ho0
    have hbot_o : evalDagGate xe d o.val o.isLt = .bot := by
      unfold evalDag at hbot; rw [hoo] at hbot; exact (Mk.invPBool_eq_bot_iff fo _).mp hbot
    rw [hbot_o] at hup; simp [Mk.inUp] at hup

/-- **Lemma I6(2)**: For `b = 2, h = 0`, `n + 7 ≤ d.size` (works for all `p : Nat`). -/
theorem lemma_I6_b2_h0_lower {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hb : g.blocks = 2) (hh : g.hLen = 0) :
    n + 7 ≤ d.size := by
  obtain ⟨o, fo, ho⟩ := hd.pruned.out_gate
  by_cases he : eBDag g d = 0
  · obtain ⟨r0, hr0⟩ := lemma_I6_first_internal_join_b2_h0 g d hd hb he
    have hx0 : ∀ v : Fin (n + p), Mk.isCarrierAtom (embed (padNeut p g.rep) v) := fun v => embedAtom_isCarrierAtom _
    have ⟨_, hacc⟩ := lemma_I2_top_gate_accounting hx0 hd.pruned ho
    have hj := pruned_J_decomp g d hd.pruned
    have ha := pruned_A_decomp g d
    have hcr := lemma_I5_cross_joins_ge g d hd
    have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
    have hjpos := pruned_joins_pos hx0 hd.pruned
    -- Sum of block contributions is at least `m + b + 2 = m + 4` since block `r0` gets `+3`!
    have hblk : g.mLen + g.blocks + 2 ≤ sumNat (aClsDag g d) (List.finRange g.blocks) +
        2 * sumNat (dIntDag g d) (List.finRange g.blocks) := by
      rw [← sumNat_mul_left, ← sumNat_add]
      have hle := sumNat_le
        (fun r : Fin g.blocks => g.blockSize r + 1 + (if r = r0 then 2 else 0))
        (fun r => aClsDag g d r + 2 * dIntDag g d r) (List.finRange g.blocks)
        (fun r _ => by
          by_cases hr : r = r0
          · subst hr; simp only [ite_true]; exact (lemma_I3_block_contrib g d hd r (Or.inl (by omega))).2.2.2 hr0
          · simp only [hr, ite_false, Nat.add_zero]; exact (lemma_I3_block_contrib g d hd r (Or.inl (by omega))).2.1)
      rw [sumNat_add, sumNat_add, g.sum_blockSize, sumNat_const, List.length_finRange, Nat.one_mul,
          sumNat_ite_eq r0 2 _ (List.nodup_finRange _), ite_eq_left (List.mem_finRange r0)] at hle
      exact hle
    rw [hb] at hcr; omega
  · have hbase := base_lower_bound_b_ge2 g d hd (by omega) ho
    simp only [hh, ite_true, hb] at hbase; omega

/-- **Lemma I6(3)**: All three `b = 1` lower bounds (works for all `p : Nat`). -/
theorem lemma_I6_b1_lower {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (hb : g.blocks = 1) :
    (g.hLen = 0 → n ≤ d.size) ∧
    (1 ≤ g.hLen → g.blockSize ⟨0, g.hblocks_pos⟩ = 1 → n + 1 ≤ d.size) ∧
    (1 ≤ g.hLen → 2 ≤ g.blockSize ⟨0, g.hblocks_pos⟩ → n + 2 ≤ d.size) := by
  let x0 := embed (padNeut p g.rep)
  have hx0 : ∀ v : Fin (n + p), Mk.isCarrierAtom (x0 v) := fun v => embedAtom_isCarrierAtom _
  obtain ⟨o, fo, ho⟩ := hd.pruned.out_gate
  have ⟨hslot, hacc⟩ := lemma_I2_top_gate_accounting hx0 hd.pruned ho
  dsimp only [x0] at hslot hacc
  have hj := pruned_J_decomp g d hd.pruned
  have ha := pruned_A_decomp g d
  have hjpos := pruned_joins_pos hx0 hd.pruned
  have hmn := g.hLen_add_mLen
  have hrm := g.b1_mLen_eq_blockSize hb
  let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  change g.mLen = g.blockSize r0 at hrm
  have hsum_a : sumNat (aClsDag g d) (List.finRange g.blocks) = aClsDag g d r0 := by
    have h1 : List.finRange g.blocks = [r0] := by
      cases g with | mk _ b hp _ => dsimp only [r0] at hb ⊢; subst hb; rfl
    rw [h1]; simp [sumNat]
  have hsum_d : sumNat (dIntDag g d) (List.finRange g.blocks) = dIntDag g d r0 := by
    have h1 : List.finRange g.blocks = [r0] := by
      cases g with | mk _ b hp _ => dsimp only [r0] at hb ⊢; subst hb; rfl
    rw [h1]; simp [sumNat]
  refine ⟨?_, ?_, ?_⟩
  · intro hh
    by_cases hc1 : g.blockSize r0 = 1
    · omega
    · have hc2 : 2 ≤ g.blockSize r0 := by have := g.blockSize_pos r0; omega
      have hblk := (lemma_I3_block_contrib g d hd r0 (Or.inr hc2)).2.1
      omega
  · intro hh hc1
    change g.blockSize r0 = 1 at hc1
    have ⟨hneut, hneut_eq⟩ := lemma_I4_neutral_contrib g d hd hh
    by_cases hlt : d.size < n + 1
    · exfalso
      -- Equality `d.size = n = h + 1` forces `F_top = 0`, `a_B = h`, `E = 1`, `d_0 = 0`, `totalCross = 0`, `J = 1`!
      have hcr0 : totalCrossJoins g d = 0 := by
        unfold totalCrossJoins
        have h1 : allPairs (List.finRange g.blocks) = [] := by
          cases g with | mk _ b hp _ => dsimp only at hb ⊢; subst hb; rfl
        rw [h1]; rfl
      have hF0 : excessTopFanout (embed (padNeut p g.rep)) d o = 0 := by clear hneut_eq; omega
      have hE1 : eBDag g d = 1 := (hneut_eq (by clear hneut_eq; omega)).2.1
      clear hneut_eq
      have hJ1 : countJoins d = 1 := by omega
      -- From `hslot` and `hF0`: `2 * M_tt + M_ta + 1 = 1 + M_tt + 0`, so `M_tt = 0` and `M_ta = 0`!
      have hmtt0 : countMtt (embed (padNeut p g.rep)) d = 0 := by omega
      have hmta0 : countMta (embed (padNeut p g.rep)) d = 0 := by omega
      -- Since `o` has target `.top` and `M_tt = 0`, `o` MUST be a join gate!
      have ho_join : d.isJoin o = true := by
        rcases pruned_gate_cases hd.pruned o with ⟨hjo, _⟩ | ⟨hmtt, _⟩ | ⟨_, ha_o⟩ | ⟨_, ha_o⟩
        · exact hjo
        · exfalso; have : 0 < countMtt (embed (padNeut p g.rep)) d := (countP_pos_iff_exists _ _).mpr ⟨o, List.mem_finRange o, hmtt⟩; omega
        · exfalso; have ht : evalDagGate x0 d o.val o.isLt = .top := by
            have h1 := hd.pruned.eval_top; unfold evalDag at h1; rw [ho] at h1; exact (Mk.invPBool_eq_top_iff fo _).mp h1
          rw [ht] at ha_o; cases ha_o
        · exfalso; have ht : evalDagGate x0 d o.val o.isLt = .top := by
            have h1 := hd.pruned.eval_top; unfold evalDag at h1; rw [ho] at h1; exact (Mk.invPBool_eq_top_iff fo _).mp h1
          rw [ht] at ha_o; cases ha_o
      -- Moreover `o` is the UNIQUE join gate, so it is the neutral join (`isEBPair = true`), and EVERY gate `< o` is `M_aa`!
      have hno_top_lt : ∀ i : Fin d.size, i ≠ o → evalDagGate x0 d i.val i.isLt ≠ .top := by
        intro i hio ht
        rcases pruned_gate_cases hd.pruned i with ⟨hji, _⟩ | ⟨hmtt, _⟩ | ⟨_, ha_i⟩ | ⟨_, ha_i⟩
        · have hge2 : 2 ≤ countJoins d := by
            unfold countJoins; rw [countP_eq_sumNat]
            have hle := sumNat_le (fun j : Fin d.size => (if j = i then 1 else 0) + (if j = o then 1 else 0))
              (fun j => if d.isJoin j then 1 else 0) (List.finRange d.size)
              (fun j _ => by
                by_cases h1 : j = i
                · subst h1; simp [hio, hji]
                · by_cases h2 : j = o
                  · subst h2; simp [h1, ho_join]
                  · simp [h1, h2])
            rw [sumNat_add, sumNat_ite_eq_of_mem i 1 _ (List.nodup_finRange _) (List.mem_finRange i),
                sumNat_ite_eq_of_mem o 1 _ (List.nodup_finRange _) (List.mem_finRange o)] at hle; omega
          omega
        · have : 0 < countMtt (embed (padNeut p g.rep)) d := (countP_pos_iff_exists _ _).mpr ⟨i, List.mem_finRange i, hmtt⟩; omega
        · rw [ht] at ha_i; cases ha_i
        · rw [ht] at ha_i; cases ha_i
      -- Also `aClsDag g d r0 = 0`, so NO gate targets `{a_0, P a_0}`!
      have ha0 : aClsDag g d r0 = 0 := by omega
      have hno_a0_gate : ∀ i : Fin d.size, ∀ s : Bool, evalDagGate x0 d i.val i.isLt ≠ .atom (g.blockOrbit r0) s := by
        intro i s hi_ev
        rcases pruned_gate_cases hd.pruned i with ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
        · rw [ht] at hi_ev; cases hi_ev
        · rw [ht] at hi_ev; cases hi_ev
        · have : 0 < countMta (embed (padNeut p g.rep)) d := (countP_pos_iff_exists _ _).mpr ⟨i, List.mem_finRange i, hmta⟩; omega
        · cases s with
          | false =>
              have : 0 < aClsPosDag g d r0 := (countP_pos_iff_exists _ _).mpr ⟨i, List.mem_finRange i, by dsimp only [x0] at hi_ev; simp [hmaa, hi_ev]⟩
              unfold aClsDag at ha0; omega
          | true =>
              have : 0 < aClsNegDag g d r0 := (countP_pos_iff_exists _ _).mpr ⟨i, List.mem_finRange i, by dsimp only [x0] at hi_ev; simp [hmaa, hi_ev]⟩
              unfold aClsDag at ha0; omega
      -- Now evaluate at `x'` with `x' j0 = g.rep j0` and `x' v = some (g.blockOrbit r0, false)` on `v ∈ B`!
      obtain ⟨v0, hv0⟩ := g.exists_neutral_of_hLen_pos hh
      let x' : Word k n := fun v => if g.inB v then some (g.blockOrbit r0, false) else g.rep v
      have hnm : cellOfWord x' ≠ some g :=
        not_match_of_support_diff g (i := v0) (Or.inr ⟨by simp [x', hv0], g.embed_inB_true hv0⟩)
      have hnd : ¬ g.disjointSupport x' :=
        not_disjoint_of_supp_some g g.hj0 (by simp only [x', g.hj0, Bool.false_eq_true, ite_false]; rw [Cell.j0, g.repCoord_val]; intro h; nomatch h)
      have hbot := hd.bot_off x' hnm hnd
      -- Since `o` is a neutral join, ONE of `d.lhs o, d.rhs o` evaluates at `x0` to `.atom (g.blockOrbit r0) s`.
      -- Because NO gate evaluates to `.atom (g.blockOrbit r0) s`, that arm MUST be an input `.inp v f` with `g.inB v = false`!
      -- Hence that arm evaluates at `x'` to `.atom (g.blockOrbit r0) s ≠ .bot`, so `evalDagGate xf d o ≠ .bot`, contradiction!
      have hnon_bot_arm : ∀ (ref : DagRef (n + p) o.val) (s : Bool),
          evalDagRef x0 d (Nat.le_of_lt o.isLt) ref = .atom (g.blockOrbit r0) s →
          evalDagRef (embed (padNeut p x')) d (Nat.le_of_lt o.isLt) ref ≠ .bot := by
        intro ref s href; cases ref with
        | inp v f =>
            simp only [evalDagRef, x0, embed, padNeut] at href ⊢
            by_cases hv : v.val < n
            · simp only [hv, dite_true] at href ⊢
              have hnb : g.inB ⟨v.val, hv⟩ = false := by
                cases hb' : g.inB ⟨v.val, hv⟩; rfl
                rw [g.embed_inB_true hb', embedAtom, Mk.invPBool_neut] at href; cases href
              simp only [x', hnb, Bool.false_eq_true, ite_false]
              rw [href]; intro hc; cases hc
            · simp only [hv, dite_false, embedAtom, Mk.invPBool_neut] at href; cases href
        | gate j f =>
            exfalso; simp only [evalDagRef] at href
            cases hjv : evalDagGate x0 d j.val (Nat.lt_trans j.isLt o.isLt) with
            | bot | top | neut => rw [hjv] at href; cases f <;> cases href
            | atom o' sb =>
                rw [hjv, Mk.invPBool_atom] at href; injection href with he _; subst he
                exact hno_a0_gate ⟨j.val, Nat.lt_trans j.isLt o.isLt⟩ sb hjv
      have ho_eb : isEBPair (evalDagRef x0 d (Nat.le_of_lt o.isLt) (d.lhs o))
                            (evalDagRef x0 d (Nat.le_of_lt o.isLt) (d.rhs o)) = true := by
        obtain ⟨q, _, hq⟩ := (countP_pos_iff_exists _ _).mp (by omega : 0 < eBDag g d)
        simp only [Bool.and_eq_true] at hq
        have hqo : q = o := by
          by_cases h : q = o; exact h
          exfalso
          have htop_q : evalDagGate x0 d q.val q.isLt = .top := by
            have ⟨ha1, ha2, hne⟩ := hd.pruned.join_atoms q hq.1
            rw [evalDagGate_eq x0 d q, hq.1]; simp only [ite_true]; exact Mk.join_ne_atoms _ _ ha1 ha2 hne
          exact hno_top_lt q h htop_q
        subst hqo; exact hq.2
      have hbot_o : evalDagGate (embed (padNeut p x')) d o.val o.isLt = .bot := by
        unfold evalDag at hbot; rw [ho] at hbot; exact (Mk.invPBool_eq_bot_iff fo _).mp hbot
      rw [evalDagGate_eq _ d o, ho_join] at hbot_o; simp only [ite_true] at hbot_o
      have ⟨hbl, hbr⟩ := (Mk.join_eq_bot_iff _ _).mp hbot_o
      have hrg_l := dag_inRgExt_pin g d (Nat.le_of_lt o.isLt) (d.lhs o)
      have hrg_r := dag_inRgExt_pin g d (Nat.le_of_lt o.isLt) (d.rhs o)
      cases hl0 : evalDagRef x0 d (Nat.le_of_lt o.isLt) (d.lhs o) with
      | bot | top => rw [hl0] at ho_eb; cases ho_eb
      | neut =>
          cases hr0' : evalDagRef x0 d (Nat.le_of_lt o.isLt) (d.rhs o) with
          | bot | top | neut => rw [hl0, hr0'] at ho_eb; cases ho_eb
          | atom o' s =>
              rw [hr0'] at hrg_r; dsimp only [InRgExt] at hrg_r
              have ho_eq : o' = g.blockOrbit r0 := Fin.ext (by dsimp [Cell.blockOrbit, r0]; omega)
              rw [ho_eq] at hr0'
              exact hnon_bot_arm (d.rhs o) s hr0' hbr
      | atom o' s =>
          rw [hl0] at hrg_l; dsimp only [InRgExt] at hrg_l
          have ho_eq : o' = g.blockOrbit r0 := Fin.ext (by dsimp [Cell.blockOrbit, r0]; omega)
          rw [ho_eq] at hl0
          exact hnon_bot_arm (d.lhs o) s hl0 hbl
    · omega
  · intro hh hc2
    change 2 ≤ g.blockSize r0 at hc2
    have hblk := (lemma_I3_block_contrib g d hd r0 (Or.inr hc2)).2.1
    have hneut := (lemma_I4_neutral_contrib g d hd hh).1
    omega

/-! ### 6. Exact unrestricted DAG size formula and complete Theorem I lower bound -/

/-- Exact minimum unrestricted binary-gate DAG size `S_DAG(k, g)` (Theorem I). -/
def exactUnrestrictedDagSize {k n : Nat} (g : Cell k n) : Nat :=
  if g.blocks = 1 then
    if g.hLen = 0 then n
    else if g.blockSize ⟨0, g.hblocks_pos⟩ = 1 then n + 1
    else n + 2
  else if g.blocks = 2 then n + 7
  else if g.hLen = 0 then 2 * g.blocks * g.blocks + n - g.blocks
  else 2 * g.blocks * g.blocks + n - g.blocks + 1

/-- **Theorem I (Pruned Core Lower Bound, all `p : Nat`)**:
    Every target-pruned guard `d' : Dag (n + p)` satisfies `exactUnrestrictedDagSize g ≤ d'.size`. -/
theorem theorem_I_lower_pruned {k n p : Nat} (g : Cell k n) (d' : Dag (n + p))
    (hpr : IsPrunedGuardPin g d') :
    exactUnrestrictedDagSize g ≤ d'.size := by
  unfold exactUnrestrictedDagSize
  by_cases hb1 : g.blocks = 1
  · simp only [hb1, ite_true]
    have ⟨h1, h2, h3⟩ := lemma_I6_b1_lower g d' hpr hb1
    by_cases hh : g.hLen = 0
    · simp only [hh, ite_true]; exact h1 hh
    · simp only [hh, ite_false]
      by_cases hc1 : g.blockSize ⟨0, g.hblocks_pos⟩ = 1
      · simp only [hc1, ite_true]; exact h2 (by omega) hc1
      · simp only [hc1, ite_false]
        have hc2 : 2 ≤ g.blockSize ⟨0, g.hblocks_pos⟩ := by have := g.blockSize_pos ⟨0, g.hblocks_pos⟩; omega
        exact h3 (by omega) hc2
  · simp only [hb1, ite_false]
    have hb2 : 2 ≤ g.blocks := by have := g.hblocks_pos; omega
    by_cases hb2eq : g.blocks = 2
    · simp only [hb2eq, ite_true]
      by_cases hh : g.hLen = 0
      · exact lemma_I6_b2_h0_lower g d' hpr hb2eq hh
      · obtain ⟨o, fo, ho⟩ := hpr.pruned.out_gate
        have hbase := base_lower_bound_b_ge2 g d' hpr hb2 ho
        simp only [hh, ite_false, hb2eq] at hbase; omega
    · simp only [hb2eq, ite_false]
      by_cases hh : g.hLen = 0
      · simp only [hh, ite_true]; exact lemma_I6_last_join_h0 g d' hpr hb2 hh
      · simp only [hh, ite_false]
        obtain ⟨o, fo, ho⟩ := hpr.pruned.out_gate
        have hbase := base_lower_bound_b_ge2 g d' hpr hb2 ho
        simp only [hh, ite_false] at hbase; omega

/-- **Theorem I (Complete Lower Bound, all `p : Nat` pinned-`e` wires)**:
    Every exact-guard DAG (even with `p` constant-`e` wires) has size `≥ exactUnrestrictedDagSize g`. -/
theorem theorem_I_lower_pin {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsExactGuardDagPin g p d) :
    exactUnrestrictedDagSize g ≤ d.size := by
  obtain ⟨d', hsz, _, hpr⟩ := prune_exact_guard_pin g d hd
  exact Nat.le_trans (theorem_I_lower_pruned g d' hpr) hsz

/-- **Theorem I (Complete Lower Bound for constant-free DAGs)**. -/
theorem theorem_I_lower {k n : Nat} (g : Cell k n) (d : Dag n)
    (hd : IsExactGuardDag g d) :
    exactUnrestrictedDagSize g ≤ d.size :=
  theorem_I_lower_pin (p := 0) g d ((isExactGuardDagPin_zero_iff g d).mpr hd)

end OddFlatCircuitComplexity
