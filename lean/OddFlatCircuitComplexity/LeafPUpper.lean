/-
  OddFlatCircuitComplexity.LeafPUpper — All explicit `IsLeafP` `compileDag`
  upper-bound constructions for Theorem J, Negative Result N1, and complete
  Theorem J assemblies:
    1. `b = 1` (all 3 exact regimes: `2n - 1`, `n + 2`, `n + c_0 + 3`),
    2. Construction J1: exact `b = 2, h = 0` split circuit (`13` / `2m + 8`),
    3. Construction J2: frontier `b = 2, h ≥ 1` neutral-amplifier circuit
       (`2m + h + 8 = D_0 + 3`) + Negative Result N1 (`2/2` cross buckets of size 1),
    4. Construction J3: frontier unified `b ≥ 3` two-block-gadget circuit
       (`2b^2 + 2(m - b) + 4 = D_0 + 5` for `h = 0`; `2b^2 + 2(m - b) + h + 4 = D_0 + 3`
       for `h ≥ 1`) + Negative Result N1 (`b(b - 1) - 1` of `b(b - 1)` cross buckets
       of size 1),
    5. Complete Theorem J public assemblies (`theorem_J_b1_exact`,
       `theorem_J_b2_h0_exact`, `theorem_J_b2_h_ge1_bounds`,
       `theorem_J_b_ge3_h0_bounds`, `theorem_J_b_ge3_h_ge1_bounds`).

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatCircuitComplexity.LeafPLower
import OddFlatCircuitComplexity.UnrestrictedUpper

namespace OddFlatCircuitComplexity

/-! ### 1. Shared lattice absorption, semantic & cross-bucket counting helpers -/

private theorem Mk.invP_bot {k : Nat} : Mk.invP (Mk.bot : Mk k) = .bot := rfl
private theorem Mk.invP_neut {k : Nat} : Mk.invP (Mk.neut : Mk k) = .neut := rfl

private theorem isCarrierAtom_invP {k : Nat} (u : Mk k) (h : u.isCarrierAtom) :
    (Mk.invP u).isCarrierAtom := by
  cases u <;> simp [Mk.isCarrierAtom, Mk.invP] at h ⊢

private theorem embed_isCarrierAtom {k n : Nat} (x : Word k n) (v : Fin n) :
    (embed x v).isCarrierAtom := embedAtom_isCarrierAtom (x v)

private theorem list_getElem_eq_of_eq {α : Type} {l1 l2 : List α} (h : l1 = l2)
    (i : Nat) (h1 : i < l1.length) : l1[i]'h1 = l2[i]'(h ▸ h1) := by
  subst h; rfl

private theorem evalWList_eq {k n : Nat} (x : Fin n → Mk k) (gs : List (WGate n))
    (j : Nat) (hj : j < gs.length) :
    evalWList x gs j =
      let gt := gs[j]'hj
      if gt.isJoin then Mk.join (evalWRef x (gs.take j) gt.l) (evalWRef x (gs.take j) gt.r)
      else Mk.meet (evalWRef x (gs.take j) gt.l) (evalWRef x (gs.take j) gt.r) := by
  have href : ∀ r : WRef n,
      (match r with
       | (.inl v, f) => Mk.invPBool f (x v)
       | (.inr m, f) => if hm : m < j then Mk.invPBool f (evalWList x gs m) else .bot) =
      evalWRef x (gs.take j) r := by
    intro r; rcases r with ⟨v | m, f⟩
    · rfl
    · simp only [evalWRef]
      by_cases hm : m < j
      · simp only [hm, dite_true]
        have hlen : m < (gs.take j).length := by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]; exact hm
        have hsp : gs = gs.take j ++ gs.drop j := (List.take_append_drop j gs).symm
        have heq := evalWList_append_left x (gs.take j) (gs.drop j) m hlen
        rw [← hsp] at heq; exact congrArg (Mk.invPBool f) heq
      · simp only [hm, dite_false]
        have hge : ¬ (m < (gs.take j).length) := by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]; exact hm
        unfold evalWList; simp only [hge, dite_false]
        cases f <;> rfl
  conv => lhs; unfold evalWList
  simp only [hj, dite_true]
  change (if (gs[j]'hj).isJoin then
            Mk.join (match (gs[j]'hj).l with | (.inl v, f) => Mk.invPBool f (x v) | (.inr m, f) => if hm : m < j then Mk.invPBool f (evalWList x gs m) else .bot)
                    (match (gs[j]'hj).r with | (.inl v, f) => Mk.invPBool f (x v) | (.inr m, f) => if hm : m < j then Mk.invPBool f (evalWList x gs m) else .bot)
          else
            Mk.meet (match (gs[j]'hj).l with | (.inl v, f) => Mk.invPBool f (x v) | (.inr m, f) => if hm : m < j then Mk.invPBool f (evalWList x gs m) else .bot)
                    (match (gs[j]'hj).r with | (.inl v, f) => Mk.invPBool f (x v) | (.inr m, f) => if hm : m < j then Mk.invPBool f (evalWList x gs m) else .bot)) = _
  rw [href, href]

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

private theorem sameCell_repCoord_some {k n : Nat} (g : Cell k n) (x : Word k n)
    (hsc : SameCell x g.rep) (r : Fin g.blocks) :
    ∃ o s, x (g.repCoord r) = some (o, s) := by
  have ⟨_, _, hnf, _⟩ := (sameCell_iff_normVal g x).mp hsc
  cases h : x (g.repCoord r) with
  | none => have := hnf r; simp [embed, h, embedAtom, Mk.isNonFixed] at this
  | some ob => exact ⟨ob.1, ob.2, rfl⟩

private theorem sameCell_inB_none {k n : Nat} (g : Cell k n) (x : Word k n)
    (hsc : SameCell x g.rep) (v : Fin n) (hv : g.inB v = true) :
    x v = none :=
  ((sameCell_iff_normVal g x).mp hsc).1 v hv

private theorem sameCell_normVal_eq {k n : Nat} (g : Cell k n) (x : Word k n)
    (hsc : SameCell x g.rep) (r : Fin g.blocks) (j : Fin n) (hj : j ∈ g.blockList r) :
    normVal g x j = embed x (g.repCoord r) :=
  ((sameCell_iff_normVal g x).mp hsc).2.1 r j hj

private theorem sameCell_repCoord_ne_orbit {k n : Nat} (g : Cell k n) (x : Word k n)
    (hsc : SameCell x g.rep) {r1 r2 : Fin g.blocks} (hne : r1 ≠ r2)
    {o1 o2 : Fin k} {s1 s2 : Bool}
    (h1 : x (g.repCoord r1) = some (o1, s1)) (h2 : x (g.repCoord r2) = some (o2, s2)) :
    o1 ≠ o2 :=
  ((sameCell_iff_normVal g x).mp hsc).2.2.2 r1 r2 hne o1 s1 o2 s2
    (by simp [embed, h1, embedAtom]) (by simp [embed, h2, embedAtom])

private theorem blockVal_eq_neut_of_disjoint {k n : Nat} (g : Cell k n) (x : Word k n)
    (r : Fin g.blocks) (hdis : g.disjointSupport x) :
    blockVal g x r = .neut := by
  unfold blockVal
  cases hbl : g.blockList r with
  | nil => exact absurd hbl (g.blockList_ne_nil r)
  | cons j js =>
      have hm : ∀ u ∈ g.blockList r, normVal g x u = .neut := fun u hu =>
        (normVal_eq_neut_iff g x u).mpr (hdis u (g.inBlock_inB_false (List.mem_filter.mp hu).2))
      apply meetList_eq_const .neut
      · exact hm j (by rw [hbl]; exact List.Mem.head _)
      · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact hm u (by rw [hbl]; exact List.Mem.tail _ hu)

private theorem neutVal_eq_neut_of_all_none {k n : Nat} (x : Word k n) (v0 : Fin n) (vs : List (Fin n))
    (h : ∀ v ∈ v0 :: vs, x v = none) : neutVal x v0 vs = .neut :=
  (eval_neutVal x v0 vs).1 h

private theorem neutVal_eq_bot_of_exists_some {k n : Nat} (x : Word k n) (v0 : Fin n) (vs : List (Fin n))
    (v : Fin n) (hv : v ∈ v0 :: vs) (h : x v ≠ none) : neutVal x v0 vs = .bot :=
  (eval_neutVal x v0 vs).2 ⟨v, hv, h⟩

private theorem neutVal_eq_neut_or_bot {k n : Nat} (x : Word k n) (v0 : Fin n) (vs : List (Fin n)) :
    neutVal x v0 vs = .neut ∨ neutVal x v0 vs = .bot := by
  rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with hall | ⟨v, hv, hvn⟩
  · exact Or.inl ((eval_neutVal x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (hall w hw)))
  · exact Or.inr ((eval_neutVal x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hvn⟩)

private theorem sameCell_of_consistent_blocks {k n : Nat} (g : Cell k n) (x : Word k n)
    (hcls : ∀ r : Fin g.blocks, ∀ j ∈ g.blockList r, normVal g x j = embed x (g.repCoord r))
    (hdiff : ∀ r1 r2 : Fin g.blocks, r1 ≠ r2 →
      ∀ o1 s1 o2 s2, x (g.repCoord r1) = some (o1, s1) → x (g.repCoord r2) = some (o2, s2) → o1 ≠ o2)
    (hocc : ∀ r : Fin g.blocks, x (g.repCoord r) ≠ none)
    (hB : ∀ v : Fin n, g.inB v = true → x v = none) :
    SameCell x g.rep := by
  apply (sameCell_iff_normVal g x).mpr
  refine ⟨hB, hcls, fun r => ?_, fun r1 r2 hne o1 s1 o2 s2 h1 h2 => ?_⟩
  · cases h : x (g.repCoord r) with
    | none => exact absurd h (hocc r)
    | some _ => simp [embed, h, embedAtom, Mk.isNonFixed]
  · cases hx1 : x (g.repCoord r1) with
    | none => simp [embed, hx1, embedAtom] at h1
    | some ob1 =>
        cases hx2 : x (g.repCoord r2) with
        | none => simp [embed, hx2, embedAtom] at h2
        | some ob2 =>
            simp [embed, hx1, hx2, embedAtom] at h1 h2
            exact hdiff r1 r2 hne o1 s1 o2 s2
              (by rw [hx1]; exact congrArg some (Prod.ext h1.1 h1.2))
              (by rw [hx2]; exact congrArg some (Prod.ext h2.1 h2.2))

private theorem word_not_sameCell_not_disjoint_cases {k n : Nat} (g : Cell k n) (x : Word k n)
    (_hns : ¬ SameCell x g.rep) (hnd : ¬ g.disjointSupport x)
    (hall_ok : ∀ r : Fin g.blocks,
      (∀ j ∈ g.blockList r, normVal g x j = embed x (g.repCoord r)) ∧
      blockVal g x r = embed x (g.repCoord r)) :
    (∃ r1 r2 : Fin g.blocks, r1 ≠ r2 ∧ ∃ o s1 s2,
      x (g.repCoord r1) = some (o, s1) ∧ x (g.repCoord r2) = some (o, s2)) ∨
    ((∀ r1 r2 : Fin g.blocks, r1 ≠ r2 → ∀ o1 s1 o2 s2,
        x (g.repCoord r1) = some (o1, s1) → x (g.repCoord r2) = some (o2, s2) → o1 ≠ o2) ∧
     (∃ r : Fin g.blocks, x (g.repCoord r) ≠ none) ∧
     ((∃ r : Fin g.blocks, x (g.repCoord r) = none) ∨
      (∀ r : Fin g.blocks, x (g.repCoord r) ≠ none))) := by
  rcases classify_word_blocks g x hnd with ⟨r, hbot⟩ | ⟨_, hcases⟩
  · exfalso; rw [(hall_ok r).2] at hbot
    have ha := embedAtom_isCarrierAtom (x (g.repCoord r))
    unfold embed at hbot; rw [hbot] at ha; cases ha
  · exact hcases

private theorem mk_join_meet_abs {k : Nat} (a b : Mk k) :
    Mk.join a (Mk.meet b a) = a := by
  cases a with
  | bot => simp [Mk.meet_bot_right, Mk.join_bot_right]
  | top => simp [Mk.join_top_left]
  | neut =>
      cases b with
      | bot => simp [Mk.meet_bot_left, Mk.join_bot_right]
      | top => simp [Mk.meet_top_left, Mk.join_self]
      | neut => simp [Mk.meet_self, Mk.join_self]
      | atom o s =>
          rw [Mk.meet_ne_atoms (.atom o s) .neut trivial trivial (fun h => nomatch h), Mk.join_bot_right]
  | atom o s =>
      cases b with
      | bot => simp [Mk.meet_bot_left, Mk.join_bot_right]
      | top => simp [Mk.meet_top_left, Mk.join_self]
      | neut =>
          rw [Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun h => nomatch h), Mk.join_bot_right]
      | atom o' s' =>
          by_cases h : Mk.atom o' s' = .atom o s
          · rw [h, Mk.meet_self, Mk.join_self]
          · rw [Mk.meet_ne_atoms (.atom o' s') (.atom o s) trivial trivial h, Mk.join_bot_right]

private theorem mk_meet_assoc {k : Nat} (a b c : Mk k) :
    Mk.meet (Mk.meet a b) c = Mk.meet a (Mk.meet b c) := by
  cases a with
  | bot => simp [Mk.meet_bot_left]
  | top => simp [Mk.meet_top_left]
  | neut =>
      cases b with
      | bot => simp [Mk.meet_bot_right, Mk.meet_bot_left]
      | top => simp [Mk.meet_top_right, Mk.meet_top_left]
      | neut =>
          cases c with
          | bot => simp [Mk.meet_bot_right]
          | top => simp [Mk.meet_top_right, Mk.meet_self]
          | neut => simp [Mk.meet_self]
          | atom o s => rw [Mk.meet_self, Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun h => nomatch h), Mk.meet_bot_right]
      | atom o s =>
          rw [Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun h => nomatch h), Mk.meet_bot_left]
          cases c with
          | bot => simp [Mk.meet_bot_right]
          | top => simp [Mk.meet_top_right, Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun h => nomatch h)]
          | neut => rw [Mk.meet_ne_atoms (.atom o s) .neut trivial trivial (fun h => nomatch h), Mk.meet_bot_right]
          | atom o' s' =>
              by_cases h : Mk.atom o s = .atom o' s'
              · rw [h, Mk.meet_self, Mk.meet_ne_atoms .neut (.atom o' s') trivial trivial (fun h' => nomatch h')]
              · rw [Mk.meet_ne_atoms (.atom o s) (.atom o' s') trivial trivial h, Mk.meet_bot_right]
  | atom o1 s1 =>
      cases b with
      | bot => simp [Mk.meet_bot_right, Mk.meet_bot_left]
      | top => simp [Mk.meet_top_right, Mk.meet_top_left]
      | neut =>
          rw [Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => nomatch h), Mk.meet_bot_left]
          cases c with
          | bot => simp [Mk.meet_bot_right]
          | top => simp [Mk.meet_top_right, Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => nomatch h)]
          | neut => rw [Mk.meet_self, Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => nomatch h)]
          | atom o' s' => rw [Mk.meet_ne_atoms .neut (.atom o' s') trivial trivial (fun h => nomatch h), Mk.meet_bot_right]
      | atom o2 s2 =>
          by_cases h12 : Mk.atom o1 s1 = .atom o2 s2
          · rw [h12, Mk.meet_self]
            cases c with
            | bot => simp [Mk.meet_bot_right]
            | top => simp [Mk.meet_top_right, Mk.meet_self]
            | neut => rw [Mk.meet_ne_atoms (.atom o2 s2) .neut trivial trivial (fun h => nomatch h), Mk.meet_bot_right]
            | atom o3 s3 =>
                by_cases h23 : Mk.atom o2 s2 = .atom o3 s3
                · rw [h23, Mk.meet_self, Mk.meet_self]
                · rw [Mk.meet_ne_atoms (.atom o2 s2) (.atom o3 s3) trivial trivial h23, Mk.meet_bot_right]
          · rw [Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial h12, Mk.meet_bot_left]
            cases c with
            | bot => simp [Mk.meet_bot_right]
            | top => simp [Mk.meet_top_right, Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial h12]
            | neut => rw [Mk.meet_ne_atoms (.atom o2 s2) .neut trivial trivial (fun h => nomatch h), Mk.meet_bot_right]
            | atom o3 s3 =>
                by_cases h23 : Mk.atom o2 s2 = .atom o3 s3
                · rw [h23, Mk.meet_self, Mk.meet_ne_atoms (.atom o1 s1) (.atom o3 s3) trivial trivial (h23 ▸ h12)]
                · rw [Mk.meet_ne_atoms (.atom o2 s2) (.atom o3 s3) trivial trivial h23, Mk.meet_bot_right]

/-- Modular cross-join counter on a `WGate` list (matches `crossDag` on `compileDag`). -/
def countCrossWRange {k n : Nat} (g : Cell k n) (gs : List (WGate n))
    (r1 r2 : Fin g.blocks) (flip : Bool) (lo hi : Nat) : Nat :=
  let x0 := embed g.rep
  (List.range (hi - lo)).countP (fun off =>
    if h : lo + off < gs.length then
      let gt := gs[lo + off]'h
      gt.isJoin && isDCrossPair r1.val r2.val flip (evalWRef x0 gs gt.l) (evalWRef x0 gs gt.r)
    else false)

private theorem countP_range_split (P : Nat → Bool) (a b : Nat) :
    (List.range (a + b)).countP P =
      (List.range a).countP P + (List.range b).countP (fun j => P (a + j)) := by
  have hsp : List.range (a + b) = List.range a ++ (List.range b).map (fun j => a + j) := by
    have hlen : (List.range (a + b)).length = (List.range a ++ (List.range b).map (fun j => a + j)).length := by simp
    refine List.ext_getElem hlen fun i h1 h2 => ?_
    by_cases hi : i < a
    · simp [List.getElem_append_left (by simp; omega : i < (List.range a).length)]
    · rw [List.getElem_append_right (by simp; omega : (List.range a).length ≤ i)]
      simp; omega
  rw [hsp, List.countP_append, List.countP_map]; rfl

theorem crossDag_compileDag_eq {k n : Nat} (g : Cell k n) (gs : List (WGate n))
    (hwf : wfWList gs) (out : WRef n) (hout : out.wf gs.length)
    (r1 r2 : Fin g.blocks) (flip : Bool) :
    crossDag (p := 0) g (compileDag gs hwf out hout) r1 r2 flip =
      countCrossWRange g gs r1 r2 flip 0 gs.length := by
  let d := compileDag gs hwf out hout
  have hpad : embed (padNeut 0 g.rep) = embed g.rep := by
    funext v; simp [embed, padNeut]
  unfold crossDag countCrossWRange
  rw [hpad, Nat.sub_zero]
  have hmap : List.range gs.length = (List.finRange d.size).map Fin.val := by
    have hlen : (List.range gs.length).length = ((List.finRange d.size).map Fin.val).length := by simp [d, compileDag]
    refine List.ext_getElem hlen fun i h1 h2 => by simp
  rw [hmap, List.countP_map, countP_eq_sumNat, countP_eq_sumNat]
  apply sumNat_congr; intro i _
  have hi : i.val < gs.length := i.isLt
  have href : ∀ (r : WRef n) (hr : r.wf i.val),
      evalDagRef (embed g.rep) d (Nat.le_of_lt i.isLt) (r.toDagRef hr) = evalWRef (embed g.rep) gs r := by
    intro r hr; rcases r with ⟨v | j, f⟩
    · rfl
    · exact congrArg (Mk.invPBool f) (eval_compileDag_gate (embed g.rep) gs hwf out hout j (Nat.lt_trans hr i.isLt))
  simp only [Function.comp, Nat.zero_add, hi, dite_true]
  change (if (gs[i.val]'hi).isJoin && isDCrossPair r1.val r2.val flip
      (evalDagRef (embed g.rep) d (Nat.le_of_lt i.isLt) ((gs[i.val]'hi).l.toDagRef (hwf i.val hi).1))
      (evalDagRef (embed g.rep) d (Nat.le_of_lt i.isLt) ((gs[i.val]'hi).r.toDagRef (hwf i.val hi).2))
    then 1 else 0) = _
  rw [href _ (hwf i.val hi).1, href _ (hwf i.val hi).2]

theorem countCrossWRange_split {k n : Nat} (g : Cell k n) (gs : List (WGate n))
    (r1 r2 : Fin g.blocks) (flip : Bool) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    countCrossWRange g gs r1 r2 flip a c =
      countCrossWRange g gs r1 r2 flip a b + countCrossWRange g gs r1 r2 flip b c := by
  unfold countCrossWRange
  have heq : c - a = (b - a) + (c - b) := by omega
  rw [heq, countP_range_split]
  congr 1
  rw [countP_eq_sumNat, countP_eq_sumNat]
  apply sumNat_congr; intro j _
  have ha : a + (b - a + j) = b + j := by omega
  simp only [ha]

theorem countCrossWRange_zero_of_no_joins {k n : Nat} (g : Cell k n) (gs : List (WGate n))
    (r1 r2 : Fin g.blocks) (flip : Bool) (lo hi : Nat)
    (hnj : ∀ (idx : Nat) (h : idx < gs.length), lo ≤ idx → idx < hi → (gs[idx]'h).isJoin = false) :
    countCrossWRange g gs r1 r2 flip lo hi = 0 := by
  unfold countCrossWRange
  exact (countP_eq_zero_iff _ _).mpr fun off hoff => by
    have hlt := List.mem_range.mp hoff
    by_cases h : lo + off < gs.length
    · simp only [h, dite_true, hnj (lo + off) h (by omega) (by omega), Bool.false_and]
    · simp only [h, dite_false]

theorem countCrossWRange_single {k n : Nat} (g : Cell k n) (gs : List (WGate n))
    (r1 r2 : Fin g.blocks) (flip : Bool) (idx : Nat) (h : idx < gs.length) :
    countCrossWRange g gs r1 r2 flip idx (idx + 1) =
      if (gs[idx]'h).isJoin && isDCrossPair r1.val r2.val flip
          (evalWRef (embed g.rep) gs (gs[idx]'h).l) (evalWRef (embed g.rep) gs (gs[idx]'h).r)
      then 1 else 0 := by
  unfold countCrossWRange
  have h1 : idx + 1 - idx = 1 := by omega
  rw [h1, List.range_succ, List.range_zero, List.nil_append, List.countP_singleton]
  simp only [Nat.add_zero, h, dite_true]

-- Clean prefix lemma for `pushMeetW` (zero `wfWList` needed!).
private theorem pushMeetW_prefix {n : Nat} :
    (tl : List (WRef n)) → (gs : List (WGate n)) → (hd : WRef n) →
    ∃ suf : List (WGate n), (pushMeetW gs hd tl).1 = gs ++ suf ∧ ∀ gt ∈ suf, gt.isJoin = false
  | [], gs, _ => ⟨[], by simp [pushMeetW], fun _ h => by cases h⟩
  | r :: rs, gs, hd => by
      obtain ⟨suf, hsuf, hnj⟩ := pushMeetW_prefix rs (gs ++ [⟨false, hd, r⟩]) (.inr gs.length, false)
      refine ⟨⟨false, hd, r⟩ :: suf, by simp only [pushMeetW]; rw [hsuf, List.append_assoc]; rfl, ?_⟩
      intro gt hgt; cases hgt with
      | head => rfl
      | tail _ hm => exact hnj gt hm

private theorem pushEach_prefix_no_joins {α : Type} {n : Nat}
    (step : List (WGate n) → α → List (WGate n) × WRef n)
    (hstep : ∀ gs a, ∃ suf, (step gs a).1 = gs ++ suf ∧ ∀ gt ∈ suf, gt.isJoin = false) :
    (l : List α) → (gs : List (WGate n)) →
    ∃ suf, (pushEach step gs l).1 = gs ++ suf ∧ ∀ gt ∈ suf, gt.isJoin = false
  | [], gs => ⟨[], by simp [pushEach], fun _ h => by cases h⟩
  | a :: as, gs => by
      obtain ⟨s1, hs1, hnj1⟩ := hstep gs a
      obtain ⟨s2, hs2, hnj2⟩ := pushEach_prefix_no_joins step hstep as (step gs a).1
      refine ⟨s1 ++ s2, by simp only [pushEach]; rw [hs2, hs1, List.append_assoc], ?_⟩
      intro gt hgt; rcases List.mem_append.mp hgt with h1 | h2
      · exact hnj1 gt h1
      · exact hnj2 gt h2

private theorem pushAllBlockConjs_no_joins {k n : Nat} (g : Cell k n) (neg : Bool) (gs : List (WGate n)) :
    ∃ suf, (pushAllBlockConjs g neg gs).1 = gs ++ suf ∧ ∀ gt ∈ suf, gt.isJoin = false :=
  pushEach_prefix_no_joins _ (fun acc r => pushMeetW_prefix (blockLitRefs g neg r).2 acc (blockLitRefs g neg r).1)
    (List.finRange g.blocks) gs

private theorem pushNeutGuard_no_joins {n : Nat} (gs : List (WGate n)) (v0 : Fin n) (vs : List (Fin n)) :
    ∃ suf, (pushNeutGuard gs v0 vs).1 = gs ++ suf ∧ ∀ gt ∈ suf, gt.isJoin = false :=
  pushMeetW_prefix _ gs _

/-! ### 2. Regime 1: Exact `b = 1` `IsLeafP` upper bounds (`2n - 1`, `n + 2`, `n + c_0 + 3`) -/

/-- **Theorem J(1) Upper Bound (`b = 1`)**: Exact `IsLeafP` DAG witnesses of sizes
    `2n - 1` (`h = 0`), `n + 2` (`h ≥ 1, c_0 = 1`), and `n + c_0 + 3` (`h ≥ 1, c_0 ≥ 2`). -/
theorem theorem_J_upper_b1 {k n : Nat} (g : Cell k n) (hb : g.blocks = 1) :
    ∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size = exactLeafPB1Size g := by
  let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  have hrm : g.mLen = g.blockSize r0 := by
    have h1 := g.sum_blockSize
    have hfr : List.finRange g.blocks = [r0] := by
      have hlen : (List.finRange g.blocks).length = 1 := by simp [hb]
      cases hf : List.finRange g.blocks with
      | nil => rw [hf] at hlen; simp at hlen
      | cons a tl =>
          cases tl with
          | cons _ _ => rw [hf] at hlen; simp only [List.length_cons] at hlen; omega
          | nil => congr 1; exact Fin.ext (by have := a.isLt; dsimp [r0]; omega)
    rw [hfr] at h1; simp [sumNat] at h1; exact h1.symm
  have hmn : g.hLen + g.mLen = n := g.hLen_add_mLen
  have hcp := g.blockSize_pos r0
  have hr_all : ∀ r : Fin g.blocks, r = r0 := fun r => Fin.ext (by dsimp [r0]; omega)
  unfold exactLeafPB1Size
  by_cases hh : g.hLen = 0
  · -- Subcase `h = 0`: `Z_0 ∨ NZ_0` (`2n - 1` gates, `IsLeafP`).
    simp only [hh, ite_true]
    let pZ := pushMeetW [] (blockLitRefs g false r0).1 (blockLitRefs g false r0).2
    obtain ⟨⟨s1, hs1, hs1l⟩, hwf1, hZ_wf, hlp1, hZ_ev⟩ := push_blockConj_spec g false r0 [] wfWList_nil
    obtain ⟨hlp1_g, hZ_lp⟩ := hlp1 lpWList_nil
    let pN := pushMeetW pZ.1 (blockLitRefs g true r0).1 (blockLitRefs g true r0).2
    obtain ⟨⟨s2, hs2, hs2l⟩, hwf2, hN_wf, hlp2, hN_ev⟩ := push_blockConj_spec g true r0 pZ.1 hwf1
    obtain ⟨hlp2_g, hN_lp⟩ := hlp2 hlp1_g
    have hZ_wf2 : pZ.2.wf pN.1.length := WRef.wf_mono (by
      change pZ.1.length ≤ pN.1.length
      rw [show pN.1 = pZ.1 ++ s2 from hs2, @List.length_append _ pZ.1 s2]; exact Nat.le_add_right _ _) hZ_wf
    let gs := pN.1 ++ [⟨true, pZ.2, pN.2⟩]
    have hwf : wfWList gs := wfWList_snoc hwf2 hZ_wf2 hN_wf
    have hlp : lpWList gs := lpWList_snoc hlp2_g hZ_lp hN_lp
    let out : WRef n := (.inr pN.1.length, false)
    have hout : out.wf gs.length := by simp [out, gs, WRef.wf]
    refine ⟨compileDag gs hwf out hout, ?_, compileDag_isLeafP gs hwf hlp out hout rfl, ?_⟩
    · have hev : ∀ x : Word k n, evalDag (embed x) (compileDag gs hwf out hout) =
          Mk.join (blockVal g x r0) (Mk.invP (blockVal g x r0)) := by
        intro x; rw [eval_compileDag]
        simp only [out, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
        rw [evalWList_snoc_last (embed x) pN.1 ⟨true, pZ.2, pN.2⟩ hZ_wf2 hN_wf]
        simp only [ite_true]
        have h1 : evalWRef (embed x) pN.1 pZ.2 = blockVal g x r0 := by
          rw [hs2, evalWRef_append_left _ _ _ hZ_wf, hZ_ev x]; rfl
        have h2 : evalWRef (embed x) pN.1 pN.2 = Mk.invP (blockVal g x r0) := hN_ev x
        rw [h1, h2]
      apply isExactGuardDag_of_cases
      · intro x hsc; rw [hev x, blockVal_eq_of_sameCell g x r0 hsc]
        obtain ⟨o, s, hval⟩ := sameCell_repCoord_some g x hsc r0
        rw [embed, hval, embedAtom, Mk.invP]
        exact Mk.join_ne_atoms _ _ trivial trivial (by intro h; injection h with _ hs; cases s <;> cases hs)
      · intro x hdis; rw [hev x, blockVal_eq_neut_of_disjoint g x r0 hdis, Mk.invP_neut, Mk.join_self]
      · intro x hns hnd; rw [hev x]
        rcases eval_blockVal_cases g x r0 with ⟨hall, hbv⟩ | hbot
        · exfalso
          rcases word_not_sameCell_not_disjoint_cases g x hns hnd (fun r => by rw [hr_all r]; exact ⟨hall, hbv⟩) with
            ⟨r1, r2, hne, _⟩ | ⟨_, _, ⟨r', hnone⟩ | hall_occ⟩
          · exact hne (by rw [hr_all r1, hr_all r2])
          · rw [hr_all r'] at hnone
            apply hnd; intro j hj
            have hrb : g.inBlock r0 j = true := by
              cases hrj : g.rep j with
              | none => unfold Cell.inB at hj; rw [hrj] at hj; cases hj
              | some ob =>
                  have hlt := g.orbit_lt_blocks j ob.1 ob.2 hrj
                  simp [Cell.inBlock, hrj, r0]; omega
            have hjm : j ∈ g.blockList r0 := List.mem_filter.mpr ⟨List.mem_finRange j, hrb⟩
            have := hall j hjm; rw [embed, hnone, embedAtom] at this
            exact (normVal_eq_neut_iff g x j).mp this
          · apply hns
            have hbn : ∀ v : Fin n, g.inB v = true → x v = none := fun v hv => by
              exfalso; have hnl0 : g.neutralList.length = 0 := hh
              have hpos : 0 < g.neutralList.length := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩)
              rw [hnl0] at hpos; cases hpos
            exact sameCell_of_consistent_blocks g x (fun r => by rw [hr_all r]; exact hall)
              (fun r1 r2 hne => absurd (by rw [hr_all r1, hr_all r2]) hne) hall_occ hbn
        · rw [hbot, Mk.invP_bot, Mk.join_self]
    · simp only [compileDag, gs, List.length_append, List.length_singleton]
      rw [show pN.1 = pZ.1 ++ s2 from hs2, @List.length_append _ pZ.1 s2,
          show pZ.1 = [] ++ s1 from hs1, List.nil_append, hs1l, hs2l]; omega
  · -- Subcase `h ≥ 1`
    simp only [hh, ite_false]
    have hh_pos : 0 < g.neutralList.length := by unfold Cell.hLen at hh; omega
    cases hnl : g.neutralList with
    | nil => rw [hnl] at hh_pos; simp at hh_pos
    | cons v0 vs =>
        have hlen_vs : vs.length + 1 = g.hLen := by unfold Cell.hLen; rw [hnl]; simp
        by_cases hm1 : g.mLen = 1
        · -- Subcase `h ≥ 1, c_0 = 1`: `E` (`h`), `A = E ∨ u_0`, `B = E ∨ Pu_0`, `G = A ∧ B` (`n + 2` gates).
          simp only [hm1, ite_true]
          let pE := pushNeutGuard [] v0 vs
          obtain ⟨⟨sE, hsE, hsEl⟩, hwfE, hE_wf, hlpE, hE_ev⟩ := pushNeutGuard_spec [] v0 vs wfWList_nil
          obtain ⟨hlpE_g, hE_lp⟩ := hlpE lpWList_nil
          let u0 : WRef n := (.inl (g.repCoord r0), false)
          let pu0 : WRef n := (.inl (g.repCoord r0), true)
          let n0 := pE.1.length
          let gA : WGate n := ⟨true, pE.2, u0⟩
          let gB : WGate n := ⟨true, pE.2, pu0⟩
          let gOut : WGate n := ⟨false, (.inr n0, false), (.inr (n0 + 1), false)⟩
          let gs1 := pE.1 ++ [gA]
          let gs2 := gs1 ++ [gB]
          let gs := gs2 ++ [gOut]
          have hwf1 : wfWList gs1 := wfWList_snoc hwfE hE_wf trivial
          have hwf2 : wfWList gs2 := wfWList_snoc hwf1 (WRef.wf_mono (by change pE.1.length ≤ gs1.length; simp [gs1]) hE_wf) trivial
          have hwf : wfWList gs := wfWList_snoc hwf2 (by simp [gs2, gs1, WRef.wf]; omega) (by simp [gs2, gs1, WRef.wf]; omega)
          have hlp : lpWList gs := lpWList_snoc (lpWList_snoc (lpWList_snoc hlpE_g hE_lp trivial) hE_lp trivial) rfl rfl
          let out : WRef n := (.inr (n0 + 2), false)
          have hout : out.wf gs.length := by simp [out, gs, gs2, gs1, WRef.wf, n0]
          refine ⟨compileDag gs hwf out hout, ?_, compileDag_isLeafP gs hwf hlp out hout rfl, ?_⟩
          · have hev : ∀ x : Word k n, evalDag (embed x) (compileDag gs hwf out hout) =
                Mk.meet (Mk.join (neutVal x v0 vs) (embed x (g.repCoord r0)))
                        (Mk.join (neutVal x v0 vs) (Mk.invP (embed x (g.repCoord r0)))) := by
              intro x; rw [eval_compileDag]
              simp only [out, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
              have hlen2 : gs2.length = n0 + 2 := by simp [gs2, gs1, n0]
              have hlen1 : gs1.length = n0 + 1 := by simp [gs1, n0]
              rw [← hlen2, evalWList_snoc_last (embed x) gs2 gOut (by simp [gs2, gs1, WRef.wf]; omega) (by simp [gs2, gs1, WRef.wf]; omega)]
              simp only [gOut, Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool]
              have hA : evalWList (embed x) gs2 n0 =
                  Mk.join (neutVal x v0 vs) (embed x (g.repCoord r0)) := by
                rw [evalWList_append_left (embed x) gs1 [gB] n0 (by omega)]
                rw [show n0 = pE.1.length from rfl, evalWList_snoc_last (embed x) pE.1 gA hE_wf trivial]
                simp only [gA, ite_true, pE, hE_ev k x]; rfl
              have hB : evalWList (embed x) gs2 (n0 + 1) =
                  Mk.join (neutVal x v0 vs) (Mk.invP (embed x (g.repCoord r0))) := by
                rw [← hlen1, evalWList_snoc_last (embed x) gs1 gB (WRef.wf_mono (by change pE.1.length ≤ gs1.length; simp [gs1]) hE_wf) trivial]
                simp only [gB, ite_true]
                rw [evalWRef_append_left (embed x) pE.1 [gA] hE_wf]; dsimp only [pE]; rw [hE_ev k x]; rfl
              rw [hA, hB]
            -- Since `c_0 = 1`, `g.blockList r0 = [g.repCoord r0]`.
            have hbl_eq : g.blockList r0 = [g.repCoord r0] := by
              have hlen1 : (g.blockList r0).length = 1 := by unfold Cell.blockSize at hrm; omega
              have hmem : g.repCoord r0 ∈ g.blockList r0 := List.mem_filter.mpr ⟨List.mem_finRange _, g.repCoord_inBlock r0⟩
              cases hbl : g.blockList r0 with
              | nil => rw [hbl] at hlen1; simp at hlen1
              | cons a tl =>
                  cases tl with
                  | cons _ _ => rw [hbl] at hlen1; simp only [List.length_cons] at hlen1; omega
                  | nil =>
                      rw [hbl] at hmem; cases hmem with
                      | head => rfl
                      | tail _ h => cases h
            apply isExactGuardDag_of_cases
            · intro x hsc; rw [hev x]
              have hE : neutVal x v0 vs = .neut := neutVal_eq_neut_of_all_none x v0 vs (fun v hv => by
                have hvm : v ∈ g.neutralList := by rw [hnl]; exact hv
                exact sameCell_inB_none g x hsc v (List.mem_filter.mp hvm).2)
              obtain ⟨o, s, hval⟩ := sameCell_repCoord_some g x hsc r0
              rw [hE, embed, hval, embedAtom, Mk.invP,
                  Mk.join_ne_atoms .neut (.atom o s) trivial trivial (fun h => nomatch h),
                  Mk.join_ne_atoms .neut (.atom o (!s)) trivial trivial (fun h => nomatch h), Mk.meet_self]
            · intro x hdis; rw [hev x]
              have hu : x (g.repCoord r0) = none := hdis (g.repCoord r0) (g.repCoord_inB_false r0)
              rw [embed, hu, embedAtom, Mk.invP_neut]
              rcases neutVal_eq_neut_or_bot x v0 vs with h | h <;> rw [h]
              · simp [Mk.join_self, Mk.meet_self]
              · simp [Mk.join_bot_left, Mk.meet_self]
            · intro x hns hnd; rw [hev x]
              have hu_ne : x (g.repCoord r0) ≠ none := by
                intro hnone; apply hnd; intro j hj
                have hrb : g.inBlock r0 j = true := by
                  cases hrj : g.rep j with
                  | none => unfold Cell.inB at hj; rw [hrj] at hj; cases hj
                  | some ob =>
                      have hlt := g.orbit_lt_blocks j ob.1 ob.2 hrj
                      simp [Cell.inBlock, hrj, r0]; omega
                have hjm : j ∈ g.blockList r0 := List.mem_filter.mpr ⟨List.mem_finRange j, hrb⟩
                rw [hbl_eq] at hjm; cases hjm with
                | head => exact hnone
                | tail _ h => cases h
              cases hxv : x (g.repCoord r0) with
              | none => exact absurd hxv hu_ne
              | some ob =>
                  -- Since `x` does not match `g` and `x (repCoord r0) ≠ none`, some `v ∈ B` must have `x v ≠ none`!
                  have hE : neutVal x v0 vs = .bot := by
                    rcases all_true_or_false (fun v : Fin n => (x v).isNone) g.neutralList with hall | ⟨v, hvm, hvn⟩
                    · exfalso; apply hns
                      apply sameCell_of_consistent_blocks g x
                      · intro r j hjm; rw [hr_all r] at hjm ⊢; rw [hbl_eq] at hjm
                        cases hjm with
                        | head => simp [normVal, Cell.coordSign, g.repCoord_val r0, Mk.invPBool]
                        | tail _ h => cases h
                      · intro r1 r2 hne; exact absurd (by rw [hr_all r1, hr_all r2]) hne
                      · intro r; rw [hr_all r]; exact hu_ne
                      · intro v hv; exact Option.isNone_iff_eq_none.mp (hall v (List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩))
                    · rw [hnl] at hvm
                      exact neutVal_eq_bot_of_exists_some x v0 vs v hvm (fun h => by simp [h] at hvn)
                  rw [hE, Mk.join_bot_left, Mk.join_bot_left, embed, hxv, embedAtom, Mk.invP]
                  exact Mk.meet_ne_atoms (.atom ob.1 ob.2) (.atom ob.1 (!ob.2)) trivial trivial (by intro h; injection h with _ hs; revert hs; cases ob.2 <;> decide)
          · simp only [compileDag, gs, gs2, gs1, List.length_append, List.length_singleton]
            rw [show pE.1 = [] ++ sE from hsE, List.nil_append, hsEl]; omega
        · -- Subcase `h ≥ 1, c_0 ≥ 2`: `Z_0`, `NZ_0`, `E`, `H = E ∨ Z_0`, `B = NZ_0 ∧ H`, `A = E ∨ NZ_0`, `C = Z_0 ∧ A`, `G = B ∨ C` (`n + c_0 + 3`).
          simp only [hm1, ite_false]
          let pZ := pushMeetW [] (blockLitRefs g false r0).1 (blockLitRefs g false r0).2
          obtain ⟨⟨s1, hs1, hs1l⟩, hwf1, hZ_wf, hlp1, hZ_ev⟩ := push_blockConj_spec g false r0 [] wfWList_nil
          obtain ⟨hlp1_g, hZ_lp⟩ := hlp1 lpWList_nil
          let pN := pushMeetW pZ.1 (blockLitRefs g true r0).1 (blockLitRefs g true r0).2
          obtain ⟨⟨s2, hs2, hs2l⟩, hwf2, hN_wf, hlp2, hN_ev⟩ := push_blockConj_spec g true r0 pZ.1 hwf1
          obtain ⟨hlp2_g, hN_lp⟩ := hlp2 hlp1_g
          let pE := pushNeutGuard pN.1 v0 vs
          obtain ⟨⟨sE, hsE, hsEl⟩, hwfE, hE_wf, hlpE, hE_ev⟩ := pushNeutGuard_spec pN.1 v0 vs hwf2
          obtain ⟨hlpE_g, hE_lp⟩ := hlpE hlp2_g
          have hZ_wfE : pZ.2.wf pE.1.length := WRef.wf_mono (by
            change pZ.1.length ≤ pE.1.length
            rw [show pE.1 = pN.1 ++ sE from hsE, @List.length_append _ pN.1 sE,
                show pN.1 = pZ.1 ++ s2 from hs2, @List.length_append _ pZ.1 s2]; omega) hZ_wf
          have hN_wfE : pN.2.wf pE.1.length := WRef.wf_mono (by
            change pN.1.length ≤ pE.1.length
            rw [show pE.1 = pN.1 ++ sE from hsE, @List.length_append _ pN.1 sE]; exact Nat.le_add_right _ _) hN_wf
          let k0 := pE.1.length
          let g1 : WGate n := ⟨true, pE.2, pZ.2⟩
          let g2 : WGate n := ⟨false, pN.2, (.inr k0, false)⟩
          let g3 : WGate n := ⟨true, pE.2, pN.2⟩
          let g4 : WGate n := ⟨false, pZ.2, (.inr (k0 + 2), false)⟩
          let g5 : WGate n := ⟨true, (.inr (k0 + 1), false), (.inr (k0 + 3), false)⟩
          let gs1 := pE.1 ++ [g1]
          let gs2 := gs1 ++ [g2]
          let gs3 := gs2 ++ [g3]
          let gs4 := gs3 ++ [g4]
          let gs5 := gs4 ++ [g5]
          have hle_E1 : pE.1.length ≤ gs1.length := by simp [gs1]
          have hle_E2 : pE.1.length ≤ gs2.length := by simp [gs2, gs1]
          have hle_E3 : pE.1.length ≤ gs3.length := by simp [gs3, gs2, gs1]
          have hw1 : wfWList gs1 := wfWList_snoc hwfE hE_wf hZ_wfE
          have hw2 : wfWList gs2 := wfWList_snoc hw1 (WRef.wf_mono hle_E1 hN_wfE) (by simp [gs1, WRef.wf]; omega)
          have hw3 : wfWList gs3 := wfWList_snoc hw2 (WRef.wf_mono hle_E2 hE_wf) (WRef.wf_mono hle_E2 hN_wfE)
          have hw4 : wfWList gs4 := wfWList_snoc hw3 (WRef.wf_mono hle_E3 hZ_wfE) (by simp [gs3, gs2, gs1, WRef.wf]; omega)
          have hw5 : wfWList gs5 := wfWList_snoc hw4 (by simp [gs4, gs3, gs2, gs1, WRef.wf]; omega) (by simp [gs4, gs3, gs2, gs1, WRef.wf]; omega)
          have hl5 : lpWList gs5 :=
            lpWList_snoc (lpWList_snoc (lpWList_snoc (lpWList_snoc (lpWList_snoc hlpE_g hE_lp hZ_lp) hN_lp rfl) hE_lp hN_lp) hZ_lp rfl) rfl rfl
          let out : WRef n := (.inr (k0 + 4), false)
          have hout : out.wf gs5.length := by simp [out, gs5, gs4, gs3, gs2, gs1, WRef.wf, k0]
          refine ⟨compileDag gs5 hw5 out hout, ?_, compileDag_isLeafP gs5 hw5 hl5 out hout rfl, ?_⟩
          · have hev : ∀ x : Word k n, evalDag (embed x) (compileDag gs5 hw5 out hout) =
                Mk.join (Mk.meet (Mk.invP (blockVal g x r0)) (Mk.join (neutVal x v0 vs) (blockVal g x r0)))
                        (Mk.meet (blockVal g x r0) (Mk.join (neutVal x v0 vs) (Mk.invP (blockVal g x r0)))) := by
              intro x; rw [eval_compileDag]
              simp only [out, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
              have hlen4 : gs4.length = k0 + 4 := by simp [gs4, gs3, gs2, gs1, k0]
              have hlen3 : gs3.length = k0 + 3 := by simp [gs3, gs2, gs1, k0]
              have hlen2 : gs2.length = k0 + 2 := by simp [gs2, gs1, k0]
              have hlen1 : gs1.length = k0 + 1 := by simp [gs1, k0]
              have hle_ZN : pZ.1.length ≤ pN.1.length := by
                rw [show pN.1 = pZ.1 ++ s2 from hs2, @List.length_append _ pZ.1 s2]; exact Nat.le_add_right _ _
              have hz_evE : evalWRef (embed x) pE.1 pZ.2 = blockVal g x r0 := by
                rw [show pE.1 = pN.1 ++ sE from hsE, evalWRef_append_left _ _ _ (WRef.wf_mono hle_ZN hZ_wf),
                    show pN.1 = pZ.1 ++ s2 from hs2, evalWRef_append_left _ _ _ hZ_wf, hZ_ev x]; rfl
              have hn_evE : evalWRef (embed x) pE.1 pN.2 = Mk.invP (blockVal g x r0) := by
                rw [show pE.1 = pN.1 ++ sE from hsE, evalWRef_append_left _ _ _ hN_wf, hN_ev x]; rfl
              have he_evE : evalWRef (embed x) pE.1 pE.2 = neutVal x v0 vs := hE_ev k x
              have hv1 : evalWList (embed x) gs1 k0 = Mk.join (neutVal x v0 vs) (blockVal g x r0) := by
                rw [show k0 = pE.1.length from rfl, evalWList_snoc_last (embed x) pE.1 g1 hE_wf hZ_wfE]
                simp only [g1, ite_true, he_evE, hz_evE]
              have hv2 : evalWList (embed x) gs2 (k0 + 1) =
                  Mk.meet (Mk.invP (blockVal g x r0)) (Mk.join (neutVal x v0 vs) (blockVal g x r0)) := by
                rw [← hlen1, evalWList_snoc_last (embed x) gs1 g2 (WRef.wf_mono hle_E1 hN_wfE) (by simp [gs1, WRef.wf]; omega)]
                simp only [g2, Bool.false_eq_true, ite_false]
                rw [evalWRef_append_left (embed x) pE.1 [g1] hN_wfE, hn_evE]
                simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hv1]
              have hv3 : evalWList (embed x) gs3 (k0 + 2) = Mk.join (neutVal x v0 vs) (Mk.invP (blockVal g x r0)) := by
                rw [← hlen2, evalWList_snoc_last (embed x) gs2 g3 (WRef.wf_mono hle_E2 hE_wf) (WRef.wf_mono hle_E2 hN_wfE)]
                simp only [g3, ite_true]
                have ha : gs2 = pE.1 ++ [g1, g2] := by simp [gs2, gs1]
                rw [ha, evalWRef_append_left (embed x) pE.1 _ hE_wf, evalWRef_append_left (embed x) pE.1 _ hN_wfE, he_evE, hn_evE]
              have hv4 : evalWList (embed x) gs4 (k0 + 3) =
                  Mk.meet (blockVal g x r0) (Mk.join (neutVal x v0 vs) (Mk.invP (blockVal g x r0))) := by
                rw [← hlen3, evalWList_snoc_last (embed x) gs3 g4 (WRef.wf_mono hle_E3 hZ_wfE) (by simp [gs3, gs2, gs1, WRef.wf]; omega)]
                simp only [g4, Bool.false_eq_true, ite_false]
                have ha : gs3 = pE.1 ++ [g1, g2, g3] := by simp [gs3, gs2, gs1]
                rw [ha, evalWRef_append_left (embed x) pE.1 _ hZ_wfE, hz_evE]
                simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]; rw [← ha, hv3]
              rw [← hlen4, evalWList_snoc_last (embed x) gs4 g5 (by simp [gs4, gs3, gs2, gs1, WRef.wf]; omega) (by simp [gs4, gs3, gs2, gs1, WRef.wf]; omega)]
              simp only [g5, ite_true, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
              rw [evalWList_append_left (embed x) gs3 [g4] (k0 + 1) (by omega),
                  evalWList_append_left (embed x) gs2 [g3] (k0 + 1) (by omega), hv2, hv4]
            apply isExactGuardDag_of_cases
            · intro x hsc; rw [hev x]
              rw [blockVal_eq_of_sameCell g x r0 hsc]
              have hE : neutVal x v0 vs = .neut := neutVal_eq_neut_of_all_none x v0 vs (fun v hv => by
                have hvm : v ∈ g.neutralList := by rw [hnl]; exact hv
                exact sameCell_inB_none g x hsc v (List.mem_filter.mp hvm).2)
              obtain ⟨o, s, hval⟩ := sameCell_repCoord_some g x hsc r0
              rw [hE, embed, hval, embedAtom, Mk.invP,
                  Mk.join_ne_atoms .neut (.atom o s) trivial trivial (fun h => nomatch h),
                  Mk.join_ne_atoms .neut (.atom o (!s)) trivial trivial (fun h => nomatch h),
                  Mk.meet_top_right, Mk.meet_top_right]
              exact Mk.join_ne_atoms _ _ trivial trivial (by intro h; injection h with _ hs; cases s <;> cases hs)
            · intro x hdis; rw [hev x]
              rw [blockVal_eq_neut_of_disjoint g x r0 hdis, Mk.invP_neut]
              rcases neutVal_eq_neut_or_bot x v0 vs with h | h <;> rw [h]
              · simp [Mk.join_self, Mk.meet_self]
              · simp [Mk.join_bot_left, Mk.meet_self, Mk.join_self]
            · intro x hns hnd; rw [hev x]
              rcases eval_blockVal_cases g x r0 with ⟨hall, hbv⟩ | hbot
              · rw [hbv]
                have hu_ne : x (g.repCoord r0) ≠ none := by
                  intro hnone; apply hnd; intro j hj
                  have hrb : g.inBlock r0 j = true := by
                    cases hrj : g.rep j with
                    | none => unfold Cell.inB at hj; rw [hrj] at hj; cases hj
                    | some ob =>
                        have hlt := g.orbit_lt_blocks j ob.1 ob.2 hrj
                        simp [Cell.inBlock, hrj, r0]; omega
                  have hjm : j ∈ g.blockList r0 := List.mem_filter.mpr ⟨List.mem_finRange j, hrb⟩
                  have := hall j hjm; rw [embed, hnone, embedAtom] at this
                  exact (normVal_eq_neut_iff g x j).mp this
                cases hxv : x (g.repCoord r0) with
                | none => exact absurd hxv hu_ne
                | some ob =>
                    have hE : neutVal x v0 vs = .bot := by
                      rcases all_true_or_false (fun v : Fin n => (x v).isNone) g.neutralList with halln | ⟨v, hvm, hvn⟩
                      · exfalso; apply hns
                        exact sameCell_of_consistent_blocks g x (fun r => by rw [hr_all r]; exact hall)
                          (fun r1 r2 hne => absurd (by rw [hr_all r1, hr_all r2]) hne)
                          (fun r => by rw [hr_all r]; exact hu_ne)
                          (fun v hv => Option.isNone_iff_eq_none.mp (halln v (List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩)))
                      · rw [hnl] at hvm
                        exact neutVal_eq_bot_of_exists_some x v0 vs v hvm (fun h => by simp [h] at hvn)
                    rw [hE, Mk.join_bot_left, Mk.join_bot_left, embed, hxv, embedAtom, Mk.invP]
                    have hne1 : Mk.atom ob.1 (!ob.2) ≠ .atom ob.1 ob.2 := by intro h; injection h with _ hs; revert hs; cases ob.2 <;> decide
                    rw [Mk.meet_ne_atoms (.atom ob.1 (!ob.2)) (.atom ob.1 ob.2) trivial trivial hne1,
                        Mk.meet_ne_atoms (.atom ob.1 ob.2) (.atom ob.1 (!ob.2)) trivial trivial hne1.symm, Mk.join_self]
              · rw [hbot, Mk.invP_bot, Mk.meet_bot_left, Mk.join_self]
          · simp only [compileDag, gs5, gs4, gs3, gs2, gs1, List.length_append, List.length_singleton]
            rw [show pE.1 = pN.1 ++ sE from hsE, @List.length_append _ pN.1 sE,
                show pN.1 = pZ.1 ++ s2 from hs2, @List.length_append _ pZ.1 s2,
                show pZ.1 = [] ++ s1 from hs1, List.nil_append, hs1l, hs2l, hsEl]; omega

/-! ### 3. Construction J1: Exact `b = 2, h = 0` `IsLeafP` split circuit (`13` / `2m + 8`) -/

/-- **Construction J1 / Theorem J(2) Upper Bound** (`b = 2, h = 0`):
    Exact `IsLeafP` DAG of size `13` (`m = 2`) and `2m + 8` (`m ≥ 3`). -/
theorem theorem_J_upper_b2_h0 {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) (hh : g.hLen = 0) :
    ∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size = exactLeafPB2H0Size g := by
  let r0 : Fin g.blocks := ⟨0, by omega⟩
  let r1 : Fin g.blocks := ⟨1, by omega⟩
  have hne01 : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
  have hfr : List.finRange g.blocks = [r0, r1] := by
    have hlen : (List.finRange g.blocks).length = 2 := by simp [hb]
    refine List.ext_getElem (by simp [hlen]) fun j h1 h2 => ?_
    have hj : j = 0 ∨ j = 1 := by simp at h2; omega
    rcases hj with rfl | rfl <;> apply Fin.ext <;> simp [r0, r1]
  have hm_eq : g.mLen = g.blockSize r0 + g.blockSize r1 := by
    rw [← g.sum_blockSize, hfr]; simp [sumNat]
  have hc0_pos := g.blockSize_pos r0
  have hc1_pos := g.blockSize_pos r1
  -- Pick `rX, rY` (`rX ≠ rY`) so that `2 ≤ blockSize rX` whenever `g.mLen ≠ 2`.
  let rX : Fin g.blocks := if 2 ≤ g.blockSize r0 then r0 else if 2 ≤ g.blockSize r1 then r1 else r0
  let rY : Fin g.blocks := if 2 ≤ g.blockSize r0 then r1 else if 2 ≤ g.blockSize r1 then r0 else r1
  have hXY_ne : rX ≠ rY := by
    dsimp only [rX, rY]
    by_cases h0 : 2 ≤ g.blockSize r0
    · simp [h0, hne01]
    · by_cases h1 : 2 ≤ g.blockSize r1 <;> simp [h0, h1, hne01, hne01.symm]
  have hXY_all : ∀ r : Fin g.blocks, r = rX ∨ r = rY := by
    intro r
    have hr01 : r = r0 ∨ r = r1 := by
      by_cases h0 : r.val = 0
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext (by have := r.isLt; dsimp [r1]; omega))
    dsimp only [rX, rY]
    by_cases h0 : 2 ≤ g.blockSize r0
    · simp only [h0, ite_true]; exact hr01
    · by_cases h1 : 2 ≤ g.blockSize r1
      · simp only [h0, h1, ite_false, ite_true]; exact hr01.symm
      · simp only [h0, h1, ite_false]; exact hr01
  have hXY_sum : g.blockSize rX + g.blockSize rY = g.mLen := by
    dsimp only [rX, rY]
    by_cases h0 : 2 ≤ g.blockSize r0
    · simp [h0, hm_eq]
    · by_cases h1 : 2 ≤ g.blockSize r1 <;> simp [h0, h1, hm_eq, Nat.add_comm]
  have hX_split_size : (if g.mLen = 2 then 0 else g.blockSize rX - 2) =
      (match (blockLitRefs g false rX).2 with | [] => 0 | _ :: ts => ts.length) := by
    have hne := g.blockList_ne_nil rX
    unfold blockLitRefs
    cases hbl : g.blockList rX with
    | nil => exact absurd hbl hne
    | cons j0 js =>
        have hlen : js.length + 1 = g.blockSize rX := by unfold Cell.blockSize; rw [hbl]; simp
        cases js with
        | nil =>
            have hcX : g.blockSize rX = 1 := by simp at hlen; omega
            have hm2 : g.mLen = 2 := by
              dsimp only [rX] at hcX
              by_cases h0 : 2 ≤ g.blockSize r0
              · simp [h0] at hcX; omega
              · by_cases h1 : 2 ≤ g.blockSize r1
                · simp [h0, h1] at hcX; omega
                · omega
            simp [hm2]
        | cons j1 ts =>
            have hcX : 2 ≤ g.blockSize rX := by simp at hlen; omega
            have hm3 : g.mLen ≠ 2 := by have := g.blockSize_pos rY; omega
            simp only [hm3, ite_false, List.map_cons, List.length_map]
            simp at hlen; omega
  -- Build `(L, R)` splitting `Z_X` (`0` gates if `c_X = 1`, `c_X - 2` gates if `c_X ≥ 2`).
  let lrX := blockLitRefs g false rX
  let refL : WRef n := lrX.1
  let pR : List (WGate n) × WRef n :=
    match lrX.2 with
    | [] => ([], refL)
    | r1' :: rs' => pushMeetW [] r1' rs'
  have hpR_spec :
      pR.1.length = (if g.mLen = 2 then 0 else g.blockSize rX - 2) ∧
      wfWList pR.1 ∧ pR.2.wf pR.1.length ∧ lpWList pR.1 ∧ pR.2.lp ∧ refL.lp ∧
      (∀ x : Word k n, Mk.meet (evalWRef (embed x) pR.1 refL) (evalWRef (embed x) pR.1 pR.2) = blockVal g x rX) ∧
      (∀ x : Word k n, (∀ j ∈ g.blockList rX, normVal g x j = embed x (g.repCoord rX)) →
        evalWRef (embed x) pR.1 refL = embed x (g.repCoord rX) ∧
        evalWRef (embed x) pR.1 pR.2 = embed x (g.repCoord rX)) := by
    have hne := g.blockList_ne_nil rX
    have hL_lp : refL.lp := by
      dsimp only [refL, lrX, blockLitRefs]; cases g.blockList rX <;> trivial
    dsimp only [pR, lrX]
    rw [hX_split_size]
    unfold blockLitRefs blockVal
    cases hbl : g.blockList rX with
    | nil => exact absurd hbl hne
    | cons j0 js =>
        cases js with
        | nil =>
            have hL_wf_nil : refL.wf 0 := by dsimp only [refL, lrX, blockLitRefs]; rw [hbl]; trivial
            refine ⟨rfl, wfWList_nil, hL_wf_nil, lpWList_nil, hL_lp, hL_lp, ?_, ?_⟩
            · intro x; simp [refL, lrX, blockLitRefs, hbl, evalWRef, normVal, meetList, Mk.meet_self]
            · intro x hall
              have h0 := hall j0 (List.Mem.head _)
              simp only [refL, lrX, blockLitRefs, hbl, evalWRef, Bool.false_xor]
              exact ⟨h0, h0⟩
        | cons j1 ts =>
            simp only [List.map_cons]
            obtain ⟨⟨suf, hsuf, hsufl⟩, hwfR, hR_wf, hlpR, hR_ev⟩ :=
              pushMeetW_spec (ts.map (fun v => (.inl v, xor false (g.coordSign v)))) []
                (.inl j1, xor false (g.coordSign j1)) wfWList_nil trivial
                (fun r' hr' => by rcases List.mem_map.mp hr' with ⟨_, _, rfl⟩; trivial)
            obtain ⟨hlpR_g, hR_lp⟩ := hlpR lpWList_nil trivial (fun r' hr' => by rcases List.mem_map.mp hr' with ⟨_, _, rfl⟩; trivial)
            refine ⟨by rw [hsuf]; simp [hsufl], hwfR, hR_wf, hlpR_g, hR_lp, hL_lp, ?_, ?_⟩
            · intro x
              have h1 : evalWRef (embed x) (pushMeetW [] (.inl j1, xor false (g.coordSign j1)) (ts.map (fun v => (.inl v, xor false (g.coordSign v))))).1 refL = normVal g x j0 := by
                simp [refL, lrX, blockLitRefs, hbl, evalWRef, normVal]
              have h2 : evalWRef (embed x) (pushMeetW [] (.inl j1, xor false (g.coordSign j1)) (ts.map (fun v => (.inl v, xor false (g.coordSign v))))).1
                  (pushMeetW [] (.inl j1, xor false (g.coordSign j1)) (ts.map (fun v => (.inl v, xor false (g.coordSign v))))).2 =
                  meetList (normVal g x j1) (ts.map (normVal g x)) := by
                rw [hR_ev k (embed x)]
                have hm : (ts.map (fun v => ((.inl v, xor false (g.coordSign v)) : WRef n))).map (evalWRef (embed x) []) =
                    ts.map (normVal g x) := by
                  simp only [List.map_map]; apply List.map_congr_left; intro v _; simp [Function.comp, evalWRef, normVal]
                rw [hm]; simp [evalWRef, normVal]
              rw [h1, h2]; simp only [meetList]
              have hassoc : ∀ (a b : Mk k) (l : List (Mk k)),
                  Mk.meet a (meetList b l) = meetList (Mk.meet a b) l := by
                intro a b l; revert a b; induction l with
                | nil => intro _ _; rfl
                | cons c cs ih => intro a b; simp only [meetList]; rw [ih, mk_meet_assoc]
              exact hassoc _ _ _
            · intro x hall
              have h0 := hall j0 (List.Mem.head _)
              have h1 := hall j1 (List.Mem.tail _ (List.Mem.head _))
              have hts : ∀ v ∈ ts, normVal g x v = embed x (g.repCoord rX) :=
                fun v hv => hall v (List.Mem.tail _ (List.Mem.tail _ hv))
              refine ⟨by simp [refL, lrX, blockLitRefs, hbl, evalWRef]; exact h0, ?_⟩
              rw [hR_ev k (embed x)]
              have hm : (ts.map (fun v => ((.inl v, xor false (g.coordSign v)) : WRef n))).map (evalWRef (embed x) []) =
                  ts.map (normVal g x) := by
                simp only [List.map_map]; apply List.map_congr_left; intro v _; simp [Function.comp, evalWRef, normVal]
              rw [hm]; simp only [evalWRef, Bool.false_xor]
              change meetList (normVal g x j1) (ts.map (normVal g x)) = embed x (g.repCoord rX)
              rw [h1]
              have hfold : ∀ (u : Mk k) (l : List (Fin n)), (∀ v ∈ l, normVal g x v = u) → meetList u (l.map (normVal g x)) = u := by
                intro u l; induction l with
                | nil => intro _; rfl
                | cons a as ih => intro ha; simp only [List.map_cons, meetList, ha a (List.Mem.head _), Mk.meet_self]
                                  exact ih (fun v hv => ha v (List.Mem.tail _ hv))
              exact hfold _ ts hts
  obtain ⟨hpR_len, hwfR, hR_wf, hlpR_g, hR_lp, hL_lp, hLR_meet, hLR_cons⟩ := hpR_spec
  -- Build `N = NZ_X`, `Y = Z_Y`, `PY = NZ_Y`.
  let pN := pushMeetW pR.1 (blockLitRefs g true rX).1 (blockLitRefs g true rX).2
  obtain ⟨⟨sN, hsN, hsNl⟩, hwfN, hN_wf, hlpN, hN_ev⟩ := push_blockConj_spec g true rX pR.1 hwfR
  obtain ⟨hlpN_g, hN_lp⟩ := hlpN hlpR_g
  let pY := pushMeetW pN.1 (blockLitRefs g false rY).1 (blockLitRefs g false rY).2
  obtain ⟨⟨sY, hsY, hsYl⟩, hwfY, hY_wf, hlpY, hY_ev⟩ := push_blockConj_spec g false rY pN.1 hwfN
  obtain ⟨hlpY_g, hY_lp⟩ := hlpY hlpN_g
  let pPY := pushMeetW pY.1 (blockLitRefs g true rY).1 (blockLitRefs g true rY).2
  obtain ⟨⟨sPY, hsPY, hsPYl⟩, hwfPY, hPY_wf, hlpPY, hPY_ev⟩ := push_blockConj_spec g true rY pY.1 hwfY
  obtain ⟨hlpPY_g, hPY_lp⟩ := hlpPY hlpY_g
  -- 13 tail gates on top of `pPY.1` (length `k0`).
  let k0 := pPY.1.length
  have hL_wf0 : refL.wf k0 := by dsimp only [refL, lrX, blockLitRefs]; cases g.blockList rX <;> trivial
  have hR_wf0 : pR.2.wf k0 := WRef.wf_mono (by
    change pR.1.length ≤ pPY.1.length
    rw [show pPY.1 = pY.1 ++ sPY from hsPY, @List.length_append _ pY.1 sPY,
        show pY.1 = pN.1 ++ sY from hsY, @List.length_append _ pN.1 sY,
        show pN.1 = pR.1 ++ sN from hsN, @List.length_append _ pR.1 sN]; omega) hR_wf
  have hN_wf0 : pN.2.wf k0 := WRef.wf_mono (by
    change pN.1.length ≤ pPY.1.length
    rw [show pPY.1 = pY.1 ++ sPY from hsPY, @List.length_append _ pY.1 sPY,
        show pY.1 = pN.1 ++ sY from hsY, @List.length_append _ pN.1 sY]; omega) hN_wf
  have hY_wf0 : pY.2.wf k0 := WRef.wf_mono (by
    change pY.1.length ≤ pPY.1.length
    rw [show pPY.1 = pY.1 ++ sPY from hsPY, @List.length_append _ pY.1 sPY]; exact Nat.le_add_right _ _) hY_wf
  let uX : WRef n := (.inl (g.repCoord rX), false)
  let puX : WRef n := (.inl (g.repCoord rX), true)
  let uY : WRef n := (.inl (g.repCoord rY), false)
  let puY : WRef n := (.inl (g.repCoord rY), true)
  let tail : List (WGate n) := [
    ⟨true, refL, pN.2⟩,                                          -- k0 + 0 : U = L ∨ N
    ⟨false, pPY.2, (.inr k0, false)⟩,                            -- k0 + 1 : Q = PY ∧ U
    ⟨true, pY.2, (.inr (k0 + 1), false)⟩,                        -- k0 + 2 : V = Y ∨ Q
    ⟨false, pN.2, (.inr (k0 + 2), false)⟩,                       -- k0 + 3 : S = N ∧ V
    ⟨true, pR.2, (.inr (k0 + 3), false)⟩,                        -- k0 + 4 : A = R ∨ S
    ⟨true, pY.2, (.inr (k0 + 3), false)⟩,                        -- k0 + 5 : B = Y ∨ S
    ⟨true, refL, (.inr (k0 + 1), false)⟩,                        -- k0 + 6 : C = L ∨ Q
    ⟨true, uX, uY⟩,                                              -- k0 + 7 : J1 = uX ∨ uY
    ⟨true, puX, puY⟩,                                            -- k0 + 8 : J2 = PuX ∨ PuY
    ⟨false, (.inr (k0 + 4), false), (.inr (k0 + 5), false)⟩,     -- k0 + 9 : M1 = A ∧ B
    ⟨false, (.inr (k0 + 9), false), (.inr (k0 + 6), false)⟩,     -- k0 + 10: M2 = M1 ∧ C
    ⟨false, (.inr (k0 + 10), false), (.inr (k0 + 7), false)⟩,    -- k0 + 11: M3 = M2 ∧ J1
    ⟨false, (.inr (k0 + 11), false), (.inr (k0 + 8), false)⟩     -- k0 + 12: G  = M3 ∧ J2
  ]
  let gs := pPY.1 ++ tail
  have hwf : wfWList gs := by
    intro idx hidx
    by_cases hlt : idx < k0
    · simp only [gs, List.getElem_append_left hlt]; exact hwfPY idx hlt
    · have hge : k0 ≤ idx := Nat.le_of_not_lt hlt
      have hoff : idx - k0 < tail.length := by
        have hlen : gs.length = k0 + tail.length := List.length_append
        omega
      have h_eq : idx = k0 + (idx - k0) := by omega
      rw [show gs[idx]'hidx = tail[idx - k0]'hoff from by simp only [gs, k0]; exact List.getElem_append_right hge]
      revert hoff h_eq; generalize idx - k0 = off; intro hoff h_eq
      match off with
      | 0 => exact ⟨WRef.wf_mono (by omega) hL_wf0, WRef.wf_mono (by omega) hN_wf0⟩
      | 1 => exact ⟨WRef.wf_mono (by omega) hPY_wf, by simp [tail, WRef.wf]; omega⟩
      | 2 => exact ⟨WRef.wf_mono (by omega) hY_wf0, by simp [tail, WRef.wf]; omega⟩
      | 3 => exact ⟨WRef.wf_mono (by omega) hN_wf0, by simp [tail, WRef.wf]; omega⟩
      | 4 => exact ⟨WRef.wf_mono (by omega) hR_wf0, by simp [tail, WRef.wf]; omega⟩
      | 5 => exact ⟨WRef.wf_mono (by omega) hY_wf0, by simp [tail, WRef.wf]; omega⟩
      | 6 => exact ⟨WRef.wf_mono (by omega) hL_wf0, by simp [tail, WRef.wf]; omega⟩
      | 7 => exact ⟨trivial, trivial⟩
      | 8 => exact ⟨trivial, trivial⟩
      | 9 => exact ⟨by simp [tail, WRef.wf]; omega, by simp [tail, WRef.wf]; omega⟩
      | 10 => exact ⟨by simp [tail, WRef.wf]; omega, by simp [tail, WRef.wf]; omega⟩
      | 11 => exact ⟨by simp [tail, WRef.wf]; omega, by simp [tail, WRef.wf]; omega⟩
      | 12 => exact ⟨by simp [tail, WRef.wf]; omega, by simp [tail, WRef.wf]; omega⟩
      | m + 13 => exfalso; simp [tail] at hoff; omega
  have hlp : lpWList gs := by
    intro idx hidx
    by_cases hlt : idx < k0
    · simp only [gs, List.getElem_append_left hlt]; exact hlpPY_g idx hlt
    · have hge : k0 ≤ idx := Nat.le_of_not_lt hlt
      have hoff : idx - k0 < tail.length := by
        have hlen : gs.length = k0 + tail.length := List.length_append
        omega
      rw [show gs[idx]'hidx = tail[idx - k0]'hoff from by simp only [gs, k0]; exact List.getElem_append_right hge]
      revert hoff; generalize idx - k0 = off; intro hoff
      match off with
      | 0 => exact ⟨hL_lp, hN_lp⟩
      | 1 => exact ⟨hPY_lp, rfl⟩
      | 2 => exact ⟨hY_lp, rfl⟩
      | 3 => exact ⟨hN_lp, rfl⟩
      | 4 => exact ⟨hR_lp, rfl⟩
      | 5 => exact ⟨hY_lp, rfl⟩
      | 6 => exact ⟨hL_lp, rfl⟩
      | 7 => exact ⟨trivial, trivial⟩
      | 8 => exact ⟨trivial, trivial⟩
      | 9 | 10 | 11 | 12 => exact ⟨rfl, rfl⟩
      | m + 13 => exfalso; simp [tail] at hoff; omega
  let out : WRef n := (.inr (k0 + 12), false)
  have hout : out.wf gs.length := by simp [out, gs, tail, WRef.wf, k0]
  refine ⟨compileDag gs hwf out hout, ?_, compileDag_isLeafP gs hwf hlp out hout rfl, ?_⟩
  · -- Semantic evaluation of the 13 tail gates.
    have hev : ∀ x : Word k n,
        let vL := evalWRef (embed x) pR.1 refL
        let vR := evalWRef (embed x) pR.1 pR.2
        let vN := Mk.invP (blockVal g x rX)
        let vY := blockVal g x rY
        let vPY := Mk.invP vY
        let vU := Mk.join vL vN
        let vQ := Mk.meet vPY vU
        let vV := Mk.join vY vQ
        let vS := Mk.meet vN vV
        let vA := Mk.join vR vS
        let vB := Mk.join vY vS
        let vC := Mk.join vL vQ
        let vJ1 := Mk.join (embed x (g.repCoord rX)) (embed x (g.repCoord rY))
        let vJ2 := Mk.join (Mk.invP (embed x (g.repCoord rX))) (Mk.invP (embed x (g.repCoord rY)))
        evalDag (embed x) (compileDag gs hwf out hout) =
          Mk.meet (Mk.meet (Mk.meet (Mk.meet vA vB) vC) vJ1) vJ2 := by
      intro x
      have hL_ev : evalWRef (embed x) gs refL = evalWRef (embed x) pR.1 refL := by
        dsimp only [refL, lrX, blockLitRefs]; cases g.blockList rX <;> rfl
      have hR_ev : evalWRef (embed x) gs pR.2 = evalWRef (embed x) pR.1 pR.2 := by
        have : gs = pR.1 ++ (sN ++ sY ++ sPY ++ tail) := by
          dsimp only [gs]
          rw [show pPY.1 = pY.1 ++ sPY from hsPY, show pY.1 = pN.1 ++ sY from hsY,
              show pN.1 = pR.1 ++ sN from hsN]; simp [List.append_assoc]
        rw [this, evalWRef_append_left _ _ _ hR_wf]
      have hN_ev' : evalWRef (embed x) gs pN.2 = Mk.invP (blockVal g x rX) := by
        have : gs = pN.1 ++ (sY ++ sPY ++ tail) := by
          dsimp only [gs]
          rw [show pPY.1 = pY.1 ++ sPY from hsPY, show pY.1 = pN.1 ++ sY from hsY]; simp [List.append_assoc]
        rw [this, evalWRef_append_left _ _ _ hN_wf, hN_ev x]; rfl
      have hY_ev' : evalWRef (embed x) gs pY.2 = blockVal g x rY := by
        have : gs = pY.1 ++ (sPY ++ tail) := by
          dsimp only [gs]; rw [show pPY.1 = pY.1 ++ sPY from hsPY]; simp [List.append_assoc]
        rw [this, evalWRef_append_left _ _ _ hY_wf, hY_ev x]; rfl
      have hPY_ev' : evalWRef (embed x) gs pPY.2 = Mk.invP (blockVal g x rY) := by
        rw [evalWRef_append_left _ _ _ hPY_wf, hPY_ev x]; rfl
      have hstep : ∀ (off : Nat) (ho : off < 13),
          evalWList (embed x) gs (k0 + off) =
            let gt := tail[off]'ho
            if gt.isJoin then Mk.join (evalWRef (embed x) gs gt.l) (evalWRef (embed x) gs gt.r)
            else Mk.meet (evalWRef (embed x) gs gt.l) (evalWRef (embed x) gs gt.r) := by
        intro off ho
        have hlt : k0 + off < gs.length := by simp [gs, tail, k0]; omega
        rw [evalWList_eq (embed x) gs (k0 + off) hlt]
        have hget : gs[k0 + off]'hlt = tail[off]'ho := by
          simp [gs, List.getElem_append_right (Nat.le_add_right k0 off), k0]
        rw [hget]
        have hwf_gt := hwf (k0 + off) hlt; rw [hget] at hwf_gt
        have h1 : evalWRef (embed x) (gs.take (k0 + off)) (tail[off]'ho).l = evalWRef (embed x) gs (tail[off]'ho).l := by
          have hsp : gs = gs.take (k0 + off) ++ gs.drop (k0 + off) := (List.take_append_drop _ _).symm
          conv => rhs; rw [hsp]
          exact (evalWRef_append_left (embed x) (gs.take (k0 + off)) (gs.drop (k0 + off))
            (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]; exact hwf_gt.1)).symm
        have h2 : evalWRef (embed x) (gs.take (k0 + off)) (tail[off]'ho).r = evalWRef (embed x) gs (tail[off]'ho).r := by
          have hsp : gs = gs.take (k0 + off) ++ gs.drop (k0 + off) := (List.take_append_drop _ _).symm
          conv => rhs; rw [hsp]
          exact (evalWRef_append_left (embed x) (gs.take (k0 + off)) (gs.drop (k0 + off))
            (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]; exact hwf_gt.2)).symm
        dsimp only; rw [h1, h2]
      have h0 := hstep 0 (by omega); have h1 := hstep 1 (by omega); have h2 := hstep 2 (by omega)
      have h3 := hstep 3 (by omega); have h4 := hstep 4 (by omega); have h5 := hstep 5 (by omega)
      have h6 := hstep 6 (by omega); have h7 := hstep 7 (by omega); have h8 := hstep 8 (by omega)
      have h9 := hstep 9 (by omega); have h10 := hstep 10 (by omega); have h11 := hstep 11 (by omega)
      have h12 := hstep 12 (by omega)
      rw [eval_compileDag]
      simp only [out, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ite_true, ite_false,
                 Bool.false_eq_true, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      rw [hL_ev, hN_ev'] at h0; rw [hPY_ev'] at h1; rw [hY_ev'] at h2; rw [hN_ev'] at h3
      rw [hR_ev] at h4; rw [hY_ev'] at h5; rw [hL_ev] at h6
      simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, ite_true, uX, puX, uY, puY] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
      rfl
    apply isExactGuardDag_of_cases
    · intro x hsc; rw [hev x]
      have ⟨hL_eq, hR_eq⟩ := hLR_cons x (fun j hj => sameCell_normVal_eq g x hsc rX j hj)
      rw [hL_eq, hR_eq, blockVal_eq_of_sameCell g x rX hsc, blockVal_eq_of_sameCell g x rY hsc]
      obtain ⟨ox, sx, hx⟩ := sameCell_repCoord_some g x hsc rX
      obtain ⟨oy, sy, hy⟩ := sameCell_repCoord_some g x hsc rY
      have hne_o : ox ≠ oy := sameCell_repCoord_ne_orbit g x hsc hXY_ne hx hy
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
          embedAtom, Mk.invP_neut, Mk.join_self, Mk.meet_self]
    · intro x hns hnd; rw [hev x]
      rcases eval_blockVal_cases g x rY with ⟨hallY, hbvY⟩ | hbotY
      · rcases eval_blockVal_cases g x rX with ⟨hallX, hbvX⟩ | hbotX
        · -- Both blocks consistent!
          have ⟨hL_eq, hR_eq⟩ := hLR_cons x hallX
          rw [hL_eq, hR_eq, hbvX, hbvY]
          rcases word_not_sameCell_not_disjoint_cases g x hns hnd (fun r => by
              rcases hXY_all r with rfl | rfl; exact ⟨hallX, hbvX⟩; exact ⟨hallY, hbvY⟩) with
            ⟨r1', r2', hne', o, s1, s2, h1, h2⟩ | ⟨hdiff, ⟨r_occ, hocc⟩, ⟨r_mis, hmis⟩ | hall_occ⟩
          · -- Orbit merge between `rX` and `rY`!
            have hxy_o : ∃ (o' : Fin k) (sx sy : Bool),
                x (g.repCoord rX) = some (o', sx) ∧ x (g.repCoord rY) = some (o', sy) := by
              rcases hXY_all r1' with rfl | rfl <;> rcases hXY_all r2' with rfl | rfl
              · exact absurd rfl hne'
              · exact ⟨o, s1, s2, h1, h2⟩
              · exact ⟨o, s2, s1, h2, h1⟩
              · exact absurd rfl hne'
            obtain ⟨o', sx, sy, hx, hy⟩ := hxy_o
            simp only [embed, hx, hy, embedAtom, Mk.invP]
            by_cases hs : sx = sy
            · subst hs
              rw [Mk.join_self, Mk.join_self]
              have hne : Mk.atom o' sx ≠ .atom o' (!sx) := by intro h; injection h with _ hs'; cases sx <;> cases hs'
              rw [mk_meet_assoc, Mk.meet_ne_atoms (.atom o' sx) (.atom o' (!sx)) trivial trivial hne, Mk.meet_bot_right]
            · have hsy : sy = !sx := by cases sx <;> cases sy <;> first | rfl | exact absurd rfl hs
              subst hsy; simp only [Bool.not_not]
              have hne : Mk.atom o' sx ≠ .atom o' (!sx) := by intro h; injection h with _ hs'; cases sx <;> cases hs'
              simp only [Mk.join_ne_atoms (.atom o' sx) (.atom o' (!sx)) trivial trivial hne,
                  Mk.join_ne_atoms (.atom o' (!sx)) (.atom o' sx) trivial trivial hne.symm,
                  Mk.meet_top_right, Mk.meet_top_left, Mk.join_self,
                  Mk.meet_ne_atoms (.atom o' (!sx)) (.atom o' sx) trivial trivial hne.symm]
          · -- Missing block (`rX` or `rY` is `none`, the other is `some`)!
            have hmiss : (x (g.repCoord rX) = none ∧ x (g.repCoord rY) ≠ none) ∨
                         (x (g.repCoord rX) ≠ none ∧ x (g.repCoord rY) = none) := by
              rcases hXY_all r_mis with rfl | rfl
              · rcases hXY_all r_occ with rfl | rfl
                · exact absurd hmis hocc
                · exact Or.inl ⟨hmis, hocc⟩
              · rcases hXY_all r_occ with rfl | rfl
                · exact Or.inr ⟨hocc, hmis⟩
                · exact absurd hmis hocc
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
          · -- All occupied and distinct orbits, impossible since `h = 0`!
            exfalso; apply hns
            have hbn : ∀ v : Fin n, g.inB v = true → x v = none := fun v hv => by
              exfalso; have hnl0 : g.neutralList.length = 0 := hh
              have hpos : 0 < g.neutralList.length := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩)
              rw [hnl0] at hpos; cases hpos
            exact sameCell_of_consistent_blocks g x (fun r => by rcases hXY_all r with rfl | rfl; exact hallX; exact hallY)
              hdiff hall_occ hbn
        · -- Block `rX` inconsistent (`N = ⊥`, `L ∧ R = ⊥`): `A = R`, `C = L`, so `A ∧ B ∧ C = ⊥`!
          rw [hbotX, Mk.invP_bot, Mk.join_bot_right, Mk.meet_bot_left, Mk.join_bot_right,
              mk_join_meet_abs]
          have hLR : Mk.meet (evalWRef (embed x) pR.1 refL) (evalWRef (embed x) pR.1 pR.2) = .bot :=
            (hLR_meet x).trans hbotX
          have hcomm : ∀ a b : Mk k, Mk.meet a b = Mk.meet b a := Mk.meet_comm
          calc Mk.meet (Mk.meet (Mk.meet (Mk.meet (evalWRef (embed x) pR.1 pR.2) (Mk.join (blockVal g x rY) .bot))
                  (evalWRef (embed x) pR.1 refL)) _) _
              = Mk.meet (Mk.meet (Mk.meet (Mk.meet (evalWRef (embed x) pR.1 refL) (evalWRef (embed x) pR.1 pR.2))
                  (Mk.join (blockVal g x rY) .bot)) _) _ := by
                congr 2
                rw [mk_meet_assoc, hcomm (Mk.join (blockVal g x rY) .bot), ← mk_meet_assoc,
                    hcomm (evalWRef (embed x) pR.1 pR.2) (evalWRef (embed x) pR.1 refL)]
            _ = .bot := by rw [hLR, Mk.meet_bot_left, Mk.meet_bot_left, Mk.meet_bot_left]
      · -- Block `rY` inconsistent (`Y = PY = ⊥`): `Q = V = S = B = ⊥`!
        rw [hbotY, Mk.invP_bot, Mk.meet_bot_left, Mk.join_bot_left, Mk.meet_bot_right,
            Mk.join_bot_left, Mk.meet_bot_right, Mk.meet_bot_left, Mk.meet_bot_left, Mk.meet_bot_left]
  · -- Exact size: `13` (`m = 2`) and `2m + 8` (`m ≥ 3`).
    simp only [compileDag, gs, tail, List.length_append, List.length_cons, List.length_nil]
    rw [show pPY.1 = pY.1 ++ sPY from hsPY, @List.length_append _ pY.1 sPY,
        show pY.1 = pN.1 ++ sY from hsY, @List.length_append _ pN.1 sY,
        show pN.1 = pR.1 ++ sN from hsN, @List.length_append _ pR.1 sN,
        hsPYl, hsYl, hsNl, hpR_len]
    unfold exactLeafPB2H0Size
    have hbx := g.blockSize_pos rX
    have hby := g.blockSize_pos rY
    by_cases hm2 : g.mLen = 2
    · simp only [hm2, ite_true]; omega
    · have hge2 : 2 ≤ g.blockSize rX := by
        dsimp only [rX]
        by_cases h0 : 2 ≤ g.blockSize r0
        · simp [h0]
        · by_cases h1 : 2 ≤ g.blockSize r1
          · simp [h0, h1]
          · omega
      simp only [hm2, ite_false]; omega

/-! ### 4. Construction J2: Frontier `b = 2, h ≥ 1` Neutral-Amplifier (`2m + h + 8 = D_0 + 3`) + Negative Result N1 -/

/-- Explicit `WGate` list for Construction J2 (`b = 2, h ≥ 1`, `2m + h + 8` gates when
    `g.neutralList = v0 :: vs`, all `IsLeafP`). -/
def buildJ2Gates {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) (v0 : Fin n) (vs : List (Fin n)) :
    List (WGate n) :=
  let r0 : Fin g.blocks := ⟨0, by omega⟩
  let r1 : Fin g.blocks := ⟨1, by omega⟩
  let pZ0 := pushMeetW [] (blockLitRefs g false r0).1 (blockLitRefs g false r0).2
  let pN0 := pushMeetW pZ0.1 (blockLitRefs g true r0).1 (blockLitRefs g true r0).2
  let pZ1 := pushMeetW pN0.1 (blockLitRefs g false r1).1 (blockLitRefs g false r1).2
  let pN1 := pushMeetW pZ1.1 (blockLitRefs g true r1).1 (blockLitRefs g true r1).2
  let pE := pushNeutGuard pN1.1 v0 vs
  let k0 := pE.1.length
  let u0 : WRef n := (.inl (g.repCoord r0), false)
  let u1 : WRef n := (.inl (g.repCoord r1), false)
  let pu1 : WRef n := (.inl (g.repCoord r1), true)
  pE.1 ++ [
    ⟨true, pZ1.2, pN1.2⟩,                                     -- k0 + 0 : T1 = Z1 ∨ NZ1
    ⟨true, u0, u1⟩,                                           -- k0 + 1 : C1 = u0 ∨ u1
    ⟨true, u0, pu1⟩,                                          -- k0 + 2 : C2 = u0 ∨ Pu1
    ⟨false, (.inr (k0 + 1), false), (.inr (k0 + 2), false)⟩,  -- k0 + 3 : M  = C1 ∧ C2
    ⟨false, (.inr (k0 + 3), false), (.inr k0, false)⟩,        -- k0 + 4 : M' = M ∧ T1
    ⟨false, pN0.2, (.inr (k0 + 4), false)⟩,                   -- k0 + 5 : Q  = NZ0 ∧ M'
    ⟨true, pE.2, (.inr (k0 + 5), false)⟩,                     -- k0 + 6 : H1 = E ∨ Q
    ⟨false, pZ0.2, (.inr (k0 + 6), false)⟩,                   -- k0 + 7 : A  = Z0 ∧ H1
    ⟨true, (.inr (k0 + 7), false), (.inr (k0 + 5), false)⟩,   -- k0 + 8 : T0 = A ∨ Q
    ⟨false, pZ1.2, (.inr (k0 + 8), false)⟩,                   -- k0 + 9 : Y' = Z1 ∧ T0
    ⟨false, pN1.2, (.inr (k0 + 8), false)⟩,                   -- k0 + 10: NY'= NZ1 ∧ T0
    ⟨true, (.inr (k0 + 9), false), (.inr (k0 + 10), false)⟩   -- k0 + 11: G  = Y' ∨ NY'
  ]

/-- **Construction J2 / Theorem J(3) Upper Bound + Negative Result N1 (J2)**:
    For every `b = 2, h ≥ 1`, produces an explicit `IsLeafP` exact guard DAG of size
    `2m + h + 8 = D_0 + 3` whose signed cross-bucket multiplicities are BOTH `1` (`2/2` buckets
    of size 1, refuting the two-gates-per-signed-cross-bucket heuristic). -/
theorem theorem_J_upper_b2_h_ge1_and_N1 {k n : Nat} (g : Cell k n)
    (hb : g.blocks = 2) (hh : 1 ≤ g.hLen) :
    ∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size = 2 * g.mLen + g.hLen + 8 ∧
      crossDag (p := 0) g d ⟨0, by omega⟩ ⟨1, by omega⟩ false = 1 ∧
      crossDag (p := 0) g d ⟨0, by omega⟩ ⟨1, by omega⟩ true = 1 := by
  let r0 : Fin g.blocks := ⟨0, by omega⟩
  let r1 : Fin g.blocks := ⟨1, by omega⟩
  have hne01 : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
  have hfr : List.finRange g.blocks = [r0, r1] := by
    have hlen : (List.finRange g.blocks).length = 2 := by simp [hb]
    refine List.ext_getElem (by simp [hlen]) fun j h1 h2 => ?_
    have hj : j = 0 ∨ j = 1 := by simp at h2; omega
    rcases hj with rfl | rfl <;> apply Fin.ext <;> simp [r0, r1]
  have hm_eq : g.mLen = g.blockSize r0 + g.blockSize r1 := by
    rw [← g.sum_blockSize, hfr]; simp [sumNat]
  have hc0_pos := g.blockSize_pos r0
  have hc1_pos := g.blockSize_pos r1
  have hr_all : ∀ r : Fin g.blocks, r = r0 ∨ r = r1 := fun r => by
    by_cases h0 : r.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by have := r.isLt; dsimp [r1]; omega))
  have hh_pos : 0 < g.neutralList.length := hh
  cases hnl : g.neutralList with
  | nil => rw [hnl] at hh_pos; simp at hh_pos
  | cons v0 vs =>
      have hlen_vs : vs.length + 1 = g.hLen := by unfold Cell.hLen; rw [hnl]; simp
      let pZ0 := pushMeetW [] (blockLitRefs g false r0).1 (blockLitRefs g false r0).2
      obtain ⟨⟨sZ0, hsZ0, hsZ0l⟩, hwfZ0, hZ0_wf, hlpZ0, hZ0_ev⟩ := push_blockConj_spec g false r0 [] wfWList_nil
      obtain ⟨hlpZ0_g, hZ0_lp⟩ := hlpZ0 lpWList_nil
      let pN0 := pushMeetW pZ0.1 (blockLitRefs g true r0).1 (blockLitRefs g true r0).2
      obtain ⟨⟨sN0, hsN0, hsN0l⟩, hwfN0, hN0_wf, hlpN0, hN0_ev⟩ := push_blockConj_spec g true r0 pZ0.1 hwfZ0
      obtain ⟨hlpN0_g, hN0_lp⟩ := hlpN0 hlpZ0_g
      let pZ1 := pushMeetW pN0.1 (blockLitRefs g false r1).1 (blockLitRefs g false r1).2
      obtain ⟨⟨sZ1, hsZ1, hsZ1l⟩, hwfZ1, hZ1_wf, hlpZ1, hZ1_ev⟩ := push_blockConj_spec g false r1 pN0.1 hwfN0
      obtain ⟨hlpZ1_g, hZ1_lp⟩ := hlpZ1 hlpN0_g
      let pN1 := pushMeetW pZ1.1 (blockLitRefs g true r1).1 (blockLitRefs g true r1).2
      obtain ⟨⟨sN1, hsN1, hsN1l⟩, hwfN1, hN1_wf, hlpN1, hN1_ev⟩ := push_blockConj_spec g true r1 pZ1.1 hwfZ1
      obtain ⟨hlpN1_g, hN1_lp⟩ := hlpN1 hlpZ1_g
      let pE := pushNeutGuard pN1.1 v0 vs
      obtain ⟨⟨sE, hsE, hsEl⟩, hwfE, hE_wf, hlpE, hE_ev⟩ := pushNeutGuard_spec pN1.1 v0 vs hwfN1
      obtain ⟨hlpE_g, hE_lp⟩ := hlpE hlpN1_g
      let k0 := pE.1.length
      have hZ0_wfE : pZ0.2.wf k0 := WRef.wf_mono (by
        change pZ0.1.length ≤ pE.1.length
        rw [show pE.1 = pN1.1 ++ sE from hsE, show pN1.1 = pZ1.1 ++ sN1 from hsN1,
            show pZ1.1 = pN0.1 ++ sZ1 from hsZ1, show pN0.1 = pZ0.1 ++ sN0 from hsN0,
            @List.length_append _ _ sE, @List.length_append _ _ sN1,
            @List.length_append _ _ sZ1, @List.length_append _ pZ0.1 sN0]; omega) hZ0_wf
      have hN0_wfE : pN0.2.wf k0 := WRef.wf_mono (by
        change pN0.1.length ≤ pE.1.length
        rw [show pE.1 = pN1.1 ++ sE from hsE, show pN1.1 = pZ1.1 ++ sN1 from hsN1,
            show pZ1.1 = pN0.1 ++ sZ1 from hsZ1,
            @List.length_append _ _ sE, @List.length_append _ _ sN1, @List.length_append _ pN0.1 sZ1]; omega) hN0_wf
      have hZ1_wfE : pZ1.2.wf k0 := WRef.wf_mono (by
        change pZ1.1.length ≤ pE.1.length
        rw [show pE.1 = pN1.1 ++ sE from hsE, show pN1.1 = pZ1.1 ++ sN1 from hsN1,
            @List.length_append _ _ sE, @List.length_append _ pZ1.1 sN1]; omega) hZ1_wf
      have hN1_wfE : pN1.2.wf k0 := WRef.wf_mono (by
        change pN1.1.length ≤ pE.1.length
        rw [show pE.1 = pN1.1 ++ sE from hsE, @List.length_append _ pN1.1 sE]; exact Nat.le_add_right _ _) hN1_wf
      let u0 : WRef n := (.inl (g.repCoord r0), false)
      let u1 : WRef n := (.inl (g.repCoord r1), false)
      let pu1 : WRef n := (.inl (g.repCoord r1), true)
      let tail : List (WGate n) := [
        ⟨true, pZ1.2, pN1.2⟩,
        ⟨true, u0, u1⟩,
        ⟨true, u0, pu1⟩,
        ⟨false, (.inr (k0 + 1), false), (.inr (k0 + 2), false)⟩,
        ⟨false, (.inr (k0 + 3), false), (.inr k0, false)⟩,
        ⟨false, pN0.2, (.inr (k0 + 4), false)⟩,
        ⟨true, pE.2, (.inr (k0 + 5), false)⟩,
        ⟨false, pZ0.2, (.inr (k0 + 6), false)⟩,
        ⟨true, (.inr (k0 + 7), false), (.inr (k0 + 5), false)⟩,
        ⟨false, pZ1.2, (.inr (k0 + 8), false)⟩,
        ⟨false, pN1.2, (.inr (k0 + 8), false)⟩,
        ⟨true, (.inr (k0 + 9), false), (.inr (k0 + 10), false)⟩
      ]
      let gs := buildJ2Gates g hb v0 vs
      have hgs_eq : gs = pE.1 ++ tail := rfl
      have hwf : wfWList gs := by
        rw [hgs_eq]
        intro idx hidx
        by_cases hlt : idx < k0
        · simp only [List.getElem_append_left hlt]; exact hwfE idx hlt
        · have hge : k0 ≤ idx := Nat.le_of_not_lt hlt
          have hoff : idx - k0 < tail.length := by
            have hlen : (pE.1 ++ tail).length = k0 + tail.length := List.length_append
            omega
          have h_eq : idx = k0 + (idx - k0) := by omega
          rw [show (pE.1 ++ tail)[idx]'hidx = tail[idx - k0]'hoff from by simp only [k0]; exact List.getElem_append_right hge]
          revert hoff h_eq; generalize idx - k0 = off; intro hoff h_eq
          match off with
          | 0 => exact ⟨WRef.wf_mono (by omega) hZ1_wfE, WRef.wf_mono (by omega) hN1_wfE⟩
          | 1 => exact ⟨trivial, trivial⟩
          | 2 => exact ⟨trivial, trivial⟩
          | 3 => exact ⟨by simp [tail, WRef.wf]; omega, by simp [tail, WRef.wf]; omega⟩
          | 4 => exact ⟨by simp [tail, WRef.wf]; omega, by simp [tail, WRef.wf]; omega⟩
          | 5 => exact ⟨WRef.wf_mono (by omega) hN0_wfE, by simp [tail, WRef.wf]; omega⟩
          | 6 => exact ⟨WRef.wf_mono (by omega) hE_wf, by simp [tail, WRef.wf]; omega⟩
          | 7 => exact ⟨WRef.wf_mono (by omega) hZ0_wfE, by simp [tail, WRef.wf]; omega⟩
          | 8 => exact ⟨by simp [tail, WRef.wf]; omega, by simp [tail, WRef.wf]; omega⟩
          | 9 => exact ⟨WRef.wf_mono (by omega) hZ1_wfE, by simp [tail, WRef.wf]; omega⟩
          | 10 => exact ⟨WRef.wf_mono (by omega) hN1_wfE, by simp [tail, WRef.wf]; omega⟩
          | 11 => exact ⟨by simp [tail, WRef.wf]; omega, by simp [tail, WRef.wf]; omega⟩
          | m + 12 => exfalso; simp [tail] at hoff; omega
      have hlp : lpWList gs := by
        rw [hgs_eq]
        intro idx hidx
        by_cases hlt : idx < k0
        · simp only [List.getElem_append_left hlt]; exact hlpE_g idx hlt
        · have hge : k0 ≤ idx := Nat.le_of_not_lt hlt
          have hoff : idx - k0 < tail.length := by
            have hlen : (pE.1 ++ tail).length = k0 + tail.length := List.length_append
            omega
          rw [show (pE.1 ++ tail)[idx]'hidx = tail[idx - k0]'hoff from by simp only [k0]; exact List.getElem_append_right hge]
          revert hoff; generalize idx - k0 = off; intro hoff
          match off with
          | 0 => exact ⟨hZ1_lp, hN1_lp⟩
          | 1 => exact ⟨trivial, trivial⟩
          | 2 => exact ⟨trivial, trivial⟩
          | 3 | 4 | 8 | 11 => exact ⟨rfl, rfl⟩
          | 5 => exact ⟨hN0_lp, rfl⟩
          | 6 => exact ⟨hE_lp, rfl⟩
          | 7 => exact ⟨hZ0_lp, rfl⟩
          | 9 => exact ⟨hZ1_lp, rfl⟩
          | 10 => exact ⟨hN1_lp, rfl⟩
          | m + 12 => exfalso; simp [tail] at hoff; omega
      let out : WRef n := (.inr (k0 + 11), false)
      have hout : out.wf gs.length := by rw [hgs_eq]; simp [out, tail, WRef.wf, k0]
      let d := compileDag gs hwf out hout
      -- Base ref evaluations inside `gs`.
      have hZ0_gs : ∀ x : Word k n, evalWRef (embed x) gs pZ0.2 = blockVal g x r0 := fun x => by
        have : gs = pZ0.1 ++ (sN0 ++ sZ1 ++ sN1 ++ sE ++ tail) := by
          rw [hgs_eq]
          rw [show pE.1 = pN1.1 ++ sE from hsE, show pN1.1 = pZ1.1 ++ sN1 from hsN1,
              show pZ1.1 = pN0.1 ++ sZ1 from hsZ1, show pN0.1 = pZ0.1 ++ sN0 from hsN0]; simp [List.append_assoc]
        rw [this, evalWRef_append_left _ _ _ hZ0_wf, hZ0_ev x]; rfl
      have hN0_gs : ∀ x : Word k n, evalWRef (embed x) gs pN0.2 = Mk.invP (blockVal g x r0) := fun x => by
        have : gs = pN0.1 ++ (sZ1 ++ sN1 ++ sE ++ tail) := by
          rw [hgs_eq]
          rw [show pE.1 = pN1.1 ++ sE from hsE, show pN1.1 = pZ1.1 ++ sN1 from hsN1,
              show pZ1.1 = pN0.1 ++ sZ1 from hsZ1]; simp [List.append_assoc]
        rw [this, evalWRef_append_left _ _ _ hN0_wf, hN0_ev x]; rfl
      have hZ1_gs : ∀ x : Word k n, evalWRef (embed x) gs pZ1.2 = blockVal g x r1 := fun x => by
        have : gs = pZ1.1 ++ (sN1 ++ sE ++ tail) := by
          rw [hgs_eq]
          rw [show pE.1 = pN1.1 ++ sE from hsE, show pN1.1 = pZ1.1 ++ sN1 from hsN1]; simp [List.append_assoc]
        rw [this, evalWRef_append_left _ _ _ hZ1_wf, hZ1_ev x]; rfl
      have hN1_gs : ∀ x : Word k n, evalWRef (embed x) gs pN1.2 = Mk.invP (blockVal g x r1) := fun x => by
        have : gs = pN1.1 ++ (sE ++ tail) := by
          rw [hgs_eq]; rw [show pE.1 = pN1.1 ++ sE from hsE]; simp [List.append_assoc]
        rw [this, evalWRef_append_left _ _ _ hN1_wf, hN1_ev x]; rfl
      have hE_gs : ∀ x : Word k n, evalWRef (embed x) gs pE.2 = neutVal x v0 vs := fun x => by
        rw [hgs_eq, evalWRef_append_left _ _ _ hE_wf, hE_ev k x]
      have hstep : ∀ (x : Word k n) (off : Nat) (ho : off < 12),
          evalWList (embed x) gs (k0 + off) =
            let gt := tail[off]'ho
            if gt.isJoin then Mk.join (evalWRef (embed x) gs gt.l) (evalWRef (embed x) gs gt.r)
            else Mk.meet (evalWRef (embed x) gs gt.l) (evalWRef (embed x) gs gt.r) := by
        intro x off ho
        have hlt : k0 + off < gs.length := by rw [hgs_eq]; simp [tail, k0]; omega
        rw [evalWList_eq (embed x) gs (k0 + off) hlt]
        have hget : gs[k0 + off]'hlt = tail[off]'ho := by
          simp only [hgs_eq, List.getElem_append_right (Nat.le_add_right k0 off), k0, Nat.add_sub_cancel_left]
        rw [hget]
        have hwf_gt := hwf (k0 + off) hlt; rw [hget] at hwf_gt
        have h1 : evalWRef (embed x) (gs.take (k0 + off)) (tail[off]'ho).l = evalWRef (embed x) gs (tail[off]'ho).l := by
          have hsp : gs = gs.take (k0 + off) ++ gs.drop (k0 + off) := (List.take_append_drop _ _).symm
          conv => rhs; rw [hsp]
          exact (evalWRef_append_left (embed x) (gs.take (k0 + off)) (gs.drop (k0 + off))
            (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]; exact hwf_gt.1)).symm
        have h2 : evalWRef (embed x) (gs.take (k0 + off)) (tail[off]'ho).r = evalWRef (embed x) gs (tail[off]'ho).r := by
          have hsp : gs = gs.take (k0 + off) ++ gs.drop (k0 + off) := (List.take_append_drop _ _).symm
          conv => rhs; rw [hsp]
          exact (evalWRef_append_left (embed x) (gs.take (k0 + off)) (gs.drop (k0 + off))
            (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]; exact hwf_gt.2)).symm
        dsimp only; rw [h1, h2]
      -- Negative Result N1 helper: both cross buckets of Construction J2 have multiplicity 1!
      have hcr_both : ∀ flip : Bool, crossDag (p := 0) g d r0 r1 flip = 1 := by
        intro flip
        rw [crossDag_compileDag_eq g gs hwf out hout r0 r1 flip]
        have hgs_len : gs.length = k0 + 12 := by rw [hgs_eq]; simp [tail, k0]
        rw [hgs_len, countCrossWRange_split g gs r0 r1 flip (Nat.zero_le k0) (by omega)]
        have hpre0 : countCrossWRange g gs r0 r1 flip 0 k0 = 0 := by
          apply countCrossWRange_zero_of_no_joins
          intro idx hidx _ hlt
          simp only [hgs_eq, List.getElem_append_left hlt]
          obtain ⟨m0, hm0, hnj0⟩ := pushMeetW_prefix (blockLitRefs g false r0).2 [] (blockLitRefs g false r0).1
          obtain ⟨m1, hm1, hnj1⟩ := pushMeetW_prefix (blockLitRefs g true r0).2 pZ0.1 (blockLitRefs g true r0).1
          obtain ⟨m2, hm2, hnj2⟩ := pushMeetW_prefix (blockLitRefs g false r1).2 pN0.1 (blockLitRefs g false r1).1
          obtain ⟨m3, hm3, hnj3⟩ := pushMeetW_prefix (blockLitRefs g true r1).2 pZ1.1 (blockLitRefs g true r1).1
          obtain ⟨m4, hm4, hnj4⟩ := pushNeutGuard_no_joins pN1.1 v0 vs
          have hall : ∀ gt ∈ pE.1, gt.isJoin = false := by
            rw [hm4, hm3, hm2, hm1, hm0]; simp only [List.nil_append]
            intro gt hgt
            rcases List.mem_append.mp hgt with h | h
            · rcases List.mem_append.mp h with h | h
              · rcases List.mem_append.mp h with h | h
                · rcases List.mem_append.mp h with h | h
                  · exact hnj0 gt h
                  · exact hnj1 gt h
                · exact hnj2 gt h
              · exact hnj3 gt h
            · exact hnj4 gt h
          exact hall _ (List.getElem_mem hlt)
        rw [hpre0, Nat.zero_add]
        have hZ0_t : evalWRef (embed g.rep) gs pZ0.2 = .atom (g.blockOrbit r0) false := by
          rw [hZ0_gs g.rep, blockVal_eq_of_sameCell g g.rep r0 (sameCell_refl _), embed, g.repCoord_val r0]; rfl
        have hN0_t : evalWRef (embed g.rep) gs pN0.2 = .atom (g.blockOrbit r0) true := by
          rw [hN0_gs g.rep, blockVal_eq_of_sameCell g g.rep r0 (sameCell_refl _), embed, g.repCoord_val r0]; rfl
        have hZ1_t : evalWRef (embed g.rep) gs pZ1.2 = .atom (g.blockOrbit r1) false := by
          rw [hZ1_gs g.rep, blockVal_eq_of_sameCell g g.rep r1 (sameCell_refl _), embed, g.repCoord_val r1]; rfl
        have hN1_t : evalWRef (embed g.rep) gs pN1.2 = .atom (g.blockOrbit r1) true := by
          rw [hN1_gs g.rep, blockVal_eq_of_sameCell g g.rep r1 (sameCell_refl _), embed, g.repCoord_val r1]; rfl
        have hE_t : evalWRef (embed g.rep) gs pE.2 = .neut := by
          rw [hE_gs g.rep]; exact neutVal_eq_neut_of_all_none g.rep v0 vs (fun v hv => g.embed_inB_true (List.mem_filter.mp (by rw [hnl]; exact hv : v ∈ g.neutralList)).2)
        have hu0_t : evalWRef (embed g.rep) gs u0 = .atom (g.blockOrbit r0) false := by simp [u0, evalWRef, Mk.invPBool, embed, g.repCoord_val r0, embedAtom]; rfl
        have hu1_t : evalWRef (embed g.rep) gs u1 = .atom (g.blockOrbit r1) false := by simp [u1, evalWRef, Mk.invPBool, embed, g.repCoord_val r1, embedAtom]; rfl
        have hpu1_t : evalWRef (embed g.rep) gs pu1 = .atom (g.blockOrbit r1) true := by simp [pu1, evalWRef, Mk.invPBool, embed, g.repCoord_val r1, embedAtom, Mk.invP]; rfl
        have h01 : Mk.atom (g.blockOrbit r0) false ≠ .atom (g.blockOrbit r1) false := by
          intro h; injection h with ho _; exact hne01 (Fin.ext (by have := congrArg Fin.val ho; dsimp [Cell.blockOrbit] at this; exact this))
        have h01' : Mk.atom (g.blockOrbit r0) false ≠ .atom (g.blockOrbit r1) true := by
          intro h; injection h with ho _; exact hne01 (Fin.ext (by have := congrArg Fin.val ho; dsimp [Cell.blockOrbit] at this; exact this))
        have h00 : Mk.atom (g.blockOrbit r0) false ≠ .atom (g.blockOrbit r0) true := by intro h; cases h
        have h11 : Mk.atom (g.blockOrbit r1) false ≠ .atom (g.blockOrbit r1) true := by intro h; cases h
        have hv0 : evalWList (embed g.rep) gs k0 = .top := by
          have h := hstep g.rep 0 (by omega); simp only [tail, List.getElem_cons_zero, ite_true, Nat.add_zero] at h
          rw [h, hZ1_t, hN1_t, Mk.join_ne_atoms (.atom (g.blockOrbit r1) false) (.atom (g.blockOrbit r1) true) trivial trivial h11]
        have hv1 : evalWList (embed g.rep) gs (k0 + 1) = .top := by
          have h := hstep g.rep 1 (by omega); simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, ite_true] at h
          rw [h, hu0_t, hu1_t, Mk.join_ne_atoms (.atom (g.blockOrbit r0) false) (.atom (g.blockOrbit r1) false) trivial trivial h01]
        have hv2 : evalWList (embed g.rep) gs (k0 + 2) = .top := by
          have h := hstep g.rep 2 (by omega); simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, ite_true] at h
          rw [h, hu0_t, hpu1_t, Mk.join_ne_atoms (.atom (g.blockOrbit r0) false) (.atom (g.blockOrbit r1) true) trivial trivial h01']
        have hv3 : evalWList (embed g.rep) gs (k0 + 3) = .top := by
          have h := hstep g.rep 3 (by omega); simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool] at h
          rw [h, hv1, hv2, Mk.meet_self]
        have hv4 : evalWList (embed g.rep) gs (k0 + 4) = .top := by
          have h := hstep g.rep 4 (by omega); simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool] at h
          rw [h, hv3, hv0, Mk.meet_self]
        have hv5 : evalWList (embed g.rep) gs (k0 + 5) = .atom (g.blockOrbit r0) true := by
          have h := hstep g.rep 5 (by omega); simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false] at h
          rw [h, hN0_t]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]; rw [hv4, Mk.meet_top_right]
        have hv6 : evalWList (embed g.rep) gs (k0 + 6) = .top := by
          have h := hstep g.rep 6 (by omega); simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, ite_true] at h
          rw [h, hE_t]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
          rw [hv5, Mk.join_ne_atoms .neut (.atom (g.blockOrbit r0) true) trivial trivial (fun h' => nomatch h')]
        have hv7 : evalWList (embed g.rep) gs (k0 + 7) = .atom (g.blockOrbit r0) false := by
          have h := hstep g.rep 7 (by omega); simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false] at h
          rw [h, hZ0_t]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]; rw [hv6, Mk.meet_top_right]
        have hv8 : evalWList (embed g.rep) gs (k0 + 8) = .top := by
          have h := hstep g.rep 8 (by omega); simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, ite_true, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false] at h
          rw [h, hv7, hv5, Mk.join_ne_atoms (.atom (g.blockOrbit r0) false) (.atom (g.blockOrbit r0) true) trivial trivial h00]
        have hv9 : evalWList (embed g.rep) gs (k0 + 9) = .atom (g.blockOrbit r1) false := by
          have h := hstep g.rep 9 (by omega); simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false] at h
          rw [h, hZ1_t]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]; rw [hv8, Mk.meet_top_right]
        have hv10 : evalWList (embed g.rep) gs (k0 + 10) = .atom (g.blockOrbit r1) true := by
          have h := hstep g.rep 10 (by omega); simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false] at h
          rw [h, hN1_t]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]; rw [hv8, Mk.meet_top_right]
        have h12 : ∀ (j : Nat) (hj : j < 12),
            countCrossWRange g gs r0 r1 flip (k0 + j) (k0 + j + 1) =
              if (j = 1 ∧ flip = false) ∨ (j = 2 ∧ flip = true) then 1 else 0 := by
          intro j hj
          rw [countCrossWRange_single g gs r0 r1 flip (k0 + j) (by rw [hgs_len]; omega)]
          have hget : gs[k0 + j]'(by rw [hgs_len]; omega) = tail[j]'hj := by
            simp only [hgs_eq, List.getElem_append_right (Nat.le_add_right k0 j), k0, Nat.add_sub_cancel_left]
          simp only [hget]
          revert hj
          match j with
          | 0 => simp [tail, hZ1_t, hN1_t, isDCrossPair, r0, r1, Cell.blockOrbit]
          | 1 => cases flip <;> simp [tail, hu0_t, hu1_t, isDCrossPair, r0, r1, Cell.blockOrbit]
          | 2 => cases flip <;> simp [tail, hu0_t, hpu1_t, isDCrossPair, r0, r1, Cell.blockOrbit]
          | 3 | 4 | 5 | 7 | 9 | 10 => simp [tail]
          | 6 => simp only [tail, List.getElem_cons_succ, List.getElem_cons_zero, Bool.true_and]; rw [hE_t]; simp [isDCrossPair]
          | 8 => simp [tail, evalWRef, Mk.invPBool, hv7, hv5, isDCrossPair, r0, r1, Cell.blockOrbit]
          | 11 => simp [tail, evalWRef, Mk.invPBool, hv9, hv10, isDCrossPair, r0, r1, Cell.blockOrbit]
          | m + 12 => intro hj; exfalso; omega
        have hsum12 : ∀ (m : Nat) (hm : m ≤ 12),
            countCrossWRange g gs r0 r1 flip k0 (k0 + m) =
              sumNat (fun j => if (j = 1 ∧ flip = false) ∨ (j = 2 ∧ flip = true) then 1 else 0) (List.range m) := by
          intro m; induction m with
          | zero => intro _; unfold countCrossWRange; simp [sumNat]
          | succ m ih =>
              intro hm
              rw [show k0 + (m + 1) = (k0 + m) + 1 by omega,
                  countCrossWRange_split g gs r0 r1 flip (by omega) (by omega : k0 + m ≤ (k0 + m) + 1),
                  ih (by omega), h12 m (by omega), List.range_succ, sumNat_append]
              simp [sumNat]
        rw [hsum12 12 (Nat.le_refl _)]
        cases flip <;> rfl
      refine ⟨d, ?_, compileDag_isLeafP gs hwf hlp out hout rfl, ?_, hcr_both false, hcr_both true⟩
      · -- Exactness of Construction J2.
        have hev : ∀ x : Word k n, evalDag (embed x) d =
            Mk.join
              (Mk.meet (blockVal g x r1)
                (Mk.join
                  (Mk.meet (blockVal g x r0)
                    (Mk.join (neutVal x v0 vs)
                      (Mk.meet (Mk.invP (blockVal g x r0))
                        (Mk.meet (Mk.meet (Mk.join (embed x (g.repCoord r0)) (embed x (g.repCoord r1)))
                                          (Mk.join (embed x (g.repCoord r0)) (Mk.invP (embed x (g.repCoord r1)))))
                                 (Mk.join (blockVal g x r1) (Mk.invP (blockVal g x r1)))))))
                  (Mk.meet (Mk.invP (blockVal g x r0))
                    (Mk.meet (Mk.meet (Mk.join (embed x (g.repCoord r0)) (embed x (g.repCoord r1)))
                                      (Mk.join (embed x (g.repCoord r0)) (Mk.invP (embed x (g.repCoord r1)))))
                             (Mk.join (blockVal g x r1) (Mk.invP (blockVal g x r1)))))))
              (Mk.meet (Mk.invP (blockVal g x r1))
                (Mk.join
                  (Mk.meet (blockVal g x r0)
                    (Mk.join (neutVal x v0 vs)
                      (Mk.meet (Mk.invP (blockVal g x r0))
                        (Mk.meet (Mk.meet (Mk.join (embed x (g.repCoord r0)) (embed x (g.repCoord r1)))
                                          (Mk.join (embed x (g.repCoord r0)) (Mk.invP (embed x (g.repCoord r1)))))
                                 (Mk.join (blockVal g x r1) (Mk.invP (blockVal g x r1)))))))
                  (Mk.meet (Mk.invP (blockVal g x r0))
                    (Mk.meet (Mk.meet (Mk.join (embed x (g.repCoord r0)) (embed x (g.repCoord r1)))
                                      (Mk.join (embed x (g.repCoord r0)) (Mk.invP (embed x (g.repCoord r1)))))
                             (Mk.join (blockVal g x r1) (Mk.invP (blockVal g x r1))))))) := by
          intro x
          have h0 := hstep x 0 (by omega); have h1 := hstep x 1 (by omega); have h2 := hstep x 2 (by omega)
          have h3 := hstep x 3 (by omega); have h4 := hstep x 4 (by omega); have h5 := hstep x 5 (by omega)
          have h6 := hstep x 6 (by omega); have h7 := hstep x 7 (by omega); have h8 := hstep x 8 (by omega)
          have h9 := hstep x 9 (by omega); have h10 := hstep x 10 (by omega); have h11 := hstep x 11 (by omega)
          rw [eval_compileDag]
          simp only [out, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
          simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ite_true, ite_false,
                     Bool.false_eq_true, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
          rw [hZ1_gs x, hN1_gs x] at h0; rw [hN0_gs x] at h5; rw [hE_gs x] at h6
          rw [hZ0_gs x] at h7; rw [hZ1_gs x] at h9; rw [hN1_gs x] at h10
          simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, ite_true, u0, u1, pu1] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
          rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
        apply isExactGuardDag_of_cases
        · intro x hsc; rw [hev x]
          rw [blockVal_eq_of_sameCell g x r0 hsc, blockVal_eq_of_sameCell g x r1 hsc]
          have hE : neutVal x v0 vs = .neut := neutVal_eq_neut_of_all_none x v0 vs (fun v hv => by
            have hvm : v ∈ g.neutralList := by rw [hnl]; exact hv
            exact sameCell_inB_none g x hsc v (List.mem_filter.mp hvm).2)
          obtain ⟨o0, s0, hx0⟩ := sameCell_repCoord_some g x hsc r0
          obtain ⟨o1, s1, hx1⟩ := sameCell_repCoord_some g x hsc r1
          have hne_o : o0 ≠ o1 := sameCell_repCoord_ne_orbit g x hsc hne01 hx0 hx1
          simp only [hE, embed, hx0, hx1, embedAtom, Mk.invP]
          have h00 : Mk.atom o0 s0 ≠ .atom o0 (!s0) := by intro h; injection h with _ hs; cases s0 <;> cases hs
          have h11 : Mk.atom o1 s1 ≠ .atom o1 (!s1) := by intro h; injection h with _ hs; cases s1 <;> cases hs
          have h01 : Mk.atom o0 s0 ≠ .atom o1 s1 := by intro h; injection h with ho _; exact hne_o ho
          have h01' : Mk.atom o0 s0 ≠ .atom o1 (!s1) := by intro h; injection h with ho _; exact hne_o ho
          rw [Mk.join_ne_atoms (.atom o1 s1) (.atom o1 (!s1)) trivial trivial h11,
              Mk.join_ne_atoms (.atom o0 s0) (.atom o1 s1) trivial trivial h01,
              Mk.join_ne_atoms (.atom o0 s0) (.atom o1 (!s1)) trivial trivial h01',
              Mk.meet_self, Mk.meet_self, Mk.meet_top_right,
              Mk.join_ne_atoms .neut (.atom o0 (!s0)) trivial trivial (fun h => nomatch h),
              Mk.meet_top_right, Mk.join_ne_atoms (.atom o0 s0) (.atom o0 (!s0)) trivial trivial h00,
              Mk.meet_top_right, Mk.meet_top_right, Mk.join_ne_atoms (.atom o1 s1) (.atom o1 (!s1)) trivial trivial h11]
        · intro x hdis; rw [hev x]
          rw [blockVal_eq_neut_of_disjoint g x r0 hdis, blockVal_eq_neut_of_disjoint g x r1 hdis]
          simp only [embed, hdis (g.repCoord r0) (g.repCoord_inB_false r0), hdis (g.repCoord r1) (g.repCoord_inB_false r1),
              embedAtom, Mk.invP_neut]
          rcases neutVal_eq_neut_or_bot x v0 vs with h | h <;> rw [h]
          · simp [Mk.join_self, Mk.meet_self]
          · simp [Mk.join_self, Mk.meet_self, Mk.join_bot_left]
        · intro x hns hnd; rw [hev x]
          rcases eval_blockVal_cases g x r1 with ⟨hall1, hbv1⟩ | hbot1
          · rcases eval_blockVal_cases g x r0 with ⟨hall0, hbv0⟩ | hbot0
            · rw [hbv0, hbv1]
              have hcases := word_not_sameCell_not_disjoint_cases g x hns hnd (fun r => by
                rcases hr_all r with rfl | rfl; exact ⟨hall0, hbv0⟩; exact ⟨hall1, hbv1⟩)
              rcases hcases with ⟨ra, rb, hne', o, sa, sb, ha, hb'⟩ | ⟨hdiff, ⟨r_occ, hocc⟩, ⟨r_mis, hmis⟩ | hall_occ⟩
              · -- Orbit merge between `r0` and `r1`!
                have hm01 : ∃ (o' : Fin k) (s0 s1 : Bool),
                    x (g.repCoord r0) = some (o', s0) ∧ x (g.repCoord r1) = some (o', s1) := by
                  rcases hr_all ra with rfl | rfl <;> rcases hr_all rb with rfl | rfl
                  · exact absurd rfl hne'
                  · exact ⟨o, sa, sb, ha, hb'⟩
                  · exact ⟨o, sb, sa, hb', ha⟩
                  · exact absurd rfl hne'
                obtain ⟨o', s0, s1, hx0, hx1⟩ := hm01
                simp only [embed, hx0, hx1, embedAtom, Mk.invP]
                have h00 : Mk.atom o' s0 ≠ .atom o' (!s0) := by intro h; injection h with _ hs; cases s0 <;> cases hs
                have h11 : Mk.atom o' s1 ≠ .atom o' (!s1) := by intro h; injection h with _ hs; cases s1 <;> cases hs
                have hM : Mk.meet (Mk.join (Mk.atom o' s0) (Mk.atom o' s1))
                                  (Mk.join (Mk.atom o' s0) (Mk.atom o' (!s1))) = .atom o' s0 := by
                  by_cases hs : s0 = s1
                  · subst hs; rw [Mk.join_self, Mk.join_ne_atoms (.atom o' s0) (.atom o' (!s0)) trivial trivial h00, Mk.meet_top_right]
                  · have hs1 : s1 = !s0 := by cases s0 <;> cases s1 <;> first | rfl | exact absurd rfl hs
                    subst hs1; simp only [Bool.not_not]
                    rw [Mk.join_ne_atoms (.atom o' s0) (.atom o' (!s0)) trivial trivial h00, Mk.join_self, Mk.meet_top_left]
                rw [hM, Mk.join_ne_atoms (.atom o' s1) (.atom o' (!s1)) trivial trivial h11, Mk.meet_top_right,
                    Mk.meet_ne_atoms (.atom o' (!s0)) (.atom o' s0) trivial trivial h00.symm, Mk.join_bot_right]
                rcases neutVal_eq_neut_or_bot x v0 vs with h | h <;> rw [h]
                · rw [Mk.join_bot_right, Mk.meet_ne_atoms (.atom o' s0) .neut trivial trivial (fun h' => nomatch h'),
                      Mk.meet_bot_right, Mk.meet_bot_right, Mk.join_self]
                · rw [Mk.join_self, Mk.meet_bot_right, Mk.meet_bot_right, Mk.meet_bot_right, Mk.join_self]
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
                      simp only [embed, hx0, h1v, embedAtom, Mk.invP]
                      have h11 : Mk.atom ob.1 ob.2 ≠ .atom ob.1 (!ob.2) := by intro h; injection h with _ hs; revert hs; cases ob.2 <;> decide
                      rw [Mk.join_ne_atoms (.atom ob.1 ob.2) (.atom ob.1 (!ob.2)) trivial trivial h11,
                          Mk.join_ne_atoms .neut (.atom ob.1 ob.2) trivial trivial (fun h => nomatch h),
                          Mk.join_ne_atoms .neut (.atom ob.1 (!ob.2)) trivial trivial (fun h => nomatch h),
                          Mk.meet_self, Mk.meet_self, Mk.meet_top_right]
                      rcases neutVal_eq_neut_or_bot x v0 vs with h | h <;> rw [h]
                      · rw [Mk.join_self, Mk.meet_self, Mk.join_self,
                            Mk.meet_ne_atoms (.atom ob.1 ob.2) .neut trivial trivial (fun h' => nomatch h'),
                            Mk.meet_ne_atoms (.atom ob.1 (!ob.2)) .neut trivial trivial (fun h' => nomatch h'), Mk.join_self]
                      · rw [Mk.join_bot_left, Mk.meet_self, Mk.join_self,
                            Mk.meet_ne_atoms (.atom ob.1 ob.2) .neut trivial trivial (fun h' => nomatch h'),
                            Mk.meet_ne_atoms (.atom ob.1 (!ob.2)) .neut trivial trivial (fun h' => nomatch h'), Mk.join_self]
                · cases h0v : x (g.repCoord r0) with
                  | none => exact absurd h0v hx0
                  | some ob =>
                      simp only [embed, h0v, hx1, embedAtom, Mk.invP]
                      rw [Mk.join_ne_atoms (.atom ob.1 ob.2) .neut trivial trivial (fun h => nomatch h),
                          Mk.join_self, Mk.join_self, Mk.meet_self, Mk.meet_top_left,
                          Mk.meet_ne_atoms (.atom ob.1 (!ob.2)) .neut trivial trivial (fun h => nomatch h),
                          Mk.join_bot_right]
                      rcases neutVal_eq_neut_or_bot x v0 vs with h | h <;> rw [h]
                      · rw [Mk.join_bot_right, Mk.meet_ne_atoms (.atom ob.1 ob.2) .neut trivial trivial (fun h' => nomatch h'),
                            Mk.meet_bot_right]
                      · rw [Mk.join_self, Mk.meet_bot_right, Mk.meet_bot_right]
              · -- All occupied, distinct orbits, so `E = ⊥`!
                cases h0v : x (g.repCoord r0) with
                | none => exact absurd h0v (hall_occ r0)
                | some ob0 =>
                    cases h1v : x (g.repCoord r1) with
                    | none => exact absurd h1v (hall_occ r1)
                    | some ob1 =>
                        have hne_o : ob0.1 ≠ ob1.1 := hdiff r0 r1 hne01 ob0.1 ob0.2 ob1.1 ob1.2 h0v h1v
                        have hE : neutVal x v0 vs = .bot := by
                          rcases all_true_or_false (fun v : Fin n => (x v).isNone) g.neutralList with halln | ⟨v, hvm, hvn⟩
                          · exfalso; apply hns
                            exact sameCell_of_consistent_blocks g x
                              (fun r => by rcases hr_all r with rfl | rfl; exact hall0; exact hall1)
                              hdiff hall_occ
                              (fun v hv => Option.isNone_iff_eq_none.mp (halln v (List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩)))
                          · rw [hnl] at hvm
                            exact neutVal_eq_bot_of_exists_some x v0 vs v hvm (fun h => by simp [h] at hvn)
                        simp only [hE, embed, h0v, h1v, embedAtom, Mk.invP]
                        have h00 : Mk.atom ob0.1 ob0.2 ≠ .atom ob0.1 (!ob0.2) := by intro h; injection h with _ hs; revert hs; cases ob0.2 <;> decide
                        have h11 : Mk.atom ob1.1 ob1.2 ≠ .atom ob1.1 (!ob1.2) := by intro h; injection h with _ hs; revert hs; cases ob1.2 <;> decide
                        have h01a : Mk.atom ob0.1 ob0.2 ≠ .atom ob1.1 ob1.2 := by intro h; injection h with ho _; exact hne_o ho
                        have h01b : Mk.atom ob0.1 ob0.2 ≠ .atom ob1.1 (!ob1.2) := by intro h; injection h with ho _; exact hne_o ho
                        have h10a : Mk.atom ob1.1 ob1.2 ≠ .atom ob0.1 (!ob0.2) := by intro h; injection h with ho _; exact hne_o.symm ho
                        have h10b : Mk.atom ob1.1 (!ob1.2) ≠ .atom ob0.1 (!ob0.2) := by intro h; injection h with ho _; exact hne_o.symm ho
                        rw [Mk.join_ne_atoms (.atom ob1.1 ob1.2) (.atom ob1.1 (!ob1.2)) trivial trivial h11,
                            Mk.join_ne_atoms (.atom ob0.1 ob0.2) (.atom ob1.1 ob1.2) trivial trivial h01a,
                            Mk.join_ne_atoms (.atom ob0.1 ob0.2) (.atom ob1.1 (!ob1.2)) trivial trivial h01b,
                            Mk.meet_self, Mk.meet_self, Mk.meet_top_right, Mk.join_bot_left,
                            Mk.meet_ne_atoms (.atom ob0.1 ob0.2) (.atom ob0.1 (!ob0.2)) trivial trivial h00, Mk.join_bot_left,
                            Mk.meet_ne_atoms (.atom ob1.1 ob1.2) (.atom ob0.1 (!ob0.2)) trivial trivial h10a,
                            Mk.meet_ne_atoms (.atom ob1.1 (!ob1.2)) (.atom ob0.1 (!ob0.2)) trivial trivial h10b, Mk.join_self]
            · -- Block 0 inconsistent: `Q = A = T0 = ⊥ ⇒ G = ⊥`
              rw [hbot0, Mk.invP_bot, Mk.meet_bot_left, Mk.meet_bot_left, Mk.join_self,
                  Mk.meet_bot_right, Mk.meet_bot_right, Mk.join_self]
          · -- Block 1 inconsistent: `Y' = NY' = G = ⊥`
            rw [hbot1, Mk.invP_bot, Mk.meet_bot_left, Mk.join_self]
      · -- Exact size: `2m + h + 8`.
        simp only [d, compileDag, hgs_eq, tail, List.length_append, List.length_cons, List.length_nil]
        rw [show pE.1 = pN1.1 ++ sE from hsE, @List.length_append _ pN1.1 sE,
            show pN1.1 = pZ1.1 ++ sN1 from hsN1, @List.length_append _ pZ1.1 sN1,
            show pZ1.1 = pN0.1 ++ sZ1 from hsZ1, @List.length_append _ pN0.1 sZ1,
            show pN0.1 = pZ0.1 ++ sN0 from hsN0, @List.length_append _ pZ0.1 sN0,
            show pZ0.1 = [] ++ sZ0 from hsZ0, List.nil_append,
            hsZ0l, hsN0l, hsZ1l, hsN1l, hsEl]; omega

/-! ### 5. Construction J3: Frontier Unified `b ≥ 3` Two-Block-Gadget (`D_0 + 5` / `D_0 + 3`) + Negative Result N1 -/

private def cycFin (b : Nat) (hb : 0 < b) (i : Nat) : Fin b := ⟨i % b, Nat.mod_lt i hb⟩

private theorem cycFin_add_ne (b : Nat) (hb : 2 ≤ b) (hb0 : 0 < b) (i : Nat) :
    cycFin b hb0 i ≠ cycFin b hb0 (i + 1) := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [cycFin] at hv
  have hlt := Nat.mod_lt i hb0
  by_cases hlast : i % b + 1 < b
  · have h1 : (i + 1) % b = i % b + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < b), Nat.mod_eq_of_lt hlast]
    omega
  · have h1 : (i + 1) % b = 0 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < b), show i % b + 1 = b by omega, Nat.mod_self]
    omega

/-- Semantic factor value for `F_i = Z_i ∨ (NZ_i ∧ (u_{i+1} ∨ u_{i+2}))` (`2 ≤ i ≤ b - 2`). -/
private def j3FVal {k n : Nat} (g : Cell k n) (x : Word k n) (i : Fin g.blocks) : Mk k :=
  let i1 := cycFin g.blocks g.hblocks_pos (i.val + 1)
  let i2 := cycFin g.blocks g.hblocks_pos (i.val + 2)
  Mk.join (blockVal g x i)
    (Mk.meet (Mk.invP (blockVal g x i)) (Mk.join (embed x (g.repCoord i1)) (embed x (g.repCoord i2))))

/-- Semantic factor value for `F_{b-1}^{rev} = NZ_{b-1} ∨ (Z_{b-1} ∧ (Pu_0 ∨ Pu_1))`. -/
private def j3FRevVal {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (x : Word k n) : Mk k :=
  let rLast : Fin g.blocks := ⟨g.blocks - 1, by omega⟩
  let r0 : Fin g.blocks := ⟨0, by omega⟩
  let r1 : Fin g.blocks := ⟨1, by omega⟩
  Mk.join (Mk.invP (blockVal g x rLast))
    (Mk.meet (blockVal g x rLast)
      (Mk.join (Mk.invP (embed x (g.repCoord r0))) (Mk.invP (embed x (g.repCoord r1)))))

/-- Semantic factor value for `M_i = u_i ∨ Pu_{i+1}` (`1 ≤ i ≤ b - 1`). -/
private def j3MVal {k n : Nat} (g : Cell k n) (x : Word k n) (i : Fin g.blocks) : Mk k :=
  let i1 := cycFin g.blocks g.hblocks_pos (i.val + 1)
  Mk.join (embed x (g.repCoord i)) (Mk.invP (embed x (g.repCoord i1)))

/-- Semantic factor value for `C_{p,r} = u_{p+1} ∨ (Pu_{r+1} ∧ (u_p ∨ u_r))`. -/
private def j3CVal {k n : Nat} (g : Cell k n) (x : Word k n) (p r : Fin g.blocks) : Mk k :=
  let p1 := cycFin g.blocks g.hblocks_pos (p.val + 1)
  let r1 := cycFin g.blocks g.hblocks_pos (r.val + 1)
  Mk.join (embed x (g.repCoord p1))
    (Mk.meet (Mk.invP (embed x (g.repCoord r1)))
      (Mk.join (embed x (g.repCoord p)) (embed x (g.repCoord r))))

/-- Semantic value of the 11-gate two-block finalizer on `(z0, z1, w, eOpt)`. -/
private def j3FinalVal {k : Nat} (z0 z1 w : Mk k) (eOpt : Option (Mk k)) : Mk k :=
  let x' := Mk.meet z0 w
  let n' := Mk.meet (Mk.invP z0) w
  let u := match eOpt with | none => Mk.join x' n' | some e => Mk.join e n'
  let q := Mk.meet (Mk.invP z1) u
  let v := Mk.join z1 q
  let s := Mk.meet n' v
  let a := Mk.join x' s
  let b := Mk.join z1 s
  let c := Mk.join x' q
  Mk.meet (Mk.meet a b) c

/-- Helper: `pushEach` cross-join counting over an appended list of `step` blocks. -/
private theorem countCrossWRange_pushEach {α : Type} {k n : Nat} (g : Cell k n)
    (step : List (WGate n) → α → List (WGate n) × WRef n)
    (cost : α → Nat) (hit : α → Nat)
    (r1 r2 : Fin g.blocks) (flip : Bool)
    (hstep_wf : ∀ gs a, wfWList gs →
      (∃ suf, (step gs a).1 = gs ++ suf ∧ suf.length = cost a) ∧
      wfWList (step gs a).1)
    (hstep_cnt : ∀ (gs gs_all : List (WGate n)) (a : α) (rest : List (WGate n)),
      wfWList gs → gs_all = (step gs a).1 ++ rest →
      countCrossWRange g gs_all r1 r2 flip gs.length (gs.length + cost a) = hit a) :
    (l : List α) → (gs gs_all : List (WGate n)) → (rest : List (WGate n)) →
    wfWList gs → gs_all = (pushEach step gs l).1 ++ rest →
    countCrossWRange g gs_all r1 r2 flip gs.length (gs.length + sumNat cost l) = sumNat hit l
  | [], gs, gs_all, _, _, _ => by
      simp only [sumNat, Nat.add_zero]
      unfold countCrossWRange; simp
  | a :: as, gs, gs_all, rest, hwf, hall => by
      obtain ⟨⟨s1, hs1, hs1l⟩, hwf1⟩ := hstep_wf gs a hwf
      have hlen1 : (step gs a).1.length = gs.length + cost a := by rw [hs1, List.length_append, hs1l]
      -- Find suffix from `pushEach step (step gs a).1 as`.
      have hpe_suf : ∀ (xs : List α) (acc : List (WGate n)), wfWList acc →
          ∃ s, (pushEach step acc xs).1 = acc ++ s ∧ s.length = sumNat cost xs := by
        intro xs; induction xs with
        | nil => intro acc _; exact ⟨[], by simp [pushEach, sumNat]⟩
        | cons y ys ih =>
            intro acc hacc
            obtain ⟨⟨sy, hsy, hsyl⟩, hwfy⟩ := hstep_wf acc y hacc
            obtain ⟨s2, hs2, hs2l⟩ := ih (step acc y).1 hwfy
            exact ⟨sy ++ s2, by simp only [pushEach]; rw [hs2, hsy, List.append_assoc], by simp [sumNat, hsyl, hs2l]⟩
      obtain ⟨s2, hs2, hs2l⟩ := hpe_suf as (step gs a).1 hwf1
      have hall1 : gs_all = (step gs a).1 ++ (s2 ++ rest) := by
        rw [hall]; simp only [pushEach]; rw [hs2, List.append_assoc]
      have h1 := hstep_cnt gs gs_all a (s2 ++ rest) hwf hall1
      have h2 := countCrossWRange_pushEach g step cost hit r1 r2 flip hstep_wf hstep_cnt as (step gs a).1 gs_all rest hwf1 hall
      rw [hlen1] at h2
      simp only [sumNat]
      rw [show gs.length + (cost a + sumNat cost as) = (gs.length + cost a) + sumNat cost as by omega,
          countCrossWRange_split g gs_all r1 r2 flip (Nat.le_add_right _ _) (Nat.le_add_right _ _),
          h1, h2]

/-- Standalone semantic correctness proof for Construction J3 (`b ≥ 3`), factored out to keep
    elaboration fast and completely free of `maxHeartbeats` overrides. -/
private theorem j3Sem_is_exact_guard {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (wFn : Word k n → Mk k) (eFn : Word k n → Option (Mk k))
    (hE_sem : ∀ x : Word k n, match eFn x with
      | none => g.hLen = 0
      | some e => 1 ≤ g.hLen ∧
          (e = .neut ↔ ∀ v : Fin n, g.inB v = true → x v = none) ∧
          (e = .neut ∨ e = .bot))
    (hW_val_mem : ∀ x : Word k n,
      let b := g.blocks
      let cyc (i : Nat) : Fin b := cycFin b g.hblocks_pos i
      let r1 : Fin b := ⟨1, by omega⟩
      let r2 : Fin b := ⟨2, by omega⟩
      let fIdxs : List (Fin b) := (List.finRange (b - 3)).map (fun j => ⟨j.val + 2, by omega⟩)
      let mIdxs : List (Fin b) := (List.finRange (b - 1)).map (fun j => ⟨j.val + 1, by omega⟩)
      let w := wFn x
      (w = Mk.join (embed x (g.repCoord r1)) (embed x (g.repCoord r2)) ∨
       w = Mk.join (embed x (g.repCoord r2)) (embed x (g.repCoord (cyc 3))) ∨
       (∃ i ∈ fIdxs, w = j3FVal g x i) ∨
       w = j3FRevVal g hb x ∨
       (∃ i ∈ mIdxs, w = j3MVal g x i) ∨
       (∃ pr ∈ nonAdjPairs b, w = j3CVal g x pr.1 pr.2) ∨
       w = .bot) ∧
      (Mk.le w (Mk.join (embed x (g.repCoord r1)) (embed x (g.repCoord r2)))) ∧
      (Mk.le w (Mk.join (embed x (g.repCoord r2)) (embed x (g.repCoord (cyc 3))))) ∧
      (∀ i ∈ fIdxs, Mk.le w (j3FVal g x i)) ∧
      (Mk.le w (j3FRevVal g hb x)) ∧
      (∀ i ∈ mIdxs, Mk.le w (j3MVal g x i)) ∧
      (∀ pr ∈ nonAdjPairs b, Mk.le w (j3CVal g x pr.1 pr.2)) ∧
      ((Mk.join (embed x (g.repCoord r1)) (embed x (g.repCoord r2)) = .top ∧
        Mk.join (embed x (g.repCoord r2)) (embed x (g.repCoord (cyc 3))) = .top ∧
        (∀ i ∈ fIdxs, j3FVal g x i = .top) ∧
        j3FRevVal g hb x = .top ∧
        (∀ i ∈ mIdxs, j3MVal g x i = .top) ∧
        (∀ pr ∈ nonAdjPairs b, j3CVal g x pr.1 pr.2 = .top)) → w = .top) ∧
      ((Mk.join (embed x (g.repCoord r1)) (embed x (g.repCoord r2)) = .neut ∧
        Mk.join (embed x (g.repCoord r2)) (embed x (g.repCoord (cyc 3))) = .neut ∧
        (∀ i ∈ fIdxs, j3FVal g x i = .neut) ∧
        j3FRevVal g hb x = .neut ∧
        (∀ i ∈ mIdxs, j3MVal g x i = .neut) ∧
        (∀ pr ∈ nonAdjPairs b, j3CVal g x pr.1 pr.2 = .neut)) → w = .neut))
    (d : Dag n)
    (hev_final : ∀ x : Word k n, evalDag (embed x) d =
      j3FinalVal (blockVal g x ⟨0, by omega⟩) (blockVal g x ⟨1, by omega⟩) (wFn x) (eFn x)) :
    IsExactGuardDag g d := by
  let b := g.blocks
  let cyc (i : Nat) : Fin b := cycFin b g.hblocks_pos i
  let r0 : Fin b := ⟨0, by omega⟩
  let r1 : Fin b := ⟨1, by omega⟩
  let r2 : Fin b := ⟨2, by omega⟩
  let rLast : Fin b := ⟨b - 1, by omega⟩
  let fIdxs : List (Fin b) := (List.finRange (b - 3)).map (fun j => ⟨j.val + 2, by omega⟩)
  let mIdxs : List (Fin b) := (List.finRange (b - 1)).map (fun j => ⟨j.val + 1, by omega⟩)
  apply isExactGuardDag_of_cases
  · -- Case 1: Target (`SameCell x g.rep`) -> `.top`.
    intro x hsc; rw [hev_final x]
    have hbv : ∀ r : Fin b, blockVal g x r = embed x (g.repCoord r) := fun r => blockVal_eq_of_sameCell g x r hsc
    have hne_pair : ∀ ra rb : Fin b, ra ≠ rb → ∀ s1 s2 : Bool,
        Mk.invPBool s1 (embed x (g.repCoord ra)) ≠ Mk.invPBool s2 (embed x (g.repCoord rb)) := by
      intro ra rb hne s1 s2
      obtain ⟨oa, sa, ha⟩ := sameCell_repCoord_some g x hsc ra
      obtain ⟨ob, sb, hb'⟩ := sameCell_repCoord_some g x hsc rb
      have ho := sameCell_repCoord_ne_orbit g x hsc hne ha hb'
      simp only [embed, ha, hb', embedAtom, Mk.invPBool_atom]
      intro h; injection h with h'; exact ho h'
    have hne_self : ∀ ra : Fin b, embed x (g.repCoord ra) ≠ Mk.invP (embed x (g.repCoord ra)) := by
      intro ra; obtain ⟨oa, sa, ha⟩ := sameCell_repCoord_some g x hsc ra
      rw [embed, ha, embedAtom, Mk.invP]; intro h; injection h with _ hs; cases sa <;> cases hs
    have hW_top : wFn x = .top := by
      apply (hW_val_mem x).2.2.2.2.2.2.2.1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Mk.join_ne_atoms _ _ (embed_isCarrierAtom x _) (embed_isCarrierAtom x _) (hne_pair r1 r2 (by intro h; have := congrArg Fin.val h; dsimp [r1, r2] at this; omega) false false)
      · exact Mk.join_ne_atoms _ _ (embed_isCarrierAtom x _) (embed_isCarrierAtom x _) (hne_pair r2 (cyc 3) (by
          have hr2 : r2 = cyc 2 := Fin.ext (by dsimp [r2, cyc, cycFin]; rw [Nat.mod_eq_of_lt (by omega)])
          rw [hr2]; exact cycFin_add_ne b (by omega) g.hblocks_pos 2) false false)
      · intro i _; dsimp only [j3FVal]; rw [hbv i]
        have h12 : cyc (i.val + 1) ≠ cyc (i.val + 2) := cycFin_add_ne b (by omega) g.hblocks_pos (i.val + 1)
        rw [Mk.join_ne_atoms _ _ (embed_isCarrierAtom x _) (embed_isCarrierAtom x _) (hne_pair _ _ h12 false false),
            Mk.meet_top_right, Mk.join_ne_atoms _ _ (embed_isCarrierAtom x _) (isCarrierAtom_invP _ (embed_isCarrierAtom x _)) (hne_self i)]
      · dsimp only [j3FRevVal]; rw [hbv rLast]
        rw [Mk.join_ne_atoms _ _ (isCarrierAtom_invP _ (embed_isCarrierAtom x _)) (isCarrierAtom_invP _ (embed_isCarrierAtom x _))
              (hne_pair r0 r1 (by intro h; have := congrArg Fin.val h; dsimp [r0, r1] at this; omega) true true),
            Mk.meet_top_right, Mk.join_ne_atoms _ _ (isCarrierAtom_invP _ (embed_isCarrierAtom x _)) (embed_isCarrierAtom x _) (hne_self rLast).symm]
      · intro i _; dsimp only [j3MVal]
        have hi1 : i ≠ cyc (i.val + 1) := fun h =>
          cycFin_add_ne b (by omega) g.hblocks_pos i.val
            ((Fin.ext (by dsimp [cyc, cycFin]; rw [Nat.mod_eq_of_lt i.isLt]) : cyc i.val = i).trans h)
        exact Mk.join_ne_atoms _ _ (embed_isCarrierAtom x _) (isCarrierAtom_invP _ (embed_isCarrierAtom x _)) (hne_pair _ _ hi1 false true)
      · intro pr hpr; dsimp only [j3CVal]
        have hlt := (mem_nonAdjPairs_iff pr.1 pr.2).mp hpr
        have hne_pr : pr.1 ≠ pr.2 := fun h => by have := congrArg Fin.val h; omega
        have hne_s : cyc (pr.1.val + 1) ≠ cyc (pr.2.val + 1) := fun h => by
          have := congrArg Fin.val h; dsimp [cyc, cycFin] at this
          have h1 : (pr.1.val + 1) % b = pr.1.val + 1 := Nat.mod_eq_of_lt (by omega)
          by_cases hr : pr.2.val + 1 < b
          · rw [h1, Nat.mod_eq_of_lt hr] at this; omega
          · have hpr2 : pr.2.val + 1 = b := by omega
            rw [h1, hpr2, Nat.mod_self] at this; omega
        rw [Mk.join_ne_atoms _ _ (embed_isCarrierAtom x _) (embed_isCarrierAtom x _) (hne_pair _ _ hne_pr false false),
            Mk.meet_top_right,
            Mk.join_ne_atoms _ _ (embed_isCarrierAtom x _) (isCarrierAtom_invP _ (embed_isCarrierAtom x _)) (hne_pair _ _ hne_s false true)]
    rw [hW_top, hbv r0, hbv r1]
    dsimp only [j3FinalVal]
    rw [Mk.meet_top_right, Mk.meet_top_right]
    have hU_top : (match eFn x with
        | none => Mk.join (embed x (g.repCoord r0)) (Mk.invP (embed x (g.repCoord r0)))
        | some e => Mk.join e (Mk.invP (embed x (g.repCoord r0)))) = .top := by
      have hs := hE_sem x
      cases hpe : eFn x with
      | none => exact Mk.join_ne_atoms _ _ (embed_isCarrierAtom x _) (isCarrierAtom_invP _ (embed_isCarrierAtom x _)) (hne_self r0)
      | some e =>
          rw [hpe] at hs
          have he_n : e = .neut := hs.2.1.mpr (fun v hv => sameCell_inB_none g x hsc v hv)
          obtain ⟨o0, s0, hx0⟩ := sameCell_repCoord_some g x hsc r0
          rw [he_n, embed, hx0, embedAtom, Mk.invP]
          exact Mk.join_ne_atoms .neut (.atom o0 (!s0)) trivial trivial (fun h => nomatch h)
    rw [hU_top, Mk.meet_top_right,
        Mk.join_ne_atoms _ _ (embed_isCarrierAtom x (g.repCoord r1)) (isCarrierAtom_invP _ (embed_isCarrierAtom x (g.repCoord r1))) (hne_self r1),
        Mk.meet_top_right,
        Mk.join_ne_atoms _ _ (embed_isCarrierAtom x (g.repCoord r0)) (isCarrierAtom_invP _ (embed_isCarrierAtom x (g.repCoord r0))) (hne_self r0),
        Mk.join_ne_atoms _ _ (embed_isCarrierAtom x (g.repCoord r1)) (isCarrierAtom_invP _ (embed_isCarrierAtom x (g.repCoord r0))) (hne_pair r1 r0 (by intro h; have := congrArg Fin.val h; dsimp [r0, r1] at this; omega) false true),
        Mk.join_ne_atoms _ _ (embed_isCarrierAtom x (g.repCoord r0)) (isCarrierAtom_invP _ (embed_isCarrierAtom x (g.repCoord r1))) (hne_pair r0 r1 (by intro h; have := congrArg Fin.val h; dsimp [r0, r1] at this; omega) false true),
        Mk.meet_self, Mk.meet_self]
  · -- Case 2: Disjoint support -> `.neut`.
    intro x hdis; rw [hev_final x]
    have hbv : ∀ r : Fin b, blockVal g x r = .neut := fun r => blockVal_eq_neut_of_disjoint g x r hdis
    have hrep : ∀ r : Fin b, embed x (g.repCoord r) = .neut := fun r => by
      rw [embed, hdis (g.repCoord r) (g.repCoord_inB_false r)]; rfl
    have hW_n : wFn x = .neut := by
      apply (hW_val_mem x).2.2.2.2.2.2.2.2
      refine ⟨by simp [hrep, Mk.join_self], by simp [hrep, Mk.join_self],
        fun i _ => by simp [j3FVal, hbv, hrep, Mk.invP_neut, Mk.join_self, Mk.meet_self],
        by simp [j3FRevVal, hbv, hrep, Mk.invP_neut, Mk.join_self, Mk.meet_self],
        fun i _ => by simp [j3MVal, hrep, Mk.invP_neut, Mk.join_self],
        fun pr _ => by simp [j3CVal, hrep, Mk.invP_neut, Mk.join_self, Mk.meet_self]⟩
    rw [hW_n, hbv r0, hbv r1]; dsimp only [j3FinalVal]
    simp only [Mk.invP_neut, Mk.meet_self]
    have hU_n : (match eFn x with
        | none => Mk.join Mk.neut Mk.neut
        | some e => Mk.join e Mk.neut) = .neut := by
      have hs := hE_sem x
      cases hpe : eFn x with
      | none => exact Mk.join_self .neut
      | some e =>
          rw [hpe] at hs
          rcases hs.2.2 with h | h <;> rw [h]
          · exact Mk.join_self .neut
          · exact Mk.join_bot_left .neut
    rw [hU_n]; simp [Mk.meet_self, Mk.join_self]
  · -- Case 3: Required `.bot` (`¬ SameCell x g.rep ∧ ¬ g.disjointSupport x`).
    intro x hns hnd; rw [hev_final x]
    rcases eval_blockVal_cases g x r0 with ⟨hall0, hbv0⟩ | hbot0
    · rcases eval_blockVal_cases g x r1 with ⟨hall1, hbv1⟩ | hbot1
      · rcases all_true_or_false (fun r : Fin b => decide (blockVal g x r ≠ .bot)) (List.finRange b) with hall_ne | ⟨r_bot, _, hr_bot⟩
        · have hall_cons : ∀ r : Fin b, (∀ j ∈ g.blockList r, normVal g x j = embed x (g.repCoord r)) ∧ blockVal g x r = embed x (g.repCoord r) := by
            intro r
            rcases eval_blockVal_cases g x r with h | hb'
            · exact h
            · exact absurd hb' (decide_eq_true_iff.mp (hall_ne r (List.mem_finRange r)))
          have hbv : ∀ r : Fin b, blockVal g x r = embed x (g.repCoord r) := fun r => (hall_cons r).2
          have ⟨hW_mem, hW_J0, hW_J1, hW_F, hW_FR, hW_M, hW_C, _, _⟩ := hW_val_mem x
          have hE_or : ∀ e, eFn x = some e → e = .neut ∨ e = .bot := by
            intro e he; have hs := hE_sem x; rw [he] at hs; exact hs.2.2
          have hjn : ∀ u : Mk k, Mk.join Mk.neut (Mk.meet Mk.neut u) = .neut := fun u => by
            cases u with
            | bot => simp [Mk.meet_bot_right, Mk.join_bot_right]
            | top => simp [Mk.meet_top_right, Mk.join_self]
            | neut => simp [Mk.meet_self, Mk.join_self]
            | atom o s => rw [Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun h => nomatch h), Mk.join_bot_right]
          cases hw : wFn x with
          | bot =>
              dsimp only [j3FinalVal]
              rw [Mk.meet_bot_right, Mk.meet_bot_right]
              simp [Mk.meet_bot_left, Mk.join_self]
          | neut =>
              rw [hbv r0, hbv r1]; dsimp only [j3FinalVal]
              cases hx0 : x (g.repCoord r0) with
              | some ob0 =>
                  simp only [embed, hx0, embedAtom, Mk.invP]
                  rw [Mk.meet_ne_atoms (.atom ob0.1 ob0.2) .neut trivial trivial (fun h => nomatch h),
                      Mk.meet_ne_atoms (.atom ob0.1 (!ob0.2)) .neut trivial trivial (fun h => nomatch h)]
                  simp [Mk.meet_bot_left, Mk.join_self]
              | none =>
                  cases hx1 : x (g.repCoord r1) with
                  | some ob1 =>
                      simp only [embed, hx0, hx1, embedAtom, Mk.invP, Mk.meet_self]
                      have hU_e : (match eFn x with | none => Mk.join Mk.neut Mk.neut | some e => Mk.join e Mk.neut) = .neut := by
                        cases hpm : eFn x with
                        | none => exact Mk.join_self .neut
                        | some e => rcases hE_or e hpm with rfl | rfl; exact Mk.join_self _; exact Mk.join_bot_left _
                      rw [hU_e, Mk.meet_ne_atoms (.atom ob1.1 (!ob1.2)) .neut trivial trivial (fun h => nomatch h),
                          Mk.join_bot_right, Mk.meet_ne_atoms .neut (.atom ob1.1 ob1.2) trivial trivial (fun h => nomatch h),
                          Mk.join_bot_right, Mk.join_bot_right,
                          Mk.meet_ne_atoms .neut (.atom ob1.1 ob1.2) trivial trivial (fun h => nomatch h), Mk.meet_bot_left]
                  | none =>
                      exfalso
                      have hex2 : ∃ j : Fin b, 2 ≤ j.val ∧ x (g.repCoord j) ≠ none := by
                        rcases word_not_sameCell_not_disjoint_cases g x hns hnd hall_cons with
                          ⟨ra, rb, _, _, _, _, ha, _⟩ | ⟨_, ⟨ra, ha⟩, _⟩
                        · have h2 : 2 ≤ ra.val := by
                            by_cases hle : 2 ≤ ra.val
                            · exact hle
                            · exfalso; have : ra = r0 ∨ ra = r1 := by
                                by_cases h0 : ra.val = 0; exact Or.inl (Fin.ext h0); exact Or.inr (Fin.ext (by dsimp [r1]; omega))
                              rcases this with rfl | rfl; rw [hx0] at ha; cases ha; rw [hx1] at ha; cases ha
                          exact ⟨ra, h2, by rw [ha]; intro h; cases h⟩
                        · have h2 : 2 ≤ ra.val := by
                            by_cases hle : 2 ≤ ra.val
                            · exact hle
                            · exfalso; have : ra = r0 ∨ ra = r1 := by
                                by_cases h0 : ra.val = 0; exact Or.inl (Fin.ext h0); exact Or.inr (Fin.ext (by dsimp [r1]; omega))
                              rcases this with rfl | rfl; exact ha hx0; exact ha hx1
                          exact ⟨ra, h2, ha⟩
                      obtain ⟨j0, hj0_2, hj0_ne⟩ := hex2
                      have hmax : ∀ (rem : Nat), (∃ j : Fin b, b - 1 - j.val ≤ rem ∧ 2 ≤ j.val ∧ x (g.repCoord j) ≠ none) →
                          ∃ i : Fin b, 2 ≤ i.val ∧ x (g.repCoord i) ≠ none ∧
                            ∀ j : Fin b, i.val < j.val → x (g.repCoord j) = none := by
                        intro rem; induction rem with
                        | zero => intro ⟨j, hj, h2, hne⟩; exact ⟨j, h2, hne, fun j' hlt => by exfalso; have := j'.isLt; omega⟩
                        | succ rem ih =>
                            intro ⟨j, hj, h2, hne⟩
                            by_cases hex' : (List.finRange b).any (fun u => decide (b - 1 - u.val ≤ rem ∧ 2 ≤ u.val) && !(x (g.repCoord u)).isNone) = true
                            · obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hex'
                              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hu
                              exact ih ⟨u, hu.1.1, hu.1.2, fun h => by simp [h] at hu⟩
                            · refine ⟨j, h2, hne, fun u hlt => ?_⟩
                              cases hxu : x (g.repCoord u) with
                              | none => rfl
                              | some _ =>
                                  exfalso; exact hex' (List.any_eq_true.mpr ⟨u, List.mem_finRange u, by
                                    simp only [hxu, Option.isNone_some, Bool.not_false, Bool.and_true, decide_eq_true_eq]
                                    exact ⟨by omega, by omega⟩⟩)
                      obtain ⟨i, hi2, hine, himax⟩ := hmax b ⟨j0, by omega, hj0_2, hj0_ne⟩
                      clear hmax
                      cases hxi : x (g.repCoord i) with
                      | none => exact absurd hxi hine
                      | some obi =>
                          by_cases hlast : i.val = b - 1
                          · have hi_eq : i = rLast := Fin.ext hlast
                            subst hi_eq
                            have hle := hW_FR; rw [hw] at hle
                            dsimp only [j3FRevVal] at hle
                            rw [hbv rLast] at hle
                            dsimp only [r0, r1] at hx0 hx1
                            simp only [embed, hxi, hx0, hx1, embedAtom, Mk.invP, Mk.join_self] at hle
                            rw [Mk.meet_ne_atoms (.atom obi.1 obi.2) .neut trivial trivial (fun h => nomatch h),
                                Mk.join_bot_right] at hle
                            rcases hle with h | h | h <;> cases h
                          · have hi_lt : i.val < b := i.isLt
                            have hle := hW_F i (List.mem_map.mpr ⟨⟨i.val - 2, by omega⟩, List.mem_finRange _, Fin.ext (by dsimp; omega)⟩); rw [hw] at hle
                            dsimp only [j3FVal] at hle
                            have hi1_n : x (g.repCoord (cycFin g.blocks g.hblocks_pos (i.val + 1))) = none :=
                              himax _ (by dsimp [cycFin]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                            have hi2_n : x (g.repCoord (cycFin g.blocks g.hblocks_pos (i.val + 2))) = none := by
                              by_cases h2 : i.val + 2 < b
                              · exact himax _ (by dsimp [cycFin]; rw [Nat.mod_eq_of_lt h2]; omega)
                              · have : (i.val + 2) % b = 0 := by
                                  have : i.val + 2 = b := by omega
                                  rw [this, Nat.mod_self]
                                have hceq : cycFin g.blocks g.hblocks_pos (i.val + 2) = r0 := Fin.ext this
                                rw [hceq]; exact hx0
                            rw [hbv i] at hle
                            simp only [embed, hxi, hi1_n, hi2_n, embedAtom, Mk.invP, Mk.join_self] at hle
                            rw [Mk.meet_ne_atoms (.atom obi.1 (!obi.2)) .neut trivial trivial (fun h => nomatch h),
                                Mk.join_bot_right] at hle
                            rcases hle with h | h | h <;> cases h
          | top =>
              have htop_of_le : ∀ v : Mk k, Mk.le .top v → v = .top := fun v h => by
                rcases h with h | h | h
                · cases h
                · exact h
                · exact h.symm
              have hJ0_top : Mk.join (embed x (g.repCoord r1)) (embed x (g.repCoord r2)) = .top := htop_of_le _ (hw ▸ hW_J0)
              have hJ1_top : Mk.join (embed x (g.repCoord r2)) (embed x (g.repCoord (cyc 3))) = .top := htop_of_le _ (hw ▸ hW_J1)
              have hF_top : ∀ i ∈ fIdxs, j3FVal g x i = .top := fun i hi => htop_of_le _ (hw ▸ hW_F i hi)
              have hFR_top : j3FRevVal g hb x = .top := htop_of_le _ (hw ▸ hW_FR)
              have hM_top : ∀ i ∈ mIdxs, j3MVal g x i = .top := fun i hi => htop_of_le _ (hw ▸ hW_M i hi)
              have hC_top : ∀ pr ∈ nonAdjPairs b, j3CVal g x pr.1 pr.2 = .top := fun pr hpr => htop_of_le _ (hw ▸ hW_C pr hpr)
              rw [hbv r0, hbv r1]; dsimp only [j3FinalVal]
              rw [Mk.meet_top_right, Mk.meet_top_right]
              have hocc_ge2 : ∀ i : Fin b, 2 ≤ i.val → x (g.repCoord i) ≠ none := by
                intro i hi2 hnone
                by_cases hlast : i.val = b - 1
                · have hi_eq : i = rLast := Fin.ext hlast
                  rw [hi_eq] at hnone
                  dsimp only [j3FRevVal] at hFR_top
                  rw [hbv rLast, embed, hnone, embedAtom, Mk.invP_neut, hjn] at hFR_top; cases hFR_top
                · have hi_lt : i.val < b := i.isLt
                  have hi_in : i ∈ fIdxs := List.mem_map.mpr ⟨⟨i.val - 2, by omega⟩, List.mem_finRange _, Fin.ext (by dsimp; omega)⟩
                  have hft := hF_top i hi_in; dsimp only [j3FVal] at hft
                  rw [hbv i, embed, hnone, embedAtom, Mk.invP_neut, hjn] at hft; cases hft
              cases hx0 : x (g.repCoord r0) with
              | none =>
                  cases hx1 : x (g.repCoord r1) with
                  | none =>
                      exfalso
                      cases hxl : x (g.repCoord rLast) with
                      | none => exact hocc_ge2 rLast (by dsimp [rLast]; omega) hxl
                      | some obl =>
                          dsimp only [j3FRevVal] at hFR_top
                          rw [hbv rLast] at hFR_top
                          dsimp only [r0, r1] at hx0 hx1
                          simp only [embed, hxl, hx0, hx1, embedAtom, Mk.invP, Mk.join_self] at hFR_top
                          rw [Mk.meet_ne_atoms (.atom obl.1 obl.2) .neut trivial trivial (fun h => nomatch h),
                              Mk.join_bot_right] at hFR_top; cases hFR_top
                  | some ob1 =>
                      simp only [embed, hx0, hx1, embedAtom, Mk.invP]
                      have hU_e : (match eFn x with | none => Mk.join Mk.neut Mk.neut | some e => Mk.join e Mk.neut) = .neut := by
                        cases hpm : eFn x with
                        | none => exact Mk.join_self .neut
                        | some e => rcases hE_or e hpm with rfl | rfl; exact Mk.join_self _; exact Mk.join_bot_left _
                      rw [hU_e, Mk.meet_ne_atoms (.atom ob1.1 (!ob1.2)) .neut trivial trivial (fun h => nomatch h),
                          Mk.join_bot_right, Mk.meet_ne_atoms .neut (.atom ob1.1 ob1.2) trivial trivial (fun h => nomatch h),
                          Mk.join_bot_right, Mk.join_bot_right,
                          Mk.meet_ne_atoms .neut (.atom ob1.1 ob1.2) trivial trivial (fun h => nomatch h), Mk.meet_bot_left]
              | some ob0 =>
                  cases hx1 : x (g.repCoord r1) with
                  | none =>
                      simp only [embed, hx0, hx1, embedAtom, Mk.invP]
                      have hne0 : Mk.atom ob0.1 ob0.2 ≠ .atom ob0.1 (!ob0.2) := by intro h; injection h with _ hs; revert hs; cases ob0.2 <;> decide
                      have hU_cases : (match eFn x with
                          | none => Mk.join (Mk.atom ob0.1 ob0.2) (Mk.atom ob0.1 (!ob0.2))
                          | some e => Mk.join e (Mk.atom ob0.1 (!ob0.2))) = .top ∨
                          (match eFn x with
                          | none => Mk.join (Mk.atom ob0.1 ob0.2) (Mk.atom ob0.1 (!ob0.2))
                          | some e => Mk.join e (Mk.atom ob0.1 (!ob0.2))) = .atom ob0.1 (!ob0.2) := by
                        cases hpm : eFn x with
                        | none => exact Or.inl (Mk.join_ne_atoms (.atom ob0.1 ob0.2) (.atom ob0.1 (!ob0.2)) trivial trivial hne0)
                        | some e =>
                            rcases hE_or e hpm with rfl | rfl
                            · exact Or.inl (Mk.join_ne_atoms .neut (.atom ob0.1 (!ob0.2)) trivial trivial (fun h => nomatch h))
                            · exact Or.inr (Mk.join_bot_left _)
                      rcases hU_cases with hU | hU <;> rw [hU]
                      · rw [Mk.meet_top_right, Mk.join_self,
                            Mk.meet_ne_atoms (.atom ob0.1 (!ob0.2)) .neut trivial trivial (fun h => nomatch h),
                            Mk.join_bot_right, Mk.join_bot_right,
                            Mk.meet_ne_atoms (.atom ob0.1 ob0.2) .neut trivial trivial (fun h => nomatch h), Mk.meet_bot_left]
                      · rw [Mk.meet_ne_atoms .neut (.atom ob0.1 (!ob0.2)) trivial trivial (fun h => nomatch h),
                            Mk.join_bot_right,
                            Mk.meet_ne_atoms (.atom ob0.1 (!ob0.2)) .neut trivial trivial (fun h => nomatch h),
                            Mk.join_bot_right, Mk.join_bot_right,
                            Mk.meet_ne_atoms (.atom ob0.1 ob0.2) .neut trivial trivial (fun h => nomatch h), Mk.meet_bot_left]
                  | some ob1 =>
                      have hall_occ : ∀ r : Fin b, x (g.repCoord r) ≠ none := fun r => by
                        by_cases h2 : 2 ≤ r.val
                        · exact hocc_ge2 r h2
                        · have : r = r0 ∨ r = r1 := by
                            by_cases h0 : r.val = 0; exact Or.inl (Fin.ext h0); exact Or.inr (Fin.ext (by dsimp [r1]; omega))
                          rcases this with rfl | rfl; rw [hx0]; intro h; cases h; rw [hx1]; intro h; cases h
                      rcases word_not_sameCell_not_disjoint_cases g x hns hnd hall_cons with
                        ⟨ra, rb, hne', o, sa, sb, ha, hb'⟩ | ⟨hdiff, _, ⟨r_mis, hmis⟩ | _⟩
                      · by_cases hop01 : ob0.1 = ob1.1 ∧ ob0.2 = !ob1.2
                        · simp only [embed, hx0, hx1, embedAtom, Mk.invP, hop01.1, hop01.2, Bool.not_not]
                          have hne1 : Mk.atom ob1.1 (!ob1.2) ≠ .atom ob1.1 ob1.2 := by intro h; injection h with _ hs; revert hs; cases ob1.2 <;> decide
                          have hU_cases : (match eFn x with
                              | none => Mk.join (Mk.atom ob1.1 (!ob1.2)) (Mk.atom ob1.1 ob1.2)
                              | some e => Mk.join e (Mk.atom ob1.1 ob1.2)) = .top ∨
                              (match eFn x with
                              | none => Mk.join (Mk.atom ob1.1 (!ob1.2)) (Mk.atom ob1.1 ob1.2)
                              | some e => Mk.join e (Mk.atom ob1.1 ob1.2)) = .atom ob1.1 ob1.2 := by
                            cases hpm : eFn x with
                            | none => exact Or.inl (Mk.join_ne_atoms (.atom ob1.1 (!ob1.2)) (.atom ob1.1 ob1.2) trivial trivial hne1)
                            | some e =>
                                rcases hE_or e hpm with rfl | rfl
                                · exact Or.inl (Mk.join_ne_atoms .neut (.atom ob1.1 ob1.2) trivial trivial (fun h => nomatch h))
                                · exact Or.inr (Mk.join_bot_left _)
                          rcases hU_cases with hU | hU <;> rw [hU]
                          · rw [Mk.meet_top_right, Mk.join_ne_atoms (.atom ob1.1 ob1.2) (.atom ob1.1 (!ob1.2)) trivial trivial hne1.symm, Mk.meet_top_right,
                                Mk.join_self, Mk.join_self, mk_meet_assoc,
                                Mk.meet_ne_atoms (.atom ob1.1 ob1.2) (.atom ob1.1 (!ob1.2)) trivial trivial hne1.symm, Mk.meet_bot_right]
                          · rw [Mk.meet_ne_atoms (.atom ob1.1 (!ob1.2)) (.atom ob1.1 ob1.2) trivial trivial hne1, Mk.join_bot_right, Mk.meet_self,
                                Mk.join_self, Mk.join_bot_right, mk_meet_assoc,
                                Mk.meet_ne_atoms (.atom ob1.1 ob1.2) (.atom ob1.1 (!ob1.2)) trivial trivial hne1.symm, Mk.meet_bot_right]
                        · exfalso
                          have hno_opp : ∀ p q : Fin b, p ≠ q →
                              (¬ (p = r0 ∧ q = r1)) → (¬ (p = r1 ∧ q = r0)) →
                              embed x (g.repCoord p) ≠ Mk.invP (embed x (g.repCoord q)) := by
                            intro p q hpq hn01 hn10 heq
                            by_cases hadj1 : q = cyc (p.val + 1)
                            · subst hadj1
                              have hp0 : p.val ≠ 0 := fun h => by
                                apply hn01; constructor
                                · exact Fin.ext h
                                · exact Fin.ext (by dsimp [cyc, cycFin, r1]; rw [h]; exact Nat.mod_eq_of_lt (by omega))
                              have hp_lt : p.val < b := p.isLt
                              have hpm : p ∈ mIdxs := List.mem_map.mpr ⟨⟨p.val - 1, by omega⟩, List.mem_finRange _, Fin.ext (by dsimp; omega)⟩
                              have hmt := hM_top p hpm; dsimp only [j3MVal] at hmt
                              rw [heq, Mk.join_self] at hmt
                              have ha' := isCarrierAtom_invP _ (embed_isCarrierAtom x (g.repCoord (cyc (p.val + 1))))
                              rw [hmt] at ha'; cases ha'
                            · by_cases hadj2 : p = cyc (q.val + 1)
                              · subst hadj2
                                have hq0 : q.val ≠ 0 := fun h => by
                                  apply hn10; constructor
                                  · exact Fin.ext (by dsimp [cyc, cycFin, r1]; rw [h]; exact Nat.mod_eq_of_lt (by omega))
                                  · exact Fin.ext h
                                have hq_lt : q.val < b := q.isLt
                                have hqm : q ∈ mIdxs := List.mem_map.mpr ⟨⟨q.val - 1, by omega⟩, List.mem_finRange _, Fin.ext (by dsimp; omega)⟩
                                have hmt := hM_top q hqm; dsimp only [j3MVal] at hmt
                                have heq' : embed x (g.repCoord q) = Mk.invP (embed x (g.repCoord (cyc (q.val + 1)))) := by
                                  rw [heq, Mk.invP_invP]
                                rw [heq', Mk.join_self] at hmt
                                have ha' := isCarrierAtom_invP _ (embed_isCarrierAtom x (g.repCoord (cyc (q.val + 1))))
                                rw [hmt] at ha'; cases ha'
                              · let p' : Fin b := cyc (p.val + b - 1)
                                let q' : Fin b := cyc (q.val + b - 1)
                                have hp'_s : cycFin g.blocks g.hblocks_pos (p'.val + 1) = p := Fin.ext (by
                                  dsimp [p', cyc, cycFin]
                                  by_cases h : p.val = 0
                                  · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega : b - 1 < b), show b - 1 + 1 = b by omega, Nat.mod_self]
                                  · have hp_lt : p.val < b := p.isLt
                                    have hpm1 : (p.val + b - 1) % b = p.val - 1 := by
                                      rw [show p.val + b - 1 = (p.val - 1) + b by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                                    rw [hpm1, show p.val - 1 + 1 = p.val by omega, Nat.mod_eq_of_lt p.isLt])
                                have hq'_s : cycFin g.blocks g.hblocks_pos (q'.val + 1) = q := Fin.ext (by
                                  dsimp [q', cyc, cycFin]
                                  by_cases h : q.val = 0
                                  · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega : b - 1 < b), show b - 1 + 1 = b by omega, Nat.mod_self]
                                  · have hq_lt : q.val < b := q.isLt
                                    have hqm1 : (q.val + b - 1) % b = q.val - 1 := by
                                      rw [show q.val + b - 1 = (q.val - 1) + b by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                                    rw [hqm1, show q.val - 1 + 1 = q.val by omega, Nat.mod_eq_of_lt q.isLt])
                                have hne' : p' ≠ q' := fun h => hpq (by rw [← hp'_s, ← hq'_s, h])
                                have hna1 : q' ≠ cyc (p'.val + 1) := fun h => by
                                  apply hadj1; dsimp only [cyc] at h ⊢; rw [← hq'_s, h, hp'_s]
                                have hna2 : p' ≠ cyc (q'.val + 1) := fun h => by
                                  apply hadj2; dsimp only [cyc] at h ⊢; rw [← hp'_s, h, hq'_s]
                                have hp'_lt : p'.val < b := p'.isLt
                                have hq'_lt : q'.val < b := q'.isLt
                                by_cases hlt : p'.val < q'.val
                                · have hmem : (p', q') ∈ nonAdjPairs b := (mem_nonAdjPairs_iff p' q').mpr ⟨hlt,
                                    fun h => hna1 (Fin.ext (by dsimp [cyc, cycFin]; rw [Nat.mod_eq_of_lt (by omega)]; omega)),
                                    fun h => hna2 (Fin.ext (by dsimp [cyc, cycFin]; rw [show q'.val + 1 = b by omega, Nat.mod_self]; omega))⟩
                                  have hct := hC_top (p', q') hmem; dsimp only [j3CVal] at hct
                                  rw [hp'_s, hq'_s, ← heq, Mk.meet_comm, mk_join_meet_abs] at hct
                                  have ha' := embed_isCarrierAtom x (g.repCoord p)
                                  rw [hct] at ha'; cases ha'
                                · have hgt : q'.val < p'.val := by have := Fin.val_ne_of_ne hne'; omega
                                  have hmem : (q', p') ∈ nonAdjPairs b := (mem_nonAdjPairs_iff q' p').mpr ⟨hgt,
                                    fun h => hna2 (Fin.ext (by dsimp [cyc, cycFin]; rw [Nat.mod_eq_of_lt (by omega)]; omega)),
                                    fun h => hna1 (Fin.ext (by dsimp [cyc, cycFin]; rw [show p'.val + 1 = b by omega, Nat.mod_self]; omega))⟩
                                  have hct := hC_top (q', p') hmem; dsimp only [j3CVal] at hct
                                  have heq' : embed x (g.repCoord q) = Mk.invP (embed x (g.repCoord p)) := by rw [heq, Mk.invP_invP]
                                  rw [hp'_s, hq'_s, ← heq', Mk.meet_comm, mk_join_meet_abs] at hct
                                  have ha' := embed_isCarrierAtom x (g.repCoord q)
                                  rw [hct] at ha'; cases ha'
                          by_cases hs : sa = sb
                          · subst hs
                            have hno_any_opp : ∀ p q : Fin b, embed x (g.repCoord p) ≠ Mk.invP (embed x (g.repCoord q)) := by
                              intro p q
                              by_cases hpq : p = q
                              · subst hpq
                                cases hxp : x (g.repCoord p) with
                                | none => exact absurd hxp (hall_occ p)
                                | some obp => rw [embed, hxp, embedAtom, Mk.invP]; intro h; injection h with _ h'; revert h'; cases obp.2 <;> decide
                              · by_cases h01 : p = r0 ∧ q = r1
                                · simp only [h01.1, h01.2, embed, hx0, hx1, embedAtom, Mk.invP]
                                  intro h; injection h with ho hs'; exact hop01 ⟨ho, hs'⟩
                                · by_cases h10 : p = r1 ∧ q = r0
                                  · simp only [h10.1, h10.2, embed, hx0, hx1, embedAtom, Mk.invP]
                                    intro h; injection h with ho hs'; exact hop01 ⟨ho.symm, by revert hs'; cases ob0.2 <;> cases ob1.2 <;> decide⟩
                                  · exact hno_opp p q hpq h01 h10
                            have hsame_adj : ∀ i : Fin b, embed x (g.repCoord i) = embed x (g.repCoord (cyc (i.val + 1))) → False := by
                              intro i heq
                              by_cases hi0 : i.val = 0
                              · have hi_eq : i = r0 := Fin.ext hi0; subst hi_eq
                                have hc1 : cyc 1 = r1 := Fin.ext (by dsimp [cyc, cycFin, r1]; exact Nat.mod_eq_of_lt (by omega))
                                rw [hc1] at heq
                                dsimp only [j3FRevVal] at hFR_top
                                rw [hbv rLast, heq, Mk.join_self] at hFR_top
                                have hne_l : embed x (g.repCoord rLast) ≠ Mk.invP (embed x (g.repCoord r1)) := hno_any_opp rLast r1
                                rw [Mk.meet_ne_atoms _ _ (embed_isCarrierAtom x _) (isCarrierAtom_invP _ (embed_isCarrierAtom x _)) hne_l,
                                    Mk.join_bot_right] at hFR_top
                                have ha' := isCarrierAtom_invP _ (embed_isCarrierAtom x (g.repCoord rLast))
                                rw [hFR_top] at ha'; cases ha'
                              · by_cases hi1 : i.val = 1
                                · have hi_eq : i = r1 := Fin.ext hi1; subst hi_eq
                                  have hc2 : cyc 2 = r2 := Fin.ext (by dsimp [cyc, cycFin, r2]; exact Nat.mod_eq_of_lt (by omega))
                                  rw [hc2] at heq; rw [heq, Mk.join_self] at hJ0_top
                                  have ha' := embed_isCarrierAtom x (g.repCoord r2); rw [hJ0_top] at ha'; cases ha'
                                · by_cases hi2 : i.val = 2
                                  · have hi_eq : i = r2 := Fin.ext hi2; subst hi_eq
                                    rw [heq, Mk.join_self] at hJ1_top
                                    have ha' := embed_isCarrierAtom x (g.repCoord (cyc 3)); rw [hJ1_top] at ha'; cases ha'
                                  · let p : Fin b := ⟨i.val - 1, by have := i.isLt; dsimp only [b] at this; omega⟩
                                    have hft := hF_top p (List.mem_map.mpr ⟨⟨p.val - 2, by dsimp [p]; have := i.isLt; dsimp only [b] at this; omega⟩, List.mem_finRange _, Fin.ext (by dsimp [p]; omega)⟩); dsimp only [j3FVal] at hft
                                    have hp1 : cycFin g.blocks g.hblocks_pos (p.val + 1) = i := Fin.ext (by dsimp [p, cycFin]; rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt])
                                    have hp2 : cycFin g.blocks g.hblocks_pos (p.val + 2) = cyc (i.val + 1) := Fin.ext (by dsimp [p, cyc, cycFin]; rw [show i.val - 1 + 2 = i.val + 1 by omega])
                                    rw [hbv p, hp1, hp2, heq, Mk.join_self] at hft
                                    have hne_p : Mk.invP (embed x (g.repCoord p)) ≠ embed x (g.repCoord (cyc (i.val + 1))) := (hno_any_opp _ _).symm
                                    rw [Mk.meet_ne_atoms _ _ (isCarrierAtom_invP _ (embed_isCarrierAtom x _)) (embed_isCarrierAtom x _) hne_p,
                                        Mk.join_bot_right] at hft
                                    have ha' := embed_isCarrierAtom x (g.repCoord p); rw [hft] at ha'; cases ha'
                            have heq_ab : embed x (g.repCoord ra) = embed x (g.repCoord rb) := by simp only [embed, ha, hb']
                            have hra_lt : ra.val < b := ra.isLt
                            have hrb_lt : rb.val < b := rb.isLt
                            by_cases hadj1 : rb = cyc (ra.val + 1)
                            · exact hsame_adj ra (hadj1 ▸ heq_ab)
                            · by_cases hadj2 : ra = cyc (rb.val + 1)
                              · exact hsame_adj rb (hadj2 ▸ heq_ab.symm)
                              · by_cases hlt : ra.val < rb.val
                                · have hmem : (ra, rb) ∈ nonAdjPairs b := (mem_nonAdjPairs_iff ra rb).mpr ⟨hlt,
                                    fun h => hadj1 (Fin.ext (by dsimp [cyc, cycFin]; rw [Nat.mod_eq_of_lt (by omega)]; omega)),
                                    fun h => hadj2 (Fin.ext (by dsimp [cyc, cycFin]; rw [show rb.val + 1 = b by omega, Nat.mod_self]; omega))⟩
                                  have hct := hC_top (ra, rb) hmem; dsimp only [j3CVal] at hct
                                  rw [heq_ab, Mk.join_self] at hct
                                  have hne_c : Mk.invP (embed x (g.repCoord (cyc (rb.val + 1)))) ≠ embed x (g.repCoord rb) := (hno_any_opp _ _).symm
                                  rw [Mk.meet_ne_atoms _ _ (isCarrierAtom_invP _ (embed_isCarrierAtom x _)) (embed_isCarrierAtom x _) hne_c,
                                      Mk.join_bot_right] at hct
                                  have ha' := embed_isCarrierAtom x (g.repCoord (cyc (ra.val + 1))); rw [hct] at ha'; cases ha'
                                · have hgt : rb.val < ra.val := by have := Fin.val_ne_of_ne hne'; omega
                                  have hmem : (rb, ra) ∈ nonAdjPairs b := (mem_nonAdjPairs_iff rb ra).mpr ⟨hgt,
                                    fun h => hadj2 (Fin.ext (by dsimp [cyc, cycFin]; rw [Nat.mod_eq_of_lt (by omega)]; omega)),
                                    fun h => hadj1 (Fin.ext (by dsimp [cyc, cycFin]; rw [show ra.val + 1 = b by omega, Nat.mod_self]; omega))⟩
                                  have hct := hC_top (rb, ra) hmem; dsimp only [j3CVal] at hct
                                  rw [← heq_ab, Mk.join_self] at hct
                                  have hne_c : Mk.invP (embed x (g.repCoord (cyc (ra.val + 1)))) ≠ embed x (g.repCoord ra) := (hno_any_opp _ _).symm
                                  rw [Mk.meet_ne_atoms _ _ (isCarrierAtom_invP _ (embed_isCarrierAtom x _)) (embed_isCarrierAtom x _) hne_c,
                                      Mk.join_bot_right] at hct
                                  have ha' := embed_isCarrierAtom x (g.repCoord (cyc (rb.val + 1))); rw [hct] at ha'; cases ha'
                          · have hsb : sb = !sa := by cases sa <;> cases sb <;> first | rfl | exact absurd rfl hs
                            subst hsb
                            have hn01 : ¬ (ra = r0 ∧ rb = r1) := fun ⟨h1, h2⟩ => by
                              rw [h1] at ha; rw [h2] at hb'; rw [hx0] at ha; rw [hx1] at hb'
                              injection ha with ha'; injection hb' with hb''
                              have ho0 : ob0.1 = o := congrArg Prod.fst ha'
                              have hs0 : ob0.2 = sa := congrArg Prod.snd ha'
                              have ho1 : ob1.1 = o := congrArg Prod.fst hb''
                              have hs1 : ob1.2 = !sa := congrArg Prod.snd hb''
                              exact hop01 ⟨ho0.trans ho1.symm, by rw [hs0, hs1, Bool.not_not]⟩
                            have hn10 : ¬ (ra = r1 ∧ rb = r0) := fun ⟨h1, h2⟩ => by
                              rw [h1] at ha; rw [h2] at hb'; rw [hx1] at ha; rw [hx0] at hb'
                              injection ha with ha'; injection hb' with hb''
                              have ho1 : ob1.1 = o := congrArg Prod.fst ha'
                              have hs1 : ob1.2 = sa := congrArg Prod.snd ha'
                              have ho0 : ob0.1 = o := congrArg Prod.fst hb''
                              have hs0 : ob0.2 = !sa := congrArg Prod.snd hb''
                              exact hop01 ⟨ho0.trans ho1.symm, by rw [hs0, hs1]⟩
                            exact hno_opp ra rb hne' hn01 hn10 (by simp only [embed, ha, hb', embedAtom, Mk.invP, Bool.not_not])
                      · exact absurd hmis (hall_occ r_mis)
                      · have hE_bot : eFn x = some .bot := by
                          have hs := hE_sem x
                          cases hpe : eFn x with
                          | none =>
                              exfalso; rw [hpe] at hs; apply hns
                              have hnl0 : g.neutralList.length = 0 := hs
                              exact sameCell_of_consistent_blocks g x (fun r => (hall_cons r).1) hdiff hall_occ
                                (fun v hv => by exfalso; have hpos : 0 < g.neutralList.length := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩); rw [hnl0] at hpos; cases hpos)
                          | some e =>
                              rw [hpe] at hs
                              rcases hs.2.2 with hn | hb'
                              · exfalso; apply hns
                                exact sameCell_of_consistent_blocks g x (fun r => (hall_cons r).1) hdiff hall_occ (hs.2.1.mp hn)
                              · rw [hb']
                        have hne_o : ob0.1 ≠ ob1.1 := hdiff r0 r1 (by intro h; have := congrArg Fin.val h; dsimp [r0, r1] at this; omega) ob0.1 ob0.2 ob1.1 ob1.2 hx0 hx1
                        simp only [hE_bot, embed, hx0, hx1, embedAtom, Mk.invP, Mk.join_bot_left]
                        have h10 : Mk.atom ob1.1 (!ob1.2) ≠ .atom ob0.1 (!ob0.2) := by intro h; injection h with ho _; exact hne_o.symm ho
                        have h01 : Mk.atom ob0.1 (!ob0.2) ≠ .atom ob1.1 ob1.2 := by intro h; injection h with ho _; exact hne_o ho
                        have h01' : Mk.atom ob0.1 ob0.2 ≠ .atom ob1.1 ob1.2 := by intro h; injection h with ho _; exact hne_o ho
                        rw [Mk.meet_ne_atoms (.atom ob1.1 (!ob1.2)) (.atom ob0.1 (!ob0.2)) trivial trivial h10, Mk.join_bot_right,
                            Mk.meet_ne_atoms (.atom ob0.1 (!ob0.2)) (.atom ob1.1 ob1.2) trivial trivial h01, Mk.join_bot_right, Mk.join_bot_right,
                            Mk.meet_ne_atoms (.atom ob0.1 ob0.2) (.atom ob1.1 ob1.2) trivial trivial h01', Mk.meet_bot_left]
          | atom oc sc =>
              let c : Mk k := .atom oc sc
              have hne_c : c ≠ Mk.invP c := by dsimp only [c, Mk.invP]; intro h; injection h with _ hs; cases sc <;> cases hs
              rw [hbv r0, hbv r1]; dsimp only [j3FinalVal]
              have hle_c : ∀ f : Mk k, Mk.le c f → f = c ∨ f = .top := fun f hf => by
                rcases hf with h | h | h
                · dsimp only [c] at h; cases h
                · exact Or.inr h
                · exact Or.inl h.symm
              by_cases hu0_c : embed x (g.repCoord r0) = c
              · rw [hu0_c, Mk.meet_self, Mk.meet_ne_atoms (Mk.invP c) c (isCarrierAtom_invP _ trivial) trivial hne_c.symm,
                    Mk.meet_bot_left, Mk.join_bot_right, Mk.join_bot_right]
                by_cases hu1_c : embed x (g.repCoord r1) = c
                · exfalso
                  have hFR_c := hle_c _ (hw ▸ hW_FR)
                  dsimp only [j3FRevVal] at hFR_c
                  rw [hbv rLast, hu0_c, hu1_c, Mk.join_self] at hFR_c
                  cases hxl : x (g.repCoord rLast) with
                  | none =>
                      rw [embed, hxl, embedAtom, Mk.invP_neut,
                          Mk.meet_ne_atoms .neut (Mk.invP c) trivial (isCarrierAtom_invP _ trivial) (by dsimp [c, Mk.invP]; intro h; cases h),
                          Mk.join_bot_right] at hFR_c
                      rcases hFR_c with h | h
                      · dsimp only [c] at h; cases h
                      · cases h
                  | some obl =>
                      by_cases hl_pc : Mk.atom obl.1 obl.2 = Mk.invP c
                      · have hM_c := hle_c _ (hw ▸ hW_M rLast (List.mem_map.mpr ⟨⟨b - 2, by omega⟩, List.mem_finRange _, Fin.ext (by dsimp [rLast]; omega)⟩))
                        dsimp only [j3MVal] at hM_c
                        have hc0 : cycFin g.blocks g.hblocks_pos (rLast.val + 1) = r0 := Fin.ext (by dsimp [rLast, cycFin, r0]; rw [show b - 1 + 1 = b by omega, Nat.mod_self])
                        rw [hc0, hu0_c, embed, hxl, embedAtom, hl_pc, Mk.join_self] at hM_c
                        rcases hM_c with h | h
                        · exact hne_c h.symm
                        · cases h
                      · rw [embed, hxl, embedAtom, Mk.meet_ne_atoms (.atom obl.1 obl.2) (Mk.invP c) trivial (isCarrierAtom_invP _ trivial) hl_pc,
                            Mk.join_bot_right] at hFR_c
                        rcases hFR_c with h | h
                        · apply hl_pc; rw [← h, Mk.invP_invP]
                        · dsimp [Mk.invP] at h; cases h
                · rw [Mk.meet_ne_atoms c (embed x (g.repCoord r1)) trivial (embed_isCarrierAtom x _) (Ne.symm hu1_c), Mk.meet_bot_left]
              · by_cases hu0_pc : embed x (g.repCoord r0) = Mk.invP c
                · rw [hu0_pc, Mk.invP_invP, Mk.meet_ne_atoms (Mk.invP c) c (isCarrierAtom_invP _ trivial) trivial hne_c.symm,
                      Mk.meet_self, Mk.join_bot_left, Mk.join_bot_left]
                  have hU_c : (match eFn x with | none => c | some e => Mk.join e c) = .top ∨
                              (match eFn x with | none => c | some e => Mk.join e c) = c := by
                    cases hpm : eFn x with
                    | none => exact Or.inr rfl
                    | some e =>
                        rcases hE_or e hpm with rfl | rfl
                        · exact Or.inl (Mk.join_ne_atoms .neut c trivial trivial (fun h => nomatch h))
                        · exact Or.inr (Mk.join_bot_left c)
                  by_cases hu1_pc : embed x (g.repCoord r1) = Mk.invP c
                  · exfalso
                    have hFR_c := hle_c _ (hw ▸ hW_FR)
                    dsimp only [j3FRevVal] at hFR_c
                    rw [hbv rLast, hu0_pc, hu1_pc, Mk.invP_invP, Mk.join_self] at hFR_c
                    cases hxl : x (g.repCoord rLast) with
                    | none =>
                        rw [embed, hxl, embedAtom, Mk.invP_neut,
                            Mk.meet_ne_atoms .neut c trivial trivial (fun h => nomatch h), Mk.join_bot_right] at hFR_c
                        rcases hFR_c with h | h
                        · dsimp only [c] at h; cases h
                        · cases h
                    | some obl =>
                        by_cases hl_c : Mk.atom obl.1 obl.2 = c
                        · by_cases hb3 : b = 3
                          · have hM1 := hle_c _ (hw ▸ hW_M r1 (List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, Fin.ext rfl⟩))
                            dsimp only [j3MVal] at hM1
                            have hc2 : cycFin g.blocks g.hblocks_pos (r1.val + 1) = rLast := Fin.ext (by dsimp [r1, rLast, cycFin]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                            rw [hc2, hu1_pc, embed, hxl, embedAtom, hl_c, Mk.join_self] at hM1
                            rcases hM1 with h | h
                            · exact hne_c h.symm
                            · cases h
                          · let rbm2 : Fin b := ⟨b - 2, by omega⟩
                            have hna : (r0, rbm2) ∈ nonAdjPairs b := (mem_nonAdjPairs_iff r0 rbm2).mpr ⟨by dsimp [r0, rbm2]; omega, by dsimp [r0, rbm2]; omega, by dsimp [r0, rbm2]; omega⟩
                            have hC0 := hle_c _ (hw ▸ hW_C (r0, rbm2) hna)
                            dsimp only [j3CVal] at hC0
                            have hc1 : cycFin g.blocks g.hblocks_pos (r0.val + 1) = r1 := Fin.ext (by dsimp [r0, r1, cycFin]; rw [Nat.mod_eq_of_lt (by omega)])
                            have hcl : cycFin g.blocks g.hblocks_pos (rbm2.val + 1) = rLast := Fin.ext (by dsimp [rbm2, rLast, cycFin]; rw [show b - 2 + 1 = b - 1 by omega, Nat.mod_eq_of_lt (by omega)])
                            rw [hc1, hcl, hu1_pc, embed, hxl, embedAtom, hl_c, Mk.meet_comm, mk_join_meet_abs] at hC0
                            rcases hC0 with h | h
                            · exact hne_c h.symm
                            · dsimp [c, Mk.invP] at h; cases h
                        · rw [embed, hxl, embedAtom, Mk.meet_ne_atoms (.atom obl.1 obl.2) c trivial trivial hl_c, Mk.join_bot_right] at hFR_c
                          have hl_pc : embed x (g.repCoord rLast) = Mk.invP c := by
                            rcases hFR_c with h | h
                            · rw [embed, hxl, embedAtom, ← h, Mk.invP_invP]
                            · dsimp [Mk.invP] at h; cases h
                          by_cases hb3 : b = 3
                          · have hJ0_c := hle_c _ (hw ▸ hW_J0)
                            have hr2l : (⟨2, by omega⟩ : Fin g.blocks) = rLast := Fin.ext (by dsimp [rLast]; omega)
                            rw [hr2l, hu1_pc, hl_pc, Mk.join_self] at hJ0_c
                            rcases hJ0_c with h | h
                            · exact hne_c h.symm
                            · dsimp [c, Mk.invP] at h; cases h
                          · let rbm2 : Fin b := ⟨b - 2, by omega⟩
                            have hF2 := hle_c _ (hw ▸ hW_F rbm2 (List.mem_map.mpr ⟨⟨b - 4, by omega⟩, List.mem_finRange _, Fin.ext (by dsimp [rbm2]; omega)⟩))
                            dsimp only [j3FVal] at hF2
                            have hc1 : cycFin g.blocks g.hblocks_pos (rbm2.val + 1) = rLast := Fin.ext (by dsimp [rbm2, rLast, cycFin]; rw [show b - 2 + 1 = b - 1 by omega, Nat.mod_eq_of_lt (by omega)])
                            have hc2 : cycFin g.blocks g.hblocks_pos (rbm2.val + 2) = r0 := Fin.ext (by dsimp [rbm2, r0, cycFin]; rw [show b - 2 + 2 = b by omega, Nat.mod_self])
                            rw [hbv rbm2, hc1, hc2, hl_pc, hu0_pc, Mk.join_self] at hF2
                            cases hx2 : x (g.repCoord rbm2) with
                            | none =>
                                rw [embed, hx2, embedAtom, Mk.invP_neut,
                                    Mk.meet_ne_atoms .neut (Mk.invP c) trivial (isCarrierAtom_invP _ trivial) (by dsimp [c, Mk.invP]; intro h; cases h),
                                    Mk.join_bot_right] at hF2
                                rcases hF2 with h | h
                                · dsimp only [c] at h; cases h
                                · cases h
                            | some ob2 =>
                                by_cases h2_c : Mk.atom ob2.1 ob2.2 = c
                                · by_cases hb4 : b = 4
                                  · have hM1 := hle_c _ (hw ▸ hW_M r1 (List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, Fin.ext rfl⟩))
                                    dsimp only [j3MVal] at hM1
                                    have h12 : cycFin g.blocks g.hblocks_pos (r1.val + 1) = rbm2 := Fin.ext (by dsimp [r1, rbm2, cycFin]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                                    rw [h12, hu1_pc, embed, hx2, embedAtom, h2_c, Mk.join_self] at hM1
                                    rcases hM1 with h | h
                                    · exact hne_c h.symm
                                    · cases h
                                  · let rbm3 : Fin b := ⟨b - 3, by omega⟩
                                    have hna : (r0, rbm3) ∈ nonAdjPairs b := (mem_nonAdjPairs_iff r0 rbm3).mpr ⟨by dsimp [r0, rbm3]; omega, by dsimp [r0, rbm3]; omega, by dsimp [r0, rbm3]; omega⟩
                                    have hC0 := hle_c _ (hw ▸ hW_C (r0, rbm3) hna)
                                    dsimp only [j3CVal] at hC0
                                    have hc1' : cycFin g.blocks g.hblocks_pos (r0.val + 1) = r1 := Fin.ext (by dsimp [r0, r1, cycFin]; rw [Nat.mod_eq_of_lt (by omega)])
                                    have hc2' : cycFin g.blocks g.hblocks_pos (rbm3.val + 1) = rbm2 := Fin.ext (by dsimp [rbm3, rbm2, cycFin]; rw [show b - 3 + 1 = b - 2 by omega, Nat.mod_eq_of_lt (by omega)])
                                    rw [hc1', hc2', hu1_pc, embed, hx2, embedAtom, h2_c, Mk.meet_comm, mk_join_meet_abs] at hC0
                                    rcases hC0 with h | h
                                    · exact hne_c h.symm
                                    · dsimp [c, Mk.invP] at h; cases h
                                · have hp2_ne : Mk.invP (Mk.atom ob2.1 ob2.2) ≠ Mk.invP c := fun h => h2_c (by rw [← Mk.invP_invP (Mk.atom ob2.1 ob2.2), h, Mk.invP_invP])
                                  rw [embed, hx2, embedAtom, Mk.meet_ne_atoms (Mk.invP (.atom ob2.1 ob2.2)) (Mk.invP c) (isCarrierAtom_invP _ trivial) (isCarrierAtom_invP _ trivial) hp2_ne,
                                      Mk.join_bot_right] at hF2
                                  rcases hF2 with h | h
                                  · exact h2_c h
                                  · cases h
                  · have hpu1_ne_c : Mk.invP (embed x (g.repCoord r1)) ≠ c := fun h => hu1_pc (by rw [← Mk.invP_invP (embed x (g.repCoord r1)), h])
                    rcases hU_c with hU | hU <;> rw [hU]
                    · rw [Mk.meet_top_right]
                      cases hx1 : x (g.repCoord r1) with
                      | none =>
                          rw [embed, hx1, embedAtom, Mk.invP_neut, Mk.join_self,
                              Mk.meet_ne_atoms c .neut trivial trivial (fun h => nomatch h), Mk.meet_bot_left, Mk.meet_bot_left]
                      | some ob1 =>
                          have h11 : Mk.atom ob1.1 ob1.2 ≠ .atom ob1.1 (!ob1.2) := by intro h; injection h with _ hs; revert hs; cases ob1.2 <;> decide
                          rw [embed, hx1, embedAtom, Mk.invP] at hpu1_ne_c ⊢
                          rw [Mk.join_ne_atoms (.atom ob1.1 ob1.2) (.atom ob1.1 (!ob1.2)) trivial trivial h11, Mk.meet_top_right]
                          rw [Mk.join_bot_left, mk_meet_assoc, Mk.meet_comm (Mk.join _ c), ← mk_meet_assoc,
                              Mk.meet_ne_atoms c (.atom ob1.1 (!ob1.2)) trivial trivial hpu1_ne_c.symm, Mk.meet_bot_left]
                    · rw [Mk.meet_ne_atoms (Mk.invP (embed x (g.repCoord r1))) c (isCarrierAtom_invP _ (embed_isCarrierAtom x _)) trivial hpu1_ne_c,
                          Mk.join_self, Mk.meet_bot_right]
                · have hpu0_ne : Mk.invP (embed x (g.repCoord r0)) ≠ c := fun h => hu0_pc (by rw [← Mk.invP_invP (embed x (g.repCoord r0)), h])
                  rw [Mk.meet_ne_atoms (embed x (g.repCoord r0)) c (embed_isCarrierAtom x _) trivial hu0_c,
                      Mk.meet_ne_atoms (Mk.invP (embed x (g.repCoord r0))) c (isCarrierAtom_invP _ (embed_isCarrierAtom x _)) trivial hpu0_ne,
                      Mk.meet_bot_left, Mk.join_self, Mk.meet_bot_left, Mk.meet_bot_left]
        · have hr_bot_eq : blockVal g x r_bot = .bot := by
            have hne := decide_eq_false_iff_not.mp hr_bot
            rcases eval_blockVal_cases g x r_bot with ⟨_, h⟩ | h
            · exfalso; apply hne; rw [h]
              have ha := embed_isCarrierAtom x (g.repCoord r_bot)
              intro hb'; rw [hb'] at ha; cases ha
            · exact h
          have hex_bot : ∃ r : Fin b, 2 ≤ r.val ∧ blockVal g x r = .bot := by
            have h2 : 2 ≤ r_bot.val := by
              by_cases hle : 2 ≤ r_bot.val
              · exact hle
              · exfalso
                have : r_bot = r0 ∨ r_bot = r1 := by
                  by_cases h0 : r_bot.val = 0; exact Or.inl (Fin.ext h0); exact Or.inr (Fin.ext (by dsimp [r1]; omega))
                rcases this with rfl | rfl
                · have ha : (embed x (g.repCoord r0)).isCarrierAtom := embed_isCarrierAtom x _
                  rw [← hbv0, hr_bot_eq] at ha; cases ha
                · have ha : (embed x (g.repCoord r1)).isCarrierAtom := embed_isCarrierAtom x _
                  rw [← hbv1, hr_bot_eq] at ha; cases ha
            exact ⟨r_bot, h2, hr_bot_eq⟩
          obtain ⟨r, hr2, hrbot⟩ := hex_bot
          have hW_bot : wFn x = .bot := by
            have hr_lt : r.val < b := r.isLt
            by_cases hlast : r.val = b - 1
            · have hreq : r = rLast := Fin.ext hlast
              rw [hreq] at hrbot
              have hle := (hW_val_mem x).2.2.2.2.1
              dsimp only [j3FRevVal] at hle; rw [hrbot, Mk.invP_bot, Mk.meet_bot_left, Mk.join_self] at hle
              cases hw' : wFn x with
              | bot => rfl
              | top => rw [hw'] at hle; rcases hle with h | h | h <;> cases h
              | neut => rw [hw'] at hle; rcases hle with h | h | h <;> cases h
              | atom _ _ => rw [hw'] at hle; rcases hle with h | h | h <;> cases h
            · have hle := (hW_val_mem x).2.2.2.1 r (List.mem_map.mpr ⟨⟨r.val - 2, by omega⟩, List.mem_finRange _, Fin.ext (by dsimp; omega)⟩)
              dsimp only [j3FVal] at hle; rw [hrbot, Mk.invP_bot, Mk.meet_bot_left, Mk.join_self] at hle
              cases hw' : wFn x with
              | bot => rfl
              | top => rw [hw'] at hle; rcases hle with h | h | h <;> cases h
              | neut => rw [hw'] at hle; rcases hle with h | h | h <;> cases h
              | atom _ _ => rw [hw'] at hle; rcases hle with h | h | h <;> cases h
          rw [hW_bot]; dsimp only [j3FinalVal]
          simp [Mk.meet_bot_right, Mk.meet_bot_left, Mk.join_self]
      · rw [hbot1]; dsimp only [j3FinalVal]
        simp [Mk.invP_bot, Mk.meet_bot_left, Mk.meet_bot_right, Mk.join_self]
    · rw [hbot0]; dsimp only [j3FinalVal]
      simp [Mk.invP_bot, Mk.meet_bot_left, Mk.join_self]

/-- Standalone bucket-sum identity for Construction J3 Negative Result N1 (`b ≥ 3`):
    every signed cross bucket `(ra, rb, flip)` (`ra < rb`) gets count `2` iff `(0, 1, true)` and `1` otherwise. -/
private theorem j3_bucket_sum_eq (b : Nat) (hb : 3 ≤ b) (hb0 : 0 < b)
    (ra rb : Fin b) (hlt : ra.val < rb.val) (flip : Bool) :
    let cyc (i : Nat) : Fin b := cycFin b hb0 i
    let fIdxs : List (Fin b) := (List.finRange (b - 3)).map (fun j => ⟨j.val + 2, by omega⟩)
    let mIdxs : List (Fin b) := (List.finRange (b - 1)).map (fun j => ⟨j.val + 1, by omega⟩)
    let hitF (i : Fin b) : Nat :=
      if (((cyc (i.val + 1)).val = ra.val ∧ (cyc (i.val + 2)).val = rb.val) ∨
          ((cyc (i.val + 1)).val = rb.val ∧ (cyc (i.val + 2)).val = ra.val)) ∧ flip = false then 1 else 0
    let hitM (i : Fin b) : Nat :=
      if ((i.val = ra.val ∧ (cyc (i.val + 1)).val = rb.val) ∨
          (i.val = rb.val ∧ (cyc (i.val + 1)).val = ra.val)) ∧ flip = true then 1 else 0
    let hitC (pr : Fin b × Fin b) : Nat :=
      (if ((pr.1.val = ra.val ∧ pr.2.val = rb.val) ∨ (pr.1.val = rb.val ∧ pr.2.val = ra.val)) ∧ flip = false then 1 else 0) +
      (if (((cyc (pr.1.val + 1)).val = ra.val ∧ (cyc (pr.2.val + 1)).val = rb.val) ∨
           ((cyc (pr.1.val + 1)).val = rb.val ∧ (cyc (pr.2.val + 1)).val = ra.val)) ∧ flip = true then 1 else 0)
    ((if ((ra.val = 1 ∧ rb.val = 2) ∧ flip = false) then 1 else 0) +
     (if (((ra.val = 2 ∧ rb.val = (3 % b)) ∨ (ra.val = (3 % b) ∧ rb.val = 2)) ∧ flip = false) then 1 else 0)) +
    sumNat hitF fIdxs +
    (if (ra.val = 0 ∧ rb.val = 1) ∧ flip = false then 1 else 0) +
    sumNat hitM mIdxs +
    sumNat hitC (nonAdjPairs b) +
    (if ra.val = 0 ∧ rb.val = 1 ∧ flip = true then 2 else 0) =
      if ra.val = 0 ∧ rb.val = 1 ∧ flip = true then 2 else 1 := by
  intro cyc fIdxs mIdxs hitF hitM hitC
  have hra_lt : ra.val < b := ra.isLt
  have hrb_lt : rb.val < b := rb.isLt
  have hf_nd : fIdxs.Nodup := nodup_map_of_inj _ (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)) _ (List.nodup_finRange _)
  have hm_nd : mIdxs.Nodup := nodup_map_of_inj _ (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)) _ (List.nodup_finRange _)
  have hna_nd : (nonAdjPairs b).Nodup := List.Pairwise.filter _ (allPairs_nodup_of_pairwise _ (finRange_pairwise b))
  have hsum_one : ∀ {α : Type} [DecidableEq α] (P : α → Prop) [DecidablePred P] (l : List α) (x0 : α),
      l.Nodup → x0 ∈ l → (∀ x ∈ l, P x ↔ x = x0) → sumNat (fun x => if P x then 1 else 0) l = 1 := by
    intro _ _ P _ l x0 hnd hx0 hiff
    rw [sumNat_congr _ (fun x => if x = x0 then 1 else 0) l (fun x hx => by
      by_cases h : x = x0
      · have hpx : P x := (hiff x hx).mpr h; subst h; simp [hpx]
      · simp [h, mt (hiff x hx).mp h])]
    exact sumNat_ite_eq_of_mem x0 1 l hnd hx0
  cases flip with
  | false =>
      simp only [Bool.false_eq_true, and_false, ite_false, Nat.add_zero]
      have hm0 : sumNat hitM mIdxs = 0 := (sumNat_eq_zero_iff _ _).mpr (fun _ _ => by simp [hitM])
      have hc_eq : sumNat hitC (nonAdjPairs b) = sumNat (fun pr => if pr = (ra, rb) then 1 else 0) (nonAdjPairs b) := by
        exact sumNat_congr _ (fun pr => if pr = (ra, rb) then 1 else 0) (nonAdjPairs b) (fun pr hpr => by
          have hplt := ((mem_nonAdjPairs_iff pr.1 pr.2).mp hpr).1
          simp only [hitC, Bool.false_eq_true, and_false, ite_false, Nat.add_zero, and_true]
          by_cases h : pr = (ra, rb)
          · subst h; simp
          · have hne' : ¬ ((pr.1.val = ra.val ∧ pr.2.val = rb.val) ∨ (pr.1.val = rb.val ∧ pr.2.val = ra.val)) := by
              intro hor; apply h; rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Prod.ext (Fin.ext h1) (Fin.ext h2)
              · omega
            simp [h, hne'])
      rw [hm0, hc_eq]
      by_cases h01 : ra.val = 0 ∧ rb.val = 1
      · have hna0 : (ra, rb) ∉ nonAdjPairs b := fun h => ((mem_nonAdjPairs_iff ra rb).mp h).2.1 (by omega)
        have hc0' : sumNat (fun pr => if pr = (ra, rb) then 1 else 0) (nonAdjPairs b) = 0 := sumNat_ite_eq_of_not_mem (ra, rb) 1 _ hna0
        have hf0 : sumNat hitF fIdxs = 0 := (sumNat_eq_zero_iff _ _).mpr fun i hi => by
          rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
          have : ¬ (((cyc (j.val + 2 + 1)).val = ra.val ∧ (cyc (j.val + 2 + 2)).val = rb.val) ∨
                    ((cyc (j.val + 2 + 1)).val = rb.val ∧ (cyc (j.val + 2 + 2)).val = ra.val)) := by
            dsimp [cyc, cycFin]
            have h1 : (j.val + 2 + 1) % b = j.val + 3 := Nat.mod_eq_of_lt (by omega)
            rw [h1]; omega
          simp [hitF, this]
        have hj1 : ¬ ((ra.val = 2 ∧ rb.val = 3 % b) ∨ (ra.val = 3 % b ∧ rb.val = 2)) := by omega
        simp [h01, hc0', hf0]
      · by_cases h12 : ra.val = 1 ∧ rb.val = 2
        · have hna0 : (ra, rb) ∉ nonAdjPairs b := fun h => ((mem_nonAdjPairs_iff ra rb).mp h).2.1 (by omega)
          have hc0' : sumNat (fun pr => if pr = (ra, rb) then 1 else 0) (nonAdjPairs b) = 0 := sumNat_ite_eq_of_not_mem (ra, rb) 1 _ hna0
          have hf0 : sumNat hitF fIdxs = 0 := (sumNat_eq_zero_iff _ _).mpr fun i hi => by
            rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
            have : ¬ (((cyc (j.val + 2 + 1)).val = ra.val ∧ (cyc (j.val + 2 + 2)).val = rb.val) ∨
                      ((cyc (j.val + 2 + 1)).val = rb.val ∧ (cyc (j.val + 2 + 2)).val = ra.val)) := by
              dsimp [cyc, cycFin]
              have h1 : (j.val + 2 + 1) % b = j.val + 3 := Nat.mod_eq_of_lt (by omega)
              rw [h1]; omega
            simp [hitF, this]
          have hj1 : ¬ ((ra.val = 2 ∧ rb.val = 3 % b) ∨ (ra.val = 3 % b ∧ rb.val = 2)) := by
            by_cases hb3 : b = 3
            · have h3m : 3 % b = 0 := by rw [hb3]
              rw [h3m]; omega
            · rw [Nat.mod_eq_of_lt (by omega : 3 < b)]; omega
          simp only [hf0, hc0', hj1, h01, false_and, ite_false, Nat.add_zero]
          simp [h12]
        · by_cases h23 : (ra.val = 2 ∧ rb.val = 3 % b) ∨ (ra.val = 3 % b ∧ rb.val = 2)
          · have hna0 : (ra, rb) ∉ nonAdjPairs b := fun h => by
              have hna' := (mem_nonAdjPairs_iff ra rb).mp h
              by_cases hb3 : b = 3
              · have h3m : 3 % b = 0 := by rw [hb3]
                rw [h3m] at h23; rcases h23 with ⟨a, c⟩ | ⟨a, c⟩ <;> omega
              · rw [Nat.mod_eq_of_lt (by omega : 3 < b)] at h23; rcases h23 with ⟨a, c⟩ | ⟨a, c⟩ <;> omega
            have hc0' : sumNat (fun pr => if pr = (ra, rb) then 1 else 0) (nonAdjPairs b) = 0 := sumNat_ite_eq_of_not_mem (ra, rb) 1 _ hna0
            have hf0 : sumNat hitF fIdxs = 0 := (sumNat_eq_zero_iff _ _).mpr fun i hi => by
              rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
              have : ¬ (((cyc (j.val + 2 + 1)).val = ra.val ∧ (cyc (j.val + 2 + 2)).val = rb.val) ∨
                        ((cyc (j.val + 2 + 1)).val = rb.val ∧ (cyc (j.val + 2 + 2)).val = ra.val)) := by
                dsimp [cyc, cycFin]
                have h1 : (j.val + 2 + 1) % b = j.val + 3 := Nat.mod_eq_of_lt (by omega)
                by_cases hb3 : b = 3
                · exfalso; omega
                · rw [Nat.mod_eq_of_lt (by omega : 3 < b)] at h23; rw [h1]
                  rcases h23 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
                  · by_cases hlast : j.val + 2 + 2 < b
                    · rw [Nat.mod_eq_of_lt hlast]; omega
                    · rw [show j.val + 2 + 2 = b by omega, Nat.mod_self]; omega
                  · omega
              simp [hitF, this]
            simp [h01, h12, h23, hc0', hf0]
          · by_cases hadj : rb.val - ra.val = 1 ∨ rb.val - ra.val = b - 1
            · have hb4 : 4 ≤ b := by
                by_cases hle4 : 4 ≤ b
                · exact hle4
                · exfalso; have hb3 : b = 3 := by clear h01 h12 h23 hadj; omega
                  have h3m : 3 % b = 0 := by rw [hb3]
                  rw [h3m] at h23
                  by_cases ha0 : ra.val = 0
                  · by_cases hb1 : rb.val = 1
                    · exact h01 ⟨ha0, hb1⟩
                    · exact h23 (Or.inr ⟨ha0, by clear h01 h12 h23 hadj; omega⟩)
                  · exact h12 ⟨by clear h01 h12 h23 hadj; omega, by clear h01 h12 h23 hadj; omega⟩
              have hna0 : (ra, rb) ∉ nonAdjPairs b := fun h => by
                have hna' := (mem_nonAdjPairs_iff ra rb).mp h; rcases hadj with h1 | h2; exact hna'.2.1 h1; exact hna'.2.2 h2
              have hc0' : sumNat (fun pr => if pr = (ra, rb) then 1 else 0) (nonAdjPairs b) = 0 := sumNat_ite_eq_of_not_mem (ra, rb) 1 _ hna0
              have h3_of_nw : rb.val - ra.val ≠ b - 1 → 3 ≤ ra.val := fun hnw => by
                have hrb1 : rb.val = ra.val + 1 := by rcases hadj with h | h; omega; exact absurd h hnw
                rw [Nat.mod_eq_of_lt (by omega : 3 < b)] at h23
                by_cases hlt3 : ra.val < 3
                · exfalso
                  by_cases ha0 : ra.val = 0
                  · exact h01 ⟨ha0, by clear h01 h12 h23 hadj hnw; omega⟩
                  · by_cases ha1 : ra.val = 1
                    · exact h12 ⟨ha1, by clear h01 h12 h23 hadj hnw; omega⟩
                    · exact h23 (Or.inl ⟨by clear h01 h12 h23 hadj hnw; omega, by clear h01 h12 h23 hadj hnw; omega⟩)
                · clear h01 h12 h23 hadj hnw; omega
              let i0 : Fin b := if rb.val - ra.val = b - 1 then ⟨b - 2, by omega⟩ else ⟨ra.val - 1, by omega⟩
              have hi0_m : i0 ∈ fIdxs := by
                dsimp only [i0]; split
                · exact List.mem_map.mpr ⟨⟨b - 4, by omega⟩, List.mem_finRange _, Fin.ext (by dsimp; omega)⟩
                · rename_i hnw; have h3 := h3_of_nw hnw
                  exact List.mem_map.mpr ⟨⟨ra.val - 3, by omega⟩, List.mem_finRange _, Fin.ext (by dsimp; omega)⟩
              have hf1 : sumNat hitF fIdxs = 1 := by
                apply hsum_one (fun i => (((cyc (i.val + 1)).val = ra.val ∧ (cyc (i.val + 2)).val = rb.val) ∨
                    ((cyc (i.val + 1)).val = rb.val ∧ (cyc (i.val + 2)).val = ra.val)) ∧ false = false) fIdxs i0 hf_nd hi0_m
                intro i hi; rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
                dsimp only [cyc, cycFin, i0]
                have h1 : (j.val + 2 + 1) % b = j.val + 3 := Nat.mod_eq_of_lt (by omega)
                rw [h1]; simp only [and_true]
                by_cases hwrap : rb.val - ra.val = b - 1
                · simp only [hwrap, ite_true]
                  have hra0 : ra.val = 0 := by omega
                  have hrb1 : rb.val = b - 1 := by omega
                  constructor
                  · intro hor; apply Fin.ext; dsimp
                    by_cases hlt2 : j.val + 2 + 2 < b
                    · rw [Nat.mod_eq_of_lt hlt2] at hor; rcases hor with ⟨a, c⟩ | ⟨a, c⟩ <;> omega
                    · clear h01 h12 h23 hadj hor; omega
                  · intro heq; have hjv : j.val + 2 = b - 2 := congrArg Fin.val heq
                    rw [show j.val + 2 + 2 = b by clear h01 h12 h23 hadj; omega, Nat.mod_self]
                    right; exact ⟨by clear h01 h12 h23 hadj; omega, by clear h01 h12 h23 hadj; omega⟩
                · simp only [hwrap, ite_false]
                  have hrb1 : rb.val = ra.val + 1 := by rcases hadj with h | h; omega; exact absurd h hwrap
                  have h3 := h3_of_nw hwrap
                  constructor
                  · intro hor; apply Fin.ext; dsimp
                    by_cases hlt2 : j.val + 2 + 2 < b
                    · rw [Nat.mod_eq_of_lt hlt2] at hor; rcases hor with ⟨a, c⟩ | ⟨a, c⟩ <;> omega
                    · rw [show j.val + 2 + 2 = b by clear h01 h12 h23 hadj hor; omega, Nat.mod_self] at hor
                      rcases hor with ⟨a, c⟩ | ⟨a, c⟩ <;> omega
                  · intro heq; have hjv : j.val + 2 = ra.val - 1 := congrArg Fin.val heq
                    rw [Nat.mod_eq_of_lt (by clear h01 h12 h23 hadj; omega)]
                    left; exact ⟨by clear h01 h12 h23 hadj; omega, by clear h01 h12 h23 hadj; omega⟩
              simp [h01, h12, h23, hc0', hf1]
            · have hna1 : (ra, rb) ∈ nonAdjPairs b := (mem_nonAdjPairs_iff ra rb).mpr ⟨hlt, fun h => hadj (Or.inl h), fun h => hadj (Or.inr h)⟩
              have hc1' : sumNat (fun pr => if pr = (ra, rb) then 1 else 0) (nonAdjPairs b) = 1 := sumNat_ite_eq_of_mem (ra, rb) 1 _ hna_nd hna1
              have hf0 : sumNat hitF fIdxs = 0 := (sumNat_eq_zero_iff _ _).mpr fun i hi => by
                rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
                have : ¬ (((cyc (j.val + 2 + 1)).val = ra.val ∧ (cyc (j.val + 2 + 2)).val = rb.val) ∨
                          ((cyc (j.val + 2 + 1)).val = rb.val ∧ (cyc (j.val + 2 + 2)).val = ra.val)) := by
                  dsimp [cyc, cycFin]
                  have h1 : (j.val + 2 + 1) % b = j.val + 3 := Nat.mod_eq_of_lt (by omega)
                  rw [h1]
                  by_cases hlt2 : j.val + 2 + 2 < b
                  · rw [Nat.mod_eq_of_lt hlt2]; intro hor; rcases hor with ⟨a, c⟩ | ⟨a, c⟩
                    · exact hadj (Or.inl (by omega))
                    · omega
                  · rw [show j.val + 2 + 2 = b by omega, Nat.mod_self]; intro hor; rcases hor with ⟨a, c⟩ | ⟨a, c⟩
                    · omega
                    · exact hadj (Or.inr (by omega))
                simp [hitF, this]
              simp [h01, h12, h23, hc1', hf0]
  | true =>
      have hf0 : sumNat hitF fIdxs = 0 := (sumNat_eq_zero_iff _ _).mpr (fun _ _ => by simp [hitF])
      simp only [Bool.true_eq_false, and_false, ite_false, hf0, Nat.zero_add, and_true]
      by_cases h01 : ra.val = 0 ∧ rb.val = 1
      · have hm0 : sumNat hitM mIdxs = 0 := (sumNat_eq_zero_iff _ _).mpr fun i hi => by
          rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
          have : ¬ ((j.val + 1 = ra.val ∧ (cyc (j.val + 1 + 1)).val = rb.val) ∨
                    (j.val + 1 = rb.val ∧ (cyc (j.val + 1 + 1)).val = ra.val)) := by
            dsimp [cyc, cycFin]
            by_cases hlt2 : j.val + 2 < b
            · rw [show j.val + 1 + 1 = j.val + 2 by omega, Nat.mod_eq_of_lt hlt2]; omega
            · rw [show j.val + 1 + 1 = b by omega, Nat.mod_self]; omega
          simp [hitM, this]
        have hc0 : sumNat hitC (nonAdjPairs b) = 0 := (sumNat_eq_zero_iff _ _).mpr fun pr hpr => by
          have hna' := (mem_nonAdjPairs_iff pr.1 pr.2).mp hpr
          have : ¬ (((cyc (pr.1.val + 1)).val = ra.val ∧ (cyc (pr.2.val + 1)).val = rb.val) ∨
                    ((cyc (pr.1.val + 1)).val = rb.val ∧ (cyc (pr.2.val + 1)).val = ra.val)) := by
            dsimp [cyc, cycFin]
            have h1 : (pr.1.val + 1) % b = pr.1.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [h1]
            by_cases hlt2 : pr.2.val + 1 < b
            · rw [Nat.mod_eq_of_lt hlt2]; omega
            · rw [show pr.2.val + 1 = b by omega, Nat.mod_self]; omega
          simp [hitC, this]
        simp [h01, hm0, hc0]
      · simp only [h01, ite_false, Nat.add_zero]
        by_cases hadj : rb.val - ra.val = 1 ∨ rb.val - ra.val = b - 1
        · have hc0 : sumNat hitC (nonAdjPairs b) = 0 := (sumNat_eq_zero_iff _ _).mpr fun pr hpr => by
            have hna' := (mem_nonAdjPairs_iff pr.1 pr.2).mp hpr
            have : ¬ (((cyc (pr.1.val + 1)).val = ra.val ∧ (cyc (pr.2.val + 1)).val = rb.val) ∨
                      ((cyc (pr.1.val + 1)).val = rb.val ∧ (cyc (pr.2.val + 1)).val = ra.val)) := by
              dsimp [cyc, cycFin]
              have h1 : (pr.1.val + 1) % b = pr.1.val + 1 := Nat.mod_eq_of_lt (by omega)
              rw [h1]
              by_cases hlt2 : pr.2.val + 1 < b
              · rw [Nat.mod_eq_of_lt hlt2]; omega
              · rw [show pr.2.val + 1 = b by omega, Nat.mod_self]; omega
            simp [hitC, this]
          let i0 : Fin b := if rb.val - ra.val = b - 1 then ⟨b - 1, by omega⟩ else ra
          have hi0_m : i0 ∈ mIdxs := by
            dsimp only [i0]; split
            · exact List.mem_map.mpr ⟨⟨b - 2, by omega⟩, List.mem_finRange _, Fin.ext (by dsimp; omega)⟩
            · rename_i hnw
              have hrb1 : rb.val = ra.val + 1 := by rcases hadj with h | h; omega; exact absurd h hnw
              have hra_pos : 1 ≤ ra.val := by
                by_cases h0 : ra.val = 0
                · exfalso; exact h01 ⟨h0, by clear h01 hadj hnw; omega⟩
                · clear h01 hadj hnw; omega
              exact List.mem_map.mpr ⟨⟨ra.val - 1, by clear h01 hadj hnw; omega⟩, List.mem_finRange _, Fin.ext (by dsimp; clear h01 hadj hnw; omega)⟩
          have hm1 : sumNat hitM mIdxs = 1 := by
            apply hsum_one (fun i => ((i.val = ra.val ∧ (cyc (i.val + 1)).val = rb.val) ∨
                (i.val = rb.val ∧ (cyc (i.val + 1)).val = ra.val)) ∧ true = true) mIdxs i0 hm_nd hi0_m
            intro i hi; rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
            dsimp only [cyc, cycFin, i0]; simp only [and_true]
            by_cases hwrap : rb.val - ra.val = b - 1
            · simp only [hwrap, ite_true]
              constructor
              · intro hor; apply Fin.ext; dsimp
                by_cases hlt2 : j.val + 1 + 1 < b
                · rw [Nat.mod_eq_of_lt hlt2] at hor; rcases hor with ⟨a, c⟩ | ⟨a, c⟩ <;> (clear h01 hadj; omega)
                · clear h01 hadj hor; omega
              · intro heq; have hjv : j.val + 1 = b - 1 := congrArg Fin.val heq
                rw [show j.val + 1 + 1 = b by clear h01 hadj; omega, Nat.mod_self]
                right; exact ⟨by clear h01 hadj; omega, by clear h01 hadj; omega⟩
            · simp only [hwrap, ite_false]
              have hrb1 : rb.val = ra.val + 1 := by rcases hadj with h | h; omega; exact absurd h hwrap
              constructor
              · intro hor; apply Fin.ext; dsimp
                by_cases hlt2 : j.val + 1 + 1 < b
                · rw [Nat.mod_eq_of_lt hlt2] at hor; rcases hor with ⟨a, c⟩ | ⟨a, c⟩ <;> (clear h01 hadj; omega)
                · rw [show j.val + 1 + 1 = b by clear h01 hadj hor; omega, Nat.mod_self] at hor
                  rcases hor with ⟨a, c⟩ | ⟨a, c⟩ <;> (clear h01 hadj; omega)
              · intro heq; have hjv : j.val + 1 = ra.val := congrArg Fin.val heq
                rw [Nat.mod_eq_of_lt (by clear h01 hadj; omega)]
                left; exact ⟨by clear h01 hadj; omega, by clear h01 hadj; omega⟩
          rw [hm1, hc0]
        · have hm0 : sumNat hitM mIdxs = 0 := (sumNat_eq_zero_iff _ _).mpr fun i hi => by
            rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
            have : ¬ ((j.val + 1 = ra.val ∧ (cyc (j.val + 1 + 1)).val = rb.val) ∨
                      (j.val + 1 = rb.val ∧ (cyc (j.val + 1 + 1)).val = ra.val)) := by
              dsimp [cyc, cycFin]
              by_cases hlt2 : j.val + 1 + 1 < b
              · rw [Nat.mod_eq_of_lt hlt2]; omega
              · rw [show j.val + 1 + 1 = b by omega, Nat.mod_self]; omega
            simp [hitM, this]
          let preA : Fin b := cyc (ra.val + b - 1)
          let preB : Fin b := cyc (rb.val + b - 1)
          let pr0 : Fin b × Fin b := if preA.val < preB.val then (preA, preB) else (preB, preA)
          have hpreA : (cyc (preA.val + 1)).val = ra.val := by
            dsimp [preA, cyc, cycFin]
            by_cases h0 : ra.val = 0
            · rw [h0]; simp [Nat.mod_eq_of_lt (by omega : b - 1 < b), show b - 1 + 1 = b by omega]
            · rw [show ra.val + b - 1 = (ra.val - 1) + b by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (show ra.val - 1 < b by omega), show ra.val - 1 + 1 = ra.val by omega, Nat.mod_eq_of_lt ra.isLt]
          have hpreB : (cyc (preB.val + 1)).val = rb.val := by
            dsimp [preB, cyc, cycFin]
            rw [show rb.val + b - 1 = (rb.val - 1) + b by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (show rb.val - 1 < b by omega), show rb.val - 1 + 1 = rb.val by omega, Nat.mod_eq_of_lt rb.isLt]
          have hpre_ne : preA.val ≠ preB.val := fun h => by
            have : (cyc (preA.val + 1)).val = (cyc (preB.val + 1)).val := by rw [h]
            rw [hpreA, hpreB] at this; omega
          have hpre_na : pr0 ∈ nonAdjPairs b := by
            have hpreA_val : preA.val = if ra.val = 0 then b - 1 else ra.val - 1 := by
              dsimp [preA, cyc, cycFin]
              by_cases h0 : ra.val = 0
              · simp [h0, Nat.mod_eq_of_lt (by omega : b - 1 < b)]
              · simp only [h0, ite_false]
                rw [show ra.val + b - 1 = (ra.val - 1) + b by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hpreB_val : preB.val = rb.val - 1 := by
              dsimp [preB, cyc, cycFin]
              rw [show rb.val + b - 1 = (rb.val - 1) + b by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            dsimp only [pr0]; split
            · by_cases h0 : ra.val = 0 <;> simp only [h0, ite_true, ite_false] at hpreA_val
              · exact (mem_nonAdjPairs_iff preA preB).mpr ⟨by assumption, by omega, by omega⟩
              · exact (mem_nonAdjPairs_iff preA preB).mpr ⟨by assumption, by omega, by omega⟩
            · by_cases h0 : ra.val = 0 <;> simp only [h0, ite_true, ite_false] at hpreA_val
              · exact (mem_nonAdjPairs_iff preB preA).mpr ⟨by omega, by omega, by omega⟩
              · exact (mem_nonAdjPairs_iff preB preA).mpr ⟨by omega, by omega, by omega⟩
          have hc1 : sumNat hitC (nonAdjPairs b) = 1 := by
            rw [sumNat_congr _ (fun pr => if (((cyc (pr.1.val + 1)).val = ra.val ∧ (cyc (pr.2.val + 1)).val = rb.val) ∨
                  ((cyc (pr.1.val + 1)).val = rb.val ∧ (cyc (pr.2.val + 1)).val = ra.val)) then 1 else 0) (nonAdjPairs b)
                  (fun _ _ => by simp [hitC])]
            apply hsum_one _ (nonAdjPairs b) pr0 hna_nd hpre_na
            intro pr hpr
            have hplt := ((mem_nonAdjPairs_iff pr.1 pr.2).mp hpr).1
            have hcyc_inj : ∀ u v : Fin b, (cyc (u.val + 1)).val = (cyc (v.val + 1)).val → u = v := by
              intro u v heq; dsimp [cyc, cycFin] at heq; apply Fin.ext
              by_cases hu : u.val + 1 < b <;> by_cases hv : v.val + 1 < b
              · rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at heq; omega
              · rw [Nat.mod_eq_of_lt hu, show v.val + 1 = b by omega, Nat.mod_self] at heq; omega
              · rw [show u.val + 1 = b by omega, Nat.mod_self, Nat.mod_eq_of_lt hv] at heq; omega
              · omega
            constructor
            · intro hor; rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hp1 : pr.1 = preA := hcyc_inj pr.1 preA (h1.trans hpreA.symm)
                have hp2 : pr.2 = preB := hcyc_inj pr.2 preB (h2.trans hpreB.symm)
                dsimp only [pr0]; rw [ite_eq_left (by rw [← hp1, ← hp2]; exact hplt)]; exact Prod.ext hp1 hp2
              · have hp1 : pr.1 = preB := hcyc_inj pr.1 preB (h1.trans hpreB.symm)
                have hp2 : pr.2 = preA := hcyc_inj pr.2 preA (h2.trans hpreA.symm)
                dsimp only [pr0]; rw [ite_eq_right (by rw [← hp1, ← hp2]; omega)]; exact Prod.ext hp1 hp2
            · intro heq; subst heq; dsimp only [pr0]
              split
              · exact Or.inl ⟨hpreA, hpreB⟩
              · exact Or.inr ⟨hpreB, hpreA⟩
          rw [hm0, hc1]

/-- Standalone cross-join counter for Construction J3 Stage F (`F_i` loop). -/
private theorem j3_countCross_F {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (pE : List (WGate n)) (getZ getN : Fin g.blocks → WRef n)
    (hgetZ_wf : ∀ r : Fin g.blocks, (getZ r).wf pE.length)
    (hgetN_wf : ∀ r : Fin g.blocks, (getN r).wf pE.length)
    (hgetZ_ev : ∀ r : Fin g.blocks, evalWRef (embed g.rep) pE (getZ r) = blockVal g g.rep r)
    (hgetN_ev : ∀ r : Fin g.blocks, evalWRef (embed g.rep) pE (getN r) = Mk.invP (blockVal g g.rep r))
    (ra rb : Fin g.blocks) (hlt : ra.val < rb.val) (flip : Bool) :
    let cyc (i : Nat) : Fin g.blocks := cycFin g.blocks g.hblocks_pos i
    let uRef (r : Fin g.blocks) (neg : Bool) : WRef n := (.inl (g.repCoord r), neg)
    let stepF (acc : List (WGate n)) (i : Fin g.blocks) : List (WGate n) × WRef n :=
      let k0 := acc.length
      let g0 : WGate n := ⟨true, uRef (cyc (i.val + 1)) false, uRef (cyc (i.val + 2)) false⟩
      let g1 : WGate n := ⟨false, getN i, (.inr k0, false)⟩
      let g2 : WGate n := ⟨true, getZ i, (.inr (k0 + 1), false)⟩
      (acc ++ [g0, g1, g2], (.inr (k0 + 2), false))
    let hitF (i : Fin g.blocks) : Nat :=
      if (((cyc (i.val + 1)).val = ra.val ∧ (cyc (i.val + 2)).val = rb.val) ∨
          ((cyc (i.val + 1)).val = rb.val ∧ (cyc (i.val + 2)).val = ra.val)) ∧ flip = false then 1 else 0
    ∀ (l : List (Fin g.blocks)) (acc gs_all rest : List (WGate n)),
      wfWList acc → (∃ suf0, acc = pE ++ suf0) → gs_all = (pushEach stepF acc l).1 ++ rest →
      countCrossWRange g gs_all ra rb flip acc.length (acc.length + sumNat (fun _ => 3) l) = sumNat hitF l := by
  intro cyc uRef stepF hitF l
  have hcr_atom : ∀ (r1' r2' : Fin g.blocks) (s1 s2 : Bool),
      isDCrossPair ra.val rb.val flip (.atom (g.blockOrbit r1') s1) (.atom (g.blockOrbit r2') s2) =
        decide (((r1'.val = ra.val ∧ r2'.val = rb.val) ∨ (r1'.val = rb.val ∧ r2'.val = ra.val)) ∧ xor s1 s2 = flip) := by
    intro _ _ _ _; rfl
  induction l with
  | nil => intro acc _ _ _ _ _; simp [sumNat, countCrossWRange]
  | cons i is ih =>
      intro acc gs_all rest hwfA ⟨suf0, hsuf0⟩ hall
      have hge : pE.length ≤ acc.length := by rw [hsuf0, List.length_append]; omega
      have hwf1 : wfWList (stepF acc i).1 := by
        dsimp only [stepF]
        have hsp : acc ++ [⟨true, uRef (cyc (i.val + 1)) false, uRef (cyc (i.val + 2)) false⟩,
            ⟨false, getN i, (.inr acc.length, false)⟩,
            ⟨true, getZ i, (.inr (acc.length + 1), false)⟩] =
            ((acc ++ [⟨true, uRef (cyc (i.val + 1)) false, uRef (cyc (i.val + 2)) false⟩]) ++
              [⟨false, getN i, (.inr acc.length, false)⟩]) ++
              [⟨true, getZ i, (.inr (acc.length + 1), false)⟩] := by simp [List.append_assoc]
        rw [hsp]
        have h1 := wfWList_snoc hwfA (gt := ⟨true, uRef (cyc (i.val + 1)) false, uRef (cyc (i.val + 2)) false⟩) trivial trivial
        have h2 := wfWList_snoc h1 (gt := ⟨false, getN i, (.inr acc.length, false)⟩) (WRef.wf_mono (by simp; omega) (hgetN_wf i)) (by simp [WRef.wf])
        exact wfWList_snoc h2 (gt := ⟨true, getZ i, (.inr (acc.length + 1), false)⟩) (WRef.wf_mono (by simp; omega) (hgetZ_wf i)) (by simp [WRef.wf])
      have hlen1 : (stepF acc i).1.length = acc.length + 3 := by simp [stepF]
      have hpe_s : ∃ s2, (pushEach stepF (stepF acc i).1 is).1 = (stepF acc i).1 ++ s2 := by
        have hgen : ∀ (xs : List (Fin g.blocks)) (a0 : List (WGate n)), ∃ s, (pushEach stepF a0 xs).1 = a0 ++ s := by
          intro xs; induction xs with
          | nil => intro a0; exact ⟨[], by simp [pushEach]⟩
          | cons y ys ihy =>
              intro a0; obtain ⟨s', hs'⟩ := ihy (stepF a0 y).1
              exact ⟨[⟨true, uRef (cyc (y.val + 1)) false, uRef (cyc (y.val + 2)) false⟩,
                      ⟨false, getN y, (.inr a0.length, false)⟩,
                      ⟨true, getZ y, (.inr (a0.length + 1), false)⟩] ++ s',
                by simp only [pushEach, stepF] at hs' ⊢; rw [hs', List.append_assoc]⟩
        exact hgen is (stepF acc i).1
      obtain ⟨s2, hs2⟩ := hpe_s
      have hgs_eq : gs_all = acc ++ ([⟨true, uRef (cyc (i.val + 1)) false, uRef (cyc (i.val + 2)) false⟩,
          ⟨false, getN i, (.inr acc.length, false)⟩,
          ⟨true, getZ i, (.inr (acc.length + 1), false)⟩] ++ (s2 ++ rest)) := by
        rw [hall]; simp only [pushEach]; rw [hs2]; simp [stepF, List.append_assoc]
      have hlt3 : acc.length + 2 < gs_all.length := by rw [hgs_eq]; simp
      have hstep_c : countCrossWRange g gs_all ra rb flip acc.length (acc.length + 3) = hitF i := by
        rw [countCrossWRange_split g gs_all ra rb flip (by omega : acc.length ≤ acc.length + 1) (by omega),
            countCrossWRange_split g gs_all ra rb flip (by omega : acc.length + 1 ≤ acc.length + 2) (by omega),
            countCrossWRange_single g gs_all ra rb flip acc.length (by omega),
            countCrossWRange_single g gs_all ra rb flip (acc.length + 1) (by omega),
            countCrossWRange_single g gs_all ra rb flip (acc.length + 2) (by omega)]
        have hg0 : gs_all[acc.length]'(by omega) = ⟨true, uRef (cyc (i.val + 1)) false, uRef (cyc (i.val + 2)) false⟩ := by
          rw [list_getElem_eq_of_eq hgs_eq acc.length (by omega), List.getElem_append_right (Nat.le_refl _)]; simp
        have hg1 : gs_all[acc.length + 1]'(by omega) = ⟨false, getN i, (.inr acc.length, false)⟩ := by
          rw [list_getElem_eq_of_eq hgs_eq (acc.length + 1) (by omega), List.getElem_append_right (by omega)]; simp
        have hg2 : gs_all[acc.length + 2]'(by omega) = ⟨true, getZ i, (.inr (acc.length + 1), false)⟩ := by
          rw [list_getElem_eq_of_eq hgs_eq (acc.length + 2) (by omega), List.getElem_append_right (by omega)]; simp
        have hv0 : evalWList (embed g.rep) gs_all acc.length = .top := by
          rw [evalWList_eq (embed g.rep) gs_all acc.length (by omega), hg0]
          have h1 : evalWRef (embed g.rep) (gs_all.take acc.length) (uRef (cyc (i.val + 1)) false) = .atom (g.blockOrbit (cyc (i.val + 1))) false := by
            simp [uRef, evalWRef, embed, g.repCoord_val, embedAtom]; rfl
          have h2 : evalWRef (embed g.rep) (gs_all.take acc.length) (uRef (cyc (i.val + 2)) false) = .atom (g.blockOrbit (cyc (i.val + 2))) false := by
            simp [uRef, evalWRef, embed, g.repCoord_val, embedAtom]; rfl
          simp only [ite_true, h1, h2]
          have hne12 : Mk.atom (g.blockOrbit (cyc (i.val + 1))) false ≠ .atom (g.blockOrbit (cyc (i.val + 2))) false := by
            intro h; injection h with ho _
            have hv := congrArg Fin.val ho; dsimp [Cell.blockOrbit] at hv
            exact cycFin_add_ne g.blocks (by omega) g.hblocks_pos (i.val + 1) (Fin.ext hv)
          exact Mk.join_ne_atoms _ _ trivial trivial hne12
        have hv1 : evalWList (embed g.rep) gs_all (acc.length + 1) = .atom (g.blockOrbit i) true := by
          rw [evalWList_eq (embed g.rep) gs_all (acc.length + 1) (by omega), hg1]
          simp only [Bool.false_eq_true, ite_false]
          have htake : gs_all.take (acc.length + 1) = acc ++ [⟨true, uRef (cyc (i.val + 1)) false, uRef (cyc (i.val + 2)) false⟩] := by
            rw [hgs_eq, show acc ++ ([⟨true, uRef (cyc (i.val + 1)) false, uRef (cyc (i.val + 2)) false⟩,
                ⟨false, getN i, (.inr acc.length, false)⟩,
                ⟨true, getZ i, (.inr (acc.length + 1), false)⟩] ++ (s2 ++ rest)) =
                (acc ++ [⟨true, uRef (cyc (i.val + 1)) false, uRef (cyc (i.val + 2)) false⟩]) ++
                ([⟨false, getN i, (.inr acc.length, false)⟩, ⟨true, getZ i, (.inr (acc.length + 1), false)⟩] ++ (s2 ++ rest)) by simp [List.append_assoc]]
            rw [List.take_left' (by simp)]
          have hN' : evalWRef (embed g.rep) (gs_all.take (acc.length + 1)) (getN i) = .atom (g.blockOrbit i) true := by
            rw [htake, hsuf0, List.append_assoc, evalWRef_append_left _ _ _ (hgetN_wf i), hgetN_ev i,
                blockVal_eq_of_sameCell g g.rep i (sameCell_refl _), embed, g.repCoord_val i]; rfl
          have h0' : evalWRef (embed g.rep) (gs_all.take (acc.length + 1)) (.inr acc.length, false) = .top := by
            have hsp_g : gs_all = gs_all.take (acc.length + 1) ++ gs_all.drop (acc.length + 1) := (List.take_append_drop _ _).symm
            have hwf_r : WRef.wf (gs_all.take (acc.length + 1)).length ((.inr acc.length, false) : WRef n) := by rw [htake]; simp [WRef.wf]
            have heq := evalWRef_append_left (embed g.rep) (gs_all.take (acc.length + 1)) (gs_all.drop (acc.length + 1)) hwf_r
            rw [← hsp_g] at heq; rw [← heq]; exact hv0
          rw [hN', h0', Mk.meet_top_right]
        have hZ_ga : evalWRef (embed g.rep) gs_all (getZ i) = .atom (g.blockOrbit i) false := by
          rw [hgs_eq, hsuf0, List.append_assoc, evalWRef_append_left _ _ _ (hgetZ_wf i), hgetZ_ev i,
              blockVal_eq_of_sameCell g g.rep i (sameCell_refl _), embed, g.repCoord_val i]; rfl
        have hu_ga : ∀ (r : Fin g.blocks) (neg : Bool), evalWRef (embed g.rep) gs_all (uRef r neg) = .atom (g.blockOrbit r) neg := fun r neg => by
          simp [uRef, evalWRef, embed, g.repCoord_val r, embedAtom, Mk.invPBool_atom]; rfl
        have hint2 : isDCrossPair ra.val rb.val flip (evalWRef (embed g.rep) gs_all (getZ i))
            (evalWRef (embed g.rep) gs_all (.inr (acc.length + 1), false)) = false := by
          rw [hZ_ga]; change isDCrossPair ra.val rb.val flip _ (evalWList (embed g.rep) gs_all (acc.length + 1)) = false
          rw [hv1, hcr_atom]; simp only [decide_eq_false_iff_not]; omega
        simp only [hg0, hg1, hg2, Bool.true_and, Bool.false_and, hu_ga, hcr_atom, hint2, Bool.false_xor]
        dsimp only [hitF]
        by_cases hc : (((cyc (i.val + 1)).val = ra.val ∧ (cyc (i.val + 2)).val = rb.val) ∨
                       ((cyc (i.val + 1)).val = rb.val ∧ (cyc (i.val + 2)).val = ra.val)) ∧ flip = false
        · simp [hc]
        · have hc' : ¬ ((((cyc (i.val + 1)).val = ra.val ∧ (cyc (i.val + 2)).val = rb.val) ∨
                          ((cyc (i.val + 1)).val = rb.val ∧ (cyc (i.val + 2)).val = ra.val)) ∧ false = flip) := by
            intro ⟨h1, h2⟩; exact hc ⟨h1, h2.symm⟩
          simp [hc]
      have h2 := ih (stepF acc i).1 gs_all rest hwf1 ⟨suf0 ++ [⟨true, uRef (cyc (i.val + 1)) false, uRef (cyc (i.val + 2)) false⟩,
          ⟨false, getN i, (.inr acc.length, false)⟩, ⟨true, getZ i, (.inr (acc.length + 1), false)⟩],
          by simp [stepF, hsuf0, List.append_assoc]⟩ hall
      rw [hlen1] at h2
      simp only [sumNat]
      rw [show acc.length + (3 + sumNat (fun _ => 3) is) = (acc.length + 3) + sumNat (fun _ => 3) is by omega,
          countCrossWRange_split g gs_all ra rb flip (b := acc.length + 3) (by omega) (by omega), hstep_c, h2]

/-- Standalone cross-join counter for Construction J3 Stage FR (`F_{b-1}^{rev}`). -/
private theorem j3_countCross_FR {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (pE pF gs_all rest : List (WGate n)) (getZ getN : Fin g.blocks → WRef n)
    (hgetZ_wf : ∀ r : Fin g.blocks, (getZ r).wf pE.length)
    (hgetN_wf : ∀ r : Fin g.blocks, (getN r).wf pE.length)
    (hgetZ_ev : ∀ r : Fin g.blocks, evalWRef (embed g.rep) pE (getZ r) = blockVal g g.rep r)
    (hgetN_ev : ∀ r : Fin g.blocks, evalWRef (embed g.rep) pE (getN r) = Mk.invP (blockVal g g.rep r))
    (hsuf : ∃ s, pF = pE ++ s)
    (ra rb : Fin g.blocks) (hlt : ra.val < rb.val) (flip : Bool)
    (hsp : gs_all = pF ++ ([⟨true, (.inl (g.repCoord ⟨0, g.hblocks_pos⟩), true), (.inl (g.repCoord ⟨1, by omega⟩), true)⟩,
        ⟨false, getZ ⟨g.blocks - 1, by omega⟩, (.inr pF.length, false)⟩,
        ⟨true, getN ⟨g.blocks - 1, by omega⟩, (.inr (pF.length + 1), false)⟩] ++ rest)) :
    countCrossWRange g gs_all ra rb flip pF.length (pF.length + 3) =
      if (ra.val = 0 ∧ rb.val = 1) ∧ flip = false then 1 else 0 := by
  let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  let r1 : Fin g.blocks := ⟨1, by omega⟩
  let rLast : Fin g.blocks := ⟨g.blocks - 1, by omega⟩
  let uRef (r : Fin g.blocks) (neg : Bool) : WRef n := (.inl (g.repCoord r), neg)
  have hcr_atom : ∀ (r1' r2' : Fin g.blocks) (s1 s2 : Bool),
      isDCrossPair ra.val rb.val flip (.atom (g.blockOrbit r1') s1) (.atom (g.blockOrbit r2') s2) =
        decide (((r1'.val = ra.val ∧ r2'.val = rb.val) ∨ (r1'.val = rb.val ∧ r2'.val = ra.val)) ∧ xor s1 s2 = flip) := by
    intro _ _ _ _; rfl
  have hlt3 : pF.length + 2 < gs_all.length := by rw [hsp]; simp
  rw [countCrossWRange_split g gs_all ra rb flip (by omega : pF.length ≤ pF.length + 1) (by omega),
      countCrossWRange_split g gs_all ra rb flip (by omega : pF.length + 1 ≤ pF.length + 2) (by omega),
      countCrossWRange_single g gs_all ra rb flip pF.length (by omega),
      countCrossWRange_single g gs_all ra rb flip (pF.length + 1) (by omega),
      countCrossWRange_single g gs_all ra rb flip (pF.length + 2) (by omega)]
  have hg0 : gs_all[pF.length]'(by omega) = ⟨true, uRef r0 true, uRef r1 true⟩ := by
    rw [list_getElem_eq_of_eq hsp pF.length (by omega), List.getElem_append_right (Nat.le_refl _)]; simp [uRef, r0, r1]
  have hg1 : gs_all[pF.length + 1]'(by omega) = ⟨false, getZ rLast, (.inr pF.length, false)⟩ := by
    rw [list_getElem_eq_of_eq hsp (pF.length + 1) (by omega), List.getElem_append_right (by omega)]; simp [rLast]
  have hg2 : gs_all[pF.length + 2]'(by omega) = ⟨true, getN rLast, (.inr (pF.length + 1), false)⟩ := by
    rw [list_getElem_eq_of_eq hsp (pF.length + 2) (by omega), List.getElem_append_right (by omega)]; simp [rLast]
  have hv0 : evalWList (embed g.rep) gs_all pF.length = .top := by
    rw [evalWList_eq (embed g.rep) gs_all pF.length (by omega), hg0]
    simp only [ite_true, uRef, evalWRef, embed, g.repCoord_val, embedAtom, Mk.invPBool_atom]
    exact Mk.join_ne_atoms _ _ trivial trivial (by intro h; injection h with ho _; have := congrArg Fin.val ho; dsimp [r0, r1, Cell.blockOrbit] at this; omega)
  obtain ⟨s0, hs0⟩ := hsuf
  have hv1 : evalWList (embed g.rep) gs_all (pF.length + 1) = .atom (g.blockOrbit rLast) false := by
    rw [evalWList_eq (embed g.rep) gs_all (pF.length + 1) (by omega), hg1]
    simp only [Bool.false_eq_true, ite_false]
    have htake : gs_all.take (pF.length + 1) = pF ++ [⟨true, uRef r0 true, uRef r1 true⟩] := by
      rw [hsp, show pF ++ ([⟨true, uRef r0 true, uRef r1 true⟩, ⟨false, getZ rLast, (.inr pF.length, false)⟩,
          ⟨true, getN rLast, (.inr (pF.length + 1), false)⟩] ++ rest) =
          (pF ++ [⟨true, uRef r0 true, uRef r1 true⟩]) ++ ([⟨false, getZ rLast, (.inr pF.length, false)⟩,
          ⟨true, getN rLast, (.inr (pF.length + 1), false)⟩] ++ rest) by simp [List.append_assoc]]
      rw [List.take_left' (by simp)]
    have hZ' : evalWRef (embed g.rep) (gs_all.take (pF.length + 1)) (getZ rLast) = .atom (g.blockOrbit rLast) false := by
      rw [htake, hs0, List.append_assoc, evalWRef_append_left _ _ _ (hgetZ_wf rLast), hgetZ_ev rLast,
          blockVal_eq_of_sameCell g g.rep rLast (sameCell_refl _), embed, g.repCoord_val rLast]; rfl
    have h0' : evalWRef (embed g.rep) (gs_all.take (pF.length + 1)) (.inr pF.length, false) = .top := by
      have hsp_g : gs_all = gs_all.take (pF.length + 1) ++ gs_all.drop (pF.length + 1) := (List.take_append_drop _ _).symm
      have hwf_r : WRef.wf (gs_all.take (pF.length + 1)).length ((.inr pF.length, false) : WRef n) := by rw [htake]; simp [WRef.wf]
      have heq := evalWRef_append_left (embed g.rep) (gs_all.take (pF.length + 1)) (gs_all.drop (pF.length + 1)) hwf_r
      rw [← hsp_g] at heq; rw [← heq]; exact hv0
    rw [hZ', h0', Mk.meet_top_right]
  have hN_ga : evalWRef (embed g.rep) gs_all (getN rLast) = .atom (g.blockOrbit rLast) true := by
    rw [hsp, hs0, List.append_assoc, evalWRef_append_left _ _ _ (hgetN_wf rLast), hgetN_ev rLast,
        blockVal_eq_of_sameCell g g.rep rLast (sameCell_refl _), embed, g.repCoord_val rLast]; rfl
  have hu_ga : ∀ (r : Fin g.blocks) (neg : Bool), evalWRef (embed g.rep) gs_all (uRef r neg) = .atom (g.blockOrbit r) neg := fun r neg => by
    simp [uRef, evalWRef, embed, g.repCoord_val r, embedAtom, Mk.invPBool_atom]; rfl
  have hint2 : isDCrossPair ra.val rb.val flip (evalWRef (embed g.rep) gs_all (getN rLast))
      (evalWRef (embed g.rep) gs_all (.inr (pF.length + 1), false)) = false := by
    rw [hN_ga]; change isDCrossPair ra.val rb.val flip _ (evalWList (embed g.rep) gs_all (pF.length + 1)) = false
    rw [hv1, hcr_atom]; simp only [decide_eq_false_iff_not]; omega
  simp only [hg0, hg1, hg2, Bool.true_and, Bool.false_and, hu_ga, hcr_atom, hint2, Bool.xor_self]
  by_cases hc : (ra.val = 0 ∧ rb.val = 1) ∧ flip = false
  · simp [hc, r0, r1]
  · have hc' : ¬ (((0 = ra.val ∧ 1 = rb.val) ∨ (0 = rb.val ∧ 1 = ra.val)) ∧ false = flip) := by
      intro ⟨hor, hf⟩; rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hc ⟨⟨h1.symm, h2.symm⟩, hf.symm⟩
      · omega
    dsimp only [r0, r1]; simp only [hc, hc', decide_false, ite_false, Bool.false_eq_true]

/-- Standalone cross-join counter for Construction J3 Stage C (`C_{p,r}` loop). -/
private theorem j3_countCross_C_step {k n : Nat} (g : Cell k n)
    (ra rb : Fin g.blocks) (hlt : ra.val < rb.val) (flip : Bool)
    (acc gs_all rest : List (WGate n)) (pr : Fin g.blocks × Fin g.blocks) :
    let cyc (i : Nat) : Fin g.blocks := cycFin g.blocks g.hblocks_pos i
    let uRef (r : Fin g.blocks) (neg : Bool) : WRef n := (.inl (g.repCoord r), neg)
    let stepC (a : List (WGate n)) (p : Fin g.blocks × Fin g.blocks) : List (WGate n) × WRef n :=
      let k0 := a.length
      let g0 : WGate n := ⟨true, uRef p.1 false, uRef p.2 false⟩
      let g1 : WGate n := ⟨false, uRef (cyc (p.2.val + 1)) true, (.inr k0, false)⟩
      let g2 : WGate n := ⟨true, uRef (cyc (p.1.val + 1)) false, (.inr (k0 + 1), false)⟩
      (a ++ [g0, g1, g2], (.inr (k0 + 2), false))
    let hitC (p : Fin g.blocks × Fin g.blocks) : Nat :=
      (if ((p.1.val = ra.val ∧ p.2.val = rb.val) ∨ (p.1.val = rb.val ∧ p.2.val = ra.val)) ∧ flip = false then 1 else 0) +
      (if (((cyc (p.1.val + 1)).val = ra.val ∧ (cyc (p.2.val + 1)).val = rb.val) ∨
           ((cyc (p.1.val + 1)).val = rb.val ∧ (cyc (p.2.val + 1)).val = ra.val)) ∧ flip = true then 1 else 0)
    gs_all = (stepC acc pr).1 ++ rest →
    countCrossWRange g gs_all ra rb flip acc.length (acc.length + 3) = hitC pr := by
  intro cyc uRef stepC hitC hall
  have hcr_atom : ∀ (r1' r2' : Fin g.blocks) (s1 s2 : Bool),
      isDCrossPair ra.val rb.val flip (.atom (g.blockOrbit r1') s1) (.atom (g.blockOrbit r2') s2) =
        decide (((r1'.val = ra.val ∧ r2'.val = rb.val) ∨ (r1'.val = rb.val ∧ r2'.val = ra.val)) ∧ xor s1 s2 = flip) := by
    intro _ _ _ _; rfl
  have hgs_eq : gs_all = acc ++ ([⟨true, uRef pr.1 false, uRef pr.2 false⟩,
      ⟨false, uRef (cyc (pr.2.val + 1)) true, (.inr acc.length, false)⟩,
      ⟨true, uRef (cyc (pr.1.val + 1)) false, (.inr (acc.length + 1), false)⟩] ++ rest) := by
    rw [hall]; simp [stepC, List.append_assoc]
  have hlt3 : acc.length + 2 < gs_all.length := by rw [hgs_eq]; simp
  rw [countCrossWRange_split g gs_all ra rb flip (by omega : acc.length ≤ acc.length + 1) (by omega),
      countCrossWRange_split g gs_all ra rb flip (by omega : acc.length + 1 ≤ acc.length + 2) (by omega),
      countCrossWRange_single g gs_all ra rb flip acc.length (by omega),
      countCrossWRange_single g gs_all ra rb flip (acc.length + 1) (by omega),
      countCrossWRange_single g gs_all ra rb flip (acc.length + 2) (by omega)]
  have hg0 : gs_all[acc.length]'(by omega) = ⟨true, uRef pr.1 false, uRef pr.2 false⟩ := by
    rw [list_getElem_eq_of_eq hgs_eq acc.length (by omega), List.getElem_append_right (Nat.le_refl _)]; simp
  have hg1 : gs_all[acc.length + 1]'(by omega) = ⟨false, uRef (cyc (pr.2.val + 1)) true, (.inr acc.length, false)⟩ := by
    rw [list_getElem_eq_of_eq hgs_eq (acc.length + 1) (by omega), List.getElem_append_right (by omega)]; simp
  have hg2 : gs_all[acc.length + 2]'(by omega) = ⟨true, uRef (cyc (pr.1.val + 1)) false, (.inr (acc.length + 1), false)⟩ := by
    rw [list_getElem_eq_of_eq hgs_eq (acc.length + 2) (by omega), List.getElem_append_right (by omega)]; simp
  have hu_ga : ∀ (r : Fin g.blocks) (neg : Bool), evalWRef (embed g.rep) gs_all (uRef r neg) = .atom (g.blockOrbit r) neg := fun r neg => by
    simp [uRef, evalWRef, embed, g.repCoord_val r, embedAtom, Mk.invPBool_atom]; rfl
  rcases pr with ⟨p1, p2⟩
  by_cases hpr_eq : p1 = p2
  · subst hpr_eq
    have hv0 : evalWList (embed g.rep) gs_all acc.length = .atom (g.blockOrbit p1) false := by
      rw [evalWList_eq (embed g.rep) gs_all acc.length (by omega), hg0]
      simp [uRef, evalWRef, embed, g.repCoord_val, embedAtom, Mk.join_self]; rfl
    have hv1 : evalWList (embed g.rep) gs_all (acc.length + 1) = .bot := by
      rw [evalWList_eq (embed g.rep) gs_all (acc.length + 1) (by omega), hg1]
      simp only [Bool.false_eq_true, ite_false]
      have htake : gs_all.take (acc.length + 1) = acc ++ [⟨true, uRef p1 false, uRef p1 false⟩] := by
        rw [hgs_eq, show acc ++ ([⟨true, uRef p1 false, uRef p1 false⟩,
            ⟨false, uRef (cyc (p1.val + 1)) true, (.inr acc.length, false)⟩,
            ⟨true, uRef (cyc (p1.val + 1)) false, (.inr (acc.length + 1), false)⟩] ++ rest) =
            (acc ++ [⟨true, uRef p1 false, uRef p1 false⟩]) ++
            ([⟨false, uRef (cyc (p1.val + 1)) true, (.inr acc.length, false)⟩,
              ⟨true, uRef (cyc (p1.val + 1)) false, (.inr (acc.length + 1), false)⟩] ++ rest) by simp [List.append_assoc]]
        rw [List.take_left' (by simp)]
      have h0' : evalWRef (embed g.rep) (gs_all.take (acc.length + 1)) (.inr acc.length, false) = .atom (g.blockOrbit p1) false := by
        have hsp_g : gs_all = gs_all.take (acc.length + 1) ++ gs_all.drop (acc.length + 1) := (List.take_append_drop _ _).symm
        have hwf_r : WRef.wf (gs_all.take (acc.length + 1)).length ((.inr acc.length, false) : WRef n) := by rw [htake]; simp [WRef.wf]
        have heq := evalWRef_append_left (embed g.rep) (gs_all.take (acc.length + 1)) (gs_all.drop (acc.length + 1)) hwf_r
        rw [← hsp_g] at heq; rw [← heq]; exact hv0
      rw [h0']
      have hu2 : evalWRef (embed g.rep) (gs_all.take (acc.length + 1)) (uRef (cyc (p1.val + 1)) true) = .atom (g.blockOrbit (cyc (p1.val + 1))) true := by
        simp [uRef, evalWRef, embed, g.repCoord_val, embedAtom, Mk.invPBool_atom]; rfl
      rw [hu2]
      exact Mk.meet_ne_atoms _ _ trivial trivial (by intro h; injection h with _ hs; cases hs)
    have hbot_cr : isDCrossPair ra.val rb.val flip (.atom (g.blockOrbit (cyc (p1.val + 1))) false)
        (evalWRef (embed g.rep) gs_all (.inr (acc.length + 1), false)) = false := by
      change isDCrossPair ra.val rb.val flip _ (evalWList (embed g.rep) gs_all (acc.length + 1)) = false
      rw [hv1]; rfl
    simp only [hg0, hg1, hg2, Bool.true_and, Bool.false_and, hu_ga, hcr_atom, hbot_cr, Bool.false_xor]
    dsimp only [hitC]
    have h0a : ¬ ((p1.val = ra.val ∧ p1.val = rb.val) ∨ (p1.val = rb.val ∧ p1.val = ra.val)) := by omega
    have h0b : ¬ (((cyc (p1.val + 1)).val = ra.val ∧ (cyc (p1.val + 1)).val = rb.val) ∨
                  ((cyc (p1.val + 1)).val = rb.val ∧ (cyc (p1.val + 1)).val = ra.val)) := by omega
    simp only [h0a, h0b, false_and, decide_false, ite_false, Bool.false_eq_true, Nat.add_zero]
  · have hv0 : evalWList (embed g.rep) gs_all acc.length = .top := by
      rw [evalWList_eq (embed g.rep) gs_all acc.length (by omega), hg0]
      have h1 : evalWRef (embed g.rep) (gs_all.take acc.length) (uRef p1 false) = .atom (g.blockOrbit p1) false := by
        simp [uRef, evalWRef, embed, g.repCoord_val, embedAtom]; rfl
      have h2 : evalWRef (embed g.rep) (gs_all.take acc.length) (uRef p2 false) = .atom (g.blockOrbit p2) false := by
        simp [uRef, evalWRef, embed, g.repCoord_val, embedAtom]; rfl
      simp only [ite_true, h1, h2]
      exact Mk.join_ne_atoms _ _ trivial trivial (by
        intro h; injection h with ho _
        have hv := congrArg Fin.val ho; dsimp [Cell.blockOrbit] at hv
        exact hpr_eq (Fin.ext hv))
    have hv1 : evalWList (embed g.rep) gs_all (acc.length + 1) = .atom (g.blockOrbit (cyc (p2.val + 1))) true := by
      rw [evalWList_eq (embed g.rep) gs_all (acc.length + 1) (by omega), hg1]
      simp only [Bool.false_eq_true, ite_false]
      have htake : gs_all.take (acc.length + 1) = acc ++ [⟨true, uRef p1 false, uRef p2 false⟩] := by
        rw [hgs_eq, show acc ++ ([⟨true, uRef p1 false, uRef p2 false⟩,
            ⟨false, uRef (cyc (p2.val + 1)) true, (.inr acc.length, false)⟩,
            ⟨true, uRef (cyc (p1.val + 1)) false, (.inr (acc.length + 1), false)⟩] ++ rest) =
            (acc ++ [⟨true, uRef p1 false, uRef p2 false⟩]) ++
            ([⟨false, uRef (cyc (p2.val + 1)) true, (.inr acc.length, false)⟩,
              ⟨true, uRef (cyc (p1.val + 1)) false, (.inr (acc.length + 1), false)⟩] ++ rest) by simp [List.append_assoc]]
        rw [List.take_left' (by simp)]
      have h0' : evalWRef (embed g.rep) (gs_all.take (acc.length + 1)) (.inr acc.length, false) = .top := by
        have hsp_g : gs_all = gs_all.take (acc.length + 1) ++ gs_all.drop (acc.length + 1) := (List.take_append_drop _ _).symm
        have hwf_r : WRef.wf (gs_all.take (acc.length + 1)).length ((.inr acc.length, false) : WRef n) := by rw [htake]; simp [WRef.wf]
        have heq := evalWRef_append_left (embed g.rep) (gs_all.take (acc.length + 1)) (gs_all.drop (acc.length + 1)) hwf_r
        rw [← hsp_g] at heq; rw [← heq]; exact hv0
      rw [h0', Mk.meet_top_right]
      simp [uRef, evalWRef, embed, g.repCoord_val, embedAtom, Mk.invPBool_atom]; rfl
    have hv1_ref : evalWRef (embed g.rep) gs_all (.inr (acc.length + 1), false) = .atom (g.blockOrbit (cyc (p2.val + 1))) true := hv1
    simp only [hg0, hg1, hg2, Bool.true_and, Bool.false_and, hu_ga, hv1_ref, hcr_atom, Bool.false_xor]
    dsimp only [hitC]
    congr 1
    · by_cases h1 : ((p1.val = ra.val ∧ p2.val = rb.val) ∨ (p1.val = rb.val ∧ p2.val = ra.val)) ∧ flip = false
      · simp [h1]
      · have h1' : ¬ (((p1.val = ra.val ∧ p2.val = rb.val) ∨ (p1.val = rb.val ∧ p2.val = ra.val)) ∧ false = flip) := fun ⟨a, c⟩ => h1 ⟨a, c.symm⟩
        simp [h1]
    · by_cases h2 : (((cyc (p1.val + 1)).val = ra.val ∧ (cyc (p2.val + 1)).val = rb.val) ∨
                     ((cyc (p1.val + 1)).val = rb.val ∧ (cyc (p2.val + 1)).val = ra.val)) ∧ flip = true
      · simp [h2]
      · have h2' : ¬ ((((cyc (p1.val + 1)).val = ra.val ∧ (cyc (p2.val + 1)).val = rb.val) ∨
                       ((cyc (p1.val + 1)).val = rb.val ∧ (cyc (p2.val + 1)).val = ra.val)) ∧ true = flip) := fun ⟨a, c⟩ => h2 ⟨a, c.symm⟩
        simp [h2]

/-- Standalone cross-join counter for Construction J3 Stage C (`pushEach stepC`). -/
private theorem j3_countCross_C {k n : Nat} (g : Cell k n)
    (ra rb : Fin g.blocks) (hlt : ra.val < rb.val) (flip : Bool) :
    let cyc (i : Nat) : Fin g.blocks := cycFin g.blocks g.hblocks_pos i
    let uRef (r : Fin g.blocks) (neg : Bool) : WRef n := (.inl (g.repCoord r), neg)
    let stepC (a : List (WGate n)) (p : Fin g.blocks × Fin g.blocks) : List (WGate n) × WRef n :=
      let k0 := a.length
      let g0 : WGate n := ⟨true, uRef p.1 false, uRef p.2 false⟩
      let g1 : WGate n := ⟨false, uRef (cyc (p.2.val + 1)) true, (.inr k0, false)⟩
      let g2 : WGate n := ⟨true, uRef (cyc (p.1.val + 1)) false, (.inr (k0 + 1), false)⟩
      (a ++ [g0, g1, g2], (.inr (k0 + 2), false))
    let hitC (p : Fin g.blocks × Fin g.blocks) : Nat :=
      (if ((p.1.val = ra.val ∧ p.2.val = rb.val) ∨ (p.1.val = rb.val ∧ p.2.val = ra.val)) ∧ flip = false then 1 else 0) +
      (if (((cyc (p.1.val + 1)).val = ra.val ∧ (cyc (p.2.val + 1)).val = rb.val) ∨
           ((cyc (p.1.val + 1)).val = rb.val ∧ (cyc (p.2.val + 1)).val = ra.val)) ∧ flip = true then 1 else 0)
    ∀ (l : List (Fin g.blocks × Fin g.blocks)) (acc gs_all rest : List (WGate n)),
      wfWList acc → gs_all = (pushEach stepC acc l).1 ++ rest →
      countCrossWRange g gs_all ra rb flip acc.length (acc.length + sumNat (fun _ => 3) l) = sumNat hitC l := by
  intro cyc uRef stepC hitC l acc gs_all rest hwfA hall
  exact countCrossWRange_pushEach g stepC (fun _ => 3) hitC ra rb flip
    (fun a pr ha => by
      dsimp only [stepC]
      refine ⟨⟨[⟨true, uRef pr.1 false, uRef pr.2 false⟩,
                ⟨false, uRef (cyc (pr.2.val + 1)) true, (.inr a.length, false)⟩,
                ⟨true, uRef (cyc (pr.1.val + 1)) false, (.inr (a.length + 1), false)⟩], rfl, rfl⟩, ?_⟩
      have hsp : a ++ [⟨true, uRef pr.1 false, uRef pr.2 false⟩,
          ⟨false, uRef (cyc (pr.2.val + 1)) true, (.inr a.length, false)⟩,
          ⟨true, uRef (cyc (pr.1.val + 1)) false, (.inr (a.length + 1), false)⟩] =
          ((a ++ [⟨true, uRef pr.1 false, uRef pr.2 false⟩]) ++
            [⟨false, uRef (cyc (pr.2.val + 1)) true, (.inr a.length, false)⟩]) ++
            [⟨true, uRef (cyc (pr.1.val + 1)) false, (.inr (a.length + 1), false)⟩] := by simp [List.append_assoc]
      rw [hsp]
      have h1 := wfWList_snoc ha (gt := ⟨true, uRef pr.1 false, uRef pr.2 false⟩) trivial trivial
      have h2 := wfWList_snoc h1 (gt := ⟨false, uRef (cyc (pr.2.val + 1)) true, (.inr a.length, false)⟩) trivial (by simp [WRef.wf])
      exact wfWList_snoc h2 (gt := ⟨true, uRef (cyc (pr.1.val + 1)) false, (.inr (a.length + 1), false)⟩) trivial (by simp [WRef.wf]))
    (fun a gsa pr r _ h => j3_countCross_C_step g ra rb hlt flip a gsa r pr h)
    l acc gs_all rest hwfA hall

/-- Standalone cross-join counter for Construction J3 Stage Fin (the 11-gate finalizer). -/
private theorem j3_countCross_Fin {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (_pE pW_gs : List (WGate n)) (pE_opt : Option (WRef n))
    (getZ getN : Fin g.blocks → WRef n) (wRef : WRef n)
    (ra rb : Fin g.blocks) (hlt : ra.val < rb.val) (flip : Bool) :
    let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
    let r1 : Fin g.blocks := ⟨1, by omega⟩
    let kW := pW_gs.length
    let gU : WGate n := ⟨true, pE_opt.getD (.inr kW, false), (.inr (kW + 1), false)⟩
    let finTail : List (WGate n) :=
      [⟨false, getZ r0, wRef⟩, ⟨false, getN r0, wRef⟩, gU,
       ⟨false, getN r1, (.inr (kW + 2), false)⟩, ⟨true, getZ r1, (.inr (kW + 3), false)⟩,
       ⟨false, (.inr (kW + 1), false), (.inr (kW + 4), false)⟩,
       ⟨true, (.inr kW, false), (.inr (kW + 5), false)⟩,
       ⟨true, getZ r1, (.inr (kW + 5), false)⟩,
       ⟨true, (.inr kW, false), (.inr (kW + 3), false)⟩,
       ⟨false, (.inr (kW + 6), false), (.inr (kW + 7), false)⟩,
       ⟨false, (.inr (kW + 9), false), (.inr (kW + 8), false)⟩]
    let gs := pW_gs ++ finTail
    (∀ j (hj : j < 11), evalWList (embed g.rep) gs (kW + j) =
        let gt := finTail[j]'hj
        let vl := evalWRef (embed g.rep) gs gt.l
        let vr := evalWRef (embed g.rep) gs gt.r
        if gt.isJoin then Mk.join vl vr else Mk.meet vl vr) →
    (∀ r : Fin g.blocks, evalWRef (embed g.rep) gs (getZ r) = .atom (g.blockOrbit r) false) →
    (∀ r : Fin g.blocks, evalWRef (embed g.rep) gs (getN r) = .atom (g.blockOrbit r) true) →
    evalWRef (embed g.rep) gs wRef = .top →
    (∀ rE, pE_opt = some rE → evalWRef (embed g.rep) gs rE = .neut) →
    countCrossWRange g gs ra rb flip kW gs.length =
      if ra.val = 0 ∧ rb.val = 1 ∧ flip = true then 2 else 0 := by
  intro r0 r1 kW gU finTail gs hfin_step hZ_t hN_t hW_t hE_t
  have hl_gs : gs.length = kW + 11 := by simp [gs, finTail, kW]
  have hcr_atom : ∀ (r1' r2' : Fin g.blocks) (s1 s2 : Bool),
      isDCrossPair ra.val rb.val flip (.atom (g.blockOrbit r1') s1) (.atom (g.blockOrbit r2') s2) =
        decide (((r1'.val = ra.val ∧ r2'.val = rb.val) ∨ (r1'.val = rb.val ∧ r2'.val = ra.val)) ∧ xor s1 s2 = flip) := by
    intro _ _ _ _; rfl
  have hv0 : evalWList (embed g.rep) gs kW = .atom (g.blockOrbit r0) false := by
    have h := hfin_step 0 (by omega); simp only [finTail, List.getElem_cons_zero, Bool.false_eq_true, ite_false, Nat.add_zero] at h
    rw [h, hZ_t r0, hW_t, Mk.meet_top_right]
  have hv1 : evalWList (embed g.rep) gs (kW + 1) = .atom (g.blockOrbit r0) true := by
    have h := hfin_step 1 (by omega); simp only [finTail, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false] at h
    rw [h, hN_t r0, hW_t, Mk.meet_top_right]
  have hv2 : evalWList (embed g.rep) gs (kW + 2) = .top := by
    have h := hfin_step 2 (by omega); simp only [finTail, List.getElem_cons_succ, List.getElem_cons_zero] at h
    rw [h]; dsimp only [gU]; simp only [ite_true]
    cases hpe : pE_opt with
    | none =>
        simp only [Option.getD_none, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hv0, hv1]
        exact Mk.join_ne_atoms _ _ trivial trivial (fun h' => by cases h')
    | some rE =>
        simp only [Option.getD_some]
        rw [hE_t rE hpe]
        simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hv1]
        exact Mk.join_ne_atoms .neut (.atom (g.blockOrbit r0) true) trivial trivial (fun h' => nomatch h')
  have hv3 : evalWList (embed g.rep) gs (kW + 3) = .atom (g.blockOrbit r1) true := by
    have h := hfin_step 3 (by omega); simp only [finTail, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false] at h
    rw [h, hN_t r1]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hv2, Mk.meet_top_right]
  have hv4 : evalWList (embed g.rep) gs (kW + 4) = .top := by
    have h := hfin_step 4 (by omega); simp only [finTail, List.getElem_cons_succ, List.getElem_cons_zero, ite_true] at h
    rw [h, hZ_t r1]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hv3]
    exact Mk.join_ne_atoms _ _ trivial trivial (fun h' => by cases h')
  have hv5 : evalWList (embed g.rep) gs (kW + 5) = .atom (g.blockOrbit r0) true := by
    have h := hfin_step 5 (by omega); simp only [finTail, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool] at h
    rw [h, hv1, hv4, Mk.meet_top_right]
  have h11 : ∀ (j : Nat) (hj : j < 11),
      countCrossWRange g gs ra rb flip (kW + j) (kW + j + 1) =
        if (j = 7 ∨ j = 8) ∧ ra.val = 0 ∧ rb.val = 1 ∧ flip = true then 1 else 0 := by
    intro j hj
    rw [countCrossWRange_single g gs ra rb flip (kW + j) (by rw [hl_gs]; omega)]
    have hget : gs[kW + j]'(by rw [hl_gs]; omega) = finTail[j]'(by simp [finTail]; omega) := by
      simp [gs, List.getElem_append_right (Nat.le_add_right kW j), kW]
    simp only [hget]
    match j, hj with
    | 0, _ | 1, _ | 3, _ | 5, _ | 9, _ | 10, _ => simp [finTail]
    | 2, _ =>
        simp only [finTail, List.getElem_cons_succ, List.getElem_cons_zero, gU, Bool.true_and]
        cases hpe : pE_opt with
        | none =>
            simp only [Option.getD_none, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hv0, hv1, hcr_atom, Bool.false_xor]
            have hne' : ¬ (((0 = ra.val ∧ 0 = rb.val) ∨ (0 = rb.val ∧ 0 = ra.val)) ∧ true = flip) := fun ⟨hor, _⟩ => by omega
            dsimp only [r0]; simp only [hne', decide_false, ite_false, Bool.false_eq_true]; simp
        | some rE =>
            simp only [Option.getD_some, hE_t rE hpe]
            simp [isDCrossPair]
    | 4, _ =>
        simp only [finTail, List.getElem_cons_succ, List.getElem_cons_zero, Bool.true_and]
        rw [hZ_t r1]
        simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hv3, hcr_atom, Bool.false_xor]
        have hne' : ¬ (((1 = ra.val ∧ 1 = rb.val) ∨ (1 = rb.val ∧ 1 = ra.val)) ∧ true = flip) := fun ⟨hor, _⟩ => by omega
        dsimp only [r1]; simp only [hne', decide_false, ite_false, Bool.false_eq_true]; simp
    | 6, _ =>
        simp only [finTail, List.getElem_cons_succ, List.getElem_cons_zero, Bool.true_and, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hv0, hv5, hcr_atom, Bool.false_xor]
        have hne' : ¬ (((0 = ra.val ∧ 0 = rb.val) ∨ (0 = rb.val ∧ 0 = ra.val)) ∧ true = flip) := fun ⟨hor, _⟩ => by omega
        dsimp only [r0]; simp only [hne', decide_false, ite_false, Bool.false_eq_true]; simp
    | 7, _ =>
        simp only [finTail, List.getElem_cons_succ, List.getElem_cons_zero, Bool.true_and]
        rw [hZ_t r1]
        simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hv5, hcr_atom, Bool.false_xor]
        by_cases hc : ra.val = 0 ∧ rb.val = 1 ∧ flip = true
        · simp [hc, r0, r1]
        · have hc' : ¬ (((1 = ra.val ∧ 0 = rb.val) ∨ (1 = rb.val ∧ 0 = ra.val)) ∧ true = flip) := fun ⟨hor, hf⟩ => hc ⟨by omega, by omega, hf.symm⟩
          dsimp only [r0, r1]; simp only [hc', decide_false, ite_false, Bool.false_eq_true]; simp [hc]
    | 8, _ =>
        simp only [finTail, List.getElem_cons_succ, List.getElem_cons_zero, Bool.true_and, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hv0, hv3, hcr_atom, Bool.false_xor]
        by_cases hc : ra.val = 0 ∧ rb.val = 1 ∧ flip = true
        · simp [hc, r0, r1]
        · have hc' : ¬ (((0 = ra.val ∧ 1 = rb.val) ∨ (0 = rb.val ∧ 1 = ra.val)) ∧ true = flip) := fun ⟨hor, hf⟩ => hc ⟨by omega, by omega, hf.symm⟩
          dsimp only [r0, r1]; simp only [hc', decide_false, ite_false, Bool.false_eq_true]; simp [hc]
    | m + 11, hm => exfalso; omega
  have hsum11 : ∀ (m : Nat) (hm : m ≤ 11),
      countCrossWRange g gs ra rb flip kW (kW + m) =
        sumNat (fun j => if (j = 7 ∨ j = 8) ∧ ra.val = 0 ∧ rb.val = 1 ∧ flip = true then 1 else 0) (List.range m) := by
    intro m; induction m with
    | zero => intro _; unfold countCrossWRange; simp [sumNat]
    | succ m ih =>
        intro hm
        rw [show kW + (m + 1) = (kW + m) + 1 by omega,
            countCrossWRange_split g gs ra rb flip (b := kW + m) (by omega) (by omega),
            ih (by omega), h11 m (by omega), List.range_succ, sumNat_append]
        simp [sumNat]
  rw [hl_gs, hsum11 11 (Nat.le_refl _)]
  by_cases hc : ra.val = 0 ∧ rb.val = 1 ∧ flip = true <;> simp [hc, sumNat, List.range_succ]

/-- Helper: `W` evaluates to `⊤` at `g.rep` in Construction J3. -/
private theorem j3_W_top_at_rep {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (wVal : Mk k)
    (hTop :
      let b := g.blocks
      let cyc (i : Nat) : Fin b := cycFin b g.hblocks_pos i
      let fIdxs : List (Fin b) := (List.finRange (b - 3)).map (fun j => ⟨j.val + 2, by omega⟩)
      let mIdxs : List (Fin b) := (List.finRange (b - 1)).map (fun j => ⟨j.val + 1, by omega⟩)
      (Mk.join (embed g.rep (g.repCoord ⟨1, by omega⟩)) (embed g.rep (g.repCoord ⟨2, by omega⟩)) = .top ∧
       Mk.join (embed g.rep (g.repCoord ⟨2, by omega⟩)) (embed g.rep (g.repCoord (cyc 3))) = .top ∧
       (∀ i ∈ fIdxs, j3FVal g g.rep i = .top) ∧
       j3FRevVal g hb g.rep = .top ∧
       (∀ i ∈ mIdxs, j3MVal g g.rep i = .top) ∧
       (∀ pr ∈ nonAdjPairs b, j3CVal g g.rep pr.1 pr.2 = .top)) → wVal = .top) :
    wVal = .top := by
  let b := g.blocks
  let r0 : Fin b := ⟨0, g.hblocks_pos⟩
  let r1 : Fin b := ⟨1, by omega⟩
  let r2 : Fin b := ⟨2, by omega⟩
  let cyc (i : Nat) : Fin b := cycFin b g.hblocks_pos i
  apply hTop
  have hbv : ∀ r : Fin b, blockVal g g.rep r = .atom (g.blockOrbit r) false := fun r => by
    rw [blockVal_eq_of_sameCell g g.rep r (sameCell_refl _), embed, g.repCoord_val r]; rfl
  have hrep : ∀ r : Fin b, embed g.rep (g.repCoord r) = .atom (g.blockOrbit r) false := fun r => by
    rw [embed, g.repCoord_val r]; rfl
  have hne_o : ∀ u v : Fin b, u ≠ v → ∀ s1 s2 : Bool, Mk.atom (g.blockOrbit u) s1 ≠ .atom (g.blockOrbit v) s2 :=
    fun u v hne _ _ h => by
      injection h with ho _
      have hv := congrArg Fin.val ho; dsimp [Cell.blockOrbit] at hv
      exact hne (Fin.ext hv)
  refine ⟨Mk.join_ne_atoms _ _ (by rw [hrep]; trivial) (by rw [hrep]; trivial) (by rw [hrep, hrep]; exact hne_o r1 r2 (by intro h; have := congrArg Fin.val h; dsimp [r1, r2] at this; omega) _ _),
    Mk.join_ne_atoms _ _ (by rw [hrep]; trivial) (by rw [hrep]; trivial) (by
      rw [hrep, hrep]
      have hr2 : r2 = cyc 2 := Fin.ext (by dsimp [r2, cyc, cycFin]; rw [Nat.mod_eq_of_lt (by omega)])
      exact hne_o r2 (cyc 3) (by rw [hr2]; exact cycFin_add_ne b (by omega) g.hblocks_pos 2) _ _),
    fun i _ => by
      dsimp only [j3FVal]; rw [hbv, hrep, hrep, Mk.invP]
      rw [Mk.join_ne_atoms (.atom (g.blockOrbit (cyc (i.val + 1))) false) (.atom (g.blockOrbit (cyc (i.val + 2))) false) trivial trivial
            (hne_o _ _ (cycFin_add_ne b (by omega) g.hblocks_pos (i.val + 1)) _ _),
          Mk.meet_top_right]
      exact Mk.join_ne_atoms (.atom (g.blockOrbit i) false) (.atom (g.blockOrbit i) true) trivial trivial (by intro h; cases h),
    by dsimp only [j3FRevVal]; rw [hbv, hrep, hrep, Mk.invP, Mk.invP, Mk.invP]; simp only [Bool.not_false]
       rw [Mk.join_ne_atoms (.atom (g.blockOrbit r0) true) (.atom (g.blockOrbit r1) true) trivial trivial
             (hne_o r0 r1 (by intro h; have := congrArg Fin.val h; dsimp [r0, r1] at this; omega) _ _),
           Mk.meet_top_right]
       exact Mk.join_ne_atoms (.atom (g.blockOrbit ⟨b - 1, by omega⟩) true) (.atom (g.blockOrbit ⟨b - 1, by omega⟩) false) trivial trivial (by intro h; cases h),
    fun i _ => by
      dsimp only [j3MVal]; rw [hrep, hrep, Mk.invP]
      have hi1 : i ≠ cyc (i.val + 1) := fun h =>
        cycFin_add_ne b (by omega) g.hblocks_pos i.val
          ((Fin.ext (by dsimp [cyc, cycFin]; rw [Nat.mod_eq_of_lt i.isLt]) : cyc i.val = i).trans h)
      exact Mk.join_ne_atoms _ _ trivial trivial (hne_o _ _ hi1 _ _),
    fun pr hpr => by
      dsimp only [j3CVal]; rw [hrep, hrep, hrep, hrep, Mk.invP]
      have hlt' := (mem_nonAdjPairs_iff pr.1 pr.2).mp hpr
      have hne1 : pr.1 ≠ pr.2 := fun h => by have := congrArg Fin.val h; omega
      have hne2 : cyc (pr.1.val + 1) ≠ cyc (pr.2.val + 1) := fun h => by
        have := congrArg Fin.val h; dsimp [cyc, cycFin] at this
        have h1 : (pr.1.val + 1) % b = pr.1.val + 1 := Nat.mod_eq_of_lt (by omega)
        by_cases hr : pr.2.val + 1 < b
        · rw [h1, Nat.mod_eq_of_lt hr] at this; omega
        · rw [h1, show pr.2.val + 1 = b by omega, Nat.mod_self] at this; omega
      rw [Mk.join_ne_atoms (.atom (g.blockOrbit pr.1) false) (.atom (g.blockOrbit pr.2) false) trivial trivial (hne_o _ _ hne1 _ _),
          Mk.meet_top_right]
      exact Mk.join_ne_atoms (.atom (g.blockOrbit (cyc (pr.1.val + 1))) false) (.atom (g.blockOrbit (cyc (pr.2.val + 1))) true) trivial trivial (hne_o _ _ hne2 _ _)⟩

/-- Helper: zero cross joins on a no-join middle slice `pC .. pW` inside `gs = pC ++ (mW ++ finTail)`. -/
private theorem j3_countCross_noJoin_slice {k n : Nat} (g : Cell k n)
    (pC mW finTail gs : List (WGate n)) (ra rb : Fin g.blocks) (flip : Bool)
    (hsp : gs = pC ++ (mW ++ finTail)) (hnj : ∀ gt ∈ mW, gt.isJoin = false) :
    countCrossWRange g gs ra rb flip pC.length (pC.length + mW.length) = 0 := by
  apply countCrossWRange_zero_of_no_joins
  intro idx hidx hge hlt_k
  have hget : gs[idx]'hidx = (mW ++ finTail)[idx - pC.length]'(by rw [hsp, List.length_append] at hidx; omega) := by
    rw [list_getElem_eq_of_eq hsp idx hidx, List.getElem_append_right hge]
  have hlt_m : idx - pC.length < mW.length := by omega
  rw [hget, List.getElem_append_left hlt_m]; exact hnj _ (List.getElem_mem hlt_m)

/-- Standalone WF/LP/eval induction for Construction J3 Stage F (`pushEach stepF`). -/
private theorem j3_pushF_spec {k n : Nat} (g : Cell k n)
    (pE : List (WGate n)) (getZ getN : Fin g.blocks → WRef n)
    (hgetZ_wf : ∀ r : Fin g.blocks, (getZ r).wf pE.length)
    (hgetN_wf : ∀ r : Fin g.blocks, (getN r).wf pE.length)
    (hgetZ_lp : ∀ r : Fin g.blocks, (getZ r).lp)
    (hgetN_lp : ∀ r : Fin g.blocks, (getN r).lp)
    (hgetZ_ev : ∀ (x : Word k n) (r : Fin g.blocks), evalWRef (embed x) pE (getZ r) = blockVal g x r)
    (hgetN_ev : ∀ (x : Word k n) (r : Fin g.blocks), evalWRef (embed x) pE (getN r) = Mk.invP (blockVal g x r)) :
    let cyc (i : Nat) : Fin g.blocks := cycFin g.blocks g.hblocks_pos i
    let uRef (r : Fin g.blocks) (neg : Bool) : WRef n := (.inl (g.repCoord r), neg)
    let stepF (acc : List (WGate n)) (i : Fin g.blocks) : List (WGate n) × WRef n :=
      let L := acc.length
      let i1 := cyc (i.val + 1); let i2 := cyc (i.val + 2)
      (acc ++ [⟨true, uRef i1 false, uRef i2 false⟩,
               ⟨false, getN i, (.inr L, false)⟩,
               ⟨true, getZ i, (.inr (L + 1), false)⟩],
       (.inr (L + 2), false))
    ∀ (l : List (Fin g.blocks)) (acc : List (WGate n)),
      wfWList acc → lpWList acc → (∃ suf0, acc = pE ++ suf0) →
      (∃ suf, (pushEach stepF acc l).1 = acc ++ suf ∧ suf.length = 3 * l.length) ∧
      wfWList (pushEach stepF acc l).1 ∧ (pushEach stepF acc l).2.length = l.length ∧
      (∀ r ∈ (pushEach stepF acc l).2, r.wf (pushEach stepF acc l).1.length) ∧
      lpWList (pushEach stepF acc l).1 ∧ (∀ r ∈ (pushEach stepF acc l).2, r.lp) ∧
      ∀ (x : Word k n) (idx : Nat) (h1 : idx < (pushEach stepF acc l).2.length) (h2 : idx < l.length),
        evalWRef (embed x) (pushEach stepF acc l).1 ((pushEach stepF acc l).2[idx]'h1) = j3FVal g x (l[idx]'h2) := by
  intro cyc uRef stepF l
  induction l with
  | nil => intro acc hwfA hlpA _; exact ⟨⟨[], by simp [pushEach]⟩, hwfA, rfl, (fun _ h => nomatch h), hlpA, (fun _ h => nomatch h), fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
  | cons i is ih =>
      intro acc hwfA hlpA ⟨suf0, hsuf0⟩
      let L := acc.length
      have hge : pE.length ≤ L := by change pE.length ≤ acc.length; rw [hsuf0, List.length_append]; omega
      let g1 : WGate n := ⟨true, uRef (cyc (i.val + 1)) false, uRef (cyc (i.val + 2)) false⟩
      let g2 : WGate n := ⟨false, getN i, (.inr L, false)⟩
      let g3 : WGate n := ⟨true, getZ i, (.inr (L + 1), false)⟩
      have hsp : (stepF acc i).1 = ((acc ++ [g1]) ++ [g2]) ++ [g3] := by simp [stepF, g1, g2, g3, L]
      have hwf1 : wfWList (stepF acc i).1 := by
        have h1 := wfWList_snoc (gt := g1) hwfA trivial trivial
        have h2 := wfWList_snoc (gt := g2) h1 (WRef.wf_mono (by simp; omega) (hgetN_wf i)) (by simp [g2, WRef.wf, L])
        have h3 := wfWList_snoc (gt := g3) h2 (WRef.wf_mono (by simp; omega) (hgetZ_wf i)) (by simp [g3, WRef.wf, L])
        exact hsp ▸ h3
      have hr1w : (stepF acc i).2.wf (stepF acc i).1.length := by simp [stepF, WRef.wf]
      have hlp1 : lpWList (stepF acc i).1 :=
        hsp ▸ lpWList_snoc (lpWList_snoc (lpWList_snoc hlpA trivial trivial) (hgetN_lp i) rfl) (hgetZ_lp i) rfl
      obtain ⟨⟨s2, hs2, hs2l⟩, hwf2, hlen2, hr2w, hlp2, hr2lp, hev2⟩ :=
        ih (stepF acc i).1 hwf1 hlp1 ⟨suf0 ++ [g1, g2, g3], by simp [stepF, g1, g2, g3, L, hsuf0, List.append_assoc]⟩
      refine ⟨⟨[g1, g2, g3] ++ s2, by simp only [pushEach]; rw [hs2]; simp [stepF, g1, g2, g3, L, List.append_assoc], by simp [hs2l]; omega⟩,
        hwf2, by simp [pushEach, hlen2], ?_, hlp2, ?_, ?_⟩
      · intro r hr; simp only [pushEach, List.mem_cons] at hr
        rcases hr with rfl | hm
        · exact WRef.wf_mono (by simp only [pushEach]; rw [hs2, @List.length_append _ (stepF acc i).1 s2]; exact Nat.le_add_right _ _) hr1w
        · exact hr2w r hm
      · intro r hr; simp only [pushEach, List.mem_cons] at hr
        rcases hr with rfl | hm; exact rfl; exact hr2lp r hm
      · intro x idx h1 h2; cases idx with
        | zero =>
            simp only [pushEach, List.getElem_cons_zero]
            rw [hs2, evalWRef_append_left _ _ _ hr1w]
            have hN_acc : evalWRef (embed x) (acc ++ [g1]) (getN i) = Mk.invP (blockVal g x i) := by
              rw [hsuf0, List.append_assoc, evalWRef_append_left _ _ _ (hgetN_wf i), hgetN_ev x i]
            have hZ_acc : evalWRef (embed x) ((acc ++ [g1]) ++ [g2]) (getZ i) = blockVal g x i := by
              rw [hsuf0, List.append_assoc, List.append_assoc, evalWRef_append_left _ _ _ (hgetZ_wf i), hgetZ_ev x i]
            have hv1 : evalWList (embed x) (acc ++ [g1]) L =
                Mk.join (embed x (g.repCoord (cyc (i.val + 1)))) (embed x (g.repCoord (cyc (i.val + 2)))) := by
              rw [show L = acc.length from rfl, evalWList_snoc_last (embed x) acc g1 trivial trivial]; rfl
            have hv2 : evalWList (embed x) ((acc ++ [g1]) ++ [g2]) (L + 1) =
                Mk.meet (Mk.invP (blockVal g x i))
                  (Mk.join (embed x (g.repCoord (cyc (i.val + 1)))) (embed x (g.repCoord (cyc (i.val + 2))))) := by
              have hlen : (acc ++ [g1]).length = L + 1 := by simp [L]
              rw [← hlen, evalWList_snoc_last (embed x) (acc ++ [g1]) g2 (WRef.wf_mono (by change pE.length ≤ (acc ++ [g1]).length; simp; omega) (hgetN_wf i)) (by simp [g2, WRef.wf, L])]
              simp only [g2, Bool.false_eq_true, ite_false]
              rw [hN_acc]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hv1]
            simp only [stepF, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
            have hlen2' : ((acc ++ [g1]) ++ [g2]).length = L + 2 := by simp [L]
            change evalWList (embed x) (stepF acc i).1 (L + 2) = j3FVal g x i
            rw [hsp, ← hlen2', evalWList_snoc_last (embed x) _ g3 (WRef.wf_mono (by change pE.length ≤ ((acc ++ [g1]) ++ [g2]).length; simp; omega) (hgetZ_wf i)) (by simp [g3, WRef.wf, L])]
            simp only [g3, ite_true]
            rw [hZ_acc]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hv2]; rfl
        | succ idx => exact hev2 x idx (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

/-- Helper: standalone cross-join counter for Construction J3 Stage M (`pushEach stepM`). -/
private theorem j3_countCross_M {k n : Nat} (g : Cell k n)
    (ra rb : Fin g.blocks) (flip : Bool) :
    let cyc (i : Nat) : Fin g.blocks := cycFin g.blocks g.hblocks_pos i
    let uRef (r : Fin g.blocks) (neg : Bool) : WRef n := (.inl (g.repCoord r), neg)
    let stepM (a : List (WGate n)) (i : Fin g.blocks) : List (WGate n) × WRef n :=
      (a ++ [⟨true, uRef i false, uRef (cyc (i.val + 1)) true⟩], (.inr a.length, false))
    let hitM (i : Fin g.blocks) : Nat :=
      if ((i.val = ra.val ∧ (cyc (i.val + 1)).val = rb.val) ∨
          (i.val = rb.val ∧ (cyc (i.val + 1)).val = ra.val)) ∧ flip = true then 1 else 0
    ∀ (l : List (Fin g.blocks)) (acc gs_all rest : List (WGate n)),
      wfWList acc → gs_all = (pushEach stepM acc l).1 ++ rest →
      countCrossWRange g gs_all ra rb flip acc.length (acc.length + sumNat (fun _ => 1) l) = sumNat hitM l := by
  intro cyc uRef stepM hitM l acc gs_all rest hwfA hall
  have hcr_atom : ∀ (r1' r2' : Fin g.blocks) (s1 s2 : Bool),
      isDCrossPair ra.val rb.val flip (.atom (g.blockOrbit r1') s1) (.atom (g.blockOrbit r2') s2) =
        decide (((r1'.val = ra.val ∧ r2'.val = rb.val) ∨ (r1'.val = rb.val ∧ r2'.val = ra.val)) ∧ xor s1 s2 = flip) := by
    intro _ _ _ _; rfl
  exact countCrossWRange_pushEach g stepM (fun _ => 1) hitM ra rb flip
    (fun a i ha => ⟨⟨_, rfl, rfl⟩, wfWList_snoc ha trivial trivial⟩)
    (fun a gsa i r _ h => by
      rw [countCrossWRange_single g gsa ra rb flip a.length (by rw [h]; simp [stepM])]
      have hg0 : gsa[a.length]'(by rw [h]; simp [stepM]) = ⟨true, uRef i false, uRef (cyc (i.val + 1)) true⟩ := by
        have h1 : gsa = a ++ ([⟨true, uRef i false, uRef (cyc (i.val + 1)) true⟩] ++ r) := by rw [h]; simp [stepM, List.append_assoc]
        rw [list_getElem_eq_of_eq h1 a.length (by rw [h]; simp [stepM]), List.getElem_append_right (Nat.le_refl _)]; simp
      have hu1 : evalWRef (embed g.rep) gsa (uRef i false) = .atom (g.blockOrbit i) false := by
        simp [uRef, evalWRef, embed, g.repCoord_val, embedAtom]; rfl
      have hu2 : evalWRef (embed g.rep) gsa (uRef (cyc (i.val + 1)) true) = .atom (g.blockOrbit (cyc (i.val + 1))) true := by
        simp [uRef, evalWRef, embed, g.repCoord_val, embedAtom, Mk.invPBool_atom]; rfl
      simp only [hg0, Bool.true_and, hu1, hu2, hcr_atom, Bool.false_xor]
      dsimp only [hitM]
      by_cases hc : ((i.val = ra.val ∧ (cyc (i.val + 1)).val = rb.val) ∨ (i.val = rb.val ∧ (cyc (i.val + 1)).val = ra.val)) ∧ flip = true
      · simp [hc]
      · have hc' : ¬ (((i.val = ra.val ∧ (cyc (i.val + 1)).val = rb.val) ∨ (i.val = rb.val ∧ (cyc (i.val + 1)).val = ra.val)) ∧ true = flip) := by
          intro ⟨h1, h2⟩; exact hc ⟨h1, h2.symm⟩
        simp [hc]) l acc gs_all rest hwfA hall

/-- Helper: 7-stage split of `countCrossWRange` from `0` to `n7` when stages 0 and 6 are zero. -/
private theorem countCrossWRange_7stage {k n : Nat} (g : Cell k n) (gs : List (WGate n))
    (ra rb : Fin g.blocks) (flip : Bool)
    (n0 n1 n2 n3 n4 n5 n6 n7 : Nat)
    (h01 : n0 ≤ n1) (h12 : n1 ≤ n2) (h23 : n2 ≤ n3) (h34 : n3 ≤ n4)
    (h45 : n4 ≤ n5) (h56 : n5 ≤ n6) (h67 : n6 ≤ n7)
    (hz0 : countCrossWRange g gs ra rb flip 0 n0 = 0)
    (hz5 : countCrossWRange g gs ra rb flip n5 n6 = 0) :
    countCrossWRange g gs ra rb flip 0 n7 =
      countCrossWRange g gs ra rb flip n0 n1 +
      countCrossWRange g gs ra rb flip n1 n2 +
      countCrossWRange g gs ra rb flip n2 n3 +
      countCrossWRange g gs ra rb flip n3 n4 +
      countCrossWRange g gs ra rb flip n4 n5 +
      countCrossWRange g gs ra rb flip n6 n7 := by
  rw [countCrossWRange_split g gs ra rb flip (b := n0) (Nat.zero_le n0) (by omega), hz0, Nat.zero_add,
      countCrossWRange_split g gs ra rb flip (b := n1) h01 (by omega),
      countCrossWRange_split g gs ra rb flip (b := n2) h12 (by omega),
      countCrossWRange_split g gs ra rb flip (b := n3) h23 (by omega),
      countCrossWRange_split g gs ra rb flip (b := n4) h34 (by omega),
      countCrossWRange_split g gs ra rb flip (b := n5) h45 (by omega),
      countCrossWRange_split g gs ra rb flip (b := n6) h56 h67, hz5, Nat.zero_add]
  omega

/-- **Construction J3 / Theorem J(4)–(5) Upper Bound + Negative Result N1 (J3)**:
    Unified `IsLeafP` construction for all `b ≥ 3` and `h ≥ 0`:
    - Size `2b^2 + 2(m - b) + 4` when `h = 0` (`= D_0 + 5`),
    - Size `2b^2 + 2(m - b) + h + 4` when `h ≥ 1` (`= D_0 + 3`),
    - Negative Result N1: every signed cross bucket `(r1 < r2, flip)` has multiplicity `1`
      EXCEPT `(0, 1, true)` which has multiplicity `2` (`b(b - 1) - 1` of `b(b - 1)` buckets of size 1). -/
theorem theorem_J_upper_b_ge3_and_N1 {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) :
    ∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧
      d.size = 2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) + 4 + (if 1 ≤ g.hLen then g.hLen else 0) ∧
      (∀ r1 r2 : Fin g.blocks, r1.val < r2.val → ∀ flip : Bool,
        crossDag (p := 0) g d r1 r2 flip = if r1.val = 0 ∧ r2.val = 1 ∧ flip = true then 2 else 1) := by
  let b := g.blocks
  have hb0 : 0 < b := g.hblocks_pos
  let r0 : Fin b := ⟨0, by omega⟩
  let r1 : Fin b := ⟨1, by omega⟩
  let r2 : Fin b := ⟨2, by omega⟩
  let rLast : Fin b := ⟨b - 1, by omega⟩
  let cyc (i : Nat) : Fin b := cycFin b hb0 i
  let uRef (r : Fin b) (neg : Bool) : WRef n := (.inl (g.repCoord r), neg)
  -- Stage 1: `Z_0..Z_{b-1}` (`m - b` gates) and `NZ_0..NZ_{b-1}` (`m - b` gates).
  let pZ := pushAllBlockConjs g false []
  obtain ⟨⟨sZ, hsZ, hsZl⟩, hwfZ, hlenZ, hwfZ_refs, hlpZ, hZ_ev⟩ := pushAllBlockConjs_spec g false [] wfWList_nil
  obtain ⟨hlpZ_g, hlpZ_refs⟩ := hlpZ lpWList_nil
  let pN := pushAllBlockConjs g true pZ.1
  obtain ⟨⟨sN, hsN, hsNl⟩, hwfN, hlenN, hwfN_refs, hlpN, hN_ev⟩ := pushAllBlockConjs_spec g true pZ.1 hwfZ
  obtain ⟨hlpN_g, hlpN_refs⟩ := hlpN hlpZ_g
  -- Stage 2: optional neutral guard `E` (`h` gates if `h ≥ 1`, `0` if `h = 0`).
  let pE : List (WGate n) × Option (WRef n) :=
    match g.neutralList with
    | [] => (pN.1, none)
    | v0 :: vs => let r := pushNeutGuard pN.1 v0 vs; (r.1, some r.2)
  have hpE_spec :
      (∃ sE, pE.1 = pN.1 ++ sE ∧ sE.length = (if 1 ≤ g.hLen then g.hLen else 0) ∧ ∀ gt ∈ sE, gt.isJoin = false) ∧
      wfWList pE.1 ∧ lpWList pE.1 ∧
      (∀ r, pE.2 = some r → r.wf pE.1.length ∧ r.lp) ∧
      (∀ x : Word k n, match pE.2 with
        | none => g.hLen = 0
        | some r => 1 ≤ g.hLen ∧
            (evalWRef (embed x) pE.1 r = .neut ↔ ∀ v : Fin n, g.inB v = true → x v = none) ∧
            (evalWRef (embed x) pE.1 r = .neut ∨ evalWRef (embed x) pE.1 r = .bot)) := by
    dsimp only [pE]
    cases hnl : g.neutralList with
    | nil =>
        have hh0 : g.hLen = 0 := by unfold Cell.hLen; rw [hnl]; rfl
        refine ⟨⟨[], by simp, by simp [hh0], (fun _ h => nomatch h)⟩, hwfN, hlpN_g, (fun _ h => nomatch h), fun _ => hh0⟩
    | cons v0 vs =>
        have hlen_vs : vs.length + 1 = g.hLen := by unfold Cell.hLen; rw [hnl]; simp
        have hh1 : 1 ≤ g.hLen := by omega
        obtain ⟨⟨sE, hsE, hsEl⟩, hwfE, hE_wf, hlpE, hE_ev⟩ := pushNeutGuard_spec pN.1 v0 vs hwfN
        obtain ⟨hlpE_g, hE_lp⟩ := hlpE hlpN_g
        obtain ⟨sE', hsE', hnjE⟩ := pushNeutGuard_no_joins pN.1 v0 vs
        have hsE_eq : sE = sE' := List.append_cancel_left (hsE.symm.trans hsE')
        refine ⟨⟨sE, hsE, by simp [hh1, hsEl, hlen_vs], hsE_eq ▸ hnjE⟩, hwfE, hlpE_g,
          fun r hr => by injection hr with h; subst h; exact ⟨hE_wf, hE_lp⟩, fun x => ?_⟩
        refine ⟨hh1, ?_, ?_⟩
        · rw [hE_ev k x]
          constructor
          · intro hn v hv
            have hvm : v ∈ v0 :: vs := by rw [← hnl]; exact List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩
            by_cases hxv : x v = none
            · exact hxv
            · exfalso; have hbot := neutVal_eq_bot_of_exists_some x v0 vs v hvm hxv; rw [hbot] at hn; cases hn
          · intro hall
            exact neutVal_eq_neut_of_all_none x v0 vs (fun v hv => hall v (List.mem_filter.mp (by rw [hnl]; exact hv : v ∈ g.neutralList)).2)
        · rw [hE_ev k x]; exact neutVal_eq_neut_or_bot x v0 vs
  obtain ⟨⟨sE, hsE, hsEl, hnjE⟩, hwfE, hlpE_g, hE_wflp, hE_sem⟩ := hpE_spec
  let getZ (r : Fin b) : WRef n := pZ.2[r.val]'(by rw [hlenZ]; exact r.isLt)
  let getN (r : Fin b) : WRef n := pN.2[r.val]'(by rw [hlenN]; exact r.isLt)
  have hgetZ_wf : ∀ r : Fin b, (getZ r).wf pE.1.length := fun r =>
    WRef.wf_mono (by
      change pZ.1.length ≤ pE.1.length
      rw [show pE.1 = pN.1 ++ sE from hsE, @List.length_append _ pN.1 sE,
          show pN.1 = pZ.1 ++ sN from hsN, @List.length_append _ pZ.1 sN]; omega) (hwfZ_refs _ (List.getElem_mem _))
  have hgetN_wf : ∀ r : Fin b, (getN r).wf pE.1.length := fun r =>
    WRef.wf_mono (by
      change pN.1.length ≤ pE.1.length
      rw [show pE.1 = pN.1 ++ sE from hsE, @List.length_append _ pN.1 sE]; exact Nat.le_add_right _ _) (hwfN_refs _ (List.getElem_mem _))
  have hgetZ_lp : ∀ r : Fin b, (getZ r).lp := fun r => hlpZ_refs _ (List.getElem_mem _)
  have hgetN_lp : ∀ r : Fin b, (getN r).lp := fun r => hlpN_refs _ (List.getElem_mem _)
  have hgetZ_ev : ∀ (x : Word k n) (r : Fin b), evalWRef (embed x) pE.1 (getZ r) = blockVal g x r := fun x r => by
    rw [show pE.1 = pN.1 ++ sE from hsE, show pN.1 = pZ.1 ++ sN from hsN,
        List.append_assoc, evalWRef_append_left _ _ _ (hwfZ_refs _ (List.getElem_mem _)), hZ_ev x r _]; rfl
  have hgetN_ev : ∀ (x : Word k n) (r : Fin b), evalWRef (embed x) pE.1 (getN r) = Mk.invP (blockVal g x r) := fun x r => by
    rw [show pE.1 = pN.1 ++ sE from hsE, evalWRef_append_left _ _ _ (hwfN_refs _ (List.getElem_mem _)), hN_ev x r _]; rfl
  -- Stage 3: Build factors of `W`:
  -- (a) `J0 = u1 ∨ u2`, `J1 = u2 ∨ u_{3%b}` (2 gates)
  let k_base := pE.1.length
  let gJ0 : WGate n := ⟨true, uRef r1 false, uRef r2 false⟩
  let gJ1 : WGate n := ⟨true, uRef r2 false, uRef (cyc 3) false⟩
  let gsJ := pE.1 ++ [gJ0, gJ1]
  have hwfJ : wfWList gsJ := by
    have : gsJ = (pE.1 ++ [gJ0]) ++ [gJ1] := by simp [gsJ]
    rw [this]; exact wfWList_snoc (wfWList_snoc hwfE trivial trivial) trivial trivial
  have hlpJ : lpWList gsJ := by
    have : gsJ = (pE.1 ++ [gJ0]) ++ [gJ1] := by simp [gsJ]
    rw [this]; exact lpWList_snoc (lpWList_snoc hlpE_g trivial trivial) trivial trivial
  let refJ0 : WRef n := (.inr k_base, false)
  let refJ1 : WRef n := (.inr (k_base + 1), false)
  -- (b) `F_i` for `i ∈ 2..b-2` (`b - 3` items × 3 gates)
  let fIdxs : List (Fin b) := (List.finRange (b - 3)).map (fun j => ⟨j.val + 2, by omega⟩)
  let stepF (acc : List (WGate n)) (i : Fin b) : List (WGate n) × WRef n :=
    let L := acc.length
    let i1 := cyc (i.val + 1); let i2 := cyc (i.val + 2)
    (acc ++ [⟨true, uRef i1 false, uRef i2 false⟩,
             ⟨false, getN i, (.inr L, false)⟩,
             ⟨true, getZ i, (.inr (L + 1), false)⟩],
     (.inr (L + 2), false))
  -- (c) `F_{b-1}^{rev}` (3 gates)
  let stepFRev (acc : List (WGate n)) : List (WGate n) × WRef n :=
    let L := acc.length
    (acc ++ [⟨true, uRef r0 true, uRef r1 true⟩,
             ⟨false, getZ rLast, (.inr L, false)⟩,
             ⟨true, getN rLast, (.inr (L + 1), false)⟩],
     (.inr (L + 2), false))
  -- (d) `M_i` for `i ∈ 1..b-1` (`b - 1` items × 1 gate)
  let mIdxs : List (Fin b) := (List.finRange (b - 1)).map (fun j => ⟨j.val + 1, by omega⟩)
  let stepM (acc : List (WGate n)) (i : Fin b) : List (WGate n) × WRef n :=
    let L := acc.length
    (acc ++ [⟨true, uRef i false, uRef (cyc (i.val + 1)) true⟩], (.inr L, false))
  -- (e) `C_{p,r}` for `(p, r) ∈ nonAdjPairs b` (`|nonAdjPairs b|` items × 3 gates)
  let stepC (acc : List (WGate n)) (pr : Fin b × Fin b) : List (WGate n) × WRef n :=
    let L := acc.length
    let p1 := cyc (pr.1.val + 1); let r1' := cyc (pr.2.val + 1)
    (acc ++ [⟨true, uRef pr.1 false, uRef pr.2 false⟩,
             ⟨false, uRef r1' true, (.inr L, false)⟩,
             ⟨true, uRef p1 false, (.inr (L + 1), false)⟩],
     (.inr (L + 2), false))
  let pF := pushEach stepF gsJ fIdxs
  let pFR := stepFRev pF.1
  let pM := pushEach stepM pFR.1 mIdxs
  let pC := pushEach stepC pM.1 (nonAdjPairs b)
  let factorRefs : List (WRef n) := refJ1 :: (pF.2 ++ [pFR.2] ++ pM.2 ++ pC.2)
  let pW := pushMeetW pC.1 refJ0 factorRefs
  -- Stage 4: 11-gate two-block finalizer on blocks `0, 1`.
  let kW := pW.1.length
  let gU : WGate n := ⟨true, pE.2.getD (.inr kW, false), (.inr (kW + 1), false)⟩
  let finTail : List (WGate n) := [
    ⟨false, getZ r0, pW.2⟩,                                     -- kW + 0 : X' = Z0 ∧ W
    ⟨false, getN r0, pW.2⟩,                                     -- kW + 1 : N' = NZ0 ∧ W
    gU,                                                         -- kW + 2 : U  = X' ∨ N' or E ∨ N'
    ⟨false, getN r1, (.inr (kW + 2), false)⟩,                   -- kW + 3 : Q  = NZ1 ∧ U
    ⟨true, getZ r1, (.inr (kW + 3), false)⟩,                    -- kW + 4 : V  = Z1 ∨ Q
    ⟨false, (.inr (kW + 1), false), (.inr (kW + 4), false)⟩,    -- kW + 5 : S  = N' ∧ V
    ⟨true, (.inr kW, false), (.inr (kW + 5), false)⟩,           -- kW + 6 : A  = X' ∨ S
    ⟨true, getZ r1, (.inr (kW + 5), false)⟩,                    -- kW + 7 : B  = Z1 ∨ S
    ⟨true, (.inr kW, false), (.inr (kW + 3), false)⟩,           -- kW + 8 : C  = X' ∨ Q
    ⟨false, (.inr (kW + 6), false), (.inr (kW + 7), false)⟩,    -- kW + 9 : AB = A ∧ B
    ⟨false, (.inr (kW + 9), false), (.inr (kW + 8), false)⟩     -- kW + 10: G  = AB ∧ C
  ]
  let gs := pW.1 ++ finTail
  -- Helper: specs for `stepF`, `stepFRev`, `stepM`, `stepC` (wf, lp, eval).
  have hstepF_wf : ∀ acc (i : Fin b), wfWList acc → k_base ≤ acc.length →
      (∃ suf, (stepF acc i).1 = acc ++ suf ∧ suf.length = 3) ∧
      wfWList (stepF acc i).1 ∧ (stepF acc i).2.wf (stepF acc i).1.length := by
    intro acc i hacc hge
    let L := acc.length
    have hZ_w : (getZ i).wf L := WRef.wf_mono hge (hgetZ_wf i)
    have hN_w : (getN i).wf L := WRef.wf_mono hge (hgetN_wf i)
    have h1 := wfWList_snoc (gt := ⟨true, uRef (cyc (i.val + 1)) false, uRef (cyc (i.val + 2)) false⟩) hacc trivial trivial
    have h2 := wfWList_snoc (gt := ⟨false, getN i, (.inr L, false)⟩) h1 (WRef.wf_mono (by simp [L]) hN_w) (by simp [WRef.wf, L])
    have h3 := wfWList_snoc (gt := ⟨true, getZ i, (.inr (L + 1), false)⟩) h2 (WRef.wf_mono (by simp [L]) hZ_w) (by simp [WRef.wf, L])
    have heq : (stepF acc i).1 = ((acc ++ [⟨true, uRef (cyc (i.val + 1)) false, uRef (cyc (i.val + 2)) false⟩]) ++
        [⟨false, getN i, (.inr L, false)⟩]) ++ [⟨true, getZ i, (.inr (L + 1), false)⟩] := by simp [stepF, L]
    refine ⟨⟨_, rfl, rfl⟩, heq ▸ h3, by simp [stepF, WRef.wf]⟩
  have hstepF_lp : ∀ acc (i : Fin b), lpWList acc → lpWList (stepF acc i).1 ∧ (stepF acc i).2.lp := by
    intro acc i hacc
    let L := acc.length
    have heq : (stepF acc i).1 = ((acc ++ [⟨true, uRef (cyc (i.val + 1)) false, uRef (cyc (i.val + 2)) false⟩]) ++
        [⟨false, getN i, (.inr L, false)⟩]) ++ [⟨true, getZ i, (.inr (L + 1), false)⟩] := by simp [stepF, L]
    refine ⟨heq ▸ lpWList_snoc (lpWList_snoc (lpWList_snoc hacc trivial trivial) (hgetN_lp i) rfl) (hgetZ_lp i) rfl, rfl⟩
  have hstepM_wf : ∀ acc (i : Fin b), wfWList acc →
      (∃ suf, (stepM acc i).1 = acc ++ suf ∧ suf.length = 1) ∧
      wfWList (stepM acc i).1 ∧ (stepM acc i).2.wf (stepM acc i).1.length := by
    intro acc i hacc
    exact ⟨⟨_, rfl, rfl⟩, wfWList_snoc hacc trivial trivial, by simp [stepM, WRef.wf]⟩
  have hstepC_wf : ∀ acc (pr : Fin b × Fin b), wfWList acc →
      (∃ suf, (stepC acc pr).1 = acc ++ suf ∧ suf.length = 3) ∧
      wfWList (stepC acc pr).1 ∧ (stepC acc pr).2.wf (stepC acc pr).1.length := by
    intro acc pr hacc
    let L := acc.length
    have h1 := wfWList_snoc (gt := ⟨true, uRef pr.1 false, uRef pr.2 false⟩) hacc trivial trivial
    have h2 := wfWList_snoc (gt := ⟨false, uRef (cyc (pr.2.val + 1)) true, (.inr L, false)⟩) h1 trivial (by simp [WRef.wf, L])
    have h3 := wfWList_snoc (gt := ⟨true, uRef (cyc (pr.1.val + 1)) false, (.inr (L + 1), false)⟩) h2 trivial (by simp [WRef.wf, L])
    have heq : (stepC acc pr).1 = ((acc ++ [⟨true, uRef pr.1 false, uRef pr.2 false⟩]) ++
        [⟨false, uRef (cyc (pr.2.val + 1)) true, (.inr L, false)⟩]) ++ [⟨true, uRef (cyc (pr.1.val + 1)) false, (.inr (L + 1), false)⟩] := by simp [stepC, L]
    exact ⟨⟨_, rfl, rfl⟩, heq ▸ h3, by simp [stepC, WRef.wf]⟩
  -- Run `pushEach` specs cleanly!
  have hpF_spec : (∃ suf, pF.1 = gsJ ++ suf ∧ suf.length = 3 * (b - 3)) ∧
      wfWList pF.1 ∧ pF.2.length = b - 3 ∧ (∀ r ∈ pF.2, r.wf pF.1.length) ∧
      lpWList pF.1 ∧ (∀ r ∈ pF.2, r.lp) ∧
      ∀ (x : Word k n) (idx : Nat) (h1 : idx < pF.2.length) (h2 : idx < fIdxs.length),
        evalWRef (embed x) pF.1 (pF.2[idx]'h1) = j3FVal g x (fIdxs[idx]'h2) := by
    obtain ⟨⟨sF, hsF, hsFl⟩, hwfF', hlenF', hwfF_refs', hlpF', hlpF_refs', hF_ev'⟩ :=
      j3_pushF_spec g pE.1 getZ getN hgetZ_wf hgetN_wf hgetZ_lp hgetN_lp hgetZ_ev hgetN_ev fIdxs gsJ hwfJ hlpJ ⟨[gJ0, gJ1], rfl⟩
    have hf_len : fIdxs.length = b - 3 := by simp [fIdxs]
    exact ⟨⟨sF, hsF, by rw [← hf_len]; exact hsFl⟩, hwfF', hlenF'.trans hf_len, hwfF_refs', hlpF', hlpF_refs', hF_ev'⟩
  obtain ⟨⟨sF, hsF, hsFl⟩, hwfF, hlenF, hwfF_refs, hlpF, hlpF_refs, hF_ev⟩ := hpF_spec
  -- Spec for `pFR = stepFRev pF.1`:
  have hpFR_spec : (∃ suf, pFR.1 = pF.1 ++ suf ∧ suf.length = 3) ∧
      wfWList pFR.1 ∧ pFR.2.wf pFR.1.length ∧ lpWList pFR.1 ∧ pFR.2.lp ∧
      ∀ x : Word k n, evalWRef (embed x) pFR.1 pFR.2 = j3FRevVal g hb x := by
    let L := pF.1.length
    have hge : k_base ≤ L := by change k_base ≤ pF.1.length; rw [show pF.1 = gsJ ++ sF from hsF]; simp [gsJ, k_base]
    let g1 : WGate n := ⟨true, uRef r0 true, uRef r1 true⟩
    let g2 : WGate n := ⟨false, getZ rLast, (.inr L, false)⟩
    let g3 : WGate n := ⟨true, getN rLast, (.inr (L + 1), false)⟩
    have hsp : pFR.1 = ((pF.1 ++ [g1]) ++ [g2]) ++ [g3] := by simp [pFR, stepFRev, g1, g2, g3, L]
    have hZ_w : (getZ rLast).wf L := WRef.wf_mono hge (hgetZ_wf rLast)
    have hN_w : (getN rLast).wf L := WRef.wf_mono hge (hgetN_wf rLast)
    have hwfFR : wfWList pFR.1 := hsp ▸ wfWList_snoc (wfWList_snoc (wfWList_snoc hwfF trivial trivial) (WRef.wf_mono (by simp [L]) hZ_w) (by simp [WRef.wf]; omega)) (WRef.wf_mono (by simp [L]) hN_w) (by simp [WRef.wf]; omega)
    have hlpFR : lpWList pFR.1 := hsp ▸ lpWList_snoc (lpWList_snoc (lpWList_snoc hlpF trivial trivial) (hgetZ_lp rLast) rfl) (hgetN_lp rLast) rfl
    refine ⟨⟨_, rfl, rfl⟩, hwfFR, by simp [pFR, stepFRev, WRef.wf], hlpFR, rfl, fun x => ?_⟩
    have hZ_acc : evalWRef (embed x) (pF.1 ++ [g1]) (getZ rLast) = blockVal g x rLast := by
      have : pF.1 ++ [g1] = pE.1 ++ ([gJ0, gJ1] ++ sF ++ [g1]) := by rw [show pF.1 = gsJ ++ sF from hsF]; simp [gsJ, List.append_assoc]
      rw [this, evalWRef_append_left _ _ _ (hgetZ_wf rLast), hgetZ_ev x rLast]
    have hN_acc : evalWRef (embed x) ((pF.1 ++ [g1]) ++ [g2]) (getN rLast) = Mk.invP (blockVal g x rLast) := by
      have : (pF.1 ++ [g1]) ++ [g2] = pE.1 ++ ([gJ0, gJ1] ++ sF ++ [g1, g2]) := by rw [show pF.1 = gsJ ++ sF from hsF]; simp [gsJ, List.append_assoc]
      rw [this, evalWRef_append_left _ _ _ (hgetN_wf rLast), hgetN_ev x rLast]
    have hv1 : evalWList (embed x) (pF.1 ++ [g1]) L =
        Mk.join (Mk.invP (embed x (g.repCoord r0))) (Mk.invP (embed x (g.repCoord r1))) := by
      rw [show L = pF.1.length from rfl, evalWList_snoc_last (embed x) pF.1 g1 trivial trivial]; rfl
    have hv2 : evalWList (embed x) ((pF.1 ++ [g1]) ++ [g2]) (L + 1) =
        Mk.meet (blockVal g x rLast) (Mk.join (Mk.invP (embed x (g.repCoord r0))) (Mk.invP (embed x (g.repCoord r1)))) := by
      have hlen : (pF.1 ++ [g1]).length = L + 1 := by simp [L]
      rw [← hlen, evalWList_snoc_last (embed x) (pF.1 ++ [g1]) g2 (WRef.wf_mono (by simp [L]) hZ_w) (by simp [WRef.wf]; omega)]
      simp only [g2, Bool.false_eq_true, ite_false]
      rw [hZ_acc]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hv1]
    have hlen2 : ((pF.1 ++ [g1]) ++ [g2]).length = L + 2 := by simp [L]
    change evalWList (embed x) pFR.1 (L + 2) = j3FRevVal g hb x
    rw [hsp, ← hlen2, evalWList_snoc_last (embed x) _ g3 (WRef.wf_mono (by simp [L]) hN_w) (by simp [WRef.wf]; omega)]
    simp only [g3, ite_true]
    rw [hN_acc]; simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hv2]; rfl
  obtain ⟨⟨sFR, hsFR, hsFRl⟩, hwfFR, hFR_wf, hlpFR, hFR_lp, hFR_ev⟩ := hpFR_spec
  -- Spec for `pM`:
  obtain ⟨⟨sM, hsM, hsMl⟩, hwfM, hlenM, hwfM_refs, hM_ev⟩ :=
    pushEach_spec stepM (fun _ => 1) hstepM_wf mIdxs pFR.1 hwfFR
  have hsumM : sumNat (fun _ : Fin b => 1) mIdxs = b - 1 := by rw [sumNat_const, Nat.one_mul]; simp [mIdxs]
  rw [hsumM] at hsMl
  obtain ⟨hlpM, hlpM_refs⟩ := pushEach_lp stepM
    (fun acc i hacc => ⟨(hstepM_wf acc i hacc).2.1, fun hl => ⟨lpWList_snoc hl trivial trivial, rfl⟩⟩) mIdxs pFR.1 hwfFR hlpFR
  -- Spec for `pC`:
  obtain ⟨⟨sC, hsC, hsCl⟩, hwfC, hlenC, hwfC_refs, hC_ev⟩ :=
    pushEach_spec stepC (fun _ => 3) hstepC_wf (nonAdjPairs b) pM.1 hwfM
  have hsumC : sumNat (fun _ : Fin b × Fin b => 3) (nonAdjPairs b) = 3 * (nonAdjPairs b).length := by
    rw [sumNat_const, Nat.mul_comm]
  rw [hsumC] at hsCl
  obtain ⟨hlpC, hlpC_refs⟩ := pushEach_lp stepC
    (fun acc pr hacc => ⟨(hstepC_wf acc pr hacc).2.1, fun hl => by
      let L := acc.length
      have heq : (stepC acc pr).1 = ((acc ++ [⟨true, uRef pr.1 false, uRef pr.2 false⟩]) ++
          [⟨false, uRef (cyc (pr.2.val + 1)) true, (.inr L, false)⟩]) ++ [⟨true, uRef (cyc (pr.1.val + 1)) false, (.inr (L + 1), false)⟩] := by simp [stepC, L]
      exact ⟨heq ▸ lpWList_snoc (lpWList_snoc (lpWList_snoc hl trivial trivial) trivial rfl) trivial rfl, rfl⟩⟩)
    (nonAdjPairs b) pM.1 hwfM hlpM
  -- Spec for `pW = pushMeetW pC.1 refJ0 factorRefs`:
  have hrefJ0_wfC : refJ0.wf pC.1.length := by
    simp only [refJ0, WRef.wf]
    rw [show pC.1 = pM.1 ++ sC from hsC, show pM.1 = pFR.1 ++ sM from hsM,
        show pFR.1 = pF.1 ++ sFR from hsFR, show pF.1 = gsJ ++ sF from hsF]
    simp [gsJ, k_base]
  have hfac_wfC : ∀ r ∈ factorRefs, r.wf pC.1.length := by
    intro r hr
    simp only [factorRefs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | (((h | rfl) | h) | h)
    · simp only [refJ1, WRef.wf]
      rw [show pC.1 = pM.1 ++ sC from hsC, show pM.1 = pFR.1 ++ sM from hsM,
          show pFR.1 = pF.1 ++ sFR from hsFR, show pF.1 = gsJ ++ sF from hsF]
      simp [gsJ, k_base]
    · exact WRef.wf_mono (by
        change pF.1.length ≤ pC.1.length
        rw [show pC.1 = pM.1 ++ sC from hsC, show pM.1 = pFR.1 ++ sM from hsM, show pFR.1 = pF.1 ++ sFR from hsFR,
            @List.length_append _ _ sC, @List.length_append _ _ sM, @List.length_append _ pF.1 sFR]; omega) (hwfF_refs r h)
    · exact WRef.wf_mono (by
        change pFR.1.length ≤ pC.1.length
        rw [show pC.1 = pM.1 ++ sC from hsC, show pM.1 = pFR.1 ++ sM from hsM,
            @List.length_append _ _ sC, @List.length_append _ pFR.1 sM]; omega) hFR_wf
    · exact WRef.wf_mono (by
        change pM.1.length ≤ pC.1.length
        rw [show pC.1 = pM.1 ++ sC from hsC, @List.length_append _ pM.1 sC]; exact Nat.le_add_right _ _) (hwfM_refs r h)
    · exact hwfC_refs r h
  have hfac_lp : ∀ r ∈ factorRefs, r.lp := by
    intro r hr
    simp only [factorRefs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | (((h | rfl) | h) | h)
    · rfl
    · exact hlpF_refs r h
    · exact hFR_lp
    · exact hlpM_refs r h
    · exact hlpC_refs r h
  obtain ⟨⟨sW, hsW, hsWl⟩, hwfW, hW_wf, hlpW_fn, hW_ev⟩ := pushMeetW_spec factorRefs pC.1 refJ0 hwfC hrefJ0_wfC hfac_wfC
  obtain ⟨hlpW, hW_lp⟩ := hlpW_fn hlpC rfl hfac_lp
  -- WF and LP of `gs = pW.1 ++ finTail`:
  have hE_le_kW : pE.1.length ≤ kW := by
    change pE.1.length ≤ pW.1.length
    rw [show pW.1 = pC.1 ++ sW from hsW, show pC.1 = pM.1 ++ sC from hsC,
        show pM.1 = pFR.1 ++ sM from hsM, show pFR.1 = pF.1 ++ sFR from hsFR,
        show pF.1 = gsJ ++ sF from hsF]
    simp [gsJ]
  have hZ0_wfW : (getZ r0).wf kW := WRef.wf_mono hE_le_kW (hgetZ_wf r0)
  have hN0_wfW : (getN r0).wf kW := WRef.wf_mono hE_le_kW (hgetN_wf r0)
  have hZ1_wfW : (getZ r1).wf kW := WRef.wf_mono hE_le_kW (hgetZ_wf r1)
  have hN1_wfW : (getN r1).wf kW := WRef.wf_mono hE_le_kW (hgetN_wf r1)
  have hwf : wfWList gs := by
    intro idx hidx
    by_cases hlt : idx < kW
    · simp only [gs, List.getElem_append_left hlt]; exact hwfW idx hlt
    · have hge : kW ≤ idx := Nat.le_of_not_lt hlt
      have hoff : idx - kW < finTail.length := by
        have hlen : gs.length = kW + finTail.length := by simp [gs, kW]
        omega
      have h_eq : idx = kW + (idx - kW) := by omega
      rw [show gs[idx]'hidx = finTail[idx - kW]'hoff from by simp only [gs, kW]; exact List.getElem_append_right hge]
      revert hoff h_eq; generalize idx - kW = off; intro hoff h_eq
      match off with
      | 0 => exact ⟨WRef.wf_mono (by omega) hZ0_wfW, WRef.wf_mono (by omega) hW_wf⟩
      | 1 => exact ⟨WRef.wf_mono (by omega) hN0_wfW, WRef.wf_mono (by omega) hW_wf⟩
      | 2 =>
          dsimp only [finTail, gU]
          cases hpe : pE.2 with
          | none => exact ⟨by simp [WRef.wf]; omega, by simp [WRef.wf]; omega⟩
          | some rE => exact ⟨by simp only [Option.getD_some]; exact WRef.wf_mono (by omega) (hE_wflp rE hpe).1, by simp [WRef.wf]; omega⟩
      | 3 => exact ⟨WRef.wf_mono (by omega) hN1_wfW, by simp [finTail, WRef.wf]; omega⟩
      | 4 => exact ⟨WRef.wf_mono (by omega) hZ1_wfW, by simp [finTail, WRef.wf]; omega⟩
      | 5 => exact ⟨by simp [finTail, WRef.wf]; omega, by simp [finTail, WRef.wf]; omega⟩
      | 6 => exact ⟨by simp [finTail, WRef.wf]; omega, by simp [finTail, WRef.wf]; omega⟩
      | 7 => exact ⟨WRef.wf_mono (by omega) hZ1_wfW, by simp [finTail, WRef.wf]; omega⟩
      | 8 => exact ⟨by simp [finTail, WRef.wf]; omega, by simp [finTail, WRef.wf]; omega⟩
      | 9 => exact ⟨by simp [finTail, WRef.wf]; omega, by simp [finTail, WRef.wf]; omega⟩
      | 10 => exact ⟨by simp [finTail, WRef.wf]; omega, by simp [finTail, WRef.wf]; omega⟩
      | m + 11 => exfalso; simp [finTail] at hoff; omega
  have hlp : lpWList gs := by
    intro idx hidx
    by_cases hlt : idx < kW
    · simp only [gs, List.getElem_append_left hlt]; exact hlpW idx hlt
    · have hge : kW ≤ idx := Nat.le_of_not_lt hlt
      have hoff : idx - kW < finTail.length := by
        have hlen : gs.length = kW + finTail.length := by simp [gs, kW]
        omega
      rw [show gs[idx]'hidx = finTail[idx - kW]'hoff from by simp only [gs, kW]; exact List.getElem_append_right hge]
      revert hoff; generalize idx - kW = off; intro hoff
      match off with
      | 0 => exact ⟨hgetZ_lp r0, hW_lp⟩
      | 1 => exact ⟨hgetN_lp r0, hW_lp⟩
      | 2 =>
          dsimp only [finTail, gU]
          cases hpe : pE.2 with
          | none => exact ⟨rfl, rfl⟩
          | some rE => exact ⟨by simp only [Option.getD_some]; exact (hE_wflp rE hpe).2, rfl⟩
      | 3 => exact ⟨hgetN_lp r1, rfl⟩
      | 4 => exact ⟨hgetZ_lp r1, rfl⟩
      | 5 | 6 | 8 | 9 | 10 => exact ⟨rfl, rfl⟩
      | 7 => exact ⟨hgetZ_lp r1, rfl⟩
      | m + 11 => exfalso; simp [finTail] at hoff; omega
  let out : WRef n := (.inr (kW + 10), false)
  have hout : out.wf gs.length := by simp [out, gs, finTail, WRef.wf, kW]
  let d := compileDag gs hwf out hout
  -- Exact evaluation of every factor in `W` and of the 11-gate finalizer!
  have hW_val_mem : ∀ (x : Word k n),
      let w := evalWRef (embed x) pW.1 pW.2
      (w = Mk.join (embed x (g.repCoord r1)) (embed x (g.repCoord r2)) ∨
       w = Mk.join (embed x (g.repCoord r2)) (embed x (g.repCoord (cyc 3))) ∨
       (∃ i ∈ fIdxs, w = j3FVal g x i) ∨
       w = j3FRevVal g hb x ∨
       (∃ i ∈ mIdxs, w = j3MVal g x i) ∨
       (∃ pr ∈ nonAdjPairs b, w = j3CVal g x pr.1 pr.2) ∨
       w = .bot) ∧
      (Mk.le w (Mk.join (embed x (g.repCoord r1)) (embed x (g.repCoord r2)))) ∧
      (Mk.le w (Mk.join (embed x (g.repCoord r2)) (embed x (g.repCoord (cyc 3))))) ∧
      (∀ i ∈ fIdxs, Mk.le w (j3FVal g x i)) ∧
      (Mk.le w (j3FRevVal g hb x)) ∧
      (∀ i ∈ mIdxs, Mk.le w (j3MVal g x i)) ∧
      (∀ pr ∈ nonAdjPairs b, Mk.le w (j3CVal g x pr.1 pr.2)) ∧
      ((Mk.join (embed x (g.repCoord r1)) (embed x (g.repCoord r2)) = .top ∧
        Mk.join (embed x (g.repCoord r2)) (embed x (g.repCoord (cyc 3))) = .top ∧
        (∀ i ∈ fIdxs, j3FVal g x i = .top) ∧
        j3FRevVal g hb x = .top ∧
        (∀ i ∈ mIdxs, j3MVal g x i = .top) ∧
        (∀ pr ∈ nonAdjPairs b, j3CVal g x pr.1 pr.2 = .top)) → w = .top) ∧
      ((Mk.join (embed x (g.repCoord r1)) (embed x (g.repCoord r2)) = .neut ∧
        Mk.join (embed x (g.repCoord r2)) (embed x (g.repCoord (cyc 3))) = .neut ∧
        (∀ i ∈ fIdxs, j3FVal g x i = .neut) ∧
        j3FRevVal g hb x = .neut ∧
        (∀ i ∈ mIdxs, j3MVal g x i = .neut) ∧
        (∀ pr ∈ nonAdjPairs b, j3CVal g x pr.1 pr.2 = .neut)) → w = .neut) := by
    intro x
    -- Evaluate each factor ref in `pC.1`.
    have hJ0_ev : evalWRef (embed x) pC.1 refJ0 = Mk.join (embed x (g.repCoord r1)) (embed x (g.repCoord r2)) := by
      have : pC.1 = (pE.1 ++ [gJ0]) ++ ([gJ1] ++ sF ++ sFR ++ sM ++ sC) := by
        rw [show pC.1 = pM.1 ++ sC from hsC, show pM.1 = pFR.1 ++ sM from hsM,
            show pFR.1 = pF.1 ++ sFR from hsFR, show pF.1 = gsJ ++ sF from hsF]; simp [gsJ, List.append_assoc]
      rw [this, evalWRef_append_left _ _ _ (by simp [refJ0, WRef.wf, k_base])]
      simp only [refJ0, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      rw [show k_base = pE.1.length from rfl, evalWList_snoc_last (embed x) pE.1 gJ0 trivial trivial]; rfl
    have hJ1_ev : evalWRef (embed x) pC.1 refJ1 = Mk.join (embed x (g.repCoord r2)) (embed x (g.repCoord (cyc 3))) := by
      have : pC.1 = ((pE.1 ++ [gJ0]) ++ [gJ1]) ++ (sF ++ sFR ++ sM ++ sC) := by
        rw [show pC.1 = pM.1 ++ sC from hsC, show pM.1 = pFR.1 ++ sM from hsM,
            show pFR.1 = pF.1 ++ sFR from hsFR, show pF.1 = gsJ ++ sF from hsF]; simp [gsJ, List.append_assoc]
      rw [this, evalWRef_append_left _ _ _ (by simp [refJ1, WRef.wf, k_base])]
      simp only [refJ1, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      have hl : (pE.1 ++ [gJ0]).length = k_base + 1 := by simp [k_base]
      rw [← hl, evalWList_snoc_last (embed x) (pE.1 ++ [gJ0]) gJ1 trivial trivial]; rfl
    have hF_evC : pF.2.map (evalWRef (embed x) pC.1) = fIdxs.map (j3FVal g x) := by
      refine List.ext_getElem (by simp [hlenF, fIdxs]) fun idx h1 h2 => ?_
      simp only [List.getElem_map]
      have h1' : idx < pF.2.length := by simpa using h1
      have h2' : idx < fIdxs.length := by simpa using h2
      have hsp : pC.1 = pF.1 ++ (sFR ++ sM ++ sC) := by
        rw [show pC.1 = pM.1 ++ sC from hsC, show pM.1 = pFR.1 ++ sM from hsM,
            show pFR.1 = pF.1 ++ sFR from hsFR]; simp [List.append_assoc]
      have hev1 : evalWRef (embed x) pC.1 (pF.2[idx]'h1') = evalWRef (embed x) pF.1 (pF.2[idx]'h1') := by
        rw [hsp, evalWRef_append_left _ _ _ (hwfF_refs _ (List.getElem_mem h1'))]
      exact hev1.trans (hF_ev x idx h1' h2')
    have hFR_evC : evalWRef (embed x) pC.1 pFR.2 = j3FRevVal g hb x := by
      have hsp : pC.1 = pFR.1 ++ (sM ++ sC) := by
        rw [show pC.1 = pM.1 ++ sC from hsC, show pM.1 = pFR.1 ++ sM from hsM]; simp [List.append_assoc]
      rw [hsp, evalWRef_append_left _ _ _ hFR_wf, hFR_ev x]
    have hM_evC : pM.2.map (evalWRef (embed x) pC.1) = mIdxs.map (j3MVal g x) := by
      refine List.ext_getElem (by simp only [List.length_map]; exact hlenM) fun idx h1 h2 => ?_
      simp only [List.getElem_map]
      have h1' : idx < pM.2.length := by simpa using h1
      have h2' : idx < mIdxs.length := by simpa using h2
      have hev1 : evalWRef (embed x) pC.1 (pM.2[idx]'h1') = evalWRef (embed x) pM.1 (pM.2[idx]'h1') := by
        rw [show pC.1 = pM.1 ++ sC from hsC, evalWRef_append_left _ _ _ (hwfM_refs _ (List.getElem_mem h1'))]
      rw [hev1]
      exact hM_ev k (embed x) (j3MVal g x) (fun acc i hacc => by
        simp only [stepM, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
        rw [evalWList_snoc_last (embed x) acc ⟨true, uRef i false, uRef (cyc (i.val + 1)) true⟩ trivial trivial]; rfl) idx h1' h2'
    have hC_evC : pC.2.map (evalWRef (embed x) pC.1) = (nonAdjPairs b).map (fun pr => j3CVal g x pr.1 pr.2) := by
      refine List.ext_getElem (by simp only [List.length_map]; exact hlenC) fun idx h1 h2 => ?_
      simp only [List.getElem_map]
      exact hC_ev k (embed x) (fun pr => j3CVal g x pr.1 pr.2) (fun acc pr hacc => by
        let L := acc.length
        let g1 : WGate n := ⟨true, uRef pr.1 false, uRef pr.2 false⟩
        let g2 : WGate n := ⟨false, uRef (cyc (pr.2.val + 1)) true, (.inr L, false)⟩
        let g3 : WGate n := ⟨true, uRef (cyc (pr.1.val + 1)) false, (.inr (L + 1), false)⟩
        have hsp : (stepC acc pr).1 = ((acc ++ [g1]) ++ [g2]) ++ [g3] := by simp [stepC, g1, g2, g3, L]
        have hv1 : evalWList (embed x) (acc ++ [g1]) L = Mk.join (embed x (g.repCoord pr.1)) (embed x (g.repCoord pr.2)) := by
          rw [show L = acc.length from rfl, evalWList_snoc_last (embed x) acc g1 trivial trivial]; rfl
        have hv2 : evalWList (embed x) ((acc ++ [g1]) ++ [g2]) (L + 1) =
            Mk.meet (Mk.invP (embed x (g.repCoord (cyc (pr.2.val + 1)))))
              (Mk.join (embed x (g.repCoord pr.1)) (embed x (g.repCoord pr.2))) := by
          have hl : (acc ++ [g1]).length = L + 1 := by simp [L]
          rw [← hl, evalWList_snoc_last (embed x) _ g2 trivial (by simp [WRef.wf]; omega)]
          simp only [g2, Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool, hv1]; rfl
        have hl2 : ((acc ++ [g1]) ++ [g2]).length = L + 2 := by simp [L]
        change evalWList (embed x) (stepC acc pr).1 (L + 2) = j3CVal g x pr.1 pr.2
        rw [hsp, ← hl2, evalWList_snoc_last (embed x) _ g3 trivial (by simp [WRef.wf]; omega)]
        simp only [g3, ite_true, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hv2]; rfl) idx (by simp at h1; exact h1) (by simp at h2; exact h2)
    have hvals : factorRefs.map (evalWRef (embed x) pC.1) =
        Mk.join (embed x (g.repCoord r2)) (embed x (g.repCoord (cyc 3))) ::
          (fIdxs.map (j3FVal g x) ++ [j3FRevVal g hb x] ++ mIdxs.map (j3MVal g x) ++
           (nonAdjPairs b).map (fun pr => j3CVal g x pr.1 pr.2)) := by
      simp only [factorRefs, List.map_cons, List.map_append, List.map_nil, hJ1_ev, hF_evC, hFR_evC, hM_evC, hC_evC]
    have hW_eq : evalWRef (embed x) pW.1 pW.2 =
        meetList (Mk.join (embed x (g.repCoord r1)) (embed x (g.repCoord r2)))
          (factorRefs.map (evalWRef (embed x) pC.1)) := by
      rw [hW_ev k (embed x), hJ0_ev]
    -- Elementary properties of `meetList`:
    have hml_le_hd : ∀ (hd : Mk k) (l : List (Mk k)), Mk.le (meetList hd l) hd := by
      intro hd l; revert hd; induction l with
      | nil => intro hd; exact Mk.le_refl hd
      | cons y ys ih => intro hd; exact Mk.le_trans (ih _) (Mk.meet_le_left hd y)
    have hml_le_mem : ∀ (hd : Mk k) (l : List (Mk k)) (v : Mk k), v ∈ l → Mk.le (meetList hd l) v := by
      intro hd l; revert hd; induction l with
      | nil => intro _ _ h; cases h
      | cons y ys ih =>
          intro hd v hv; cases hv with
          | head => exact Mk.le_trans (hml_le_hd _ ys) (Mk.meet_le_right hd y)
          | tail _ hm => exact ih (Mk.meet hd y) v hm
    have hml_mem_or_bot : ∀ (hd : Mk k) (l : List (Mk k)), meetList hd l = hd ∨ (∃ v ∈ l, meetList hd l = v) ∨ meetList hd l = .bot := by
      intro hd l; revert hd; induction l with
      | nil => intro _; exact Or.inl rfl
      | cons y ys ih =>
          intro hd
          rcases ih (Mk.meet hd y) with h1 | ⟨v, hv, h2⟩ | h3
          · have hpair : Mk.meet hd y = hd ∨ Mk.meet hd y = y ∨ Mk.meet hd y = .bot := by
              cases hd <;> cases y <;> try (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
              rename_i o1 s1 o2 s2
              by_cases h : Mk.atom o1 s1 = .atom o2 s2
              · left; rw [h, Mk.meet_self]
              · right; right; exact Mk.meet_ne_atoms _ _ trivial trivial h
            rcases hpair with hp | hp | hp
            · exact Or.inl (h1.trans hp)
            · exact Or.inr (Or.inl ⟨y, List.Mem.head _, h1.trans hp⟩)
            · exact Or.inr (Or.inr (h1.trans hp))
          · exact Or.inr (Or.inl ⟨v, List.Mem.tail _ hv, h2⟩)
          · exact Or.inr (Or.inr h3)
    have hml_const : ∀ (c : Mk k) (l : List (Mk k)), (∀ v ∈ l, v = c) → meetList c l = c := by
      intro c l; induction l with
      | nil => intro _; rfl
      | cons y ys ih => intro hall; simp only [meetList, hall y (List.Mem.head _), Mk.meet_self]
                        exact ih (fun v hv => hall v (List.Mem.tail _ hv))
    rw [hW_eq, hvals]
    refine ⟨?_, hml_le_hd _ _, hml_le_mem _ _ _ (List.Mem.head _), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hml_mem_or_bot _ _ with h | ⟨v, hv, heq⟩ | h
      · exact Or.inl h
      · rcases List.mem_cons.mp hv with rfl | hm
        · exact Or.inr (Or.inl heq)
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hm
          rcases hm with (((⟨i, hi, rfl⟩ | rfl) | ⟨i, hi, rfl⟩) | ⟨pr, hpr, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨i, hi, heq⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl heq)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, heq⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pr, hpr, heq⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · intro i hi; exact hml_le_mem _ _ _ (List.mem_cons.mpr (Or.inr (by simp only [List.mem_append]; left; left; left; exact List.mem_map.mpr ⟨i, hi, rfl⟩)))
    · exact hml_le_mem _ _ _ (List.mem_cons.mpr (Or.inr (by simp only [List.mem_append, List.mem_cons]; left; left; right; exact Or.inl trivial)))
    · intro i hi; exact hml_le_mem _ _ _ (List.mem_cons.mpr (Or.inr (by simp only [List.mem_append]; left; right; exact List.mem_map.mpr ⟨i, hi, rfl⟩)))
    · intro pr hpr; exact hml_le_mem _ _ _ (List.mem_cons.mpr (Or.inr (by simp only [List.mem_append]; right; exact List.mem_map.mpr ⟨pr, hpr, rfl⟩)))
    · intro ⟨h1, h2, h3, h4, h5, h6⟩; rw [h1]
      apply hml_const; intro v hv; rcases List.mem_cons.mp hv with rfl | hm
      · exact h2
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hm
        rcases hm with (((⟨i, hi, rfl⟩ | rfl) | ⟨i, hi, rfl⟩) | ⟨pr, hpr, rfl⟩)
        · exact h3 i hi
        · exact h4
        · exact h5 i hi
        · exact h6 pr hpr
    · intro ⟨h1, h2, h3, h4, h5, h6⟩; rw [h1]
      apply hml_const; intro v hv; rcases List.mem_cons.mp hv with rfl | hm
      · exact h2
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hm
        rcases hm with (((⟨i, hi, rfl⟩ | rfl) | ⟨i, hi, rfl⟩) | ⟨pr, hpr, rfl⟩)
        · exact h3 i hi
        · exact h4
        · exact h5 i hi
        · exact h6 pr hpr
  -- Helper: step evaluation in `finTail`.
  have hfin_step : ∀ (x : Word k n) (off : Nat) (ho : off < 11),
      evalWList (embed x) gs (kW + off) =
        let gt := finTail[off]'ho
        if gt.isJoin then Mk.join (evalWRef (embed x) gs gt.l) (evalWRef (embed x) gs gt.r)
        else Mk.meet (evalWRef (embed x) gs gt.l) (evalWRef (embed x) gs gt.r) := by
    intro x off ho
    have hlt : kW + off < gs.length := by simp [gs, finTail, kW]; omega
    rw [evalWList_eq (embed x) gs (kW + off) hlt]
    have hget : gs[kW + off]'hlt = finTail[off]'ho := by
      simp [gs, List.getElem_append_right (Nat.le_add_right kW off), kW]
    rw [hget]
    have hwf_gt := hwf (kW + off) hlt; rw [hget] at hwf_gt
    have h1 : evalWRef (embed x) (gs.take (kW + off)) (finTail[off]'ho).l = evalWRef (embed x) gs (finTail[off]'ho).l := by
      have hsp : gs = gs.take (kW + off) ++ gs.drop (kW + off) := (List.take_append_drop _ _).symm
      conv => rhs; rw [hsp]
      exact (evalWRef_append_left (embed x) (gs.take (kW + off)) (gs.drop (kW + off))
        (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]; exact hwf_gt.1)).symm
    have h2 : evalWRef (embed x) (gs.take (kW + off)) (finTail[off]'ho).r = evalWRef (embed x) gs (finTail[off]'ho).r := by
      have hsp : gs = gs.take (kW + off) ++ gs.drop (kW + off) := (List.take_append_drop _ _).symm
      conv => rhs; rw [hsp]
      exact (evalWRef_append_left (embed x) (gs.take (kW + off)) (gs.drop (kW + off))
        (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]; exact hwf_gt.2)).symm
    dsimp only; rw [h1, h2]
  have hgs_eq_pE : gs = pE.1 ++ ([gJ0, gJ1] ++ sF ++ sFR ++ sM ++ sC ++ sW ++ finTail) := by
    dsimp only [gs]
    rw [show pW.1 = pC.1 ++ sW from hsW, show pC.1 = pM.1 ++ sC from hsC,
        show pM.1 = pFR.1 ++ sM from hsM, show pFR.1 = pF.1 ++ sFR from hsFR,
        show pF.1 = gsJ ++ sF from hsF]; simp [gsJ, List.append_assoc]
  have hZ_gs : ∀ (x : Word k n) (r : Fin b), evalWRef (embed x) gs (getZ r) = blockVal g x r := fun x r => by
    rw [hgs_eq_pE, evalWRef_append_left _ _ _ (hgetZ_wf r), hgetZ_ev x r]
  have hN_gs : ∀ (x : Word k n) (r : Fin b), evalWRef (embed x) gs (getN r) = Mk.invP (blockVal g x r) := fun x r => by
    rw [hgs_eq_pE, evalWRef_append_left _ _ _ (hgetN_wf r), hgetN_ev x r]
  have hW_gs : ∀ x : Word k n, evalWRef (embed x) gs pW.2 = evalWRef (embed x) pW.1 pW.2 := fun x =>
    evalWRef_append_left _ _ _ hW_wf
  have hev_final : ∀ x : Word k n, evalDag (embed x) d =
      j3FinalVal (blockVal g x r0) (blockVal g x r1) (evalWRef (embed x) pW.1 pW.2)
        (pE.2.map (evalWRef (embed x) pE.1)) := by
    intro x
    have h0 := hfin_step x 0 (by omega); have h1 := hfin_step x 1 (by omega); have h2 := hfin_step x 2 (by omega)
    have h3 := hfin_step x 3 (by omega); have h4 := hfin_step x 4 (by omega); have h5 := hfin_step x 5 (by omega)
    have h6 := hfin_step x 6 (by omega); have h7 := hfin_step x 7 (by omega); have h8 := hfin_step x 8 (by omega)
    have h9 := hfin_step x 9 (by omega); have h10 := hfin_step x 10 (by omega)
    rw [eval_compileDag]
    simp only [out, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
    simp only [finTail, List.getElem_cons_zero, List.getElem_cons_succ, ite_true, ite_false,
               Bool.false_eq_true, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [hZ_gs x r0, hW_gs x] at h0
    rw [hN_gs x r0, hW_gs x] at h1
    rw [hN_gs x r1] at h3; rw [hZ_gs x r1] at h4; rw [hZ_gs x r1] at h7
    simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false] at h3 h4 h5 h6 h7 h8 h9 h10
    have hU_ev : evalWList (embed x) gs (kW + 2) =
        match pE.2.map (evalWRef (embed x) pE.1) with
        | none => Mk.join (Mk.meet (blockVal g x r0) (evalWRef (embed x) pW.1 pW.2))
                          (Mk.meet (Mk.invP (blockVal g x r0)) (evalWRef (embed x) pW.1 pW.2))
        | some e => Mk.join e (Mk.meet (Mk.invP (blockVal g x r0)) (evalWRef (embed x) pW.1 pW.2)) := by
      rw [h2]; dsimp only [gU]; simp only [ite_true]
      cases hpe : pE.2 with
      | none => simp only [Option.getD_none, Option.map_none, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, h0, h1]
      | some rE =>
          have hE_gs' : evalWRef (embed x) gs rE = evalWRef (embed x) pE.1 rE := by
            rw [hgs_eq_pE, evalWRef_append_left _ _ _ (hE_wflp rE hpe).1]
          simp only [Option.getD_some, Option.map_some]
          rw [hE_gs']
          simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, h1]
    rw [h10, h9, h8, h7, h6, h5, h4, h3, hU_ev, h0, h1]; rfl
  refine ⟨d, ?_, compileDag_isLeafP gs hwf hlp out hout rfl, ?_, ?_⟩
  · -- Part 1: Complete correctness of Construction J3 (via factored j3Sem_is_exact_guard)!
    exact j3Sem_is_exact_guard g hb
      (fun x => evalWRef (embed x) pW.1 pW.2)
      (fun x => pE.2.map (evalWRef (embed x) pE.1))
      (fun x => by
        have hs := hE_sem x
        cases hpe : pE.2 with
        | none => rw [hpe] at hs; exact hs
        | some rE => rw [hpe] at hs; exact hs)
      hW_val_mem d hev_final
  · -- Part 2: Exact gate count `2 * b^2 + 2 * (m - b) + 4 + (if 1 ≤ h then h else 0)`!
    have hna := nonAdjPairs_length_mul_two b hb
    have hfac_len : factorRefs.length = 2 * b - 2 + (nonAdjPairs b).length := by
      simp only [factorRefs, List.length_cons, List.length_append, List.length_nil]
      rw [show pF.2.length = b - 3 from hlenF, show pM.2.length = mIdxs.length from hlenM,
          show pC.2.length = (nonAdjPairs b).length from hlenC]
      simp only [mIdxs, List.length_map, List.length_finRange]; omega
    simp only [d, compileDag, gs, finTail, List.length_append, List.length_cons, List.length_nil]
    rw [show pW.1 = pC.1 ++ sW from hsW, @List.length_append _ pC.1 sW,
        show pC.1 = pM.1 ++ sC from hsC, @List.length_append _ pM.1 sC,
        show pM.1 = pFR.1 ++ sM from hsM, @List.length_append _ pFR.1 sM,
        show pFR.1 = pF.1 ++ sFR from hsFR, @List.length_append _ pF.1 sFR,
        show pF.1 = gsJ ++ sF from hsF, @List.length_append _ gsJ sF,
        show gsJ = pE.1 ++ [gJ0, gJ1] from rfl, @List.length_append _ pE.1 _,
        show pE.1 = pN.1 ++ sE from hsE, @List.length_append _ pN.1 sE,
        show pN.1 = pZ.1 ++ sN from hsN, @List.length_append _ pZ.1 sN,
        show pZ.1 = [] ++ sZ from hsZ, List.nil_append,
        List.length_cons, List.length_cons, List.length_nil,
        hsWl, hsCl, hsMl, hsFRl, hsFl, hsEl, hsNl, hsZl, hfac_len]
    have hmul : 2 * b * b = 2 * (b * (b - 3)) + 6 * b := by
      have : b * b = b * (b - 3) + 3 * b := by
        calc b * b = b * ((b - 3) + 3) := by congr 1; omega
          _ = b * (b - 3) + b * 3 := Nat.mul_add _ _ _
          _ = b * (b - 3) + 3 * b := by rw [Nat.mul_comm b 3]
      calc 2 * b * b = 2 * (b * b) := Nat.mul_assoc 2 b b
        _ = 2 * (b * (b - 3) + 3 * b) := by rw [this]
        _ = 2 * (b * (b - 3)) + 2 * (3 * b) := Nat.mul_add 2 _ _
        _ = 2 * (b * (b - 3)) + 6 * b := by omega
    dsimp only [b] at hna hmul ⊢
    omega
  · -- Part 3: Negative Result N1 on Construction J3 (`b(b-1)-1` of `b(b-1)` buckets of size 1, only `(0, 1, true)` has size 2)!
    intro ra rb hlt flip
    rw [crossDag_compileDag_eq g gs hwf out hout ra rb flip]
    -- Split `gs` into its 8 stages!
    have hl_E : pE.1.length = k_base := rfl
    have hl_J : gsJ.length = k_base + 2 := by simp [gsJ, k_base]
    have hl_F : pF.1.length = gsJ.length + 3 * (b - 3) := by rw [show pF.1 = gsJ ++ sF from hsF, @List.length_append _ gsJ sF, hsFl]
    have hl_FR : pFR.1.length = pF.1.length + 3 := by rw [show pFR.1 = pF.1 ++ sFR from hsFR, @List.length_append _ pF.1 sFR, hsFRl]
    have hl_M : pM.1.length = pFR.1.length + (b - 1) := by rw [show pM.1 = pFR.1 ++ sM from hsM, @List.length_append _ pFR.1 sM, hsMl]
    have hl_C : pC.1.length = pM.1.length + 3 * (nonAdjPairs b).length := by rw [show pC.1 = pM.1 ++ sC from hsC, @List.length_append _ pM.1 sC, hsCl]
    have hl_W : kW = pC.1.length + factorRefs.length := by change pW.1.length = _; rw [show pW.1 = pC.1 ++ sW from hsW, @List.length_append _ pC.1 sW, hsWl]
    have hl_gs : gs.length = kW + 11 := by simp [gs, finTail, kW]
    -- Helper: target values of `uRef`, `getZ`, `getN` at `g.rep`.
    have hu_t : ∀ (r : Fin b) (neg : Bool), evalWRef (embed g.rep) gs (uRef r neg) = .atom (g.blockOrbit r) neg := fun r neg => by
      simp [uRef, evalWRef, embed, g.repCoord_val r, embedAtom, Mk.invPBool_atom]; rfl
    have hZ_t : ∀ (r : Fin b), evalWRef (embed g.rep) gs (getZ r) = .atom (g.blockOrbit r) false := fun r => by
      rw [hZ_gs g.rep r, blockVal_eq_of_sameCell g g.rep r (sameCell_refl _), embed, g.repCoord_val r]; rfl
    have hN_t : ∀ (r : Fin b), evalWRef (embed g.rep) gs (getN r) = .atom (g.blockOrbit r) true := fun r => by
      rw [hN_gs g.rep r, blockVal_eq_of_sameCell g g.rep r (sameCell_refl _), embed, g.repCoord_val r]; rfl
    have hcr_atom : ∀ (r1' r2' : Fin b) (s1 s2 : Bool),
        isDCrossPair ra.val rb.val flip (.atom (g.blockOrbit r1') s1) (.atom (g.blockOrbit r2') s2) =
          decide (((r1'.val = ra.val ∧ r2'.val = rb.val) ∨ (r1'.val = rb.val ∧ r2'.val = ra.val)) ∧ xor s1 s2 = flip) := by
      intro _ _ _ _; rfl
    -- Stage 0..k_base: zero joins!
    have hc_E : countCrossWRange g gs ra rb flip 0 k_base = 0 := by
      apply countCrossWRange_zero_of_no_joins
      intro idx hidx _ hlt_k
      have hget : gs[idx]'hidx = pE.1[idx]'hlt_k := by
        rw [list_getElem_eq_of_eq hgs_eq_pE idx hidx, List.getElem_append_left hlt_k]
      rw [hget]
      obtain ⟨mZ, hmZ, hnjZ⟩ := pushAllBlockConjs_no_joins g false []
      obtain ⟨mN, hmN, hnjN⟩ := pushAllBlockConjs_no_joins g true pZ.1
      have hall : ∀ gt ∈ pE.1, gt.isJoin = false := by
        rw [show pE.1 = pN.1 ++ sE from hsE, show pN.1 = pZ.1 ++ mN from hmN, show pZ.1 = [] ++ mZ from hmZ]
        simp only [List.nil_append]
        intro gt hgt
        rcases List.mem_append.mp hgt with h | h
        · rcases List.mem_append.mp h with h1 | h2; exact hnjZ gt h1; exact hnjN gt h2
        · exact hnjE gt h
      exact hall _ (List.getElem_mem hlt_k)
    -- Stage J: `J0 = (1, 2, false)`, `J1 = (2, 3%b, false)`.
    have hc_J : countCrossWRange g gs ra rb flip k_base gsJ.length =
        (if ((ra.val = 1 ∧ rb.val = 2) ∧ flip = false) then 1 else 0) +
        (if (((ra.val = 2 ∧ rb.val = (3 % b)) ∨ (ra.val = (3 % b) ∧ rb.val = 2)) ∧ flip = false) then 1 else 0) := by
      rw [hl_J, countCrossWRange_split g gs ra rb flip (by omega : k_base ≤ k_base + 1) (by omega),
          countCrossWRange_single g gs ra rb flip k_base (by omega),
          countCrossWRange_single g gs ra rb flip (k_base + 1) (by omega)]
      have hg0 : gs[k_base]'(by omega) = gJ0 := by
        rw [list_getElem_eq_of_eq hgs_eq_pE k_base (by omega), List.getElem_append_right (Nat.le_refl _)]; simp
      have hg1 : gs[k_base + 1]'(by omega) = gJ1 := by
        rw [list_getElem_eq_of_eq hgs_eq_pE (k_base + 1) (by omega), List.getElem_append_right (by dsimp [k_base]; omega)]; simp [k_base]
      simp only [hg0, hg1, gJ0, gJ1, Bool.true_and, hu_t, hcr_atom, Bool.false_xor]
      congr 1
      · by_cases h1 : ra.val = 1 ∧ rb.val = 2 ∧ flip = false
        · simp [h1, r1, r2]
        · have hne' : ¬ (((1 = ra.val ∧ 2 = rb.val) ∨ (1 = rb.val ∧ 2 = ra.val)) ∧ false = flip) := by
            intro ⟨hor, hf⟩; apply h1; rcases hor with ⟨a, c⟩ | ⟨a, c⟩
            · exact ⟨a.symm, c.symm, hf.symm⟩
            · omega
          have h1' : ¬ ((ra.val = 1 ∧ rb.val = 2) ∧ flip = false) := fun ⟨⟨a, c⟩, hf⟩ => h1 ⟨a, c, hf⟩
          dsimp only [r1, r2]; simp only [hne', h1', decide_false, ite_false, Bool.false_eq_true]
      · by_cases h2 : ((ra.val = 2 ∧ rb.val = 3 % b) ∨ (ra.val = 3 % b ∧ rb.val = 2)) ∧ flip = false
        · rcases h2 with ⟨⟨h2a, h2b⟩ | ⟨h2a, h2b⟩, hf⟩ <;> simp [h2a, h2b, hf, r2, cyc, cycFin]
        · have hne' : ¬ (((2 = ra.val ∧ 3 % b = rb.val) ∨ (2 = rb.val ∧ 3 % b = ra.val)) ∧ false = flip) := by
            intro hc; apply h2; rcases hc with ⟨⟨a, c⟩ | ⟨a, c⟩, hf⟩
            · exact ⟨Or.inl ⟨a.symm, c.symm⟩, hf.symm⟩
            · exact ⟨Or.inr ⟨c.symm, a.symm⟩, hf.symm⟩
          dsimp only [r2, cyc, cycFin]; simp only [hne', h2, decide_false, ite_false, Bool.false_eq_true]
    -- Stage F (`i ∈ 2..b-2`): each `F_i` contributes `1` iff `(i+1, i+2) mod b = {ra, rb} ∧ flip = false`!
    let hitF (i : Fin b) : Nat :=
      if (((cyc (i.val + 1)).val = ra.val ∧ (cyc (i.val + 2)).val = rb.val) ∨
          ((cyc (i.val + 1)).val = rb.val ∧ (cyc (i.val + 2)).val = ra.val)) ∧ flip = false then 1 else 0
    have hc_F : countCrossWRange g gs ra rb flip gsJ.length pF.1.length = sumNat hitF fIdxs := by
      have hsp : gs = pF.1 ++ (sFR ++ sM ++ sC ++ sW ++ finTail) := by
        show pW.1 ++ finTail = _
        rw [show pW.1 = pC.1 ++ sW from hsW, show pC.1 = pM.1 ++ sC from hsC,
            show pM.1 = pFR.1 ++ sM from hsM, show pFR.1 = pF.1 ++ sFR from hsFR]; simp [List.append_assoc]
      have hlen_sum : sumNat (fun _ : Fin b => 3) fIdxs = 3 * (b - 3) := by
        rw [sumNat_const]; simp only [fIdxs, List.length_map, List.length_finRange]
      rw [hl_F, ← hlen_sum]
      exact j3_countCross_F g hb pE.1 getZ getN hgetZ_wf hgetN_wf (hgetZ_ev g.rep) (hgetN_ev g.rep)
        ra rb hlt flip fIdxs gsJ gs (sFR ++ sM ++ sC ++ sW ++ finTail) hwfJ ⟨[gJ0, gJ1], rfl⟩ hsp
    -- Stage FR (`F_{b-1}^{rev}`): contributes `1` iff `(0, 1, false)`!
    have hc_FR : countCrossWRange g gs ra rb flip pF.1.length pFR.1.length =
        if (ra.val = 0 ∧ rb.val = 1) ∧ flip = false then 1 else 0 := by
      have hsp : gs = pF.1 ++ ([⟨true, (.inl (g.repCoord ⟨0, g.hblocks_pos⟩), true), (.inl (g.repCoord ⟨1, by omega⟩), true)⟩,
          ⟨false, getZ ⟨g.blocks - 1, by omega⟩, (.inr pF.1.length, false)⟩,
          ⟨true, getN ⟨g.blocks - 1, by omega⟩, (.inr (pF.1.length + 1), false)⟩] ++ (sM ++ sC ++ sW ++ finTail)) := by
        show pW.1 ++ finTail = _
        rw [show pW.1 = pC.1 ++ sW from hsW, show pC.1 = pM.1 ++ sC from hsC,
            show pM.1 = pFR.1 ++ sM from hsM]; simp [pFR, stepFRev, uRef, r0, r1, rLast, List.append_assoc]; dsimp only [b]; exact ⟨rfl, rfl⟩
      rw [hl_FR]
      exact j3_countCross_FR g hb pE.1 pF.1 gs (sM ++ sC ++ sW ++ finTail) getZ getN
        hgetZ_wf hgetN_wf (hgetZ_ev g.rep) (hgetN_ev g.rep)
        ⟨[gJ0, gJ1] ++ sF, by rw [show pF.1 = gsJ ++ sF from hsF]; simp [gsJ, List.append_assoc]⟩
        ra rb hlt flip hsp
    -- Stage M (`i ∈ 1..b-1`): each `M_i` contributes `1` iff `{i, (i+1)%b} = {ra, rb} ∧ flip = true`!
    let hitM (i : Fin b) : Nat :=
      if ((i.val = ra.val ∧ (cyc (i.val + 1)).val = rb.val) ∨
          (i.val = rb.val ∧ (cyc (i.val + 1)).val = ra.val)) ∧ flip = true then 1 else 0
    have hc_M : countCrossWRange g gs ra rb flip pFR.1.length pM.1.length = sumNat hitM mIdxs := by
      have hsp : gs = pM.1 ++ (sC ++ sW ++ finTail) := by
        show pW.1 ++ finTail = _
        rw [show pW.1 = pC.1 ++ sW from hsW, show pC.1 = pM.1 ++ sC from hsC]; simp [List.append_assoc]
      rw [hl_M, ← hsumM]
      exact j3_countCross_M g ra rb flip mIdxs pFR.1 gs (sC ++ sW ++ finTail) hwfFR hsp
    -- Stage C (`(p, r) ∈ nonAdjPairs b`): inner join hits `(p, r, false)`, outer join hits `((p+1)%b, (r+1)%b, true)`!
    let hitC (pr : Fin b × Fin b) : Nat :=
      (if ((pr.1.val = ra.val ∧ pr.2.val = rb.val) ∨ (pr.1.val = rb.val ∧ pr.2.val = ra.val)) ∧ flip = false then 1 else 0) +
      (if (((cyc (pr.1.val + 1)).val = ra.val ∧ (cyc (pr.2.val + 1)).val = rb.val) ∨
           ((cyc (pr.1.val + 1)).val = rb.val ∧ (cyc (pr.2.val + 1)).val = ra.val)) ∧ flip = true then 1 else 0)
    have hc_C : countCrossWRange g gs ra rb flip pM.1.length pC.1.length = sumNat hitC (nonAdjPairs b) := by
      have hsp : gs = pC.1 ++ (sW ++ finTail) := by
        show pW.1 ++ finTail = _; rw [show pW.1 = pC.1 ++ sW from hsW, List.append_assoc]
      rw [hl_C, ← hsumC]
      exact j3_countCross_C g ra rb hlt flip (nonAdjPairs b) pM.1 gs (sW ++ finTail) hwfM hsp
    -- Stage W (`pushMeetW`): zero joins!
    have hc_W : countCrossWRange g gs ra rb flip pC.1.length kW = 0 := by
      obtain ⟨mW, hmW, hnjW⟩ := pushMeetW_prefix factorRefs pC.1 refJ0
      have hkW : kW = pC.1.length + mW.length := by
        change pW.1.length = _; rw [show pW.1 = pC.1 ++ mW from hmW, @List.length_append _ pC.1 mW]
      rw [hkW]
      exact j3_countCross_noJoin_slice g pC.1 mW finTail gs ra rb flip
        (by show pW.1 ++ finTail = _; rw [show pW.1 = pC.1 ++ mW from hmW, List.append_assoc]) hnjW
    -- Stage Fin (11-gate finalizer): `B` and `C` both hit `(0, 1, true)` -> `2` iff `(0, 1, true)`, else `0`!
    have hc_Fin : countCrossWRange g gs ra rb flip kW gs.length =
        if ra.val = 0 ∧ rb.val = 1 ∧ flip = true then 2 else 0 := by
      have hW_t : evalWRef (embed g.rep) gs pW.2 = .top := by
        rw [hW_gs g.rep]
        exact j3_W_top_at_rep g hb _ (hW_val_mem g.rep).2.2.2.2.2.2.2.1
      have hE_t : ∀ rE, pE.2 = some rE → evalWRef (embed g.rep) gs rE = .neut := fun rE hpe => by
        rw [hgs_eq_pE, evalWRef_append_left _ _ _ (hE_wflp rE hpe).1]
        have hs := hE_sem g.rep; rw [hpe] at hs
        exact hs.2.1.mpr (fun v hv => by unfold Cell.inB at hv; cases hrv : g.rep v with | none => rfl | some _ => rw [hrv] at hv; cases hv)
      exact j3_countCross_Fin g hb pE.1 pW.1 pE.2 getZ getN pW.2 ra rb hlt flip (hfin_step g.rep) hZ_t hN_t hW_t hE_t
    -- Combine all 7 stage counts!
    have hle_kW_gs : kW ≤ gs.length := by
      change pW.1.length ≤ (pW.1 ++ finTail).length
      rw [List.length_append]; exact Nat.le_add_right _ _
    have htotal := countCrossWRange_7stage g gs ra rb flip
      k_base gsJ.length pF.1.length pFR.1.length pM.1.length pC.1.length kW gs.length
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hle_kW_gs hc_E hc_W
    rw [htotal, hc_J, hc_F, hc_FR, hc_M, hc_C, hc_Fin]
    exact j3_bucket_sum_eq b hb g.hblocks_pos ra rb hlt flip

/-! ### 6. Complete Theorem J & Negative Result N1 Public Assemblies -/

/-- **Theorem J(1) (Exact `b = 1` `leaf-P` Classification)**:
    `S_DAG^{leaf-P}(k, g) = exactLeafPB1Size g` (`2n - 1`, `n + 2`, `n + c_0 + 3`). -/
theorem theorem_J_b1_exact {k n : Nat} (g : Cell k n) (hb : g.blocks = 1) :
    (∀ d : Dag n, IsExactGuardDag g d → d.IsLeafP → exactLeafPB1Size g ≤ d.size) ∧
    (∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size = exactLeafPB1Size g) :=
  ⟨fun d hd hlp => theorem_J_b1_lower_pin (p := 0) g d ((isExactGuardDagPin_zero_iff g d).mpr hd) hlp hb,
   theorem_J_upper_b1 g hb⟩

/-- **Theorem J(2) (Exact `b = 2, h = 0` `leaf-P` Classification)**:
    `S_DAG^{leaf-P}(k, g) = exactLeafPB2H0Size g` (`13` for `m = 2`, `2m + 8` for `m ≥ 3`). -/
theorem theorem_J_b2_h0_exact {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) (hh : g.hLen = 0) :
    (∀ d : Dag n, IsExactGuardDag g d → d.IsLeafP → exactLeafPB2H0Size g ≤ d.size) ∧
    (∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size = exactLeafPB2H0Size g) :=
  ⟨fun d hd hlp => lemma_J3_b2_h0_lower g d hd hlp hb hh,
   theorem_J_upper_b2_h0 g hb hh⟩

/-- **Theorem J(3) (Sharpened `b = 2, h ≥ 1` `leaf-P` Bounds, gap 3)**:
    `2m + h + 5 ≤ S_DAG^{leaf-P}(k, g) ≤ 2m + h + 8` (`D_0 .. D_0 + 3`). -/
theorem theorem_J_b2_h_ge1_bounds {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) (hh : 1 ≤ g.hLen) :
    (∀ d : Dag n, IsExactGuardDag g d → d.IsLeafP → 2 * g.mLen + g.hLen + 5 ≤ d.size) ∧
    (∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size = 2 * g.mLen + g.hLen + 8) :=
  ⟨fun d hd hlp => theorem_J_b2_h_ge1_lower g d hd hlp hb hh,
   let ⟨d, hd, hlp, hsz, _, _⟩ := theorem_J_upper_b2_h_ge1_and_N1 g hb hh
   ⟨d, hd, hlp, hsz⟩⟩

/-- **Theorem J(4) (Sharpened `b ≥ 3, h = 0` `leaf-P` Bounds, gap 4)**:
    `2b^2 + 2(m - b) ≤ S_DAG^{leaf-P}(k, g) ≤ 2b^2 + 2(m - b) + 4` (`D_0 + 1 .. D_0 + 5`). -/
theorem theorem_J_b_ge3_h0_bounds {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (hh : g.hLen = 0) :
    (∀ d : Dag n, IsExactGuardDag g d → d.IsLeafP → 2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) ≤ d.size) ∧
    (∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size = 2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) + 4) :=
  ⟨fun d hd hlp => theorem_J_b_ge3_h0_lower g d hd hlp hb hh,
   let ⟨d, hd, hlp, hsz, _⟩ := theorem_J_upper_b_ge3_and_N1 g hb
   ⟨d, hd, hlp, by simp [hh] at hsz; exact hsz⟩⟩

/-- **Theorem J(5) (Sharpened `b ≥ 3, h ≥ 1` `leaf-P` Bounds, gap 3)**:
    `2b^2 + 2(m - b) + h + 1 ≤ S_DAG^{leaf-P}(k, g) ≤ 2b^2 + 2(m - b) + h + 4` (`D_0 .. D_0 + 3`). -/
theorem theorem_J_b_ge3_h_ge1_bounds {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (hh : 1 ≤ g.hLen) :
    (∀ d : Dag n, IsExactGuardDag g d → d.IsLeafP → 2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) + g.hLen + 1 ≤ d.size) ∧
    (∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size = 2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) + g.hLen + 4) :=
  ⟨fun d hd hlp => theorem_J_b_ge3_h_ge1_lower g d hd hlp hb hh,
   let ⟨d, hd, hlp, hsz, _⟩ := theorem_J_upper_b_ge3_and_N1 g hb
   ⟨d, hd, hlp, by simp [hh] at hsz; omega⟩⟩

/-- **Negative Result N1 (J2 witness)**: At `b = 2, h ≥ 1`, Construction J2 is an exact `IsLeafP`
    guard DAG of size `2m + h + 8 = D_0 + 3` with `crossDag = 1` on BOTH (`2/2`) signed cross buckets. -/
theorem negative_N1_J2_single_gate_buckets {k n : Nat} (g : Cell k n)
    (hb : g.blocks = 2) (hh : 1 ≤ g.hLen) :
    ∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size = 2 * g.mLen + g.hLen + 8 ∧
      crossDag (p := 0) g d ⟨0, by omega⟩ ⟨1, by omega⟩ false = 1 ∧
      crossDag (p := 0) g d ⟨0, by omega⟩ ⟨1, by omega⟩ true = 1 :=
  theorem_J_upper_b2_h_ge1_and_N1 g hb hh

/-- **Negative Result N1 (J3 witness)**: For all `b ≥ 3` (`h = 0` or `h ≥ 1`), Construction J3 is
    an exact `IsLeafP` guard DAG with `crossDag = 1` on `b(b - 1) - 1` of the `b(b - 1)` signed
    cross buckets (every bucket except `(0, 1, true)` which has `2`). -/
theorem negative_N1_J3_single_gate_buckets {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) :
    ∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧
      d.size = 2 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) + 4 + (if 1 ≤ g.hLen then g.hLen else 0) ∧
      (∀ r1 r2 : Fin g.blocks, r1.val < r2.val → ∀ flip : Bool,
        crossDag (p := 0) g d r1 r2 flip = if r1.val = 0 ∧ r2.val = 1 ∧ flip = true then 2 else 1) :=
  theorem_J_upper_b_ge3_and_N1 g hb

end OddFlatCircuitComplexity

