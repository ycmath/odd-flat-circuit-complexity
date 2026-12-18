/-
  OddFlatCircuitComplexity.TargetPruning — Lemma I1 (target-pruning and dead-gate
  elimination), Lemma I2 (exact top-gate accounting identity
  `d'.size = 2 * J - 1 + A + F_top` and `F_top = 0` characterization),
  surviving-join and `M_aa` decompositions by block/neutral/cross bucket,
  neutral-wire exclusion when `E = 0`, and Lemma I5 (signed cross-bucket lower
  bound `≥ b * (b - 1)`).

  All lemmas are formulated uniformly over `IsExactGuardDagPin g p d` (with `p`
  pinned-`e` wires), so `p = 0` gives constant-free `Dag n` and `p = 1` gives
  constant-`e`-augmented DAGs for Theorem K3 without proof duplication.

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatCircuitComplexity.DagCore

namespace OddFlatCircuitComplexity

/-! ### 1. Out-degree and target-pruned DAG invariant (`IsTargetPruned`) -/

def refUsesGate {N len : Nat} (gIdx : Nat) : DagRef N len → Nat
  | .inp _ _ => 0
  | .gate j _ => if j.val = gIdx then 1 else 0

def outdeg {N : Nat} (d : Dag N) (i : Fin d.size) : Nat :=
  sumNat (fun j : Fin d.size => refUsesGate i.val (d.lhs j) + refUsesGate i.val (d.rhs j))
    (List.finRange d.size)

/-- Target-pruned DAG invariant (output specification of Lemma I1). -/
structure IsTargetPruned {k N : Nat} (x0 : Fin N → Mk k) (d : Dag N) : Prop where
  eval_top : evalDag x0 d = .top
  out_gate : ∃ (o : Fin d.size) (f : Bool), d.out = .gate o f
  no_bot : ∀ i : Fin d.size, evalDagGate x0 d i.val i.isLt ≠ .bot
  join_atoms : ∀ i : Fin d.size, d.isJoin i = true →
    let u := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i)
    let v := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)
    Mk.isCarrierAtom u ∧ Mk.isCarrierAtom v ∧ u ≠ v
  outdeg_pos : ∀ (o : Fin d.size) (f : Bool), d.out = .gate o f →
    ∀ i : Fin d.size, i ≠ o → 1 ≤ outdeg d i

/-- Pruned guard specification with `p` pinned-`e` wires. -/
structure IsPrunedGuardPin {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) : Prop where
  pruned : IsTargetPruned (embed (padNeut p g.rep)) d
  bot_off : ∀ x : Word k n, cellOfWord x ≠ some g → ¬ g.disjointSupport x →
    evalDag (embed (padNeut p x)) d = .bot

/-! ### 2. Lemma I1: Constructive target-pruning and dead-gate elimination -/

private theorem toDagRef_congr {N m : Nat} {r1 r2 : WRef N} (heq : r1 = r2)
    (h1 : r1.wf m) (h2 : r2.wf m) : r1.toDagRef h1 = r2.toDagRef h2 := by
  subst heq; rfl

private theorem toDagRef_eq_gate {N m : Nat} {r : WRef N} {hr : r.wf m}
    {j : Fin m} {f : Bool} (heq : r = (.inr j.val, f)) : r.toDagRef hr = .gate j f := by
  subst heq; rfl

private def substDagRef {N len : Nat} (fmap : Nat → WRef N) : DagRef N len → WRef N
  | .inp v f => (.inl v, f)
  | .gate j f => let r := fmap j.val; (r.1, xor f r.2)

private theorem substDagRef_wf {N len m : Nat} (fmap : Nat → WRef N)
    (hf : ∀ j < len, (fmap j).wf m) (r : DagRef N len) : (substDagRef fmap r).wf m := by
  cases r with
  | inp _ _ => trivial
  | gate j _ =>
      have h := hf j.val j.isLt
      simp only [substDagRef]
      rcases hfj : fmap j.val with ⟨_ | idx, _⟩ <;> (rw [hfj] at h; exact h)

private theorem substDagRef_lp {N len : Nat} (fmap : Nat → WRef N)
    (hf : ∀ j < len, (fmap j).lp) (r : DagRef N len) (hr : r.isLeafP) :
    (substDagRef fmap r).lp := by
  cases r with
  | inp _ _ => trivial
  | gate j f =>
      have hfl : f = false := hr
      have hj := hf j.val j.isLt
      subst hfl; simp only [substDagRef]
      rcases hfj : fmap j.val with ⟨_ | idx, b⟩
      · trivial
      · rw [hfj] at hj; dsimp only [WRef.lp] at hj ⊢; simpa using hj

private theorem evalWRef_subst {k N len : Nat} (x : Fin N → Mk k)
    (gs : List (WGate N)) (fmap : Nat → WRef N) (r : DagRef N len) :
    evalWRef x gs (substDagRef fmap r) =
      match r with
      | .inp v f => Mk.invPBool f (x v)
      | .gate j f => Mk.invPBool f (evalWRef x gs (fmap j.val)) := by
  cases r with
  | inp v f => rfl
  | gate j f =>
      simp only [substDagRef]
      rcases fmap j.val with ⟨v | idx, b⟩ <;> simp [evalWRef, Mk.invPBool_invPBool]

/-- Pass 1 of Lemma I1: bypass every join gate whose output at `x0` equals one of its inputs. -/
private def bypassJoinsLoop {k N : Nat} (x0 : Fin N → Mk k) (d : Dag N) :
    (t : Nat) → t ≤ d.size → List (WGate N) × (Nat → WRef N)
  | 0, _ => ([], fun _ => (.inr 0, false))
  | t + 1, ht =>
      let prev := bypassJoinsLoop x0 d t (Nat.le_of_lt ht)
      let gs := prev.1
      let fmap := prev.2
      let i : Fin d.size := ⟨t, ht⟩
      let u' := substDagRef fmap (d.lhs i)
      let v' := substDagRef fmap (d.rhs i)
      let vu := evalWRef x0 gs u'
      let vv := evalWRef x0 gs v'
      if d.isJoin i then
        if vu = Mk.join vu vv then
          (gs, fun j => if j = t then u' else fmap j)
        else if vv = Mk.join vu vv then
          (gs, fun j => if j = t then v' else fmap j)
        else
          (gs ++ [⟨true, u', v'⟩], fun j => if j = t then (.inr gs.length, false) else fmap j)
      else
        (gs ++ [⟨false, u', v'⟩], fun j => if j = t then (.inr gs.length, false) else fmap j)

private theorem bypassJoinsLoop_spec {k N : Nat} (x0 : Fin N → Mk k) (d : Dag N) :
    (t : Nat) → (ht : t ≤ d.size) →
    let res := bypassJoinsLoop x0 d t ht
    res.1.length ≤ t ∧
    wfWList res.1 ∧
    (d.IsLeafP → lpWList res.1 ∧ ∀ j < t, (res.2 j).lp) ∧
    (∀ j < t, (res.2 j).wf res.1.length) ∧
    (∀ (j : Nat) (hj : j < t), evalWRef x0 res.1 (res.2 j) = evalDagGate x0 d j (Nat.lt_of_lt_of_le hj ht)) ∧
    (∀ (x : Fin N → Mk k) (j : Nat) (hj : j < t),
      Mk.le (evalWRef x res.1 (res.2 j)) (evalDagGate x d j (Nat.lt_of_lt_of_le hj ht))) ∧
    (∀ (idx : Nat) (hidx : idx < res.1.length), (res.1[idx]'hidx).isJoin = true →
      let u := evalWRef x0 res.1 (res.1[idx]'hidx).l
      let v := evalWRef x0 res.1 (res.1[idx]'hidx).r
      Mk.isCarrierAtom u ∧ Mk.isCarrierAtom v ∧ u ≠ v)
  | 0, _ =>
      ⟨Nat.le_refl 0, wfWList_nil, fun _ => ⟨lpWList_nil, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
       fun _ h => absurd h (Nat.not_lt_zero _),
       fun _ h => absurd h (Nat.not_lt_zero _),
       fun _ _ h => absurd h (Nat.not_lt_zero _),
       fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | t + 1, ht => by
      obtain ⟨hlen, hwf, hlp, hfwf, hev0, hle, hja⟩ := bypassJoinsLoop_spec x0 d t (Nat.le_of_lt ht)
      dsimp only [bypassJoinsLoop]
      rcases hprev : bypassJoinsLoop x0 d t (Nat.le_of_lt ht) with ⟨gs, fmap⟩
      rw [hprev] at hlen hwf hlp hfwf hev0 hle hja
      dsimp only at hlen hwf hlp hfwf hev0 hle hja ⊢
      let i : Fin d.size := ⟨t, ht⟩
      let u' := substDagRef fmap (d.lhs i)
      let v' := substDagRef fmap (d.rhs i)
      have hu'_wf : u'.wf gs.length := substDagRef_wf fmap hfwf (d.lhs i)
      have hv'_wf : v'.wf gs.length := substDagRef_wf fmap hfwf (d.rhs i)
      have href0 : ∀ (r : DagRef N t),
          evalWRef x0 gs (substDagRef fmap r) = evalDagRef x0 d (Nat.le_of_lt ht) r := by
        intro r; rw [evalWRef_subst]; cases r with
        | inp _ _ => rfl
        | gate j f =>
            dsimp only [evalDagRef]
            rw [hev0 j.val j.isLt]
      have href_le : ∀ (x : Fin N → Mk k) (r : DagRef N t),
          Mk.le (evalWRef x gs (substDagRef fmap r)) (evalDagRef x d (Nat.le_of_lt ht) r) := by
        intro x r; rw [evalWRef_subst]; cases r with
        | inp _ _ => exact Mk.le_refl _
        | gate j f => exact Mk.le_invPBool f (hle x j.val j.isLt)
      have hu0 : evalWRef x0 gs u' = evalDagRef x0 d (Nat.le_of_lt ht) (d.lhs i) := href0 (d.lhs i)
      have hv0 : evalWRef x0 gs v' = evalDagRef x0 d (Nat.le_of_lt ht) (d.rhs i) := href0 (d.rhs i)
      cases hji : d.isJoin i
      · simp only [Bool.false_eq_true, ite_false]
        let gs' := gs ++ [⟨false, u', v'⟩]
        have hwf' : wfWList gs' := wfWList_snoc hwf hu'_wf hv'_wf
        refine ⟨by simp; omega, hwf', ?_, ?_, ?_, ?_, ?_⟩
        · intro hdl
          obtain ⟨hlp_g, hlp_f⟩ := hlp hdl
          have hu_lp : u'.lp := substDagRef_lp fmap hlp_f (d.lhs i) (hdl.1 i).1
          have hv_lp : v'.lp := substDagRef_lp fmap hlp_f (d.rhs i) (hdl.1 i).2
          refine ⟨lpWList_snoc hlp_g hu_lp hv_lp, fun j hj => ?_⟩
          by_cases hjt : j = t
          · simp [hjt, WRef.lp]
          · simp [hjt, hlp_f j (by omega)]
        · intro j hj
          by_cases hjt : j = t
          · simp [hjt, WRef.wf]
          · simp only [hjt, ite_false]; exact WRef.wf_mono (by simp) (hfwf j (by omega))
        · intro j hj
          by_cases hjt : j = t
          · subst hjt; simp only [ite_true, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
            rw [evalWList_snoc_last x0 gs ⟨false, u', v'⟩ hu'_wf hv'_wf]
            simp only [Bool.false_eq_true, ite_false, hu0, hv0]
            rw [evalDagGate_eq x0 d i, hji]; rfl
          · simp only [hjt, ite_false]
            rw [evalWRef_append_left x0 gs _ (hfwf j (by omega))]
            exact hev0 j (by omega)
        · intro x j hj
          by_cases hjt : j = t
          · subst hjt; simp only [ite_true, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
            rw [evalWList_snoc_last x gs ⟨false, u', v'⟩ hu'_wf hv'_wf]
            simp only [Bool.false_eq_true, ite_false]
            rw [evalDagGate_eq x d i, hji]; simp only [Bool.false_eq_true, ite_false]
            exact Mk.le_meet (href_le x (d.lhs i)) (href_le x (d.rhs i))
          · simp only [hjt, ite_false]
            rw [evalWRef_append_left x gs _ (hfwf j (by omega))]
            exact hle x j (by omega)
        · intro idx hidx hjidx
          by_cases hlt : idx < gs.length
          · simp only [List.getElem_append_left hlt] at hjidx ⊢
            have h1 := evalWRef_append_left x0 gs [⟨false, u', v'⟩] (WRef.wf_mono (Nat.le_of_lt hlt) (hwf idx hlt).1)
            have h2 := evalWRef_append_left x0 gs [⟨false, u', v'⟩] (WRef.wf_mono (Nat.le_of_lt hlt) (hwf idx hlt).2)
            rw [h1, h2]; exact hja idx hlt hjidx
          · simp only [List.length_append, List.length_singleton] at hidx
            have heq : idx = gs.length := by omega
            subst heq
            simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hjidx
            cases hjidx
      · simp only [ite_true]
        by_cases hleft : evalWRef x0 gs u' = Mk.join (evalWRef x0 gs u') (evalWRef x0 gs v')
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hleft)]
          refine ⟨by dsimp only; omega, hwf, ?_, ?_, ?_, ?_, hja⟩
          · intro hdl
            obtain ⟨hlp_g, hlp_f⟩ := hlp hdl
            have hu_lp : u'.lp := substDagRef_lp fmap hlp_f (d.lhs i) (hdl.1 i).1
            refine ⟨hlp_g, fun j hj => ?_⟩
            by_cases hjt : j = t
            · subst hjt; simpa using hu_lp
            · simp only [hjt, ite_false]; exact hlp_f j (by omega)
          · intro j hj
            by_cases hjt : j = t
            · subst hjt; simpa using hu'_wf
            · simp only [hjt, ite_false]; exact hfwf j (by omega)
          · intro j hj
            by_cases hjt : j = t
            · subst hjt; simp only [ite_true]
              rw [evalDagGate_eq x0 d i, hji]; simp only [ite_true, ← hu0, ← hv0]; exact hleft
            · simp only [hjt, ite_false]; exact hev0 j (by omega)
          · intro x j hj
            by_cases hjt : j = t
            · subst hjt; simp only [ite_true]
              rw [evalDagGate_eq x d i, hji]; simp only [ite_true]
              exact Mk.le_trans (href_le x (d.lhs i)) (Mk.le_join_left _ _)
            · simp only [hjt, ite_false]; exact hle x j (by omega)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hleft)]
          by_cases hright : evalWRef x0 gs v' = Mk.join (evalWRef x0 gs u') (evalWRef x0 gs v')
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hright)]
            refine ⟨by dsimp only; omega, hwf, ?_, ?_, ?_, ?_, hja⟩
            · intro hdl
              obtain ⟨hlp_g, hlp_f⟩ := hlp hdl
              have hv_lp : v'.lp := substDagRef_lp fmap hlp_f (d.rhs i) (hdl.1 i).2
              refine ⟨hlp_g, fun j hj => ?_⟩
              by_cases hjt : j = t
              · subst hjt; simpa using hv_lp
              · simp only [hjt, ite_false]; exact hlp_f j (by omega)
            · intro j hj
              by_cases hjt : j = t
              · subst hjt; simpa using hv'_wf
              · simp only [hjt, ite_false]; exact hfwf j (by omega)
            · intro j hj
              by_cases hjt : j = t
              · subst hjt; simp only [ite_true]
                rw [evalDagGate_eq x0 d i, hji]; simp only [ite_true, ← hu0, ← hv0]; exact hright
              · simp only [hjt, ite_false]; exact hev0 j (by omega)
            · intro x j hj
              by_cases hjt : j = t
              · subst hjt; simp only [ite_true]
                rw [evalDagGate_eq x d i, hji]; simp only [ite_true]
                exact Mk.le_trans (href_le x (d.rhs i)) (Mk.le_join_right _ _)
              · simp only [hjt, ite_false]; exact hle x j (by omega)
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hright)]
            let gs' := gs ++ [⟨true, u', v'⟩]
            have hwf' : wfWList gs' := wfWList_snoc hwf hu'_wf hv'_wf
            refine ⟨by simp; omega, hwf', ?_, ?_, ?_, ?_, ?_⟩
            · intro hdl
              obtain ⟨hlp_g, hlp_f⟩ := hlp hdl
              have hu_lp : u'.lp := substDagRef_lp fmap hlp_f (d.lhs i) (hdl.1 i).1
              have hv_lp : v'.lp := substDagRef_lp fmap hlp_f (d.rhs i) (hdl.1 i).2
              refine ⟨lpWList_snoc hlp_g hu_lp hv_lp, fun j hj => ?_⟩
              by_cases hjt : j = t
              · simp [hjt, WRef.lp]
              · simp [hjt, hlp_f j (by omega)]
            · intro j hj
              by_cases hjt : j = t
              · simp [hjt, WRef.wf]
              · simp only [hjt, ite_false]; exact WRef.wf_mono (by simp) (hfwf j (by omega))
            · intro j hj
              by_cases hjt : j = t
              · subst hjt; simp only [ite_true, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
                rw [evalWList_snoc_last x0 gs ⟨true, u', v'⟩ hu'_wf hv'_wf]
                simp only [ite_true, hu0, hv0]
                rw [evalDagGate_eq x0 d i, hji]; rfl
              · simp only [hjt, ite_false]
                rw [evalWRef_append_left x0 gs _ (hfwf j (by omega))]
                exact hev0 j (by omega)
            · intro x j hj
              by_cases hjt : j = t
              · subst hjt; simp only [ite_true, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
                rw [evalWList_snoc_last x gs ⟨true, u', v'⟩ hu'_wf hv'_wf]
                simp only [ite_true]
                rw [evalDagGate_eq x d i, hji]; simp only [ite_true]
                exact Mk.le_join (href_le x (d.lhs i)) (href_le x (d.rhs i))
              · simp only [hjt, ite_false]
                rw [evalWRef_append_left x gs _ (hfwf j (by omega))]
                exact hle x j (by omega)
            · intro idx hidx hjidx
              by_cases hlt : idx < gs.length
              · simp only [List.getElem_append_left hlt] at hjidx ⊢
                have h1 := evalWRef_append_left x0 gs [⟨true, u', v'⟩] (WRef.wf_mono (Nat.le_of_lt hlt) (hwf idx hlt).1)
                have h2 := evalWRef_append_left x0 gs [⟨true, u', v'⟩] (WRef.wf_mono (Nat.le_of_lt hlt) (hwf idx hlt).2)
                rw [h1, h2]; exact hja idx hlt hjidx
              · simp only [List.length_append, List.length_singleton] at hidx
                have heq : idx = gs.length := by omega
                subst heq
                simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
                rw [evalWRef_append_left x0 gs _ hu'_wf, evalWRef_append_left x0 gs _ hv'_wf]
                have ⟨ha1, ha2, hne, _⟩ := Mk.join_strict_atoms hleft hright
                exact ⟨ha1, ha2, hne⟩

/-- Pass 2 of Lemma I1: backward reachability marking from `d.out`. -/
private def markRef {N len : Nat} (r : DagRef N len) (m : Nat → Bool) : Nat → Bool :=
  match r with
  | .inp _ _ => m
  | .gate j _ => fun idx => m idx || decide (idx = j.val)

private theorem markRef_mono {N len : Nat} (r : DagRef N len) (m : Nat → Bool) (j : Nat)
    (hj : m j = true) : markRef r m j = true := by
  cases r with
  | inp _ _ => exact hj
  | gate g _ => simp [markRef, hj]

private def reachBackLoop {N : Nat} (d : Dag N) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, m => m
  | t + 1, m =>
      let m' :=
        if h : t < d.size then
          if m t then markRef (d.rhs ⟨t, h⟩) (markRef (d.lhs ⟨t, h⟩) m) else m
        else m
      reachBackLoop d t m'

private def reachMask {N : Nat} (d : Dag N) : Nat → Bool :=
  reachBackLoop d d.size (markRef d.out (fun _ => false))

private theorem reachBackLoop_mono {N : Nat} (d : Dag N) :
    (t : Nat) → (m : Nat → Bool) → ∀ j, m j = true → reachBackLoop d t m j = true
  | 0, _, _, h => h
  | t + 1, m, j, h => by
      apply reachBackLoop_mono d t _ j
      split
      · split
        · cases d.lhs ⟨t, _⟩ <;> cases d.rhs ⟨t, _⟩ <;> simp [markRef, h]
        · exact h
      · exact h

private theorem reachBackLoop_closed {N : Nat} (d : Dag N) :
    (t : Nat) → (ht : t ≤ d.size) → (m : Nat → Bool) →
    (∀ (i : Nat) (hi : i < d.size), t ≤ i → m i = true →
      (∀ g f, d.lhs ⟨i, hi⟩ = .gate g f → m g.val = true) ∧
      (∀ g f, d.rhs ⟨i, hi⟩ = .gate g f → m g.val = true)) →
    ∀ (i : Nat) (hi : i < d.size), reachBackLoop d t m i = true →
      (∀ g f, d.lhs ⟨i, hi⟩ = .gate g f → reachBackLoop d t m g.val = true) ∧
      (∀ g f, d.rhs ⟨i, hi⟩ = .gate g f → reachBackLoop d t m g.val = true)
  | 0, _, m, hcl, i, hi, hmi => hcl i hi (Nat.zero_le _) hmi
  | t + 1, ht, m, hcl, i, hi, hmi => by
      let m' := if m t then markRef (d.rhs ⟨t, ht⟩) (markRef (d.lhs ⟨t, ht⟩) m) else m
      have hstep_eq : reachBackLoop d (t + 1) m = reachBackLoop d t m' := by
        simp only [reachBackLoop, Nat.lt_of_succ_le ht, dite_true, m']
      rw [hstep_eq] at hmi ⊢
      have hmono : ∀ j, m j = true → m' j = true := by
        intro j hj; dsimp only [m']; split
        · exact markRef_mono _ _ j (markRef_mono _ _ j hj)
        · exact hj
      have hcl' : ∀ (u : Nat) (hu : u < d.size), t ≤ u → m' u = true →
          (∀ g f, d.lhs ⟨u, hu⟩ = .gate g f → m' g.val = true) ∧
          (∀ g f, d.rhs ⟨u, hu⟩ = .gate g f → m' g.val = true) := by
        intro u hu htu hmu
        by_cases hut : u = t
        · subst hut
          have hmt : m u = true := by
            dsimp only [m'] at hmu
            cases hmu0 : m u with
            | true => rfl
            | false => rw [hmu0] at hmu; simp [hmu0] at hmu
          dsimp only [m']; rw [hmt]; simp only [ite_true]
          constructor
          · intro g f hlg
            have h1 : markRef (d.lhs ⟨u, hu⟩) m g.val = true := by rw [hlg]; simp [markRef]
            exact markRef_mono _ _ _ h1
          · intro g f hrg; rw [hrg]; simp [markRef]
        · have hgt : t + 1 ≤ u := by omega
          have hmu0 : m u = true := by
            have hstable : m' u = m u := by
              dsimp only [m']; split
              · have hm : ∀ (r : DagRef N t) (m0 : Nat → Bool), markRef r m0 u = m0 u := by
                  intro r m0; cases r with
                  | inp _ _ => rfl
                  | gate g _ => simp [markRef, show u ≠ g.val by have := g.isLt; omega]
                rw [hm, hm]
              · rfl
            rw [← hstable]; exact hmu
          exact ⟨fun g f hl => hmono _ ((hcl u hu hgt hmu0).1 g f hl),
                 fun g f hr => hmono _ ((hcl u hu hgt hmu0).2 g f hr)⟩
      exact reachBackLoop_closed d t (Nat.le_of_lt ht) m' hcl' i hi hmi

private theorem reachMask_spec {N : Nat} (d : Dag N) :
    (∀ o f, d.out = .gate o f → reachMask d o.val = true) ∧
    (∀ (i : Nat) (hi : i < d.size), reachMask d i = true →
      (∀ g f, d.lhs ⟨i, hi⟩ = .gate g f → reachMask d g.val = true) ∧
      (∀ g f, d.rhs ⟨i, hi⟩ = .gate g f → reachMask d g.val = true)) ∧
    (∀ (j : Nat) (hj : j < d.size), reachMask d j = true →
      (∃ f, d.out = .gate ⟨j, hj⟩ f) ∨
      ∃ (u : Nat) (hu : u < d.size), reachMask d u = true ∧
        ((∃ (hju : j < u) (f : Bool), d.lhs ⟨u, hu⟩ = .gate ⟨j, hju⟩ f) ∨
         (∃ (hju : j < u) (f : Bool), d.rhs ⟨u, hu⟩ = .gate ⟨j, hju⟩ f))) := by
  let m0 := markRef d.out (fun _ => false)
  refine ⟨?_, ?_, ?_⟩
  · intro o f ho
    apply reachBackLoop_mono d d.size m0 o.val
    simp [m0, ho, markRef]
  · apply reachBackLoop_closed d d.size (Nat.le_refl _) m0
    intro i hi hge; omega
  · have hgen : ∀ (t : Nat) (ht : t ≤ d.size) (m : Nat → Bool),
        (∀ (j : Nat) (hj : j < d.size), m j = true →
          (∃ f, d.out = .gate ⟨j, hj⟩ f) ∨
          ∃ (u : Nat) (hu : u < d.size), m u = true ∧
            ((∃ (hju : j < u) (f : Bool), d.lhs ⟨u, hu⟩ = .gate ⟨j, hju⟩ f) ∨
             (∃ (hju : j < u) (f : Bool), d.rhs ⟨u, hu⟩ = .gate ⟨j, hju⟩ f))) →
        ∀ (j : Nat) (hj : j < d.size), reachBackLoop d t m j = true →
          (∃ f, d.out = .gate ⟨j, hj⟩ f) ∨
          ∃ (u : Nat) (hu : u < d.size), reachBackLoop d t m u = true ∧
            ((∃ (hju : j < u) (f : Bool), d.lhs ⟨u, hu⟩ = .gate ⟨j, hju⟩ f) ∨
             (∃ (hju : j < u) (f : Bool), d.rhs ⟨u, hu⟩ = .gate ⟨j, hju⟩ f)) := by
      intro t; induction t with
      | zero => intro _ _ h; exact h
      | succ t ih =>
          intro ht m hinv j hj hmj
          let m' := if m t then markRef (d.rhs ⟨t, ht⟩) (markRef (d.lhs ⟨t, ht⟩) m) else m
          have hstep_eq : reachBackLoop d (t + 1) m = reachBackLoop d t m' := by
            simp only [reachBackLoop, Nat.lt_of_succ_le ht, dite_true, m']
          rw [hstep_eq] at hmj ⊢
          have hmono : ∀ u, m u = true → m' u = true := by
            intro u hu; dsimp only [m']; split
            · exact markRef_mono _ _ u (markRef_mono _ _ u hu)
            · exact hu
          refine ih (Nat.le_of_lt ht) m' ?_ j hj hmj
          intro x hx hmx
          by_cases hmx0 : m x = true
          · rcases hinv x hx hmx0 with ho | ⟨u, hu, hmu, huse⟩
            · exact Or.inl ho
            · exact Or.inr ⟨u, hu, hmono u hmu, huse⟩
          · right
            dsimp only [m'] at hmx
            cases hmt : m t with
            | false => rw [hmt] at hmx; simp [hmx0] at hmx
            | true =>
                rw [hmt] at hmx; simp only [ite_true] at hmx
                refine ⟨t, ht, hmono t hmt, ?_⟩
                cases hr : d.rhs ⟨t, ht⟩ with
                | inp _ _ =>
                    rw [hr] at hmx; dsimp only [markRef] at hmx
                    cases hl : d.lhs ⟨t, ht⟩ with
                    | inp _ _ => rw [hl] at hmx; exact absurd hmx hmx0
                    | gate g f =>
                        rw [hl] at hmx
                        have hmx0f : m x = false := by cases h : m x <;> simp_all
                        simp only [hmx0f, Bool.false_or, decide_eq_true_iff] at hmx
                        subst hmx; exact Or.inl ⟨g.isLt, f, rfl⟩
                | gate g f =>
                    rw [hr] at hmx; simp only [markRef, Bool.or_eq_true, decide_eq_true_iff] at hmx
                    rcases hmx with h1 | h2
                    · cases hl : d.lhs ⟨t, ht⟩ with
                      | inp _ _ => rw [hl] at h1; exact absurd h1 hmx0
                      | gate g' f' =>
                          rw [hl] at h1
                          have hmx0f : m x = false := by cases h : m x <;> simp_all
                          simp only [hmx0f, Bool.false_or, decide_eq_true_iff] at h1
                          subst h1; exact Or.inl ⟨g'.isLt, f', rfl⟩
                    · subst h2; exact Or.inr ⟨g.isLt, f, rfl⟩
    apply hgen d.size (Nat.le_refl _) m0
    intro j hj hmj; left
    dsimp only [m0] at hmj
    cases ho : d.out with
    | inp _ _ => rw [ho] at hmj; simp [markRef] at hmj
    | gate o f =>
        rw [ho] at hmj; simp only [markRef, Bool.false_or, decide_eq_true_iff] at hmj
        exact ⟨f, by congr 1; exact Fin.ext hmj.symm⟩

/-- Compact a DAG to only gates with `mask i = true`. -/
private def remapRef {N len : Nat} (newIdx : Nat → Nat) : DagRef N len → WRef N
  | .inp v f => (.inl v, f)
  | .gate j f => (.inr (newIdx j.val), f)

private theorem remapRef_fin_congr {N : Nat} (f : Nat → Nat) (d : Dag N)
    {a b : Fin d.size} (h : a = b) :
    remapRef f (d.lhs a) = remapRef f (d.lhs b) ∧
    remapRef f (d.rhs a) = remapRef f (d.rhs b) := by
  subst h; exact ⟨rfl, rfl⟩

private def compactLoop {N : Nat} (d : Dag N) (mask : Nat → Bool) :
    (t : Nat) → t ≤ d.size → List (WGate N) × (Nat → Nat) × (Nat → Nat)
  | 0, _ => ([], fun _ => 0, fun _ => 0)
  | t + 1, ht =>
      let prev := compactLoop d mask t (Nat.le_of_lt ht)
      let gs := prev.1
      let oldToNew := prev.2.1
      let newToOld := prev.2.2
      if mask t then
        let i : Fin d.size := ⟨t, ht⟩
        let gt : WGate N := ⟨d.isJoin i, remapRef oldToNew (d.lhs i), remapRef oldToNew (d.rhs i)⟩
        let idx := gs.length
        (gs ++ [gt],
         fun j => if j = t then idx else oldToNew j,
         fun u => if u = idx then t else newToOld u)
      else prev

private theorem compactLoop_spec {N : Nat} (d : Dag N) (mask : Nat → Bool)
    (hclosed : ∀ (i : Nat) (hi : i < d.size), mask i = true →
      (∀ g f, d.lhs ⟨i, hi⟩ = .gate g f → mask g.val = true) ∧
      (∀ g f, d.rhs ⟨i, hi⟩ = .gate g f → mask g.val = true)) :
    (t : Nat) → (ht : t ≤ d.size) →
    let res := compactLoop d mask t ht
    res.1.length ≤ t ∧
    wfWList res.1 ∧
    (d.IsLeafP → lpWList res.1) ∧
    (∀ j < t, mask j = true → res.2.1 j < res.1.length ∧ res.2.2 (res.2.1 j) = j) ∧
    (∀ (u : Nat) (hu : u < res.1.length),
      res.2.2 u < t ∧ mask (res.2.2 u) = true ∧ res.2.1 (res.2.2 u) = u ∧
      (∃ (ho : res.2.2 u < d.size),
        (res.1[u]'hu).isJoin = d.isJoin ⟨res.2.2 u, ho⟩ ∧
        (res.1[u]'hu).l = remapRef res.2.1 (d.lhs ⟨res.2.2 u, ho⟩) ∧
        (res.1[u]'hu).r = remapRef res.2.1 (d.rhs ⟨res.2.2 u, ho⟩))) ∧
    (∀ (k : Nat) (x : Fin N → Mk k) (j : Nat) (hj : j < t), mask j = true →
      evalWList x res.1 (res.2.1 j) = evalDagGate x d j (Nat.lt_of_lt_of_le hj ht))
  | 0, _ =>
      ⟨Nat.le_refl 0, wfWList_nil, fun _ => lpWList_nil,
       fun _ h => absurd h (Nat.not_lt_zero _),
       fun _ h => absurd h (Nat.not_lt_zero _),
       fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | t + 1, ht => by
      obtain ⟨hlen, hwf, hlp, hon, hno, hev⟩ := compactLoop_spec d mask hclosed t (Nat.le_of_lt ht)
      dsimp only [compactLoop]
      rcases hprev : compactLoop d mask t (Nat.le_of_lt ht) with ⟨gs, o2n, n2o⟩
      rw [hprev] at hlen hwf hlp hon hno hev
      dsimp only at hlen hwf hlp hon hno hev ⊢
      cases hmt : mask t with
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          refine ⟨by omega, hwf, hlp, ?_, ?_, ?_⟩
          · intro j hj hmj
            have hjt : j < t := by by_cases h : j = t; subst h; rw [hmt] at hmj; cases hmj; omega
            exact hon j hjt hmj
          · intro u hu
            obtain ⟨h1, h2, h3, h4⟩ := hno u hu
            exact ⟨by omega, h2, h3, h4⟩
          · intro k x j hj hmj
            have hjt : j < t := by by_cases h : j = t; subst h; rw [hmt] at hmj; cases hmj; omega
            exact hev k x j hjt hmj
      | true =>
          simp only [ite_true]
          let i : Fin d.size := ⟨t, ht⟩
          let gt : WGate N := ⟨d.isJoin i, remapRef o2n (d.lhs i), remapRef o2n (d.rhs i)⟩
          let o2n' := fun j => if j = t then gs.length else o2n j
          let n2o' := fun u => if u = gs.length then t else n2o u
          have hrem_wf : ∀ (r : DagRef N t), (∀ g f, r = .gate g f → mask g.val = true) → (remapRef o2n r).wf gs.length := by
            intro r hmr; cases r with
            | inp _ _ => trivial
            | gate g f => exact (hon g.val g.isLt (hmr g f rfl)).1
          have hclt := hclosed t ht hmt
          have hlw : gt.l.wf gs.length := hrem_wf (d.lhs i) hclt.1
          have hrw : gt.r.wf gs.length := hrem_wf (d.rhs i) hclt.2
          have hrem_eq : ∀ (m : Nat) (hm : m ≤ t) (r : DagRef N m), remapRef o2n' r = remapRef o2n r := by
            intro m hm r; cases r with
            | inp _ _ => rfl
            | gate g f => simp [remapRef, o2n', show g.val ≠ t by have := g.isLt; omega]
          have hwf' : wfWList (gs ++ [gt]) := wfWList_snoc hwf hlw hrw
          refine ⟨by simp; omega, hwf', ?_, ?_, ?_, ?_⟩
          · intro hdl
            have hrlp : ∀ (r : DagRef N t), r.isLeafP → (remapRef o2n r).lp := by
              intro r hr; cases r with | inp _ _ => trivial | gate _ _ => exact hr
            exact lpWList_snoc (hlp hdl) (hrlp _ (hdl.1 i).1) (hrlp _ (hdl.1 i).2)
          · intro j hj hmj
            by_cases hjt : j = t
            · subst hjt; simp
            · have hjlt : j < t := by omega
              obtain ⟨h1, h2⟩ := hon j hjlt hmj
              have hne : o2n j ≠ gs.length := Nat.ne_of_lt h1
              refine ⟨by simp only [hjt, ite_false, List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt h1, ?_⟩
              simp only [hjt, hne, ite_false]; exact h2
          · intro u hu
            by_cases hlt : u < gs.length
            · obtain ⟨h1, h2, h3, ho, hj, hl, hr⟩ := hno u hlt
              have hne : u ≠ gs.length := Nat.ne_of_lt hlt
              have hnet : n2o u ≠ t := Nat.ne_of_lt h1
              have hn2o : (if u = gs.length then t else n2o u) = n2o u := by simp only [hne, ite_false]
              have ho' : n2o' u < d.size := by dsimp only [n2o']; rw [hn2o]; exact ho
              have hfin : (⟨n2o' u, ho'⟩ : Fin d.size) = ⟨n2o u, ho⟩ := Fin.ext hn2o
              refine ⟨by rw [hn2o]; exact Nat.lt_succ_of_lt h1,
                by rw [hn2o]; exact h2,
                by rw [hn2o]; simp only [hnet, ite_false]; exact h3,
                ho', ?_, ?_, ?_⟩
              · change ((gs ++ [gt])[u]'hu).isJoin = d.isJoin ⟨n2o' u, ho'⟩
                rw [List.getElem_append_left hlt, hfin]; exact hj
              · change ((gs ++ [gt])[u]'hu).l = remapRef o2n' (d.lhs ⟨n2o' u, ho'⟩)
                rw [List.getElem_append_left hlt, hl, (remapRef_fin_congr o2n' d hfin).1]
                exact (hrem_eq _ (Nat.le_of_lt h1) _).symm
              · change ((gs ++ [gt])[u]'hu).r = remapRef o2n' (d.rhs ⟨n2o' u, ho'⟩)
                rw [List.getElem_append_left hlt, hr, (remapRef_fin_congr o2n' d hfin).2]
                exact (hrem_eq _ (Nat.le_of_lt h1) _).symm
            · have hu' : u < gs.length + 1 := by simp only [List.length_append, List.length_singleton] at hu; exact hu
              have heq : u = gs.length := by omega
              subst heq
              have hn2o : (if gs.length = gs.length then t else n2o gs.length) = t := by simp only [ite_true]
              have ho' : n2o' gs.length < d.size := by dsimp only [n2o']; rw [hn2o]; exact ht
              have hfin : (⟨n2o' gs.length, ho'⟩ : Fin d.size) = i := Fin.ext hn2o
              refine ⟨by rw [hn2o]; exact Nat.lt_succ_self t,
                by rw [hn2o]; exact hmt,
                by rw [hn2o]; simp only [ite_true],
                ho', ?_, ?_, ?_⟩
              · change ((gs ++ [gt])[gs.length]'(by simp)).isJoin = d.isJoin ⟨n2o' gs.length, ho'⟩
                rw [List.getElem_append_right (Nat.le_refl _), hfin]
                simp only [Nat.sub_self, List.getElem_cons_zero]; rfl
              · change ((gs ++ [gt])[gs.length]'(by simp)).l = remapRef o2n' (d.lhs ⟨n2o' gs.length, ho'⟩)
                rw [List.getElem_append_right (Nat.le_refl _), (remapRef_fin_congr o2n' d hfin).1]
                simp only [Nat.sub_self, List.getElem_cons_zero]
                exact (hrem_eq _ (Nat.le_refl t) _).symm
              · change ((gs ++ [gt])[gs.length]'(by simp)).r = remapRef o2n' (d.rhs ⟨n2o' gs.length, ho'⟩)
                rw [List.getElem_append_right (Nat.le_refl _), (remapRef_fin_congr o2n' d hfin).2]
                simp only [Nat.sub_self, List.getElem_cons_zero]
                exact (hrem_eq _ (Nat.le_refl t) _).symm
          · intro k x j hj hmj
            by_cases hjt : j = t
            · subst hjt; simp only [ite_true]
              rw [evalWList_snoc_last x gs gt hlw hrw, evalDagGate_eq x d i]
              have href_ev : ∀ (r : DagRef N j), (∀ g f, r = .gate g f → mask g.val = true) →
                  evalWRef x gs (remapRef o2n r) = evalDagRef x d (Nat.le_of_lt ht) r := by
                intro r hmr; cases r with
                | inp _ _ => rfl
                | gate g f =>
                    dsimp only [remapRef, evalWRef, evalDagRef]
                    rw [hev k x g.val g.isLt (hmr g f rfl)]
              simp only [gt, href_ev (d.lhs i) hclt.1, href_ev (d.rhs i) hclt.2]
            · have hjlt : j < t := by omega
              obtain ⟨h1, _⟩ := hon j hjlt hmj
              simp only [hjt, ite_false]
              rw [evalWList_append_left x gs [gt] (o2n j) h1]
              exact hev k x j hjlt hmj

private theorem bypassJoinsLoop_len_lt_of_bad_join {k N : Nat} (x0 : Fin N → Mk k) (d : Dag N) :
    (t : Nat) → (ht : t ≤ d.size) →
    (∃ (j : Nat) (hj : j < t),
      let i : Fin d.size := ⟨j, Nat.lt_of_lt_of_le hj ht⟩
      d.isJoin i = true ∧
      ¬ (Mk.isCarrierAtom (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i)) ∧
         Mk.isCarrierAtom (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) ∧
         evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) ≠
         evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i))) →
    (bypassJoinsLoop x0 d t ht).1.length < t
  | 0, _, ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)
  | t + 1, ht, ⟨j, hj, hji, hbad⟩ => by
      obtain ⟨hlen, _, _, _, hev0, _, _⟩ := bypassJoinsLoop_spec x0 d t (Nat.le_of_lt ht)
      dsimp only [bypassJoinsLoop]
      rcases hprev : bypassJoinsLoop x0 d t (Nat.le_of_lt ht) with ⟨gs, fmap⟩
      rw [hprev] at hlen hev0
      dsimp only at hlen hev0 ⊢
      by_cases hjt : j < t
      · have hlt : gs.length < t := by
          have := bypassJoinsLoop_len_lt_of_bad_join x0 d t (Nat.le_of_lt ht) ⟨j, hjt, hji, hbad⟩
          rw [hprev] at this; exact this
        cases d.isJoin ⟨t, ht⟩ <;> simp only [Bool.false_eq_true, ite_false, ite_true]
        · simp only [List.length_append, List.length_singleton]; omega
        · split
          · dsimp only; omega
          · split
            · dsimp only; omega
            · simp only [List.length_append, List.length_singleton]; omega
      · have hjeq : j = t := by omega
        subst hjeq
        simp only [hji, ite_true]
        let i : Fin d.size := ⟨j, ht⟩
        have href0 : ∀ (r : DagRef N j),
            evalWRef x0 gs (substDagRef fmap r) = evalDagRef x0 d (Nat.le_of_lt ht) r := by
          intro r; rw [evalWRef_subst]; cases r with
          | inp _ _ => rfl
          | gate g f => dsimp only [evalDagRef]; rw [hev0 g.val g.isLt]
        have hu0 := href0 (d.lhs i)
        have hv0 := href0 (d.rhs i)
        split
        · dsimp only; omega
        · split
          · dsimp only; omega
          · exfalso
            rename_i hleft hright
            have ⟨ha1, ha2, hne, _⟩ := Mk.join_strict_atoms hleft hright
            rw [hu0] at ha1 hne; rw [hv0] at ha2 hne
            exact hbad ⟨ha1, ha2, hne⟩

private theorem compactLoop_len_lt_of_false {N : Nat} (d : Dag N) (mask : Nat → Bool) :
    (t : Nat) → (ht : t ≤ d.size) →
    (∃ j < t, mask j = false) → (compactLoop d mask t ht).1.length < t
  | 0, _, ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)
  | t + 1, ht, ⟨j, hj, hmf⟩ => by
      dsimp only [compactLoop]
      rcases hprev : compactLoop d mask t (Nat.le_of_lt ht) with ⟨gs, o2n, n2o⟩
      by_cases hjt : j < t
      · have hlt : gs.length < t := by
          have := compactLoop_len_lt_of_false d mask t (Nat.le_of_lt ht) ⟨j, hjt, hmf⟩
          rw [hprev] at this; exact this
        cases mask t with
        | false => simp only [Bool.false_eq_true, ite_false]; omega
        | true => simp only [ite_true, List.length_append, List.length_singleton]; omega
      · have hjeq : j = t := by omega
        subst hjeq
        simp only [hmf, Bool.false_eq_true, ite_false]
        have hle : gs.length ≤ j := by
          have hcl : ∀ (m : Nat) (hm : m ≤ d.size), (compactLoop d mask m hm).1.length ≤ m := by
            intro m; induction m with
            | zero => intro _; exact Nat.le_refl 0
            | succ m ih =>
                intro hm; dsimp only [compactLoop]
                have h1 := ih (Nat.le_of_lt hm)
                cases mask m <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.length_append, List.length_singleton] <;> omega
          have := hcl j (Nat.le_of_lt ht); rw [hprev] at this; exact this
        omega

private theorem pruned_no_bot_of_ja_outdeg {k N : Nat} {x0 : Fin N → Mk k} {d : Dag N}
    (htop : evalDag x0 d = .top)
    (hout : ∃ (o : Fin d.size) (f : Bool), d.out = .gate o f)
    (hja : ∀ i : Fin d.size, d.isJoin i = true →
      let u := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i)
      let v := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)
      Mk.isCarrierAtom u ∧ Mk.isCarrierAtom v ∧ u ≠ v)
    (houtdeg : ∀ (o : Fin d.size) (f : Bool), d.out = .gate o f →
      ∀ i : Fin d.size, i ≠ o → 1 ≤ outdeg d i) :
    ∀ i : Fin d.size, evalDagGate x0 d i.val i.isLt ≠ .bot := by
  obtain ⟨o, fo, hoo⟩ := hout
  have hdown : ∀ (rem : Nat) (i : Fin d.size), d.size - i.val ≤ rem →
      evalDagGate x0 d i.val i.isLt ≠ .bot := by
    intro rem; induction rem with
    | zero => intro i h; exfalso; have := i.isLt; omega
    | succ r ih =>
        intro i hrem hbot
        by_cases hio : i = o
        · subst hio
          have ht : Mk.invPBool fo (evalDagGate x0 d i.val i.isLt) = .top := by
            rw [← htop]; unfold evalDag; rw [hoo]; rfl
          rw [hbot, Mk.invPBool_bot] at ht; cases ht
        · have hpos := houtdeg o fo hoo i hio
          have hex : ∃ u : Fin d.size, 1 ≤ refUsesGate i.val (d.lhs u) + refUsesGate i.val (d.rhs u) := by
            rcases all_true_or_false (fun u : Fin d.size => decide (refUsesGate i.val (d.lhs u) + refUsesGate i.val (d.rhs u) = 0)) (List.finRange d.size) with hall | ⟨u, _, hu⟩
            · exfalso
              have hz : outdeg d i = 0 := (sumNat_eq_zero_iff _ _).mpr (fun u hu => decide_eq_true_iff.mp (hall u hu))
              omega
            · exact ⟨u, by have := decide_eq_false_iff_not.mp hu; omega⟩
          obtain ⟨u, hu⟩ := hex
          have hlt_iu : i.val < u.val ∧
              (evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.lhs u) = .bot ∨
               evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.rhs u) = .bot) := by
            by_cases hl : 1 ≤ refUsesGate i.val (d.lhs u)
            · cases hlu : d.lhs u with
              | inp _ _ => rw [hlu] at hl; simp [refUsesGate] at hl
              | gate g f =>
                  rw [hlu] at hl; simp only [refUsesGate] at hl
                  have hgi : g.val = i.val := by by_cases h : g.val = i.val; exact h; simp [h] at hl
                  refine ⟨by have := g.isLt; omega, Or.inl ?_⟩
                  simp only [evalDagRef, hgi, hbot, Mk.invPBool_bot]
            · have hr : 1 ≤ refUsesGate i.val (d.rhs u) := by omega
              cases hru : d.rhs u with
              | inp _ _ => rw [hru] at hr; simp [refUsesGate] at hr
              | gate g f =>
                  rw [hru] at hr; simp only [refUsesGate] at hr
                  have hgi : g.val = i.val := by by_cases h : g.val = i.val; exact h; simp [h] at hr
                  refine ⟨by have := g.isLt; omega, Or.inr ?_⟩
                  simp only [evalDagRef, hgi, hbot, Mk.invPBool_bot]
          have hunb : evalDagGate x0 d u.val u.isLt ≠ .bot := ih u (by omega)
          cases hju : d.isJoin u with
          | false =>
              apply hunb; rw [evalDagGate_eq x0 d u, hju]; simp only [Bool.false_eq_true, ite_false]
              rcases hlt_iu.2 with h | h
              · rw [h, Mk.meet_bot_left]
              · rw [h, Mk.meet_bot_right]
          | true =>
              have ⟨ha1, ha2, _⟩ := hja u hju
              rcases hlt_iu.2 with h | h
              · rw [h] at ha1; cases ha1
              · rw [h] at ha2; cases ha2
  exact fun i => hdown d.size i (Nat.sub_le _ _)

private theorem compact_pruned_of_ja {k N : Nat} (x0 : Fin N → Mk k)
    (hx0 : ∀ v : Fin N, Mk.isCarrierAtom (x0 v))
    (d1 : Dag N) (hd1_top : evalDag x0 d1 = .top)
    (hd1_ja : ∀ i : Fin d1.size, d1.isJoin i = true →
      let u := evalDagRef x0 d1 (Nat.le_of_lt i.isLt) (d1.lhs i)
      let v := evalDagRef x0 d1 (Nat.le_of_lt i.isLt) (d1.rhs i)
      Mk.isCarrierAtom u ∧ Mk.isCarrierAtom v ∧ u ≠ v) :
    ∃ d2 : Dag N, d2.size ≤ d1.size ∧
      ((∃ j < d1.size, reachMask d1 j = false) → d2.size < d1.size) ∧
      (d1.IsLeafP → d2.IsLeafP) ∧
      (∀ x : Fin N → Mk k, evalDag x d2 = evalDag x d1) ∧
      IsTargetPruned x0 d2 := by
  have hd1_out_gate : ∃ (o1 : Fin d1.size) (f1 : Bool), d1.out = .gate o1 f1 := by
    cases ho : d1.out with
    | gate o1 f1 => exact ⟨o1, f1, rfl⟩
    | inp v f =>
        exfalso; have ha : Mk.isCarrierAtom (evalDag x0 d1) := by
          unfold evalDag; rw [ho]; exact (Mk.isCarrierAtom_invPBool_iff f _).mpr (hx0 v)
        rw [hd1_top] at ha; cases ha
  obtain ⟨hrm_out, hrm_cl, hrm_used⟩ := reachMask_spec d1
  obtain ⟨hlen2, hwf2, hlp2, hon2, hno2, hev2⟩ := compactLoop_spec d1 (reachMask d1) hrm_cl d1.size (Nat.le_refl _)
  let res2 := compactLoop d1 (reachMask d1) d1.size (Nat.le_refl _)
  let out2 := remapRef res2.2.1 d1.out
  have hout2_wf : out2.wf res2.1.length := by
    obtain ⟨o1, f1, ho1⟩ := hd1_out_gate
    rw [show out2 = (.inr (res2.2.1 o1.val), f1) by simp [out2, ho1, remapRef]]
    exact (hon2 o1.val o1.isLt (hrm_out o1 f1 ho1)).1
  let d2 : Dag N := compileDag res2.1 hwf2 out2 hout2_wf
  have hd2_ev : ∀ x : Fin N → Mk k, evalDag x d2 = evalDag x d1 := by
    intro x; rw [eval_compileDag]
    obtain ⟨o1, f1, ho1⟩ := hd1_out_gate
    have h1 : evalWRef x res2.1 out2 = Mk.invPBool f1 (evalWList x res2.1 (res2.2.1 o1.val)) := by
      simp [out2, ho1, remapRef, evalWRef]
    rw [h1, hev2 k x o1.val o1.isLt (hrm_out o1 f1 ho1)]
    unfold evalDag; rw [ho1]; rfl
  have hd2_ref_ev : ∀ (x : Fin N → Mk k) (u : Fin d2.size) (ho : res2.2.2 u.val < d1.size),
      evalDagRef x d2 (Nat.le_of_lt u.isLt) (d2.lhs u) =
        evalDagRef x d1 (Nat.le_of_lt ho) (d1.lhs ⟨res2.2.2 u.val, ho⟩) ∧
      evalDagRef x d2 (Nat.le_of_lt u.isLt) (d2.rhs u) =
        evalDagRef x d1 (Nat.le_of_lt ho) (d1.rhs ⟨res2.2.2 u.val, ho⟩) := by
    intro x u ho
    obtain ⟨_, hm, _, _, _, hl, hr⟩ := hno2 u.val u.isLt
    have hrem : ∀ (r : DagRef N (res2.2.2 u.val)),
        (∀ g f, r = .gate g f → reachMask d1 g.val = true) →
        (hwr : (remapRef res2.2.1 r).wf u.val) →
        evalDagRef x d2 (Nat.le_of_lt u.isLt) ((remapRef res2.2.1 r).toDagRef hwr) =
        evalDagRef x d1 (Nat.le_of_lt ho) r := by
      intro r hmr hwr; cases r with
      | inp _ _ => rfl
      | gate g f =>
          simp only [remapRef, WRef.toDagRef, evalDagRef]
          rw [eval_compileDag_gate x res2.1 hwf2 out2 hout2_wf (res2.2.1 g.val) (Nat.lt_trans hwr u.isLt),
              hev2 k x g.val (Nat.lt_trans g.isLt ho) (hmr g f rfl)]
    constructor
    · change evalDagRef x d2 _ ((res2.1[u.val]'u.isLt).l.toDagRef (hwf2 u.val u.isLt).1) = _
      have hlw : (remapRef res2.2.1 (d1.lhs ⟨res2.2.2 u.val, ho⟩)).wf u.val := by rw [← hl]; exact (hwf2 u.val u.isLt).1
      rw [toDagRef_congr hl (hwf2 u.val u.isLt).1 hlw]
      exact hrem _ (hrm_cl _ ho hm).1 hlw
    · change evalDagRef x d2 _ ((res2.1[u.val]'u.isLt).r.toDagRef (hwf2 u.val u.isLt).2) = _
      have hrw : (remapRef res2.2.1 (d1.rhs ⟨res2.2.2 u.val, ho⟩)).wf u.val := by rw [← hr]; exact (hwf2 u.val u.isLt).2
      rw [toDagRef_congr hr (hwf2 u.val u.isLt).2 hrw]
      exact hrem _ (hrm_cl _ ho hm).2 hrw
  have hd2_top : evalDag x0 d2 = .top := by rw [hd2_ev, hd1_top]
  have hd2_out_gate : ∃ (o : Fin d2.size) (f : Bool), d2.out = .gate o f := by
    obtain ⟨o1, f1, ho1⟩ := hd1_out_gate
    refine ⟨⟨res2.2.1 o1.val, (hon2 o1.val o1.isLt (hrm_out o1 f1 ho1)).1⟩, f1, ?_⟩
    exact toDagRef_eq_gate (by simp [out2, ho1, remapRef])
  have hd2_ja : ∀ i : Fin d2.size, d2.isJoin i = true →
      let u := evalDagRef x0 d2 (Nat.le_of_lt i.isLt) (d2.lhs i)
      let v := evalDagRef x0 d2 (Nat.le_of_lt i.isLt) (d2.rhs i)
      Mk.isCarrierAtom u ∧ Mk.isCarrierAtom v ∧ u ≠ v := by
    intro i hji
    obtain ⟨_, _, _, ho, hj_eq, _, _⟩ := hno2 i.val i.isLt
    have hji1 : d1.isJoin ⟨res2.2.2 i.val, ho⟩ = true := by
      have : (res2.1[i.val]'i.isLt).isJoin = true := hji
      rw [← hj_eq]; exact this
    obtain ⟨hl, hr⟩ := hd2_ref_ev x0 i ho
    dsimp only; rw [hl, hr]; exact hd1_ja ⟨res2.2.2 i.val, ho⟩ hji1
  have hd2_outdeg : ∀ (o : Fin d2.size) (f : Bool), d2.out = .gate o f →
      ∀ i : Fin d2.size, i ≠ o → 1 ≤ outdeg d2 i := by
    intro o f ho_eq i hne
    obtain ⟨_, hm, hinv, ho_lt, _⟩ := hno2 i.val i.isLt
    rcases hrm_used (res2.2.2 i.val) ho_lt hm with ⟨f', ho1⟩ | ⟨u1, hu1, hmu1, huse⟩
    · exfalso
      have ho2 : d2.out = .gate i f' :=
        toDagRef_eq_gate (by dsimp only [out2, res2]; rw [ho1]; simp only [remapRef]; rw [hinv])
      rw [ho2] at ho_eq; injection ho_eq with he; exact hne he
    · obtain ⟨hu2_lt, hu2_inv⟩ := hon2 u1 hu1 hmu1
      let u2 : Fin d2.size := ⟨res2.2.1 u1, hu2_lt⟩
      have hterm : 1 ≤ refUsesGate i.val (d2.lhs u2) + refUsesGate i.val (d2.rhs u2) := by
        obtain ⟨_, _, _, huo, _, hlu, hru⟩ := hno2 u2.val u2.isLt
        have hu1_eq : res2.2.2 u2.val = u1 := hu2_inv
        have hfin_u : (⟨res2.2.2 u2.val, huo⟩ : Fin d1.size) = ⟨u1, hu1⟩ := Fin.ext hu1_eq
        rcases huse with ⟨_, fl, hl1⟩ | ⟨_, fr, hr1⟩
        · have hl_w : (res2.1[u2.val]'u2.isLt).l = (.inr i.val, fl) := by
            rw [hlu, (remapRef_fin_congr res2.2.1 d1 hfin_u).1, hl1]
            dsimp only [remapRef, res2]; rw [hinv]
          have hwf_l : i.val < u2.val := by
            have := (hwf2 u2.val u2.isLt).1; rw [hl_w] at this; exact this
          have hle : d2.lhs u2 = .gate ⟨i.val, hwf_l⟩ fl := toDagRef_eq_gate hl_w
          rw [hle]; simp [refUsesGate]
        · have hr_w : (res2.1[u2.val]'u2.isLt).r = (.inr i.val, fr) := by
            rw [hru, (remapRef_fin_congr res2.2.1 d1 hfin_u).2, hr1]
            dsimp only [remapRef, res2]; rw [hinv]
          have hwf_r : i.val < u2.val := by
            have := (hwf2 u2.val u2.isLt).2; rw [hr_w] at this; exact this
          have hre : d2.rhs u2 = .gate ⟨i.val, hwf_r⟩ fr := toDagRef_eq_gate hr_w
          rw [hre]; simp [refUsesGate]
      unfold outdeg
      exact Nat.le_trans hterm
        (single_le_sumNat (fun j : Fin d2.size => refUsesGate i.val (d2.lhs j) + refUsesGate i.val (d2.rhs j))
          (List.finRange d2.size) (List.mem_finRange u2))
  have hd2_nobot := pruned_no_bot_of_ja_outdeg hd2_top hd2_out_gate hd2_ja hd2_outdeg
  refine ⟨d2, hlen2, fun hfalse => compactLoop_len_lt_of_false d1 (reachMask d1) d1.size (Nat.le_refl _) hfalse,
    fun hdl1 => ?_, hd2_ev, ⟨hd2_top, hd2_out_gate, hd2_nobot, hd2_ja, hd2_outdeg⟩⟩
  have hout2_lp : out2.lp := by
    cases ho : d1.out with
    | inp _ _ => simp [out2, ho, remapRef, WRef.lp]
    | gate _ f => have hf : f = false := by have := hdl1.2; rw [ho] at this; exact this
                  simp [out2, ho, remapRef, WRef.lp, hf]
  exact compileDag_isLeafP res2.1 hwf2 (hlp2 hdl1) out2 hout2_wf hout2_lp

/-- **Lemma I1 (Target-Pruning for DAGs)**: Every DAG evaluating to `⊤` at an atomic
    target `x0` can be pruned to size `≤ d.size` (preserving `IsLeafP`, pointwise `≤`,
    and target `⊤`) satisfying `IsTargetPruned x0 d'`. -/
theorem lemma_I1_target_pruning {k N : Nat} (x0 : Fin N → Mk k)
    (hx0 : ∀ v : Fin N, Mk.isCarrierAtom (x0 v))
    (d : Dag N) (htop : evalDag x0 d = .top) :
    ∃ d' : Dag N, d'.size ≤ d.size ∧ (d.IsLeafP → d'.IsLeafP) ∧
      (∀ x : Fin N → Mk k, Mk.le (evalDag x d') (evalDag x d)) ∧
      IsTargetPruned x0 d' := by
  -- Pass 1: bypass non-strict joins.
  obtain ⟨hlen1, hwf1, hlp1, hfwf1, hev01, hle1, hja1⟩ := bypassJoinsLoop_spec x0 d d.size (Nat.le_refl _)
  let res1 := bypassJoinsLoop x0 d d.size (Nat.le_refl _)
  let out1 := substDagRef res1.2 d.out
  have hout1_wf : out1.wf res1.1.length := substDagRef_wf res1.2 hfwf1 d.out
  let d1 : Dag N := compileDag res1.1 hwf1 out1 hout1_wf
  have hd1_top : evalDag x0 d1 = .top := by
    rw [eval_compileDag, evalWRef_subst]
    cases ho : d.out with
    | inp v f => rw [← htop]; unfold evalDag; rw [ho]; rfl
    | gate j f =>
        dsimp only [res1]
        rw [hev01 j.val j.isLt, ← htop]; unfold evalDag; rw [ho]; rfl
  have hd1_le : ∀ x : Fin N → Mk k, Mk.le (evalDag x d1) (evalDag x d) := by
    intro x; rw [eval_compileDag, evalWRef_subst]
    cases ho : d.out with
    | inp v f => unfold evalDag; rw [ho]; exact Mk.le_refl _
    | gate j f => unfold evalDag; rw [ho]; exact Mk.le_invPBool f (hle1 x j.val j.isLt)
  have hd1_lp : d.IsLeafP → d1.IsLeafP := fun hdl => by
    obtain ⟨hl1, hf1⟩ := hlp1 hdl
    exact compileDag_isLeafP res1.1 hwf1 hl1 out1 hout1_wf (substDagRef_lp res1.2 hf1 d.out hdl.2)
  have hd1_ja : ∀ i : Fin d1.size, d1.isJoin i = true →
      let u := evalDagRef x0 d1 (Nat.le_of_lt i.isLt) (d1.lhs i)
      let v := evalDagRef x0 d1 (Nat.le_of_lt i.isLt) (d1.rhs i)
      Mk.isCarrierAtom u ∧ Mk.isCarrierAtom v ∧ u ≠ v := by
    intro i hji
    have href : ∀ (r : WRef N) (hr : r.wf i.val),
        evalDagRef x0 d1 (Nat.le_of_lt i.isLt) (r.toDagRef hr) = evalWRef x0 res1.1 r := by
      intro r hr; rcases r with ⟨_ | j, f⟩
      · rfl
      · exact congrArg (Mk.invPBool f) (eval_compileDag_gate x0 res1.1 hwf1 out1 hout1_wf j (Nat.lt_trans hr i.isLt))
    have hji' : (res1.1[i.val]'i.isLt).isJoin = true := hji
    change Mk.isCarrierAtom (evalDagRef x0 d1 (Nat.le_of_lt i.isLt) ((res1.1[i.val]'i.isLt).l.toDagRef (hwf1 i.val i.isLt).1)) ∧
           Mk.isCarrierAtom (evalDagRef x0 d1 (Nat.le_of_lt i.isLt) ((res1.1[i.val]'i.isLt).r.toDagRef (hwf1 i.val i.isLt).2)) ∧
           evalDagRef x0 d1 (Nat.le_of_lt i.isLt) ((res1.1[i.val]'i.isLt).l.toDagRef (hwf1 i.val i.isLt).1) ≠
           evalDagRef x0 d1 (Nat.le_of_lt i.isLt) ((res1.1[i.val]'i.isLt).r.toDagRef (hwf1 i.val i.isLt).2)
    rw [href _ (hwf1 i.val i.isLt).1, href _ (hwf1 i.val i.isLt).2]
    exact hja1 i.val i.isLt hji'
  -- Pass 2: dead-gate elimination on d1.
  obtain ⟨d2, hlen2, _, hd2_lp, hd2_ev, hd2_pr⟩ := compact_pruned_of_ja x0 hx0 d1 hd1_top hd1_ja
  exact ⟨d2, Nat.le_trans hlen2 hlen1, fun hdl => hd2_lp (hd1_lp hdl),
    fun x => by rw [hd2_ev]; exact hd1_le x, hd2_pr⟩

/-- **Strict-Drop Target-Pruning (R2-01 / R2-02)**:
    If `evalDag x0 d = .top` at an atomic target `x0` and `¬ IsTargetPruned x0 d`,
    then target-pruning strictly decreases gate count (`d'.size < d.size`), while
    preserving `IsLeafP`, pointwise `≤`, and `IsTargetPruned x0 d'`. -/
theorem lemma_I1_target_pruning_strict_of_not_pruned {k N : Nat} (x0 : Fin N → Mk k)
    (hx0 : ∀ v : Fin N, Mk.isCarrierAtom (x0 v))
    (d : Dag N) (htop : evalDag x0 d = .top) (hnot : ¬ IsTargetPruned x0 d) :
    ∃ d' : Dag N, d'.size < d.size ∧ (d.IsLeafP → d'.IsLeafP) ∧
      (∀ x : Fin N → Mk k, Mk.le (evalDag x d') (evalDag x d)) ∧
      IsTargetPruned x0 d' := by
  have hd_out_gate : ∃ (o : Fin d.size) (f : Bool), d.out = .gate o f := by
    cases ho : d.out with
    | gate o f => exact ⟨o, f, rfl⟩
    | inp v f =>
        exfalso; have ha : Mk.isCarrierAtom (evalDag x0 d) := by
          unfold evalDag; rw [ho]; exact (Mk.isCarrierAtom_invPBool_iff f _).mpr (hx0 v)
        rw [htop] at ha; cases ha
  let goodJoin (i : Fin d.size) : Bool :=
    (!d.isJoin i) ||
    ((evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i)).isCarrierAtomBool &&
     (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)).isCarrierAtomBool &&
     decide (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) ≠
             evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)))
  rcases all_true_or_false goodJoin (List.finRange d.size) with hja_all | ⟨ibad, _, hbad_f⟩
  · -- All joins already satisfy `join_atoms`; hence some non-output gate has `outdeg = 0`!
    have hd_ja : ∀ i : Fin d.size, d.isJoin i = true →
        let u := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i)
        let v := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)
        Mk.isCarrierAtom u ∧ Mk.isCarrierAtom v ∧ u ≠ v := by
      intro i hji
      have hg := hja_all i (List.mem_finRange i)
      simp only [goodJoin, hji, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hg
      exact ⟨(Mk.isCarrierAtom_iff_bool _).mpr hg.1.1, (Mk.isCarrierAtom_iff_bool _).mpr hg.1.2, hg.2⟩
    obtain ⟨o, fo, hoo⟩ := hd_out_gate
    rcases all_true_or_false (fun i : Fin d.size => decide (i = o) || decide (1 ≤ outdeg d i))
        (List.finRange d.size) with hout_all | ⟨idead, _, hdead_f⟩
    · exfalso
      have hd_outdeg : ∀ (o' : Fin d.size) (f' : Bool), d.out = .gate o' f' →
          ∀ i : Fin d.size, i ≠ o' → 1 ≤ outdeg d i := by
        intro o' f' ho' i hne
        have hoo' : o' = o := by rw [hoo] at ho'; injection ho' with h; exact h.symm
        subst hoo'
        have hi := hout_all i (List.mem_finRange i)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hi
        rcases hi with rfl | hpos
        · exact absurd rfl hne
        · exact hpos
      exact hnot ⟨htop, ⟨o, fo, hoo⟩, pruned_no_bot_of_ja_outdeg htop ⟨o, fo, hoo⟩ hd_ja hd_outdeg, hd_ja, hd_outdeg⟩
    · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hdead_f
      have hreach_false : reachMask d idead.val = false := by
        cases hrm : reachMask d idead.val with
        | false => rfl
        | true =>
            exfalso
            rcases (reachMask_spec d).2.2 idead.val idead.isLt hrm with ⟨f', ho'⟩ | ⟨u, hu, _, huse⟩
            · rw [hoo] at ho'; injection ho' with heq
              exact hdead_f.1 heq.symm
            · have hpos : 1 ≤ outdeg d idead := by
                have hterm : 1 ≤ refUsesGate idead.val (d.lhs ⟨u, hu⟩) + refUsesGate idead.val (d.rhs ⟨u, hu⟩) := by
                  rcases huse with ⟨_, _, hl⟩ | ⟨_, _, hr⟩
                  · rw [hl]; simp [refUsesGate]
                  · rw [hr]; simp [refUsesGate]
                unfold outdeg
                exact Nat.le_trans hterm
                  (single_le_sumNat (fun j : Fin d.size => refUsesGate idead.val (d.lhs j) + refUsesGate idead.val (d.rhs j))
                    (List.finRange d.size) (List.mem_finRange ⟨u, hu⟩))
              exact hdead_f.2 hpos
      obtain ⟨d2, _, hlt2, hd2_lp, hd2_ev, hd2_pr⟩ := compact_pruned_of_ja x0 hx0 d htop hd_ja
      exact ⟨d2, hlt2 ⟨idead.val, idead.isLt, hreach_false⟩, hd2_lp,
        fun x => by rw [hd2_ev x]; exact Mk.le_refl _, hd2_pr⟩
  · -- At least one join fails `join_atoms`; Pass 1 strictly drops a gate!
    simp only [goodJoin, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hbad_f
    have hbad_prop : ¬ (Mk.isCarrierAtom (evalDagRef x0 d (Nat.le_of_lt ibad.isLt) (d.lhs ibad)) ∧
        Mk.isCarrierAtom (evalDagRef x0 d (Nat.le_of_lt ibad.isLt) (d.rhs ibad)) ∧
        evalDagRef x0 d (Nat.le_of_lt ibad.isLt) (d.lhs ibad) ≠
        evalDagRef x0 d (Nat.le_of_lt ibad.isLt) (d.rhs ibad)) := by
      intro ⟨ha1, ha2, hne⟩
      rcases hbad_f.2 with (h1 | h2) | h3
      · rw [(Mk.isCarrierAtom_iff_bool _).mp ha1] at h1; cases h1
      · rw [(Mk.isCarrierAtom_iff_bool _).mp ha2] at h2; cases h2
      · exact h3 hne
    obtain ⟨_, hwf1, hlp1, hfwf1, hev01, hle1, hja1⟩ := bypassJoinsLoop_spec x0 d d.size (Nat.le_refl _)
    have hlt1 : (bypassJoinsLoop x0 d d.size (Nat.le_refl _)).1.length < d.size :=
      bypassJoinsLoop_len_lt_of_bad_join x0 d d.size (Nat.le_refl _) ⟨ibad.val, ibad.isLt, hbad_f.1, hbad_prop⟩
    let res1 := bypassJoinsLoop x0 d d.size (Nat.le_refl _)
    let out1 := substDagRef res1.2 d.out
    have hout1_wf : out1.wf res1.1.length := substDagRef_wf res1.2 hfwf1 d.out
    let d1 : Dag N := compileDag res1.1 hwf1 out1 hout1_wf
    have hd1_top : evalDag x0 d1 = .top := by
      rw [eval_compileDag, evalWRef_subst]
      cases ho : d.out with
      | inp _ _ => rw [← htop]; unfold evalDag; rw [ho]; rfl
      | gate j _ => dsimp only [res1]; rw [hev01 j.val j.isLt, ← htop]; unfold evalDag; rw [ho]; rfl
    have hd1_le : ∀ x : Fin N → Mk k, Mk.le (evalDag x d1) (evalDag x d) := by
      intro x; rw [eval_compileDag, evalWRef_subst]
      cases ho : d.out with
      | inp _ _ => unfold evalDag; rw [ho]; exact Mk.le_refl _
      | gate j f => unfold evalDag; rw [ho]; exact Mk.le_invPBool f (hle1 x j.val j.isLt)
    have hd1_lp : d.IsLeafP → d1.IsLeafP := fun hdl => by
      obtain ⟨hl1, hf1⟩ := hlp1 hdl
      exact compileDag_isLeafP res1.1 hwf1 hl1 out1 hout1_wf (substDagRef_lp res1.2 hf1 d.out hdl.2)
    have hd1_ja : ∀ i : Fin d1.size, d1.isJoin i = true →
        let u := evalDagRef x0 d1 (Nat.le_of_lt i.isLt) (d1.lhs i)
        let v := evalDagRef x0 d1 (Nat.le_of_lt i.isLt) (d1.rhs i)
        Mk.isCarrierAtom u ∧ Mk.isCarrierAtom v ∧ u ≠ v := by
      intro i hji
      have href : ∀ (r : WRef N) (hr : r.wf i.val),
          evalDagRef x0 d1 (Nat.le_of_lt i.isLt) (r.toDagRef hr) = evalWRef x0 res1.1 r := by
        intro r hr; rcases r with ⟨_ | j, f⟩
        · rfl
        · exact congrArg (Mk.invPBool f) (eval_compileDag_gate x0 res1.1 hwf1 out1 hout1_wf j (Nat.lt_trans hr i.isLt))
      have hji' : (res1.1[i.val]'i.isLt).isJoin = true := hji
      change Mk.isCarrierAtom (evalDagRef x0 d1 (Nat.le_of_lt i.isLt) ((res1.1[i.val]'i.isLt).l.toDagRef (hwf1 i.val i.isLt).1)) ∧
             Mk.isCarrierAtom (evalDagRef x0 d1 (Nat.le_of_lt i.isLt) ((res1.1[i.val]'i.isLt).r.toDagRef (hwf1 i.val i.isLt).2)) ∧
             evalDagRef x0 d1 (Nat.le_of_lt i.isLt) ((res1.1[i.val]'i.isLt).l.toDagRef (hwf1 i.val i.isLt).1) ≠
             evalDagRef x0 d1 (Nat.le_of_lt i.isLt) ((res1.1[i.val]'i.isLt).r.toDagRef (hwf1 i.val i.isLt).2)
      rw [href _ (hwf1 i.val i.isLt).1, href _ (hwf1 i.val i.isLt).2]
      exact hja1 i.val i.isLt hji'
    obtain ⟨d2, hlen2, _, hd2_lp, hd2_ev, hd2_pr⟩ := compact_pruned_of_ja x0 hx0 d1 hd1_top hd1_ja
    exact ⟨d2, Nat.lt_of_le_of_lt hlen2 hlt1, fun hdl => hd2_lp (hd1_lp hdl),
      fun x => by rw [hd2_ev]; exact hd1_le x, hd2_pr⟩

/-- Corollary of Lemma I1 for any exact-guard DAG with `p` pinned-`e` wires. -/
theorem prune_exact_guard_pin {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsExactGuardDagPin g p d) :
    ∃ d' : Dag (n + p), d'.size ≤ d.size ∧ (d.IsLeafP → d'.IsLeafP) ∧
      IsPrunedGuardPin g d' := by
  have hx0 : ∀ v : Fin (n + p), Mk.isCarrierAtom (embed (padNeut p g.rep) v) :=
    fun v => embedAtom_isCarrierAtom _
  have htop : evalDag (embed (padNeut p g.rep)) d = .top := by
    rw [hd g.rep, cellOfRepresentative g]; simp
  obtain ⟨d', hsz, hlp, hle, hpr⟩ := lemma_I1_target_pruning (embed (padNeut p g.rep)) hx0 d htop
  refine ⟨d', hsz, hlp, hpr, fun x hnm hnd => ?_⟩
  have hbot : evalDag (embed (padNeut p x)) d = .bot := by
    rw [hd x]; simp only [hnm, hnd, ite_false]
  have h := hle (embed (padNeut p x)); rw [hbot] at h
  exact Mk.le_bot_iff.mp h

/-- Strict-drop corollary of Lemma I1 for any exact-guard DAG with `p` pinned-`e` wires
    that is not already target-pruned. -/
theorem prune_exact_guard_pin_strict_of_not_pruned {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsExactGuardDagPin g p d)
    (hnot : ¬ IsTargetPruned (embed (padNeut p g.rep)) d) :
    ∃ d' : Dag (n + p), d'.size < d.size ∧ (d.IsLeafP → d'.IsLeafP) ∧
      IsPrunedGuardPin g d' := by
  have hx0 : ∀ v : Fin (n + p), Mk.isCarrierAtom (embed (padNeut p g.rep) v) :=
    fun v => embedAtom_isCarrierAtom _
  have htop : evalDag (embed (padNeut p g.rep)) d = .top := by
    rw [hd g.rep, cellOfRepresentative g]; simp
  obtain ⟨d', hsz, hlp, hle, hpr⟩ :=
    lemma_I1_target_pruning_strict_of_not_pruned (embed (padNeut p g.rep)) hx0 d htop hnot
  refine ⟨d', hsz, hlp, hpr, fun x hnm hnd => ?_⟩
  have hbot : evalDag (embed (padNeut p x)) d = .bot := by
    rw [hd x]; simp only [hnm, hnd, ite_false]
  have h := hle (embed (padNeut p x)); rw [hbot] at h
  exact Mk.le_bot_iff.mp h

/-- Constructive (choice-free) double-negation elimination for `IsTargetPruned x0 d`
    whenever `evalDag x0 d = .top` at an atomic target `x0`. -/
theorem isTargetPruned_of_not_not {k N : Nat} {x0 : Fin N → Mk k}
    (hx0 : ∀ v : Fin N, Mk.isCarrierAtom (x0 v))
    {d : Dag N} (htop : evalDag x0 d = .top)
    (hnn : ¬ IsTargetPruned x0 d → False) :
    IsTargetPruned x0 d := by
  have hout : ∃ (o : Fin d.size) (f : Bool), d.out = .gate o f := by
    cases ho : d.out with
    | gate o f => exact ⟨o, f, rfl⟩
    | inp v f =>
        exfalso; have ha : Mk.isCarrierAtom (evalDag x0 d) := by
          unfold evalDag; rw [ho]; exact (Mk.isCarrierAtom_invPBool_iff f _).mpr (hx0 v)
        rw [htop] at ha; cases ha
  have hja : ∀ i : Fin d.size, d.isJoin i = true →
      let u := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i)
      let v := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)
      Mk.isCarrierAtom u ∧ Mk.isCarrierAtom v ∧ u ≠ v := by
    intro i hji
    by_cases h1 : (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i)).isCarrierAtomBool = true
    · by_cases h2 : (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)).isCarrierAtomBool = true
      · by_cases h3 : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) = evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)
        · exfalso; exact hnn (fun hpr => (hpr.join_atoms i hji).2.2 h3)
        · exact ⟨(Mk.isCarrierAtom_iff_bool _).mpr h1, (Mk.isCarrierAtom_iff_bool _).mpr h2, h3⟩
      · exfalso; exact hnn (fun hpr => h2 ((Mk.isCarrierAtom_iff_bool _).mp (hpr.join_atoms i hji).2.1))
    · exfalso; exact hnn (fun hpr => h1 ((Mk.isCarrierAtom_iff_bool _).mp (hpr.join_atoms i hji).1))
  have houtdeg : ∀ (o : Fin d.size) (f : Bool), d.out = .gate o f →
      ∀ i : Fin d.size, i ≠ o → 1 ≤ outdeg d i := by
    intro o f ho i hne
    by_cases hpos : 1 ≤ outdeg d i
    · exact hpos
    · exfalso; exact hnn (fun hpr => hpos (hpr.outdeg_pos o f ho i hne))
  exact ⟨htop, hout, pruned_no_bot_of_ja_outdeg htop hout hja houtdeg, hja, houtdeg⟩

/-! ### 3. Lemma I2: Exact top-gate accounting identity `S(D') = 2J - 1 + A + F_top` -/

def countJoins {N : Nat} (d : Dag N) : Nat :=
  (List.finRange d.size).countP (fun i => d.isJoin i)

def isMttGate {k N : Nat} (x0 : Fin N → Mk k) (d : Dag N) (i : Fin d.size) : Bool :=
  (!d.isJoin i) &&
  decide (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) = .top) &&
  decide (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) = .top)

def isMtaGate {k N : Nat} (x0 : Fin N → Mk k) (d : Dag N) (i : Fin d.size) : Bool :=
  let u := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i)
  let v := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)
  (!d.isJoin i) &&
  ((decide (u = .top) && v.isCarrierAtomBool) || (u.isCarrierAtomBool && decide (v = .top)))

def isMaaGate {k N : Nat} (x0 : Fin N → Mk k) (d : Dag N) (i : Fin d.size) : Bool :=
  let u := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i)
  let v := evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)
  (!d.isJoin i) && u.isCarrierAtomBool && v.isCarrierAtomBool && decide (u = v)

def countMtt {k N : Nat} (x0 : Fin N → Mk k) (d : Dag N) : Nat :=
  (List.finRange d.size).countP (isMttGate x0 d)

def countMta {k N : Nat} (x0 : Fin N → Mk k) (d : Dag N) : Nat :=
  (List.finRange d.size).countP (isMtaGate x0 d)

def countMaa {k N : Nat} (x0 : Fin N → Mk k) (d : Dag N) : Nat :=
  (List.finRange d.size).countP (isMaaGate x0 d)

def excessTopFanout {k N : Nat} (x0 : Fin N → Mk k) (d : Dag N) (o : Fin d.size) : Nat :=
  outdeg d o +
  sumNat (fun i : Fin d.size =>
    if i ≠ o ∧ evalDagGate x0 d i.val i.isLt = .top then outdeg d i - 1 else 0)
    (List.finRange d.size)

/-- In a target-pruned DAG, every gate `i` falls into exactly one of `{Join, M_tt, M_ta, M_aa}`. -/
theorem pruned_gate_cases {k N : Nat} {x0 : Fin N → Mk k} {d : Dag N}
    (hpr : IsTargetPruned x0 d) (i : Fin d.size) :
    (d.isJoin i = true ∧ evalDagGate x0 d i.val i.isLt = .top) ∨
    (isMttGate x0 d i = true ∧ evalDagGate x0 d i.val i.isLt = .top) ∨
    (isMtaGate x0 d i = true ∧ Mk.isCarrierAtom (evalDagGate x0 d i.val i.isLt)) ∨
    (isMaaGate x0 d i = true ∧ Mk.isCarrierAtom (evalDagGate x0 d i.val i.isLt)) := by
  have hnb := hpr.no_bot i
  rw [evalDagGate_eq x0 d i] at hnb ⊢
  cases hj : d.isJoin i with
  | true =>
      left; simp only [ite_true]
      have ⟨hu, hv, hne⟩ := hpr.join_atoms i hj
      exact ⟨trivial, Mk.join_ne_atoms _ _ hu hv hne⟩
  | false =>
      right; simp only [hj, Bool.false_eq_true, ite_false] at hnb ⊢
      have hsub : ∀ (u v : Mk k),
          evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) = u →
          evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) = v →
          Mk.meet u v ≠ .bot →
          (isMttGate x0 d i = true ∧ Mk.meet u v = .top) ∨
          (isMtaGate x0 d i = true ∧ Mk.isCarrierAtom (Mk.meet u v)) ∨
          (isMaaGate x0 d i = true ∧ Mk.isCarrierAtom (Mk.meet u v)) := by
        intro u v hu hv hnb'
        cases u with
        | bot => rw [Mk.meet_bot_left] at hnb'; exact absurd rfl hnb'
        | top =>
            rw [Mk.meet_top_left] at hnb' ⊢
            cases v with
            | bot => exact absurd rfl hnb'
            | top => left; exact ⟨by simp [isMttGate, hj, hu, hv], rfl⟩
            | neut => right; left; exact ⟨by simp [isMtaGate, hj, hu, hv, Mk.isCarrierAtomBool], trivial⟩
            | atom _ _ => right; left; exact ⟨by simp [isMtaGate, hj, hu, hv, Mk.isCarrierAtomBool], trivial⟩
        | neut =>
            cases v with
            | bot => rw [Mk.meet_bot_right] at hnb'; exact absurd rfl hnb'
            | top => rw [Mk.meet_top_right]; right; left; exact ⟨by simp [isMtaGate, hj, hu, hv, Mk.isCarrierAtomBool], trivial⟩
            | neut => rw [Mk.meet_self]; right; right; exact ⟨by simp [isMaaGate, hj, hu, hv, Mk.isCarrierAtomBool], trivial⟩
            | atom _ _ => rw [Mk.meet_ne_atoms .neut (.atom _ _) trivial trivial (fun h => by cases h)] at hnb'; exact absurd rfl hnb'
        | atom o1 s1 =>
            cases v with
            | bot => rw [Mk.meet_bot_right] at hnb'; exact absurd rfl hnb'
            | top => rw [Mk.meet_top_right]; right; left; exact ⟨by simp [isMtaGate, hj, hu, hv, Mk.isCarrierAtomBool], trivial⟩
            | neut => rw [Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h)] at hnb'; exact absurd rfl hnb'
            | atom o2 s2 =>
                by_cases he : Mk.atom o1 s1 = .atom o2 s2
                · rw [he, Mk.meet_self]; right; right; exact ⟨by simp [isMaaGate, hj, hu, hv, Mk.isCarrierAtomBool, he], trivial⟩
                · rw [Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial he] at hnb'; exact absurd rfl hnb'
      exact hsub _ _ rfl rfl hnb

theorem pruned_joins_pos {k N : Nat} {x0 : Fin N → Mk k}
    (hx0 : ∀ v, Mk.isCarrierAtom (x0 v)) {d : Dag N} (hpr : IsTargetPruned x0 d) :
    1 ≤ countJoins d := by
  by_cases hz : countJoins d = 0
  · exfalso
    have hnj : ∀ i : Fin d.size, d.isJoin i = false :=
      fun i => (countP_eq_zero_iff _ _).mp hz i (List.mem_finRange i)
    have hat : ∀ (m : Nat) (hm : m < d.size), Mk.isCarrierAtom (evalDagGate x0 d m hm) := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ih =>
          intro hm
          have href : ∀ (r : DagRef N m), Mk.isCarrierAtom (evalDagRef x0 d (Nat.le_of_lt hm) r) := by
            intro r; cases r with
            | inp v f => exact (Mk.isCarrierAtom_invPBool_iff f _).mpr (hx0 v)
            | gate j f => exact (Mk.isCarrierAtom_invPBool_iff f _).mpr (ih j.val j.isLt (Nat.lt_trans j.isLt hm))
          have hu := href (d.lhs ⟨m, hm⟩); have hv := href (d.rhs ⟨m, hm⟩)
          have hnb := hpr.no_bot ⟨m, hm⟩
          rw [evalDagGate_eq x0 d ⟨m, hm⟩, hnj ⟨m, hm⟩] at hnb ⊢
          simp only [Bool.false_eq_true, ite_false] at hnb ⊢
          by_cases he : evalDagRef x0 d (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩) =
                        evalDagRef x0 d (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩)
          · rw [he, Mk.meet_self]; exact hv
          · rw [Mk.meet_ne_atoms _ _ hu hv he] at hnb; exact absurd rfl hnb
    obtain ⟨o, f, ho⟩ := hpr.out_gate
    have hta : Mk.isCarrierAtom (evalDag x0 d) := by
      unfold evalDag; rw [ho]; exact (Mk.isCarrierAtom_invPBool_iff f _).mpr (hat o.val o.isLt)
    rw [hpr.eval_top] at hta; cases hta
  · omega

/-- **Lemma I2 (Exact Top-Gate Accounting Identity)**:
    `d.size = 2 * countJoins d - 1 + countMaa x0 d + excessTopFanout x0 d o`. -/
theorem lemma_I2_top_gate_accounting {k N : Nat} {x0 : Fin N → Mk k}
    (hx0 : ∀ v, Mk.isCarrierAtom (x0 v)) {d : Dag N} (hpr : IsTargetPruned x0 d)
    {o : Fin d.size} {fo : Bool} (ho : d.out = .gate o fo) :
    2 * countMtt x0 d + countMta x0 d + 1 =
      countJoins d + countMtt x0 d + excessTopFanout x0 d o ∧
    d.size = 2 * countJoins d - 1 + countMaa x0 d + excessTopFanout x0 d o := by
  have htop_o : evalDagGate x0 d o.val o.isLt = .top := by
    have ht := hpr.eval_top; unfold evalDag at ht; rw [ho] at ht
    exact (Mk.invPBool_eq_top_iff fo _).mp ht
  have hslot_ref : ∀ {m : Nat} (hm : m ≤ d.size) (r : DagRef N m),
      sumNat (fun i : Fin d.size =>
        if evalDagGate x0 d i.val i.isLt = .top then refUsesGate i.val r else 0) (List.finRange d.size) =
      if evalDagRef x0 d hm r = .top then 1 else 0 := by
    intro m hm r; cases r with
    | inp v f =>
        have hnt : Mk.invPBool f (x0 v) ≠ .top := by
          have ha := (Mk.isCarrierAtom_invPBool_iff f _).mpr (hx0 v)
          intro h; rw [h] at ha; cases ha
        simp only [refUsesGate, evalDagRef, hnt, ite_false]
        exact (sumNat_eq_zero_iff _ _).mpr (fun _ _ => by split <;> rfl)
    | gate j f =>
        let j' : Fin d.size := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
        have hcongr : sumNat (fun i : Fin d.size =>
            if evalDagGate x0 d i.val i.isLt = .top then refUsesGate i.val (.gate j f : DagRef N m) else 0) (List.finRange d.size) =
            sumNat (fun i : Fin d.size =>
              if i = j' then (if evalDagGate x0 d j'.val j'.isLt = .top then 1 else 0) else 0) (List.finRange d.size) := by
          apply sumNat_congr; intro i _
          simp only [refUsesGate]
          by_cases hij : i = j'
          · subst hij; simp [j']
          · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
            simp [hij, hne]
        rw [hcongr, sumNat_ite_eq j' _ (List.finRange d.size) (List.nodup_finRange _)]
        simp [List.mem_finRange, evalDagRef, Mk.invPBool_eq_top_iff, j']
  -- Double-count outgoing edges from target-⊤ gates.
  have hsum_out :
      sumNat (fun i : Fin d.size => if evalDagGate x0 d i.val i.isLt = .top then outdeg d i else 0) (List.finRange d.size) =
      2 * countMtt x0 d + countMta x0 d := by
    have h1 : sumNat (fun i : Fin d.size => if evalDagGate x0 d i.val i.isLt = .top then outdeg d i else 0) (List.finRange d.size) =
        sumNat (fun i : Fin d.size => sumNat (fun j : Fin d.size =>
          (if evalDagGate x0 d i.val i.isLt = .top then refUsesGate i.val (d.lhs j) else 0) +
          (if evalDagGate x0 d i.val i.isLt = .top then refUsesGate i.val (d.rhs j) else 0)) (List.finRange d.size)) (List.finRange d.size) := by
      apply sumNat_congr; intro i _
      by_cases ht : evalDagGate x0 d i.val i.isLt = .top
      · simp only [ht, ite_true, outdeg]
      · simp only [ht, ite_false]; exact ((sumNat_eq_zero_iff _ _).mpr (fun _ _ => rfl)).symm
    rw [h1, sumNat_swap]
    have h2 : sumNat (fun j : Fin d.size => sumNat (fun i : Fin d.size =>
        (if evalDagGate x0 d i.val i.isLt = .top then refUsesGate i.val (d.lhs j) else 0) +
        (if evalDagGate x0 d i.val i.isLt = .top then refUsesGate i.val (d.rhs j) else 0)) (List.finRange d.size)) (List.finRange d.size) =
      sumNat (fun j : Fin d.size =>
        (if evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j) = .top then 1 else 0) +
        (if evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j) = .top then 1 else 0)) (List.finRange d.size) := by
      apply sumNat_congr; intro j _
      rw [sumNat_add, hslot_ref, hslot_ref]
    rw [h2]
    have h3 : sumNat (fun j : Fin d.size =>
        (if evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j) = .top then 1 else 0) +
        (if evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j) = .top then 1 else 0)) (List.finRange d.size) =
      sumNat (fun j : Fin d.size =>
        2 * (if isMttGate x0 d j then 1 else 0) + (if isMtaGate x0 d j then 1 else 0)) (List.finRange d.size) := by
      apply sumNat_congr; intro j _
      rcases pruned_gate_cases hpr j with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
      · have ⟨hu, hv, _⟩ := hpr.join_atoms j hj
        have hut : evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j) ≠ .top := by intro h; rw [h] at hu; cases hu
        have hvt : evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j) ≠ .top := by intro h; rw [h] at hv; cases hv
        simp [isMttGate, isMtaGate, hj, hut, hvt]
      · simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmtt
        have ⟨⟨hj, hu⟩, hv⟩ := hmtt
        simp [isMttGate, isMtaGate, hj, hu, hv, Mk.isCarrierAtomBool]
      · simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
        rcases hmta with ⟨hj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · have hvt : evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j) ≠ .top := by
            have := (Mk.isCarrierAtom_iff_bool _).mpr hv; intro h; rw [h] at this; cases this
          simp [isMttGate, isMtaGate, hj, hu, hv, hvt]
        · have hut : evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j) ≠ .top := by
            have := (Mk.isCarrierAtom_iff_bool _).mpr hu; intro h; rw [h] at this; cases this
          simp [isMttGate, isMtaGate, hj, hu, hv, hut]
      · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
        have ⟨⟨⟨hj, hu⟩, hv⟩, _⟩ := hmaa
        have hut : evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.lhs j) ≠ .top := by
          have := (Mk.isCarrierAtom_iff_bool _).mpr hu; intro h; rw [h] at this; cases this
        have hvt : evalDagRef x0 d (Nat.le_of_lt j.isLt) (d.rhs j) ≠ .top := by
          have := (Mk.isCarrierAtom_iff_bool _).mpr hv; intro h; rw [h] at this; cases this
        simp [isMttGate, isMtaGate, hj, hut, hvt]
    rw [h3, sumNat_add, sumNat_mul_left, ← countP_eq_sumNat, ← countP_eq_sumNat]; rfl
  -- Express LHS in terms of `countTop` and `excessTopFanout`.
  let countTop := (List.finRange d.size).countP (fun i => decide (evalDagGate x0 d i.val i.isLt = .top))
  have hsum_excess :
      sumNat (fun i : Fin d.size => if evalDagGate x0 d i.val i.isLt = .top then outdeg d i else 0) (List.finRange d.size) + 1 =
      countTop + excessTopFanout x0 d o := by
    unfold excessTopFanout
    have hsplit : sumNat (fun i : Fin d.size => if evalDagGate x0 d i.val i.isLt = .top then outdeg d i else 0) (List.finRange d.size) =
        outdeg d o +
        sumNat (fun i : Fin d.size =>
          (if i ≠ o ∧ evalDagGate x0 d i.val i.isLt = .top then 1 else 0) +
          (if i ≠ o ∧ evalDagGate x0 d i.val i.isLt = .top then outdeg d i - 1 else 0)) (List.finRange d.size) := by
      have ho_eq : outdeg d o = sumNat (fun i : Fin d.size => if i = o then outdeg d i else 0) (List.finRange d.size) :=
        (sumNat_ite_pair_eq o (outdeg d) (List.finRange d.size) (List.nodup_finRange _) (List.mem_finRange o)).symm
      rw [ho_eq, ← sumNat_add]
      apply sumNat_congr; intro i _
      by_cases hio : i = o
      · subst hio; simp [htop_o]
      · by_cases ht : evalDagGate x0 d i.val i.isLt = .top
        · have hpos := hpr.outdeg_pos o fo ho i hio
          simp only [ht, hio, ne_eq, not_false_eq_true, and_self, ite_true, ite_false]; omega
        · simp [hio, ht]
    have hct : countTop =
        1 + sumNat (fun i : Fin d.size => if i ≠ o ∧ evalDagGate x0 d i.val i.isLt = .top then 1 else 0) (List.finRange d.size) := by
      simp only [countTop, countP_eq_sumNat]
      have ho1 : 1 = sumNat (fun i : Fin d.size => if i = o then 1 else 0) (List.finRange d.size) := by
        rw [sumNat_ite_eq o 1 _ (List.nodup_finRange _)]; simp only [List.mem_finRange o, ite_true]
      conv => rhs; lhs; rw [ho1]
      rw [← sumNat_add]
      apply sumNat_congr; intro i _
      by_cases hio : i = o
      · subst hio; rw [htop_o]; simp
      · by_cases ht : evalDagGate x0 d i.val i.isLt = .top <;> simp [hio, ht]
    rw [hsplit, sumNat_add, hct]; omega
  -- Count identities: `countTop = J + M_tt` and `d.size = J + M_tt + M_ta + A`.
  have htop_eq : countTop = countJoins d + countMtt x0 d := by
    simp only [countTop, countJoins, countMtt, countP_eq_sumNat, ← sumNat_add]
    apply sumNat_congr; intro i _
    rcases pruned_gate_cases hpr i with ⟨hj, ht⟩ | ⟨hmtt, ht⟩ | ⟨hmta, ha⟩ | ⟨hmaa, ha⟩
    · simp [hj, ht, isMttGate]
    · have hj : d.isJoin i = false := by simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true'] at hmtt; exact hmtt.1.1
      simp [hj, ht, hmtt]
    · have hnt : evalDagGate x0 d i.val i.isLt ≠ .top := by intro h; rw [h] at ha; cases ha
      have hj : d.isJoin i = false := by simp only [isMtaGate, Bool.and_eq_true, Bool.not_eq_true'] at hmta; exact hmta.1
      have hnmtt : isMttGate x0 d i = false := by
        simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff] at hmta
        rcases hmta.2 with ⟨_, hv⟩ | ⟨hu, _⟩
        · have hvt : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) ≠ .top := by
            have := (Mk.isCarrierAtom_iff_bool _).mpr hv; intro h; rw [h] at this; cases this
          simp [isMttGate, hvt]
        · have hut : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) ≠ .top := by
            have := (Mk.isCarrierAtom_iff_bool _).mpr hu; intro h; rw [h] at this; cases this
          simp [isMttGate, hut]
      simp [hnt, hj, hnmtt]
    · have hnt : evalDagGate x0 d i.val i.isLt ≠ .top := by intro h; rw [h] at ha; cases ha
      have hj : d.isJoin i = false := by simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true'] at hmaa; exact hmaa.1.1.1
      have hnmtt : isMttGate x0 d i = false := by
        simp only [isMaaGate, Bool.and_eq_true] at hmaa
        have hut : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) ≠ .top := by
          have := (Mk.isCarrierAtom_iff_bool _).mpr hmaa.1.1.2; intro h; rw [h] at this; cases this
        simp [isMttGate, hut]
      simp [hnt, hj, hnmtt]
  have hsz_eq : d.size = countJoins d + countMtt x0 d + countMta x0 d + countMaa x0 d := by
    have hlen : d.size = sumNat (fun _ : Fin d.size => 1) (List.finRange d.size) := by
      rw [sumNat_const, List.length_finRange, Nat.one_mul]
    rw [hlen]
    simp only [countJoins, countMtt, countMta, countMaa, countP_eq_sumNat, ← sumNat_add]
    apply sumNat_congr; intro i _
    rcases pruned_gate_cases hpr i with ⟨hj, _⟩ | ⟨hmtt, _⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
    · simp [hj, isMttGate, isMtaGate, isMaaGate]
    · simp only [isMttGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmtt
      have ⟨⟨hj, hu⟩, hv⟩ := hmtt
      simp [hj, isMttGate, isMtaGate, isMaaGate, hu, hv, Mk.isCarrierAtomBool]
    · simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmta
      rcases hmta with ⟨hj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · have hvt : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) ≠ .top := by
          have := (Mk.isCarrierAtom_iff_bool _).mpr hv; intro h; rw [h] at this; cases this
        have htop_na : Mk.isCarrierAtomBool (Mk.top : Mk k) = false := rfl
        simp [hj, isMttGate, isMtaGate, isMaaGate, hu, hv, hvt, htop_na]
      · have hut : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) ≠ .top := by
          have := (Mk.isCarrierAtom_iff_bool _).mpr hu; intro h; rw [h] at this; cases this
        have htop_na : Mk.isCarrierAtomBool (Mk.top : Mk k) = false := rfl
        simp [hj, isMttGate, isMtaGate, isMaaGate, hu, hv, hut, htop_na]
    · simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hmaa
      have ⟨⟨⟨hj, hu⟩, hv⟩, heq⟩ := hmaa
      have hut : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) ≠ .top := by
        have := (Mk.isCarrierAtom_iff_bool _).mpr hu; intro h; rw [h] at this; cases this
      have hvt : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) ≠ .top := by
        have := (Mk.isCarrierAtom_iff_bool _).mpr hv; intro h; rw [h] at this; cases this
      simp [hj, isMttGate, isMtaGate, isMaaGate, hv, heq, hvt]
  have hjpos := pruned_joins_pos hx0 hpr
  exact ⟨by omega, by omega⟩

theorem lemma_I2_excess_zero_iff {k N : Nat} {x0 : Fin N → Mk k} {d : Dag N}
    (hpr : IsTargetPruned x0 d) {o : Fin d.size} {fo : Bool} (ho : d.out = .gate o fo) :
    excessTopFanout x0 d o = 0 ↔
      outdeg d o = 0 ∧ ∀ i : Fin d.size, i ≠ o → evalDagGate x0 d i.val i.isLt = .top → outdeg d i = 1 := by
  unfold excessTopFanout
  rw [Nat.add_eq_zero_iff, sumNat_eq_zero_iff]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨h1, fun i hio ht => ?_⟩
    have hz := h2 i (List.mem_finRange i)
    simp only [hio, ht, ne_eq, not_false_eq_true, and_self, ite_true] at hz
    have hpos := hpr.outdeg_pos o fo ho i hio
    omega
  · intro ⟨h1, h2⟩
    refine ⟨h1, fun i _ => ?_⟩
    by_cases h : i ≠ o ∧ evalDagGate x0 d i.val i.isLt = .top
    · simp [h, h2 i h.1 h.2]
    · simp [h]

/-! ### 4. Decompositions of surviving joins and `M_aa` gates + neutral exclusion -/

def isDIntPair {k : Nat} (i : Nat) : Mk k → Mk k → Bool
  | .atom o1 s1, .atom o2 s2 => decide (o1.val = i ∧ o2.val = i ∧ s1 ≠ s2)
  | _, _ => false

def isEBPair {k : Nat} : Mk k → Mk k → Bool
  | .neut, .atom _ _ => true
  | .atom _ _, .neut => true
  | _, _ => false

def dIntDag {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) (r : Fin g.blocks) : Nat :=
  let x0 := embed (padNeut p g.rep)
  (List.finRange d.size).countP (fun i =>
    d.isJoin i && isDIntPair r.val
      (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
      (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)))

def eBDag {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) : Nat :=
  let x0 := embed (padNeut p g.rep)
  (List.finRange d.size).countP (fun i =>
    d.isJoin i && isEBPair
      (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
      (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)))

def crossDag {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (r1 r2 : Fin g.blocks) (flip : Bool) : Nat :=
  let x0 := embed (padNeut p g.rep)
  (List.finRange d.size).countP (fun i =>
    d.isJoin i && isDCrossPair r1.val r2.val flip
      (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
      (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)))

def totalCrossJoins {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) : Nat :=
  sumNat (fun q : Fin g.blocks × Fin g.blocks =>
    crossDag g d q.1 q.2 false + crossDag g d q.1 q.2 true)
    (allPairs (List.finRange g.blocks))

def aClsPosDag {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) (r : Fin g.blocks) : Nat :=
  let x0 := embed (padNeut p g.rep)
  (List.finRange d.size).countP (fun i =>
    isMaaGate x0 d i && decide (evalDagGate x0 d i.val i.isLt = .atom (g.blockOrbit r) false))

def aClsNegDag {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) (r : Fin g.blocks) : Nat :=
  let x0 := embed (padNeut p g.rep)
  (List.finRange d.size).countP (fun i =>
    isMaaGate x0 d i && decide (evalDagGate x0 d i.val i.isLt = .atom (g.blockOrbit r) true))

def aClsDag {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) (r : Fin g.blocks) : Nat :=
  aClsPosDag g d r + aClsNegDag g d r

def aBDag {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) : Nat :=
  let x0 := embed (padNeut p g.rep)
  (List.finRange d.size).countP (fun i =>
    isMaaGate x0 d i && decide (evalDagGate x0 d i.val i.isLt = .neut))

theorem pruned_J_decomp {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hpr : IsTargetPruned (embed (padNeut p g.rep)) d) :
    countJoins d =
      sumNat (dIntDag g d) (List.finRange g.blocks) + eBDag g d + totalCrossJoins g d := by
  let x0 := embed (padNeut p g.rep)
  have hfin1 : ∀ (c : Fin g.blocks),
      sumNat (fun r : Fin g.blocks => if r.val = c.val then 1 else 0) (List.finRange g.blocks) = 1 := by
    intro c
    rw [sumNat_congr _ (fun r : Fin g.blocks => if r = c then 1 else 0) _ (fun r _ => by
      by_cases h : r = c
      · subst h; simp
      · have hv : r.val ≠ c.val := fun he => h (Fin.ext he)
        simp [h, hv])]
    rw [sumNat_ite_eq c 1 _ (List.nodup_finRange _)]; simp only [List.mem_finRange c, ite_true]
  have hpair1 : ∀ (a b : Fin g.blocks), a.val < b.val →
      sumNat (fun q : Fin g.blocks × Fin g.blocks =>
        if (a.val = q.1.val ∧ b.val = q.2.val) ∨ (a.val = q.2.val ∧ b.val = q.1.val) then 1 else 0)
        (allPairs (List.finRange g.blocks)) = 1 := by
    intro a b hab
    have hnd := allPairs_nodup_of_pairwise (List.finRange g.blocks) (finRange_pairwise g.blocks)
    have hmem := mem_allPairs_of_lt (List.finRange g.blocks) (finRange_pairwise g.blocks)
      (List.mem_finRange a) (List.mem_finRange b) hab
    rw [sumNat_congr _ (fun q => if q = (a, b) then 1 else 0) _ (fun q hq => by
      have hqlt := allPairs_lt_of_pairwise (List.finRange g.blocks) (finRange_pairwise g.blocks) hq
      by_cases he : q = (a, b)
      · subst he; simp
      · have hne : ¬ ((a.val = q.1.val ∧ b.val = q.2.val) ∨ (a.val = q.2.val ∧ b.val = q.1.val)) := by
          intro hor; apply he
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
          · omega
        simp [he, hne])]
    rw [sumNat_ite_eq (a, b) 1 _ hnd]; simp only [hmem, ite_true]
  -- Swap all three sums to per-gate sums.
  have h1 : sumNat (dIntDag g d) (List.finRange g.blocks) =
      sumNat (fun i : Fin d.size => sumNat (fun r : Fin g.blocks =>
        if d.isJoin i && isDIntPair r.val (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
                                          (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i))
        then 1 else 0) (List.finRange g.blocks)) (List.finRange d.size) := by
    rw [sumNat_swap]; apply sumNat_congr; intro r _; exact countP_eq_sumNat _ _
  have h2 : totalCrossJoins g d =
      sumNat (fun i : Fin d.size => sumNat (fun q : Fin g.blocks × Fin g.blocks =>
        (if d.isJoin i && isDCrossPair q.1.val q.2.val false
              (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
              (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) then 1 else 0) +
        (if d.isJoin i && isDCrossPair q.1.val q.2.val true
              (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
              (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) then 1 else 0))
        (allPairs (List.finRange g.blocks))) (List.finRange d.size) := by
    rw [sumNat_swap]; apply sumNat_congr; intro q _
    unfold crossDag; rw [countP_eq_sumNat, countP_eq_sumNat, ← sumNat_add]
  rw [h1, h2]; unfold countJoins eBDag; rw [countP_eq_sumNat, countP_eq_sumNat, ← sumNat_add, ← sumNat_add]
  apply sumNat_congr; intro i _
  cases hji : d.isJoin i with
  | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      rw [sumNat_const, sumNat_const]; omega
  | true =>
      simp only [Bool.true_and, ite_true]
      have ⟨hu, hv, hne⟩ := hpr.join_atoms i hji
      have hru := dag_inRgExt_pin g d (Nat.le_of_lt i.isLt) (d.lhs i)
      have hrv := dag_inRgExt_pin g d (Nat.le_of_lt i.isLt) (d.rhs i)
      generalize evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) = u at hu hne hru ⊢
      generalize evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) = v at hv hne hrv ⊢
      cases u with
      | bot | top => cases hu
      | neut =>
          cases v with
          | bot | top => cases hv
          | neut => exact absurd rfl hne
          | atom _ _ =>
              simp only [isDIntPair, isEBPair, isDCrossPair, Bool.false_eq_true, ite_false, ite_true]
              rw [sumNat_const, sumNat_const]; omega
      | atom o1 s1 =>
          cases v with
          | bot | top => cases hv
          | neut =>
              simp only [isDIntPair, isEBPair, isDCrossPair, Bool.false_eq_true, ite_false, ite_true]
              rw [sumNat_const, sumNat_const]; omega
          | atom o2 s2 =>
              simp only [isEBPair, Bool.false_eq_true, ite_false, Nat.add_zero]
              by_cases ho : o1.val = o2.val
              · have hs : s1 ≠ s2 := fun h => hne (by congr 1; exact Fin.ext ho)
                have hcr : ∀ q ∈ allPairs (List.finRange g.blocks),
                    ((if isDCrossPair q.1.val q.2.val false (.atom o1 s1) (.atom o2 s2) then 1 else 0) +
                     (if isDCrossPair q.1.val q.2.val true (.atom o1 s1) (.atom o2 s2) then 1 else 0)) = 0 := by
                  intro q hq
                  have hlt := allPairs_lt_of_pairwise (List.finRange g.blocks) (finRange_pairwise g.blocks) hq
                  have hne_q : q.1.val ≠ q.2.val := by omega
                  simp [isDCrossPair, show ¬ ((o1.val = q.1.val ∧ o2.val = q.2.val) ∨ (o1.val = q.2.val ∧ o2.val = q.1.val)) by omega]
                rw [(sumNat_eq_zero_iff _ _).mpr hcr, Nat.add_zero]
                rw [sumNat_congr _ (fun r : Fin g.blocks => if r.val = o1.val then 1 else 0) _ (fun r _ => by
                  simp only [isDIntPair, ho, hs, ne_eq, not_false_eq_true, and_true, and_self, decide_eq_true_eq]
                  by_cases h : r.val = o1.val <;> simp [h, eq_comm])]
                exact (hfin1 ⟨o1.val, hru⟩).symm
              · have hdint : ∀ r ∈ List.finRange g.blocks,
                    (if isDIntPair r.val (.atom o1 s1) (.atom o2 s2) then 1 else 0) = 0 := by
                  intro r _; simp [isDIntPair, show ¬ (o1.val = r.val ∧ o2.val = r.val ∧ s1 ≠ s2) by omega]
                rw [(sumNat_eq_zero_iff _ _).mpr hdint, Nat.zero_add]
                have hsum_cr : sumNat (fun q : Fin g.blocks × Fin g.blocks =>
                    (if isDCrossPair q.1.val q.2.val false (.atom o1 s1) (.atom o2 s2) then 1 else 0) +
                    (if isDCrossPair q.1.val q.2.val true (.atom o1 s1) (.atom o2 s2) then 1 else 0))
                    (allPairs (List.finRange g.blocks)) =
                  sumNat (fun q : Fin g.blocks × Fin g.blocks =>
                    if (o1.val = q.1.val ∧ o2.val = q.2.val) ∨ (o1.val = q.2.val ∧ o2.val = q.1.val) then 1 else 0)
                    (allPairs (List.finRange g.blocks)) := by
                  apply sumNat_congr; intro q _
                  simp only [isDCrossPair]
                  by_cases h : (o1.val = q.1.val ∧ o2.val = q.2.val) ∨ (o1.val = q.2.val ∧ o2.val = q.1.val)
                  · cases s1 <;> cases s2 <;> simp [h]
                  · simp [h]
                rw [hsum_cr]
                by_cases hlt : o1.val < o2.val
                · exact (hpair1 ⟨o1.val, hru⟩ ⟨o2.val, hrv⟩ hlt).symm
                · have hgt : o2.val < o1.val := by omega
                  rw [sumNat_congr _ (fun q : Fin g.blocks × Fin g.blocks =>
                      if (o2.val = q.1.val ∧ o1.val = q.2.val) ∨ (o2.val = q.2.val ∧ o1.val = q.1.val) then 1 else 0) _ (fun q _ => by
                      have heq : ((o1.val = q.1.val ∧ o2.val = q.2.val) ∨ (o1.val = q.2.val ∧ o2.val = q.1.val)) ↔
                                 ((o2.val = q.1.val ∧ o1.val = q.2.val) ∨ (o2.val = q.2.val ∧ o1.val = q.1.val)) := by
                        constructor <;> (intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩)
                      by_cases h : (o1.val = q.1.val ∧ o2.val = q.2.val) ∨ (o1.val = q.2.val ∧ o2.val = q.1.val)
                      · simp only [h, heq.mp h, ite_true]
                      · simp only [h, show ¬ ((o2.val = q.1.val ∧ o1.val = q.2.val) ∨ (o2.val = q.2.val ∧ o1.val = q.1.val)) from fun h' => h (heq.mpr h'), ite_false])]
                  exact (hpair1 ⟨o2.val, hrv⟩ ⟨o1.val, hru⟩ hgt).symm

theorem pruned_A_decomp {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) :
    countMaa (embed (padNeut p g.rep)) d =
      sumNat (aClsDag g d) (List.finRange g.blocks) + aBDag g d := by
  let x0 := embed (padNeut p g.rep)
  have hfin1 : ∀ (c : Fin g.blocks),
      sumNat (fun r : Fin g.blocks => if r.val = c.val then 1 else 0) (List.finRange g.blocks) = 1 := by
    intro c
    rw [sumNat_congr _ (fun r : Fin g.blocks => if r = c then 1 else 0) _ (fun r _ => by
      by_cases h : r = c
      · subst h; simp
      · have hv : r.val ≠ c.val := fun he => h (Fin.ext he)
        simp [h, hv])]
    rw [sumNat_ite_eq c 1 _ (List.nodup_finRange _)]; simp only [List.mem_finRange c, ite_true]
  have h1 : sumNat (aClsDag g d) (List.finRange g.blocks) =
      sumNat (fun i : Fin d.size => sumNat (fun r : Fin g.blocks =>
        (if isMaaGate x0 d i && decide (evalDagGate x0 d i.val i.isLt = .atom (g.blockOrbit r) false) then 1 else 0) +
        (if isMaaGate x0 d i && decide (evalDagGate x0 d i.val i.isLt = .atom (g.blockOrbit r) true) then 1 else 0))
        (List.finRange g.blocks)) (List.finRange d.size) := by
    rw [sumNat_swap]; apply sumNat_congr; intro r _
    unfold aClsDag aClsPosDag aClsNegDag; rw [countP_eq_sumNat, countP_eq_sumNat, ← sumNat_add]
  rw [h1]; unfold countMaa aBDag; rw [countP_eq_sumNat, countP_eq_sumNat, ← sumNat_add]
  apply sumNat_congr; intro i _
  cases hm : isMaaGate x0 d i with
  | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      rw [sumNat_const]; omega
  | true =>
      simp only [Bool.true_and, ite_true]
      have hrg := dag_inRgExt_pin g d (Nat.le_refl d.size) (.gate i false)
      simp only [evalDagRef, Mk.invPBool, Bool.false_eq_true, ite_false] at hrg
      have hat : Mk.isCarrierAtom (evalDagGate x0 d i.val i.isLt) := by
        simp only [isMaaGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at hm
        rw [evalDagGate_eq x0 d i, hm.1.1.1]; simp only [Bool.false_eq_true, ite_false]
        rw [hm.2, Mk.meet_self]; exact (Mk.isCarrierAtom_iff_bool _).mpr hm.1.2
      generalize evalDagGate x0 d i.val i.isLt = w at hrg hat ⊢
      cases w with
      | bot | top => cases hat
      | neut =>
          simp only [decide_true, ite_true]
          have hz : sumNat (fun r : Fin g.blocks =>
              (if decide (Mk.neut = .atom (g.blockOrbit r) false) then 1 else 0) +
              (if decide (Mk.neut = .atom (g.blockOrbit r) true) then 1 else 0)) (List.finRange g.blocks) = 0 :=
            (sumNat_eq_zero_iff _ _).mpr (fun _ _ => by simp)
          rw [hz]
      | atom o s =>
          have hnn : Mk.atom o s ≠ .neut := fun h => nomatch h
          simp only [hnn, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero]
          have hcongr : sumNat (fun r : Fin g.blocks =>
              (if decide (Mk.atom o s = .atom (g.blockOrbit r) false) then 1 else 0) +
              (if decide (Mk.atom o s = .atom (g.blockOrbit r) true) then 1 else 0)) (List.finRange g.blocks) =
            sumNat (fun r : Fin g.blocks => if r.val = o.val then 1 else 0) (List.finRange g.blocks) := by
            apply sumNat_congr; intro r _
            by_cases h : r.val = o.val
            · have heq : o = g.blockOrbit r := Fin.ext h.symm
              subst heq; cases s <;> simp [h]
            · have hne : o ≠ g.blockOrbit r := fun he => h (congrArg Fin.val he).symm
              simp [h, hne]
          rw [hcongr]; exact (hfin1 ⟨o.val, hrg⟩).symm

/-- If `eBDag g d = 0` in a target-pruned DAG, then NO gate or gate input evaluates to `.neut` at `x0`. -/
theorem no_neut_wire_of_eB_zero {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hpr : IsTargetPruned (embed (padNeut p g.rep)) d) (heB : eBDag g d = 0) :
    (∀ i : Fin d.size, evalDagGate (embed (padNeut p g.rep)) d i.val i.isLt ≠ .neut) ∧
    (∀ i : Fin d.size,
      evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt i.isLt) (d.lhs i) ≠ .neut ∧
      evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt i.isLt) (d.rhs i) ≠ .neut) := by
  let x0 := embed (padNeut p g.rep)
  have hno_eb : ∀ i : Fin d.size,
      (d.isJoin i && isEBPair (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
                              (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i))) = false :=
    fun i => (countP_eq_zero_iff _ _).mp heB i (List.mem_finRange i)
  obtain ⟨o, fo, hoo⟩ := hpr.out_gate
  have hgate_nn : ∀ i : Fin d.size, evalDagGate x0 d i.val i.isLt ≠ .neut := by
    have hdown : ∀ (rem : Nat) (i : Fin d.size), d.size - i.val ≤ rem →
        evalDagGate x0 d i.val i.isLt ≠ .neut := by
      intro rem; induction rem with
      | zero => intro i h; exfalso; have := i.isLt; omega
      | succ r ih =>
          intro i hrem hneut
          by_cases hio : i = o
          · subst hio
            have ht : Mk.invPBool fo (evalDagGate x0 d i.val i.isLt) = .top := by
              rw [← hpr.eval_top]; unfold evalDag; rw [hoo]; rfl
            rw [hneut, Mk.invPBool_neut] at ht; cases ht
          · have hpos := hpr.outdeg_pos o fo hoo i hio
            have hex : ∃ u : Fin d.size, 1 ≤ refUsesGate i.val (d.lhs u) + refUsesGate i.val (d.rhs u) := by
              rcases all_true_or_false (fun u : Fin d.size => decide (refUsesGate i.val (d.lhs u) + refUsesGate i.val (d.rhs u) = 0)) (List.finRange d.size) with hall | ⟨u, _, hu⟩
              · exfalso; have hz : outdeg d i = 0 := (sumNat_eq_zero_iff _ _).mpr (fun u hu => decide_eq_true_iff.mp (hall u hu)); omega
              · exact ⟨u, by have := decide_eq_false_iff_not.mp hu; omega⟩
            obtain ⟨u, hu⟩ := hex
            have hlt_iu : i.val < u.val ∧
                (evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.lhs u) = .neut ∨
                 evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.rhs u) = .neut) := by
              by_cases hl : 1 ≤ refUsesGate i.val (d.lhs u)
              · cases hlu : d.lhs u with
                | inp _ _ => rw [hlu] at hl; simp [refUsesGate] at hl
                | gate g' f =>
                    rw [hlu] at hl; simp only [refUsesGate] at hl
                    have hgi : g'.val = i.val := by by_cases h : g'.val = i.val; exact h; simp [h] at hl
                    refine ⟨by have := g'.isLt; omega, Or.inl ?_⟩
                    simp only [evalDagRef, hgi, hneut, Mk.invPBool_neut]
              · have hr : 1 ≤ refUsesGate i.val (d.rhs u) := by omega
                cases hru : d.rhs u with
                | inp _ _ => rw [hru] at hr; simp [refUsesGate] at hr
                | gate g' f =>
                    rw [hru] at hr; simp only [refUsesGate] at hr
                    have hgi : g'.val = i.val := by by_cases h : g'.val = i.val; exact h; simp [h] at hr
                    refine ⟨by have := g'.isLt; omega, Or.inr ?_⟩
                    simp only [evalDagRef, hgi, hneut, Mk.invPBool_neut]
            have hunn : evalDagGate x0 d u.val u.isLt ≠ .neut := ih u (by omega)
            cases hju : d.isJoin u with
            | true =>
                have hneb := hno_eb u; rw [hju, Bool.true_and] at hneb
                have ⟨ha1, ha2, hne⟩ := hpr.join_atoms u hju
                rcases hlt_iu.2 with hl | hr
                · rw [hl] at hne hneb
                  cases hv : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.rhs u) with
                  | bot | top => rw [hv] at ha2; cases ha2
                  | neut => exact hne hv.symm
                  | atom _ _ => rw [hv] at hneb; simp [isEBPair] at hneb
                · rw [hr] at hne hneb
                  cases hu' : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.lhs u) with
                  | bot | top => rw [hu'] at ha1; cases ha1
                  | neut => exact hne hu'
                  | atom _ _ => rw [hu'] at hneb; simp [isEBPair] at hneb
            | false =>
                have hnb := hpr.no_bot u
                rw [evalDagGate_eq x0 d u, hju] at hnb hunn
                simp only [Bool.false_eq_true, ite_false] at hnb hunn
                rcases hlt_iu.2 with hl | hr
                · rw [hl] at hnb hunn
                  cases hv : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.rhs u) with
                  | bot => rw [hv, Mk.meet_bot_right] at hnb; exact hnb rfl
                  | top => rw [hv, Mk.meet_top_right] at hunn; exact hunn rfl
                  | neut => rw [hv, Mk.meet_self] at hunn; exact hunn rfl
                  | atom _ _ => rw [hv, Mk.meet_ne_atoms .neut (.atom _ _) trivial trivial (fun h => nomatch h)] at hnb; exact hnb rfl
                · rw [hr] at hnb hunn
                  cases hu' : evalDagRef x0 d (Nat.le_of_lt u.isLt) (d.lhs u) with
                  | bot => rw [hu', Mk.meet_bot_left] at hnb; exact hnb rfl
                  | top => rw [hu', Mk.meet_top_left] at hunn; exact hunn rfl
                  | neut => rw [hu', Mk.meet_self] at hunn; exact hunn rfl
                  | atom _ _ => rw [hu', Mk.meet_ne_atoms (.atom _ _) .neut trivial trivial (fun h => nomatch h)] at hnb; exact hnb rfl
    exact fun i => hdown d.size i (Nat.sub_le _ _)
  refine ⟨hgate_nn, fun i => ?_⟩
  have hcheck : ∀ (isL : Bool),
      (if isL then evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i)
       else evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) ≠ .neut := by
    intro isL hneut
    cases hji : d.isJoin i with
    | true =>
        have hneb := hno_eb i; rw [hji, Bool.true_and] at hneb
        have ⟨ha1, ha2, hne⟩ := hpr.join_atoms i hji
        cases isL with
        | true =>
            simp only [ite_true] at hneut; rw [hneut] at hne hneb
            cases hv : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) with
            | bot | top => rw [hv] at ha2; cases ha2
            | neut => exact hne hv.symm
            | atom _ _ => rw [hv] at hneb; simp [isEBPair] at hneb
        | false =>
            simp only [Bool.false_eq_true, ite_false] at hneut; rw [hneut] at hne hneb
            cases hu' : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) with
            | bot | top => rw [hu'] at ha1; cases ha1
            | neut => exact hne hu'
            | atom _ _ => rw [hu'] at hneb; simp [isEBPair] at hneb
    | false =>
        have hnb := hpr.no_bot i; have hnn := hgate_nn i
        rw [evalDagGate_eq x0 d i, hji] at hnb hnn
        simp only [Bool.false_eq_true, ite_false] at hnb hnn
        cases isL with
        | true =>
            simp only [ite_true] at hneut; rw [hneut] at hnb hnn
            cases hv : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) with
            | bot => rw [hv, Mk.meet_bot_right] at hnb; exact hnb rfl
            | top => rw [hv, Mk.meet_top_right] at hnn; exact hnn rfl
            | neut => rw [hv, Mk.meet_self] at hnn; exact hnn rfl
            | atom _ _ => rw [hv, Mk.meet_ne_atoms .neut (.atom _ _) trivial trivial (fun h => nomatch h)] at hnb; exact hnb rfl
        | false =>
            simp only [Bool.false_eq_true, ite_false] at hneut; rw [hneut] at hnb hnn
            cases hu' : evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) with
            | bot => rw [hu', Mk.meet_bot_left] at hnb; exact hnb rfl
            | top => rw [hu', Mk.meet_top_left] at hnn; exact hnn rfl
            | neut => rw [hu', Mk.meet_self] at hnn; exact hnn rfl
            | atom _ _ => rw [hu', Mk.meet_ne_atoms (.atom _ _) .neut trivial trivial (fun h => nomatch h)] at hnb; exact hnb rfl
  exact ⟨hcheck true, hcheck false⟩

/-! ### 5. Lemma I5: Signed cross-bucket lower bound (`≥ b * (b - 1)`) -/

/-- **Lemma I5 (per bucket)**: Every signed cross bucket `(r1, r2, flip)` (`r1 < r2`) has at
    least one surviving join in a pruned guard DAG. -/
theorem lemma_I5_cross_bucket_ge_one {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) (r1 r2 : Fin g.blocks) (hlt : r1.val < r2.val) (flip : Bool) :
    1 ≤ crossDag g d r1 r2 flip := by
  by_cases hz : crossDag g d r1 r2 flip = 0
  · exfalso
    let x0 := embed (padNeut p g.rep)
    let oi := g.blockOrbit r1
    let oj := g.blockOrbit r2
    have hne_o : oi ≠ oj := fun h => by have := congrArg Fin.val h; dsimp [oi, oj, Cell.blockOrbit] at this; omega
    have hne_r : r1 ≠ r2 := fun h => by have := congrArg Fin.val h; omega
    let x' : Word k n := fun v => mergeAtomMap oi oj flip (g.rep v)
    have hnone : ∀ i : Fin d.size,
        (d.isJoin i && isDCrossPair r1.val r2.val flip
          (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
          (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i))) = false :=
      fun i => (countP_eq_zero_iff _ _).mp hz i (List.mem_finRange i)
    have hpres := dag_hom_preserve d (mergeMkMap oi oj flip)
      (mergeMkMap_invPBool oi oj flip) x0 (embed (padNeut p x'))
      (fun v => by
        simp only [x0, embed, padNeut]
        split
        · exact mergeMkMap_embedAtom oi oj flip _
        · rfl)
      (fun i => by
        have hnc : isDCrossPair oi.val oj.val flip
            (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i))
            (evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i)) = false := by
          cases hji : d.isJoin i with
          | true =>
              have h := hnone i; rw [hji, Bool.true_and] at h; exact h
          | false =>
              rcases pruned_gate_cases hd.pruned i with ⟨hc, _⟩ | ⟨hmtt, _⟩ | ⟨hmta, _⟩ | ⟨hmaa, _⟩
              · rw [hji] at hc; cases hc
              · simp only [isMttGate, Bool.and_eq_true, decide_eq_true_iff] at hmtt
                rw [hmtt.1.2, hmtt.2]; rfl
              · simp only [isMtaGate, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff] at hmta
                rcases hmta.2 with ⟨hu, _⟩ | ⟨_, hv⟩
                · rw [hu]; rfl
                · rw [hv]; cases evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.lhs i) <;> rfl
              · simp only [isMaaGate, Bool.and_eq_true, decide_eq_true_iff] at hmaa
                rw [hmaa.2]
                cases evalDagRef x0 d (Nat.le_of_lt i.isLt) (d.rhs i) with
                | bot | top | neut => rfl
                | atom o _ =>
                    simp only [isDCrossPair, decide_eq_false_iff_not]
                    intro h; rcases h with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩ <;> omega
        have h := mergeMkMap_eq_of_not_cross hne_o flip _ _ hnc
        cases d.isJoin i <;> simp [h])
    have hxi : x' (g.repCoord r1) = some (oj, xor false flip) := by
      simp [x', g.repCoord_val r1, mergeAtomMap, oi, Cell.blockOrbit]
    have hxj : x' (g.repCoord r2) = some (oj, false) := by
      dsimp only [x']; rw [g.repCoord_val r2]; simp only [mergeAtomMap]
      change (if oj = oi then some (oj, false ^^ flip) else some (oj, false)) = some (oj, false)
      simp [hne_o.symm]
    have hnm := not_match_of_orbit_merge g hne_r (g.repCoord_inBlock r1) (g.repCoord_inBlock r2) hxi hxj
    have hnd := not_disjoint_of_supp_some g (x := x') (g.repCoord_inB_false r2) (by rw [hxj]; intro h; cases h)
    have hbot := hd.bot_off x' hnm hnd
    rw [hd.pruned.eval_top, hbot] at hpres; cases hpres
  · omega

/-- **Lemma I5 (total cross joins)**: `b * (b - 1) ≤ totalCrossJoins g d`. -/
theorem lemma_I5_cross_joins_ge {k n p : Nat} (g : Cell k n) (d : Dag (n + p))
    (hd : IsPrunedGuardPin g d) :
    g.blocks * (g.blocks - 1) ≤ totalCrossJoins g d := by
  unfold totalCrossJoins
  have h1 := sumNat_le (fun _ : Fin g.blocks × Fin g.blocks => 2)
    (fun q => crossDag g d q.1 q.2 false + crossDag g d q.1 q.2 true)
    (allPairs (List.finRange g.blocks))
    (fun q hq => by
      have hlt := allPairs_lt_of_pairwise (List.finRange g.blocks) (finRange_pairwise g.blocks) hq
      have hpos := lemma_I5_cross_bucket_ge_one g d hd q.1 q.2 hlt false
      have hneg := lemma_I5_cross_bucket_ge_one g d hd q.1 q.2 hlt true
      omega)
  rw [sumNat_const, allPairs_length, List.length_finRange, choose_two_mul_two] at h1
  exact h1

end OddFlatCircuitComplexity
