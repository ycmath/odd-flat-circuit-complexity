/-
  OddFlatCircuitComplexity.DagCore — Straight-line binary-gate DAG syntax
  `Dag n`, wire references `DagRef n len`, leaf-only-P predicate `Dag.IsLeafP`,
  evaluation `evalDag`, exact guard predicate `IsExactGuardDag`, padded-neutral
  generalization `IsExactGuardDagPin` (supporting Theorem K3 constant-`e`
  invariance without proof duplication), standing boundary-safety and
  monotonicity theorems, and constructive `WGate` / `compileDag` / `pushMeetW`
  builders.

  `DagRef`, `Dag`, `Dag.IsLeafP`, `evalDagGate`, `evalDagRef`, `evalDag`, and
  `IsExactGuardDag` match Release #28 v1.0.0 (DOI: 10.5281/zenodo.25371940)
  verbatim; `WRef`, `WGate`, `compileDag`, and `pushMeetW` are visibility-adjusted
  (publicized) from Release #28 `Secondary.lean`; and `push_blockConj_spec` and
  `pushNeutGuard_spec` are adapted from Release #28 with explicit `IsLeafP`
  preservation and `WRef` bounds.

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatCircuitComplexity.Cells

namespace OddFlatCircuitComplexity

/-! ### 1. Straight-line binary-gate DAG syntax and semantics (Release #28 verbatim) -/

/-- Reference inside a straight-line DAG of length `len` over `n` variables, with optional `P`-flip. -/
inductive DagRef (n len : Nat) where
  | inp  : Fin n → Bool → DagRef n len
  | gate : Fin len → Bool → DagRef n len
  deriving DecidableEq

def DagRef.lift {n l1 l2 : Nat} (h : l1 ≤ l2) : DagRef n l1 → DagRef n l2
  | .inp v f => .inp v f
  | .gate i f => .gate ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩ f

/-- Straight-line binary-gate DAG over `n` inputs with free unary `P` (optionally restricted to inputs). -/
structure Dag (n : Nat) where
  size   : Nat
  isJoin : Fin size → Bool
  lhs    : (i : Fin size) → DagRef n i.val
  rhs    : (i : Fin size) → DagRef n i.val
  out    : DagRef n size

def DagRef.isLeafP {n len : Nat} : DagRef n len → Prop
  | .inp _ _ => True
  | .gate _ f => f = false

namespace Dag
/-- A DAG is `leaf-P` when internal unary `P`-flips on gate wires are disallowed. -/
def IsLeafP {n : Nat} (d : Dag n) : Prop :=
  (∀ i : Fin d.size, (d.lhs i).isLeafP ∧ (d.rhs i).isLeafP) ∧ d.out.isLeafP
end Dag

def evalDagGate {k n : Nat} (x : Fin n → Mk k) (d : Dag n) : (i : Nat) → i < d.size → Mk k
  | i, hi =>
      let evalR {m : Nat} (hm : m ≤ i) : DagRef n m → Mk k
        | .inp v f => Mk.invPBool f (x v)
        | .gate j f => Mk.invPBool f (evalDagGate x d j.val (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le j.isLt hm) (Nat.le_of_lt hi)))
      let u := evalR (Nat.le_refl i) (d.lhs ⟨i, hi⟩)
      let v := evalR (Nat.le_refl i) (d.rhs ⟨i, hi⟩)
      if d.isJoin ⟨i, hi⟩ then Mk.join u v else Mk.meet u v
termination_by i => i

def evalDagRef {k n : Nat} (x : Fin n → Mk k) (d : Dag n) {m : Nat} (hm : m ≤ d.size) : DagRef n m → Mk k
  | .inp v f => Mk.invPBool f (x v)
  | .gate j f => Mk.invPBool f (evalDagGate x d j.val (Nat.lt_of_lt_of_le j.isLt hm))

def evalDag {k n : Nat} (x : Fin n → Mk k) (d : Dag n) : Mk k :=
  evalDagRef x d (Nat.le_refl d.size) d.out

theorem evalDagGate_eq {k n : Nat} (x : Fin n → Mk k) (d : Dag n) (i : Fin d.size) :
    evalDagGate x d i.val i.isLt =
      if d.isJoin i then Mk.join (evalDagRef x d (Nat.le_of_lt i.isLt) (d.lhs i))
                                 (evalDagRef x d (Nat.le_of_lt i.isLt) (d.rhs i))
      else Mk.meet (evalDagRef x d (Nat.le_of_lt i.isLt) (d.lhs i))
                   (evalDagRef x d (Nat.le_of_lt i.isLt) (d.rhs i)) := by
  conv => lhs; unfold evalDagGate
  cases d.lhs i <;> cases d.rhs i <;> rfl

/-- Exact guard specification for a straight-line binary-gate DAG. -/
def IsExactGuardDag {k n : Nat} (g : Cell k n) (d : Dag n) : Prop :=
  ∀ x : Word k n, evalDag (embed x) d =
    if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot

/-- Pad an `n`-coordinate word with `p` extra coordinates pinned to `e` (`none`). -/
def padNeut {k n : Nat} (p : Nat) (x : Word k n) : Word k (n + p) :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else none

/-- Exact guard specification for a DAG over `n + p` wires whose last `p` wires are pinned to `e`. -/
def IsExactGuardDagPin {k n : Nat} (g : Cell k n) (p : Nat) (d : Dag (n + p)) : Prop :=
  ∀ x : Word k n, evalDag (embed (padNeut p x)) d =
    if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot

theorem padNeut_zero_eq {k n : Nat} (x : Word k n) : padNeut 0 x = x := by
  funext i; simp [padNeut]

theorem isExactGuardDagPin_zero_iff {k n : Nat} (g : Cell k n) (d : Dag n) :
    IsExactGuardDagPin g 0 d ↔ IsExactGuardDag g d := by
  constructor
  · intro h x; simpa [padNeut_zero_eq] using h x
  · intro h x; simpa [padNeut_zero_eq] using h x

/-! ### 2. Standing boundary-safety, monotonicity, homomorphism, and rank-lift lemmas -/

theorem dag_hom_preserve {k1 k2 n : Nat} (d : Dag n) (φ : Mk k1 → Mk k2)
    (hP : ∀ f u, φ (Mk.invPBool f u) = Mk.invPBool f (φ u))
    (x : Fin n → Mk k1) (y : Fin n → Mk k2) (hxy : ∀ v, φ (x v) = y v)
    (hg : ∀ i : Fin d.size,
      let u := evalDagRef x d (Nat.le_of_lt i.isLt) (d.lhs i)
      let v := evalDagRef x d (Nat.le_of_lt i.isLt) (d.rhs i)
      (if d.isJoin i then φ (Mk.join u v) = Mk.join (φ u) (φ v)
       else φ (Mk.meet u v) = Mk.meet (φ u) (φ v))) :
    φ (evalDag x d) = evalDag y d := by
  have hind : ∀ (m : Nat) (hm : m < d.size), φ (evalDagGate x d m hm) = evalDagGate y d m hm := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm
        have href : ∀ (r : DagRef n m), φ (evalDagRef x d (Nat.le_of_lt hm) r) = evalDagRef y d (Nat.le_of_lt hm) r := by
          intro r; cases r with
          | inp v f => simp [evalDagRef, hP, hxy]
          | gate j f => simp [evalDagRef, hP, ih j.val j.isLt (Nat.lt_trans j.isLt hm)]
        rw [evalDagGate_eq x d ⟨m, hm⟩, evalDagGate_eq y d ⟨m, hm⟩]
        have hgm := hg ⟨m, hm⟩; dsimp only at hgm
        cases hj : d.isJoin ⟨m, hm⟩ <;> simp only [hj, Bool.false_eq_true, ite_true, ite_false] at hgm ⊢ <;>
          rw [hgm, href, href]
  unfold evalDag; cases d.out with
  | inp v f => simp [evalDagRef, hP, hxy]
  | gate j f => simp [evalDagRef, hP, hind j.val j.isLt]

/-- Standing boundary safety: every constant-free DAG evaluates `⊥^n` to `⊥`. -/
theorem dag_bot_safety {k n : Nat} (d : Dag n) :
    evalDag (fun _ : Fin n => (Mk.bot : Mk k)) d = .bot := by
  have hind : ∀ (m : Nat) (hm : m < d.size),
      evalDagGate (fun _ : Fin n => (Mk.bot : Mk k)) d m hm = .bot := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm
        have href : ∀ (r : DagRef n m),
            evalDagRef (fun _ : Fin n => (Mk.bot : Mk k)) d (Nat.le_of_lt hm) r = .bot := by
          intro r; cases r with
          | inp _ f => exact Mk.invPBool_bot f
          | gate j f => simp [evalDagRef, ih j.val j.isLt (Nat.lt_trans j.isLt hm), Mk.invPBool_bot]
        rw [evalDagGate_eq _ d ⟨m, hm⟩, href, href]
        cases d.isJoin ⟨m, hm⟩ <;> simp [Mk.meet_bot_left, Mk.join_bot_left]
  unfold evalDag; cases d.out with
  | inp _ f => exact Mk.invPBool_bot f
  | gate j f => simp [evalDagRef, hind j.val j.isLt, Mk.invPBool_bot]

/-- Standing neutral safety: every constant-free DAG evaluates `e^n` to `e`. -/
theorem dag_neut_safety {k n : Nat} (d : Dag n) :
    evalDag (fun _ : Fin n => (Mk.neut : Mk k)) d = .neut := by
  have hind : ∀ (m : Nat) (hm : m < d.size),
      evalDagGate (fun _ : Fin n => (Mk.neut : Mk k)) d m hm = .neut := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm
        have href : ∀ (r : DagRef n m),
            evalDagRef (fun _ : Fin n => (Mk.neut : Mk k)) d (Nat.le_of_lt hm) r = .neut := by
          intro r; cases r with
          | inp _ f => exact Mk.invPBool_neut f
          | gate j f => simp [evalDagRef, ih j.val j.isLt (Nat.lt_trans j.isLt hm), Mk.invPBool_neut]
        rw [evalDagGate_eq _ d ⟨m, hm⟩, href, href]
        cases d.isJoin ⟨m, hm⟩ <;> simp [Mk.meet_self, Mk.join_self]
  unfold evalDag; cases d.out with
  | inp _ f => exact Mk.invPBool_neut f
  | gate j f => simp [evalDagRef, hind j.val j.isLt, Mk.invPBool_neut]

/-- Degenerate `b = 0` impossibility: no constant-free DAG sends `e^n` to `⊤`. -/
theorem no_exact_dag_all_neut {k n : Nat} (d : Dag n) :
    evalDag (embed (fun _ : Fin n => (none : RAtom k))) d ≠ .top := by
  have heq : embed (fun _ : Fin n => (none : RAtom k)) = fun _ : Fin n => (Mk.neut : Mk k) := rfl
  rw [heq, dag_neut_safety d]; intro h; cases h

/-- Pointwise monotonicity of `evalDag` with respect to `Mk.le`. -/
theorem dag_eval_monotone {k n : Nat} (d : Dag n) {x y : Fin n → Mk k}
    (hxy : ∀ v, Mk.le (x v) (y v)) :
    Mk.le (evalDag x d) (evalDag y d) := by
  have hind : ∀ (m : Nat) (hm : m < d.size),
      Mk.le (evalDagGate x d m hm) (evalDagGate y d m hm) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm
        have href : ∀ (r : DagRef n m),
            Mk.le (evalDagRef x d (Nat.le_of_lt hm) r) (evalDagRef y d (Nat.le_of_lt hm) r) := by
          intro r; cases r with
          | inp v f => exact Mk.le_invPBool f (hxy v)
          | gate j f => exact Mk.le_invPBool f (ih j.val j.isLt (Nat.lt_trans j.isLt hm))
        rw [evalDagGate_eq x d ⟨m, hm⟩, evalDagGate_eq y d ⟨m, hm⟩]
        cases d.isJoin ⟨m, hm⟩
        · simp only [Bool.false_eq_true, ite_false]; exact Mk.le_meet (href _) (href _)
        · simp only [ite_true]; exact Mk.le_join (href _) (href _)
  unfold evalDag; cases d.out with
  | inp v f => exact Mk.le_invPBool f (hxy v)
  | gate j f => exact Mk.le_invPBool f (hind j.val j.isLt)

/-- Subcarrier confinement at `padNeut p g.rep`: every non-fixed atom has orbit `< g.blocks`. -/
theorem dag_inRgExt_pin {k n p : Nat} (g : Cell k n) (d : Dag (n + p)) :
    ∀ {m : Nat} (hm : m ≤ d.size) (r : DagRef (n + p) m),
      InRgExt g (evalDagRef (embed (padNeut p g.rep)) d hm r) := by
  have hinvP : ∀ (f : Bool) (u : Mk k), InRgExt g u → InRgExt g (Mk.invPBool f u) := by
    intro f u hu; cases u with
    | bot | top | neut => cases f <;> trivial
    | atom _ _ => simpa [Mk.invPBool_atom, InRgExt] using hu
  have hinp : ∀ v : Fin (n + p), InRgExt g (embed (padNeut p g.rep) v) := by
    intro v; simp only [embed, padNeut]; split
    · rename_i hlt; cases hrv : g.rep ⟨v.val, hlt⟩ with
      | none => trivial
      | some ob => exact g.orbit_lt_blocks ⟨v.val, hlt⟩ ob.1 ob.2 hrv
    · trivial
  have hgate : ∀ (m : Nat) (hm : m < d.size),
      InRgExt g (evalDagGate (embed (padNeut p g.rep)) d m hm) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm
        have href : ∀ (r : DagRef (n + p) m),
            InRgExt g (evalDagRef (embed (padNeut p g.rep)) d (Nat.le_of_lt hm) r) := by
          intro r; cases r with
          | inp v f => exact hinvP f _ (hinp v)
          | gate j f => exact hinvP f _ (ih j.val j.isLt (Nat.lt_trans j.isLt hm))
        have hu := href (d.lhs ⟨m, hm⟩); have hv := href (d.rhs ⟨m, hm⟩)
        rw [evalDagGate_eq _ d ⟨m, hm⟩]
        cases d.isJoin ⟨m, hm⟩
        · simp only [Bool.false_eq_true, ite_false]
          cases h : Mk.meet _ _ with
          | bot | top | neut => trivial
          | atom _ _ =>
              rcases Mk.meet_atom_cases _ _ (by rw [h]; trivial) with h1 | h2
              · rw [← h1, h] at hu; exact hu
              · rw [← h2, h] at hv; exact hv
        · simp only [ite_true]
          cases h : Mk.join _ _ with
          | bot | top | neut => trivial
          | atom _ _ =>
              rcases Mk.join_atom_cases _ _ (by rw [h]; trivial) with h1 | h2
              · rw [← h1, h] at hu; exact hu
              · rw [← h2, h] at hv; exact hv
  intro m hm r; cases r with
  | inp v f => exact hinvP f _ (hinp v)
  | gate j f => exact hinvP f _ (hgate j.val (Nat.lt_of_lt_of_le j.isLt hm))

theorem dag_eval_liftMk {k1 k2 n : Nat} (hk : k1 ≤ k2) (d : Dag n) (x : Fin n → Mk k1) :
    liftMk hk (evalDag x d) = evalDag (fun v => liftMk hk (x v)) d :=
  dag_hom_preserve d (liftMk hk) (liftMk_invPBool hk) x (fun v => liftMk hk (x v))
    (fun _ => rfl) (fun i => by cases d.isJoin i <;> simp [liftMk_meet, liftMk_join])

/-- Rank monotonicity: an exact-guard DAG at rank `k` is automatically exact at minimal rank `g.blocks`. -/
theorem isExactGuardDag_toMinRank {k n : Nat} (g : Cell k n) (d : Dag n)
    (hd : IsExactGuardDag g d) : IsExactGuardDag g.toMinRank d := by
  intro x
  have hk := nonfixed_block_count_le g
  have hl := dag_eval_liftMk hk d (embed x)
  have hemb : (fun v => liftMk hk (embed x v)) = embed (liftWord hk x) := by
    funext v; simp [embed, liftWord, liftMk_embedAtom]
  rw [hemb, hd (liftWord hk x)] at hl
  apply liftMk_inj hk
  rw [hl]
  have hcell : cellOfWord (liftWord hk x) = some g ↔ cellOfWord x = some g.toMinRank := by
    rw [word_matches_unique_cell, word_matches_unique_cell, ← liftWord_toMinRank_rep g, sameCell_liftWord_iff]
  have hdisj := g.toMinRank_disjoint_iff x
  by_cases hm : cellOfWord x = some g.toMinRank
  · simp only [hcell.mpr hm, hm, ite_true]; rfl
  · simp only [show ¬ (cellOfWord (liftWord hk x) = some g) from fun h => hm (hcell.mp h), hm, ite_false]
    by_cases hdi : g.toMinRank.disjointSupport x
    · simp only [hdisj.mpr hdi, hdi, ite_true]; rfl
    · simp only [show ¬ g.disjointSupport (liftWord hk x) from fun h => hdi (hdisj.mp h), hdi, ite_false]; rfl

/-! ### 3. Unindexed straight-line DAG builder (publicized from Release #28 `Secondary.lean`) -/

/-- Simple unindexed wire reference for ergonomic straight-line DAG construction. -/
abbrev WRef (n : Nat) := (Fin n ⊕ Nat) × Bool

structure WGate (n : Nat) where
  isJoin : Bool
  l      : WRef n
  r      : WRef n

def WRef.wf {n : Nat} (m : Nat) : WRef n → Prop
  | (.inl _, _) => True
  | (.inr j, _) => j < m

def WRef.lp {n : Nat} : WRef n → Prop
  | (.inl _, _) => True
  | (.inr _, f) => f = false

def WRef.toDagRef {n m : Nat} (r : WRef n) (h : r.wf m) : DagRef n m :=
  match r with
  | (.inl v, f) => .inp v f
  | (.inr j, f) => .gate ⟨j, h⟩ f

def WRef.flip {n : Nat} (r : WRef n) : WRef n := (r.1, !r.2)

def evalWList {k n : Nat} (x : Fin n → Mk k) (gs : List (WGate n)) : Nat → Mk k
  | i =>
      if h : i < gs.length then
        let gt := gs[i]'h
        let ev : WRef n → Mk k
          | (.inl v, f) => Mk.invPBool f (x v)
          | (.inr j, f) => if _hj : j < i then Mk.invPBool f (evalWList x gs j) else .bot
        if gt.isJoin then Mk.join (ev gt.l) (ev gt.r) else Mk.meet (ev gt.l) (ev gt.r)
      else .bot
termination_by i => i

def evalWRef {k n : Nat} (x : Fin n → Mk k) (gs : List (WGate n)) : WRef n → Mk k
  | (.inl v, f) => Mk.invPBool f (x v)
  | (.inr j, f) => Mk.invPBool f (evalWList x gs j)

def wfWList {n : Nat} (gs : List (WGate n)) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).l.wf i ∧ (gs[i]'hi).r.wf i

def lpWList {n : Nat} (gs : List (WGate n)) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).l.lp ∧ (gs[i]'hi).r.lp

def compileDag {n : Nat} (gs : List (WGate n)) (hwf : wfWList gs)
    (out : WRef n) (hout : out.wf gs.length) : Dag n where
  size := gs.length
  isJoin i := (gs[i.val]'i.isLt).isJoin
  lhs i := (gs[i.val]'i.isLt).l.toDagRef (hwf i.val i.isLt).1
  rhs i := (gs[i.val]'i.isLt).r.toDagRef (hwf i.val i.isLt).2
  out := out.toDagRef hout

theorem WRef.wf_mono {n m1 m2 : Nat} {r : WRef n} (h : m1 ≤ m2) (hr : r.wf m1) : r.wf m2 := by
  rcases r with ⟨_ | j, _⟩
  · trivial
  · exact Nat.lt_of_lt_of_le hr h

theorem WRef.flip_wf {n m : Nat} {r : WRef n} (hr : r.wf m) : r.flip.wf m := by
  rcases r with ⟨_ | _, _⟩ <;> exact hr

theorem evalWRef_flip {k n : Nat} (x : Fin n → Mk k) (gs : List (WGate n)) (r : WRef n) :
    evalWRef x gs r.flip = Mk.invP (evalWRef x gs r) := by
  rcases r with ⟨_ | _, f⟩ <;> cases f <;> simp [WRef.flip, evalWRef, Mk.invPBool, Mk.invP_invP]

theorem eval_compileDag_gate {k n : Nat} (x : Fin n → Mk k) (gs : List (WGate n))
    (hwf : wfWList gs) (out : WRef n) (hout : out.wf gs.length)
    (i : Nat) (hi : i < gs.length) :
    evalDagGate x (compileDag gs hwf out hout) i hi = evalWList x gs i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
      rw [evalDagGate_eq x (compileDag gs hwf out hout) ⟨i, hi⟩]
      conv => rhs; unfold evalWList
      simp only [hi, dite_true]
      have href : ∀ (r : WRef n) (hr : r.wf i),
          evalDagRef x (compileDag gs hwf out hout) (Nat.le_of_lt hi) (r.toDagRef hr) = evalWRef x gs r := by
        intro r hr; rcases r with ⟨_ | j, f⟩
        · rfl
        · exact congrArg (Mk.invPBool f) (ih j hr (Nat.lt_trans hr hi))
      have hev_eq : ∀ (r : WRef n), r.wf i →
          (match r with
           | (.inl v, f) => Mk.invPBool f (x v)
           | (.inr j, f) => if _hj : j < i then Mk.invPBool f (evalWList x gs j) else .bot) =
          evalWRef x gs r := by
        intro r hr; rcases r with ⟨_ | j, f⟩
        · rfl
        · have hj : j < i := hr; simp only [hj, dite_true, evalWRef]
      change (if (gs[i]'hi).isJoin then
                Mk.join (evalDagRef x (compileDag gs hwf out hout) (Nat.le_of_lt hi) ((gs[i]'hi).l.toDagRef (hwf i hi).1))
                        (evalDagRef x (compileDag gs hwf out hout) (Nat.le_of_lt hi) ((gs[i]'hi).r.toDagRef (hwf i hi).2))
              else
                Mk.meet (evalDagRef x (compileDag gs hwf out hout) (Nat.le_of_lt hi) ((gs[i]'hi).l.toDagRef (hwf i hi).1))
                        (evalDagRef x (compileDag gs hwf out hout) (Nat.le_of_lt hi) ((gs[i]'hi).r.toDagRef (hwf i hi).2))) = _
      rw [href _ (hwf i hi).1, href _ (hwf i hi).2, hev_eq _ (hwf i hi).1, hev_eq _ (hwf i hi).2]

theorem eval_compileDag {k n : Nat} (x : Fin n → Mk k) (gs : List (WGate n))
    (hwf : wfWList gs) (out : WRef n) (hout : out.wf gs.length) :
    evalDag x (compileDag gs hwf out hout) = evalWRef x gs out := by
  unfold evalDag; rcases out with ⟨v | j, f⟩
  · rfl
  · exact congrArg (Mk.invPBool f) (eval_compileDag_gate x gs hwf _ hout j hout)

theorem compileDag_isLeafP {n : Nat} (gs : List (WGate n)) (hwf : wfWList gs)
    (hlp : lpWList gs) (out : WRef n) (hout : out.wf gs.length) (holp : out.lp) :
    (compileDag gs hwf out hout).IsLeafP := by
  have h1 : ∀ (m : Nat) (r : WRef n) (hr : r.wf m), r.lp → (r.toDagRef hr).isLeafP := by
    intro m r hr h; rcases r with ⟨_ | _, _⟩ <;> exact h
  exact ⟨fun i => ⟨h1 _ _ _ (hlp i.val i.isLt).1, h1 _ _ _ (hlp i.val i.isLt).2⟩, h1 _ _ _ holp⟩

theorem evalWList_append_left {k n : Nat} (x : Fin n → Mk k) (gs hs : List (WGate n))
    (i : Nat) (hi : i < gs.length) : evalWList x (gs ++ hs) i = evalWList x gs i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
      conv => lhs; unfold evalWList
      conv => rhs; unfold evalWList
      have hi' : i < (gs ++ hs).length := by simp; omega
      simp only [hi, hi', dite_true, List.getElem_append_left hi]
      have href : ∀ (r : WRef n),
          (match r with | (.inl v, f) => Mk.invPBool f (x v) | (.inr j, f) => if hj : j < i then Mk.invPBool f (evalWList x (gs ++ hs) j) else .bot) =
          (match r with | (.inl v, f) => Mk.invPBool f (x v) | (.inr j, f) => if hj : j < i then Mk.invPBool f (evalWList x gs j) else .bot) := by
        intro r; rcases r with ⟨_ | j, f⟩
        · rfl
        · by_cases hj : j < i
          · simp only [hj, dite_true, ih j hj (Nat.lt_trans hj hi)]
          · simp [hj]
      rw [href, href]

theorem evalWRef_append_left {k n : Nat} (x : Fin n → Mk k) (gs hs : List (WGate n))
    {r : WRef n} (hr : r.wf gs.length) : evalWRef x (gs ++ hs) r = evalWRef x gs r := by
  rcases r with ⟨_ | j, f⟩
  · rfl
  · simp only [evalWRef, evalWList_append_left x gs hs j hr]

theorem evalWList_snoc_last {k n : Nat} (x : Fin n → Mk k) (gs : List (WGate n)) (gt : WGate n)
    (hl : gt.l.wf gs.length) (hr : gt.r.wf gs.length) :
    evalWList x (gs ++ [gt]) gs.length =
      if gt.isJoin then Mk.join (evalWRef x gs gt.l) (evalWRef x gs gt.r)
      else Mk.meet (evalWRef x gs gt.l) (evalWRef x gs gt.r) := by
  conv => lhs; unfold evalWList
  have hlt : gs.length < (gs ++ [gt]).length := by simp
  simp only [hlt, dite_true, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
  have href : ∀ (r : WRef n), r.wf gs.length →
      (match r with | (.inl v, f) => Mk.invPBool f (x v) | (.inr j, f) => if hj : j < gs.length then Mk.invPBool f (evalWList x (gs ++ [gt]) j) else .bot) =
      evalWRef x gs r := by
    intro r hw; rcases r with ⟨_ | j, f⟩
    · rfl
    · have hj : j < gs.length := hw
      simp only [hj, dite_true, evalWList_append_left x gs [gt] j hj, evalWRef]
  rw [href gt.l hl, href gt.r hr]

theorem wfWList_nil {n : Nat} : wfWList ([] : List (WGate n)) := fun _ h => absurd h (Nat.not_lt_zero _)

theorem lpWList_nil {n : Nat} : lpWList ([] : List (WGate n)) := fun _ h => absurd h (Nat.not_lt_zero _)

theorem wfWList_snoc {n : Nat} {gs : List (WGate n)} {gt : WGate n}
    (hwf : wfWList gs) (hl : gt.l.wf gs.length) (hr : gt.r.wf gs.length) :
    wfWList (gs ++ [gt]) := by
  intro i hi
  by_cases hlt : i < gs.length
  · simp only [List.getElem_append_left hlt]; exact hwf i hlt
  · simp only [List.length_append, List.length_cons, List.length_nil] at hi
    have heq : i = gs.length := by omega
    subst heq
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hl, hr⟩

theorem lpWList_snoc {n : Nat} {gs : List (WGate n)} {gt : WGate n}
    (hlp : lpWList gs) (hl : gt.l.lp) (hr : gt.r.lp) : lpWList (gs ++ [gt]) := by
  intro i hi
  by_cases hlt : i < gs.length
  · simp only [List.getElem_append_left hlt]; exact hlp i hlt
  · simp only [List.length_append, List.length_cons, List.length_nil] at hi
    have heq : i = gs.length := by omega
    subst heq
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hl, hr⟩

/-! ### 4. Fold-meet `pushMeetW`, `pushEach`, `blockVal`, and `neutVal` -/

/-- Semantic fold-meet of a nonempty list of values in `M_k`. -/
def meetList {k : Nat} (hd : Mk k) : List (Mk k) → Mk k
  | [] => hd
  | v :: vs => meetList (Mk.meet hd v) vs

theorem meetList_eq_const {k : Nat} (c : Mk k) (hd : Mk k) (tl : List (Mk k))
    (hh : hd = c) (ht : ∀ v ∈ tl, v = c) : meetList hd tl = c := by
  induction tl generalizing hd with
  | nil => exact hh
  | cons v vs ih =>
      apply ih (Mk.meet hd v)
      · rw [hh, ht v (List.Mem.head _), Mk.meet_self]
      · exact fun u hu => ht u (List.Mem.tail _ hu)

theorem meetList_eq_top_iff {k : Nat} (hd : Mk k) (tl : List (Mk k)) :
    meetList hd tl = .top ↔ hd = .top ∧ ∀ v ∈ tl, v = .top := by
  induction tl generalizing hd with
  | nil => exact ⟨fun h => ⟨h, fun _ hm => by cases hm⟩, fun ⟨h, _⟩ => h⟩
  | cons v vs ih =>
      rw [meetList, ih, Mk.meet_eq_top_iff]
      constructor
      · intro ⟨⟨hh, hv⟩, hvs⟩
        refine ⟨hh, fun u hu => ?_⟩
        cases hu with | head => exact hv | tail _ hm => exact hvs u hm
      · intro ⟨hh, hall⟩
        exact ⟨⟨hh, hall v (List.Mem.head _)⟩, fun u hu => hall u (List.Mem.tail _ hu)⟩

theorem meetList_le_elem {k : Nat} (hd : Mk k) (tl : List (Mk k)) :
    Mk.le (meetList hd tl) hd ∧ ∀ v ∈ tl, Mk.le (meetList hd tl) v := by
  induction tl generalizing hd with
  | nil => exact ⟨Mk.le_refl hd, fun _ h => by cases h⟩
  | cons v vs ih =>
      obtain ⟨h1, h2⟩ := ih (Mk.meet hd v)
      refine ⟨Mk.le_trans h1 (Mk.meet_le_left hd v), fun u hu => ?_⟩
      cases hu with
      | head => exact Mk.le_trans h1 (Mk.meet_le_right hd v)
      | tail _ hm => exact h2 u hm

theorem meetList_bot_of_mem {k : Nat} (hd : Mk k) (tl : List (Mk k))
    (h : hd = .bot ∨ ∃ v ∈ tl, v = .bot) : meetList hd tl = .bot := by
  obtain ⟨h1, h2⟩ := meetList_le_elem hd tl
  rcases h with rfl | ⟨v, hv, rfl⟩
  · exact Mk.le_bot_iff.mp h1
  · exact Mk.le_bot_iff.mp (h2 .bot hv)

theorem meetList_invPBool {k : Nat} (f : Bool) (hd : Mk k) (tl : List (Mk k)) :
    Mk.invPBool f (meetList hd tl) = meetList (Mk.invPBool f hd) (tl.map (Mk.invPBool f)) := by
  induction tl generalizing hd with
  | nil => rfl
  | cons v vs ih =>
      simp only [meetList, List.map_cons, ih, Mk.invPBool_meet]

theorem meetList_atoms_or_bot {k : Nat} (hd : Mk k) (tl : List (Mk k))
    (hh : Mk.isCarrierAtom hd) (ht : ∀ v ∈ tl, Mk.isCarrierAtom v) :
    (Mk.isCarrierAtom (meetList hd tl) ∧ meetList hd tl = hd ∧ ∀ v ∈ tl, v = hd) ∨
    meetList hd tl = .bot := by
  induction tl generalizing hd with
  | nil => exact Or.inl ⟨hh, rfl, fun _ h => by cases h⟩
  | cons v vs ih =>
      have hv := ht v (List.Mem.head _)
      by_cases he : hd = v
      · subst he
        rw [meetList, Mk.meet_self]
        rcases ih hd hh (fun u hu => ht u (List.Mem.tail _ hu)) with ⟨ha, heq, hall⟩ | hb
        · exact Or.inl ⟨ha, heq, fun u hu => by cases hu with | head => rfl | tail _ hm => exact hall u hm⟩
        · exact Or.inr hb
      · rw [meetList, Mk.meet_ne_atoms hd v hh hv he]
        exact Or.inr (meetList_bot_of_mem .bot vs (Or.inl rfl))

/-- Fold-meet of a nonempty list of `WRef n` using `tl.length` binary meet gates
    (preserves `lpWList` when the initial DAG, `hd`, and supplied tail references satisfy `lp`). -/
def pushMeetW {n : Nat} (gs : List (WGate n)) (hd : WRef n) :
    List (WRef n) → List (WGate n) × WRef n
  | [] => (gs, hd)
  | r :: rs =>
      let gs' := gs ++ [⟨false, hd, r⟩]
      pushMeetW gs' (.inr gs.length, false) rs

theorem pushMeetW_spec {n : Nat} :
    (tl : List (WRef n)) → (gs : List (WGate n)) → (hd : WRef n) →
    wfWList gs → hd.wf gs.length → (∀ r ∈ tl, r.wf gs.length) →
    let res := pushMeetW gs hd tl
    (∃ suf, res.1 = gs ++ suf ∧ suf.length = tl.length) ∧
    wfWList res.1 ∧ res.2.wf res.1.length ∧
    (lpWList gs → hd.lp → (∀ r ∈ tl, r.lp) → lpWList res.1 ∧ res.2.lp) ∧
    ∀ (k : Nat) (x : Fin n → Mk k),
      evalWRef x res.1 res.2 = meetList (evalWRef x gs hd) (tl.map (evalWRef x gs))
  | [], gs, hd, hwf, hhd, _ =>
      ⟨⟨[], (List.append_nil gs).symm, rfl⟩, hwf, hhd, fun a b _ => ⟨a, b⟩, fun _ _ => rfl⟩
  | r :: rs, gs, hd, hwf, hhd, htl => by
      have hr := htl r (List.Mem.head _)
      let gs' := gs ++ [⟨false, hd, r⟩]
      have hwf' : wfWList gs' := wfWList_snoc hwf hhd hr
      have hlen' : gs'.length = gs.length + 1 := List.length_append
      have hnew_wf : WRef.wf gs'.length ((.inr gs.length, false) : WRef n) := hlen'.symm ▸ Nat.lt_succ_self gs.length
      have hrs_wf : ∀ u ∈ rs, u.wf gs'.length := fun u hu => WRef.wf_mono (hlen'.symm ▸ Nat.le_succ gs.length) (htl u (List.Mem.tail _ hu))
      obtain ⟨⟨suf, hsuf, hsufl⟩, hwfr, houtw, hlpr, hevr⟩ := pushMeetW_spec rs gs' (.inr gs.length, false) hwf' hnew_wf hrs_wf
      refine ⟨⟨⟨false, hd, r⟩ :: suf, by simp only [pushMeetW]; rw [hsuf, List.append_assoc]; rfl, by simp only [List.length_cons, hsufl]⟩,
              hwfr, houtw, ?_, ?_⟩
      · intro hlp hdlp htllp
        exact hlpr (lpWList_snoc hlp hdlp (htllp r (List.Mem.head _))) rfl (fun u hu => htllp u (List.Mem.tail _ hu))
      · intro k x
        have hnew_ev : evalWRef x gs' (.inr gs.length, false) = Mk.meet (evalWRef x gs hd) (evalWRef x gs r) := by
          simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
          rw [evalWList_snoc_last x gs ⟨false, hd, r⟩ hhd hr]; rfl
        have hmap_eq : rs.map (evalWRef x gs') = rs.map (evalWRef x gs) := by
          apply List.map_congr_left
          intro u hu; exact evalWRef_append_left x gs _ (htl u (List.Mem.tail _ hu))
        simp only [pushMeetW, List.map_cons, meetList]
        rw [hevr k x, hnew_ev, hmap_eq]

/-- Fold-append helper for DAG construction: maps a list of items to `WRef`s. -/
def pushEach {α : Type} {n : Nat}
    (step : List (WGate n) → α → List (WGate n) × WRef n)
    (gs : List (WGate n)) : List α → List (WGate n) × List (WRef n)
  | [] => (gs, [])
  | a :: as =>
      let r1 := step gs a
      let r2 := pushEach step r1.1 as
      (r2.1, r1.2 :: r2.2)

theorem pushEach_spec {α : Type} {n : Nat}
    (step : List (WGate n) → α → List (WGate n) × WRef n)
    (cost : α → Nat)
    (hstep : ∀ gs a, wfWList gs →
      (∃ suf, (step gs a).1 = gs ++ suf ∧ suf.length = cost a) ∧
      wfWList (step gs a).1 ∧ (step gs a).2.wf (step gs a).1.length) :
    (l : List α) → (gs : List (WGate n)) → wfWList gs →
    (∃ suf, (pushEach step gs l).1 = gs ++ suf ∧ suf.length = sumNat cost l) ∧
    wfWList (pushEach step gs l).1 ∧
    (pushEach step gs l).2.length = l.length ∧
    (∀ r ∈ (pushEach step gs l).2, r.wf (pushEach step gs l).1.length) ∧
    (∀ (k : Nat) (x : Fin n → Mk k) (sem : α → Mk k),
      (∀ gs' a, wfWList gs' → evalWRef x (step gs' a).1 (step gs' a).2 = sem a) →
      ∀ (i : Nat) (h1 : i < (pushEach step gs l).2.length) (h2 : i < l.length),
        evalWRef x (pushEach step gs l).1 ((pushEach step gs l).2[i]'h1) = sem (l[i]'h2))
  | [], gs, hwf => ⟨⟨[], by simp [pushEach, sumNat]⟩, hwf, rfl, (fun _ h => by cases h), fun _ _ _ _ _ h1 _ => absurd h1 (Nat.not_lt_zero _)⟩
  | a :: as, gs, hwf => by
      obtain ⟨⟨s1, hs1, hs1l⟩, hwf1, hr1w⟩ := hstep gs a hwf
      obtain ⟨⟨s2, hs2, hs2l⟩, hwf2, hlen2, hr2w, hev2⟩ := pushEach_spec step cost hstep as (step gs a).1 hwf1
      refine ⟨⟨s1 ++ s2, by simp only [pushEach]; rw [hs2, hs1, List.append_assoc], by simp [sumNat, hs1l, hs2l]⟩,
              hwf2, by simp [pushEach, hlen2], ?_, ?_⟩
      · intro r hr; simp only [pushEach, List.mem_cons] at hr
        rcases hr with rfl | hm
        · exact WRef.wf_mono (by simp only [pushEach]; rw [hs2, List.length_append]; omega) hr1w
        · exact hr2w r hm
      · intro k x sem hsem i h1 h2
        cases i with
        | zero =>
            simp only [pushEach, List.getElem_cons_zero]
            rw [hs2, evalWRef_append_left x _ s2 hr1w, hsem gs a hwf]
        | succ i =>
            exact hev2 k x sem hsem i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem pushEach_lp {α : Type} {n : Nat}
    (step : List (WGate n) → α → List (WGate n) × WRef n)
    (hstep : ∀ gs a, wfWList gs → wfWList (step gs a).1 ∧ (lpWList gs → lpWList (step gs a).1 ∧ (step gs a).2.lp)) :
    (l : List α) → (gs : List (WGate n)) → wfWList gs → lpWList gs →
    lpWList (pushEach step gs l).1 ∧ ∀ r ∈ (pushEach step gs l).2, r.lp
  | [], _, _, hlp => ⟨hlp, fun _ h => by cases h⟩
  | a :: as, gs, hwf, hlp => by
      have ⟨hwf1, hlp1⟩ := hstep gs a hwf
      have ⟨hl1, hr1⟩ := hlp1 hlp
      have ⟨hl2, hr2⟩ := pushEach_lp step hstep as (step gs a).1 hwf1 hl1
      exact ⟨hl2, fun r hr => by simp only [pushEach, List.mem_cons] at hr; rcases hr with rfl | hm; exact hr1; exact hr2 r hm⟩

/-- Semantic block conjunction `Z_r(x) = ⋀_{j ∈ C_r} y_j(x)`. -/
def blockVal {k n : Nat} (g : Cell k n) (x : Word k n) (r : Fin g.blocks) : Mk k :=
  match g.blockList r with
  | [] => normVal g x (g.repCoord r)
  | j :: js => meetList (normVal g x j) (js.map (normVal g x))

theorem eval_blockVal_cases {k n : Nat} (g : Cell k n) (x : Word k n) (r : Fin g.blocks) :
    ((∀ j ∈ g.blockList r, normVal g x j = embed x (g.repCoord r)) ∧
      blockVal g x r = embed x (g.repCoord r)) ∨
    blockVal g x r = .bot := by
  have hne := g.blockList_ne_nil r
  have hrep_in : g.repCoord r ∈ g.blockList r :=
    List.mem_filter.mpr ⟨List.mem_finRange _, g.repCoord_inBlock r⟩
  unfold blockVal
  cases hb : g.blockList r with
  | nil => exact absurd hb hne
  | cons j js =>
      rw [hb] at hrep_in
      rcases meetList_atoms_or_bot (normVal g x j) (js.map (normVal g x))
          (normVal_atom g x j)
          (fun v hv => by rcases List.mem_map.mp hv with ⟨u, _, rfl⟩; exact normVal_atom g x u) with
        ⟨_, heq, hall⟩ | hbot
      · left
        have hmem_all : ∀ u ∈ j :: js, normVal g x u = normVal g x j := by
          intro u hu; cases hu with
          | head => rfl
          | tail _ hm => exact hall _ (List.mem_map.mpr ⟨u, hm, rfl⟩)
        have hrep_eq : embed x (g.repCoord r) = normVal g x j := by
          rw [← normVal_repCoord]; exact hmem_all _ hrep_in
        exact ⟨fun u hu => (hmem_all u hu).trans hrep_eq.symm, heq.trans hrep_eq.symm⟩
      · exact Or.inr hbot

/-- Semantic neutral detector `E(x) = (⋀_{v ∈ v0 :: vs} x_v) ∧ P x_{v0}`. -/
def neutVal {k n : Nat} (x : Word k n) (v0 : Fin n) (vs : List (Fin n)) : Mk k :=
  meetList (Mk.invP (embed x v0)) (embed x v0 :: vs.map (embed x))

theorem eval_neutVal {k n : Nat} (x : Word k n) (v0 : Fin n) (vs : List (Fin n)) :
    ((∀ v ∈ v0 :: vs, x v = none) → neutVal x v0 vs = .neut) ∧
    ((∃ v ∈ v0 :: vs, x v ≠ none) → neutVal x v0 vs = .bot) := by
  constructor
  · intro hall
    unfold neutVal
    apply meetList_eq_const .neut
    · simp [embed, hall v0 (List.Mem.head _), embedAtom, Mk.invP]
    · intro w hw; cases hw with
      | head => simp [embed, hall v0 (List.Mem.head _), embedAtom]
      | tail _ hm =>
          rcases List.mem_map.mp hm with ⟨v, hv, rfl⟩
          simp [embed, hall v (List.Mem.tail _ hv), embedAtom]
  · intro ⟨v, hv, hne⟩
    unfold neutVal
    rcases meetList_atoms_or_bot (Mk.invP (embed x v0)) (embed x v0 :: vs.map (embed x))
        (by rw [embed, ← embedAtom_invP]; exact embedAtom_isCarrierAtom _)
        (fun w hw => by
          cases hw with
          | head => exact embedAtom_isCarrierAtom _
          | tail _ hm => rcases List.mem_map.mp hm with ⟨u, _, rfl⟩; exact embedAtom_isCarrierAtom _) with
      ⟨_, _, hall⟩ | hbot
    · exfalso
      have hv_eq : embed x v = Mk.invP (embed x v0) := by
        cases hv with
        | head => exact hall _ (List.Mem.head _)
        | tail _ hm => exact hall _ (List.Mem.tail _ (List.mem_map.mpr ⟨v, hm, rfl⟩))
      have hv0_eq : embed x v0 = Mk.invP (embed x v0) := hall _ (List.Mem.head _)
      cases hxv0 : x v0 with
      | none =>
          simp only [embed, hxv0, embedAtom, Mk.invP] at hv_eq
          cases hxv : x v with
          | none => exact hne hxv
          | some _ => rw [hxv] at hv_eq; cases hv_eq
      | some ob0 =>
          simp only [embed, hxv0, embedAtom, Mk.invP] at hv0_eq
          injection hv0_eq with _ hs; cases ob0.2 <;> simp at hs
    · exact hbot

/-- Helper: build `blockConj` (or its `P`-negation when `neg = true`) in `c_r - 1` meet gates. -/
def blockLitRefs {k n : Nat} (g : Cell k n) (neg : Bool) (r : Fin g.blocks) :
    WRef n × List (WRef n) :=
  match g.blockList r with
  | [] => ((.inl (g.repCoord r), xor neg (g.coordSign (g.repCoord r))), [])
  | j :: js => ((.inl j, xor neg (g.coordSign j)), js.map (fun v => (.inl v, xor neg (g.coordSign v))))

theorem push_blockConj_spec {k n : Nat} (g : Cell k n) (neg : Bool) (r : Fin g.blocks)
    (gs : List (WGate n)) (hwf : wfWList gs) :
    let lr := blockLitRefs g neg r
    let res := pushMeetW gs lr.1 lr.2
    (∃ suf, res.1 = gs ++ suf ∧ suf.length = g.blockSize r - 1) ∧
    wfWList res.1 ∧ res.2.wf res.1.length ∧
    (lpWList gs → lpWList res.1 ∧ res.2.lp) ∧
    ∀ x : Word k n, evalWRef (embed x) res.1 res.2 =
      Mk.invPBool neg (blockVal g x r) := by
  have hne := g.blockList_ne_nil r
  dsimp only [blockLitRefs]
  unfold blockVal Cell.blockSize
  cases hb : g.blockList r with
  | nil => exact absurd hb hne
  | cons j js =>
      obtain ⟨⟨suf, hsuf, hsufl⟩, hwfr, houtw, hlpr, hevr⟩ :=
        pushMeetW_spec (js.map (fun v => (.inl v, xor neg (g.coordSign v)))) gs
          (.inl j, xor neg (g.coordSign j)) hwf trivial
          (fun r' hr' => by rcases List.mem_map.mp hr' with ⟨_, _, rfl⟩; trivial)
      refine ⟨⟨suf, hsuf, by simp [hsufl]⟩, hwfr, houtw,
        fun hlp => hlpr hlp trivial (fun r' hr' => by rcases List.mem_map.mp hr' with ⟨_, _, rfl⟩; trivial),
        fun x => ?_⟩
      rw [hevr k (embed x), meetList_invPBool]
      have h1 : evalWRef (embed x) gs (.inl j, xor neg (g.coordSign j)) = Mk.invPBool neg (normVal g x j) := by
        simp [evalWRef, normVal, Mk.invPBool_invPBool]
      have h2 : (js.map (fun v => ((.inl v, xor neg (g.coordSign v)) : WRef n))).map (evalWRef (embed x) gs) =
          (js.map (normVal g x)).map (Mk.invPBool neg) := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro v _; simp [Function.comp, evalWRef, normVal, Mk.invPBool_invPBool]
      rw [h1, h2]

/-- Helper: build `neutGuard v0 vs` in `vs.length + 1 = h` meet gates (all leaf-P). -/
def pushNeutGuard {n : Nat} (gs : List (WGate n)) (v0 : Fin n) (vs : List (Fin n)) :
    List (WGate n) × WRef n :=
  pushMeetW gs (.inl v0, true) ((.inl v0, false) :: vs.map (fun v => (.inl v, false)))

theorem pushNeutGuard_spec {n : Nat} (gs : List (WGate n)) (v0 : Fin n) (vs : List (Fin n))
    (hwf : wfWList gs) :
    let res := pushNeutGuard gs v0 vs
    (∃ suf, res.1 = gs ++ suf ∧ suf.length = vs.length + 1) ∧
    wfWList res.1 ∧ res.2.wf res.1.length ∧
    (lpWList gs → lpWList res.1 ∧ res.2.lp) ∧
    ∀ (k : Nat) (x : Word k n), evalWRef (embed x) res.1 res.2 = neutVal x v0 vs := by
  obtain ⟨⟨suf, hsuf, hsufl⟩, hwfr, houtw, hlpr, hevr⟩ :=
    pushMeetW_spec ((.inl v0, false) :: vs.map (fun v => (.inl v, false))) gs (.inl v0, true) hwf trivial
      (fun r hr => by cases hr with | head => trivial | tail _ hm => rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; trivial)
  refine ⟨⟨suf, hsuf, by simp [hsufl]⟩, hwfr, houtw,
    fun hlp => hlpr hlp trivial (fun r hr => by cases hr with | head => trivial | tail _ hm => rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; trivial),
    fun k x => ?_⟩
  rw [pushNeutGuard, hevr k (embed x), neutVal]
  congr 1
  simp only [List.map_cons, List.map_map]
  congr 1

/-- Constructive word classification for exact-guard correctness proofs. -/
theorem classify_word_blocks {k n : Nat} (g : Cell k n) (x : Word k n)
    (hnd : ¬ g.disjointSupport x) :
    (∃ r : Fin g.blocks, blockVal g x r = .bot) ∨
    ((∀ r : Fin g.blocks,
        (∀ j ∈ g.blockList r, normVal g x j = embed x (g.repCoord r)) ∧
        blockVal g x r = embed x (g.repCoord r)) ∧
      ((∃ r1 r2 : Fin g.blocks, r1 ≠ r2 ∧ ∃ o s1 s2,
          x (g.repCoord r1) = some (o, s1) ∧ x (g.repCoord r2) = some (o, s2)) ∨
       ((∀ r1 r2 : Fin g.blocks, r1 ≠ r2 → ∀ o1 s1 o2 s2,
          x (g.repCoord r1) = some (o1, s1) → x (g.repCoord r2) = some (o2, s2) → o1 ≠ o2) ∧
        ((∃ r1 : Fin g.blocks, x (g.repCoord r1) ≠ none) ∧
         ((∃ r0 : Fin g.blocks, x (g.repCoord r0) = none) ∨
          (∀ r : Fin g.blocks, x (g.repCoord r) ≠ none)))))) := by
  by_cases hbot : (List.finRange g.blocks).any (fun r => decide (blockVal g x r = .bot)) = true
  · obtain ⟨r, _, hr⟩ := List.any_eq_true.mp hbot
    exact Or.inl ⟨r, decide_eq_true_iff.mp hr⟩
  · right
    have hall_ok : ∀ r : Fin g.blocks,
        (∀ j ∈ g.blockList r, normVal g x j = embed x (g.repCoord r)) ∧
        blockVal g x r = embed x (g.repCoord r) := by
      intro r
      rcases eval_blockVal_cases g x r with h | hb
      · exact h
      · exfalso; exact hbot (List.any_eq_true.mpr ⟨r, List.mem_finRange r, decide_eq_true_iff.mpr hb⟩)
    refine ⟨hall_ok, ?_⟩
    let isMerge (p : Fin g.blocks × Fin g.blocks) : Bool :=
      decide (p.1 ≠ p.2) &&
      match x (g.repCoord p.1), x (g.repCoord p.2) with
      | some (o1, _), some (o2, _) => decide (o1 = o2)
      | _, _ => false
    let allP := (List.finRange g.blocks).flatMap (fun r1 => (List.finRange g.blocks).map (fun r2 => (r1, r2)))
    by_cases hmg : allP.any isMerge = true
    · left
      obtain ⟨⟨r1, r2⟩, _, hm⟩ := List.any_eq_true.mp hmg
      simp only [isMerge, Bool.and_eq_true, decide_eq_true_iff] at hm
      cases h1 : x (g.repCoord r1) with
      | none => rw [h1] at hm; cases hm.2
      | some ob1 =>
          cases h2 : x (g.repCoord r2) with
          | none => rw [h1, h2] at hm; cases hm.2
          | some ob2 =>
              rw [h1, h2] at hm
              have hoeq : ob1.1 = ob2.1 := decide_eq_true_iff.mp hm.2
              exact ⟨r1, r2, hm.1, ob1.1, ob1.2, ob2.2, h1, hoeq ▸ h2⟩
    · right
      have hdiff : ∀ r1 r2 : Fin g.blocks, r1 ≠ r2 → ∀ o1 s1 o2 s2,
          x (g.repCoord r1) = some (o1, s1) → x (g.repCoord r2) = some (o2, s2) → o1 ≠ o2 := by
        intro r1 r2 hne o1 s1 o2 s2 h1 h2 heq
        apply hmg; apply List.any_eq_true.mpr
        refine ⟨(r1, r2), ?_, ?_⟩
        · exact List.mem_flatMap.mpr ⟨r1, List.mem_finRange r1, List.mem_map.mpr ⟨r2, List.mem_finRange r2, rfl⟩⟩
        · simp [isMerge, hne, h1, h2, heq]
      have hocc : ∃ r1 : Fin g.blocks, x (g.repCoord r1) ≠ none := by
        rcases all_true_or_false (fun r : Fin g.blocks => (x (g.repCoord r)).isNone) (List.finRange g.blocks) with hall | ⟨r1, _, hr1⟩
        · exfalso; apply hnd; intro j hj
          cases hrj : g.rep j with
          | none => unfold Cell.inB at hj; rw [hrj] at hj; cases hj
          | some ob =>
              let r : Fin g.blocks := ⟨ob.1.val, g.orbit_lt_blocks j ob.1 ob.2 hrj⟩
              have hjin : j ∈ g.blockList r := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [Cell.inBlock, hrj, r]⟩
              have hnone : x (g.repCoord r) = none := Option.isNone_iff_eq_none.mp (hall r (List.mem_finRange r))
              have heq := (hall_ok r).1 j hjin
              rw [embed, hnone, embedAtom] at heq
              exact (normVal_eq_neut_iff g x j).mp heq
        · exact ⟨r1, fun h => by simp [h] at hr1⟩
      refine ⟨hdiff, hocc, ?_⟩
      rcases all_true_or_false (fun r : Fin g.blocks => !(x (g.repCoord r)).isNone) (List.finRange g.blocks) with hall | ⟨r0, _, hr0⟩
      · right; intro r hnone; have := hall r (List.mem_finRange r); simp [hnone] at this
      · left; exact ⟨r0, Option.isNone_iff_eq_none.mp (by cases h : (x (g.repCoord r0)).isNone <;> simp_all)⟩

/-- Helper to prove `IsExactGuardDag g d` by splitting into match, disjoint, and other cases. -/
theorem isExactGuardDag_of_cases {k n : Nat} {g : Cell k n} {d : Dag n}
    (htop : ∀ x : Word k n, SameCell x g.rep → evalDag (embed x) d = .top)
    (hneut : ∀ x : Word k n, g.disjointSupport x → evalDag (embed x) d = .neut)
    (hbot : ∀ x : Word k n, ¬ SameCell x g.rep → ¬ g.disjointSupport x → evalDag (embed x) d = .bot) :
    IsExactGuardDag g d := by
  intro x
  by_cases hm : cellOfWord x = some g
  · simp only [hm, ite_true]; exact htop x ((word_matches_unique_cell x g).mp hm)
  · simp only [hm, ite_false]
    by_cases hd : g.disjointSupport x
    · simp only [hd, ite_true]; exact hneut x hd
    · simp only [hd, ite_false]; exact hbot x (fun h => hm ((word_matches_unique_cell x g).mpr h)) hd

end OddFlatCircuitComplexity
