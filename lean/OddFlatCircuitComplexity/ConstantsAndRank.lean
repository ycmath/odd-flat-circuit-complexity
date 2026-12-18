/-
  OddFlatCircuitComplexity.ConstantsAndRank — Theorem K (Ambient-Rank Independence
  and Constant-Wire Augmentation):
    - Theorem K1: ambient-rank monotonicity (`S_DAG(b, g) ≤ S_DAG(k, g)` and
      `S_DAG^{leaf-P}(b, g) ≤ S_DAG^{leaf-P}(k, g)` for all `k ≥ b`), exact
      ambient-rank independence for ALL unrestricted signatures (`S_DAG(k, g) = S_DAG(b, g)`),
      and exact ambient-rank independence for `leaf-P` at `b = 1` and `(b = 2, h = 0)`;
    - Theorem K2: `{⊥, ⊤}` constant-wire DAGs (`DagConst`) and bottom-up constant
      elimination proving `S_DAG^{⊥,⊤} = S_DAG` and `S_DAG^{leaf-P, ⊥,⊤} = S_DAG^{leaf-P}`;
    - Theorem K3: `{⊥, ⊤, e}` constant-wire DAGs (`DagExt`) proving:
        (a) exact invariance `S_DAG^{⊥,⊤,e}(k, g) = S_DAG(k, g)` across ALL signatures,
        (b) exact `b = 1` `leaf-P` invariance `S_DAG^{leaf-P, ⊥,⊤,e}(k, g) = S_DAG^{leaf-P}(k, g)`,
        (c) explicit 12-gate boundary-safe `IsLeafP` + `e` separation witness at
            `b = 2, h = 0, m = 2` strictly beating the constant-free exact minimum `13`
            for every ambient rank `k ≥ 2`.

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatCircuitComplexity.UnrestrictedUpper
import OddFlatCircuitComplexity.LeafPUpper

namespace OddFlatCircuitComplexity

/-! ### 1. Theorem K1: Ambient-Rank Independence & Monotonicity -/

private theorem toMinRank_mLen {k n : Nat} (g : Cell k n) :
    g.toMinRank.mLen = g.mLen := by
  unfold Cell.mLen Cell.suppList Cell.inB
  have heq : (List.finRange n).filter (fun i => !(g.toMinRank.rep i).isNone) =
      (List.finRange n).filter (fun i => !(g.rep i).isNone) := by
    apply filter_congr_mem; intro i _
    cases h : g.rep i with
    | none => simp [Cell.toMinRank, Cell.toMinRankRep_none g i h]
    | some ob =>
        simp [Cell.toMinRank, Cell.toMinRankRep_some g i ob.1 ob.2 h]
  rw [heq]

private theorem toMinRank_hLen {k n : Nat} (g : Cell k n) :
    g.toMinRank.hLen = g.hLen := by
  have h1 := g.hLen_add_mLen
  have h2 := g.toMinRank.hLen_add_mLen
  have hm := toMinRank_mLen g
  omega

private theorem toMinRank_blockSize {k n : Nat} (g : Cell k n) (r : Fin g.blocks) :
    g.toMinRank.blockSize r = g.blockSize r := by
  unfold Cell.blockSize Cell.blockList
  have heq : (List.finRange n).filter (g.toMinRank.inBlock r) =
      (List.finRange n).filter (g.inBlock r) := by
    apply filter_congr_mem; intro i _
    unfold Cell.inBlock
    cases h : g.rep i with
    | none => simp [Cell.toMinRank, Cell.toMinRankRep_none g i h]
    | some ob => simp [Cell.toMinRank, Cell.toMinRankRep_some g i ob.1 ob.2 h]
  rw [heq]

theorem exactUnrestrictedDagSize_toMinRank {k n : Nat} (g : Cell k n) :
    exactUnrestrictedDagSize g.toMinRank = exactUnrestrictedDagSize g := by
  unfold exactUnrestrictedDagSize
  have hb : g.toMinRank.blocks = g.blocks := rfl
  have hh := toMinRank_hLen g
  have hm := toMinRank_mLen g
  simp only [hb, hh]
  by_cases hb1 : g.blocks = 1
  · simp only [hb1, ite_true]
    by_cases h0 : g.hLen = 0
    · simp [h0]
    · simp only [h0, ite_false]
      have hbs : g.toMinRank.blockSize ⟨0, g.toMinRank.hblocks_pos⟩ = g.blockSize ⟨0, g.hblocks_pos⟩ :=
        toMinRank_blockSize g ⟨0, g.hblocks_pos⟩
      rw [hbs]
  · simp [hb1]

theorem exactLeafPB1Size_toMinRank {k n : Nat} (g : Cell k n) :
    exactLeafPB1Size g.toMinRank = exactLeafPB1Size g := by
  unfold exactLeafPB1Size
  rw [toMinRank_hLen g, toMinRank_mLen g]

theorem exactLeafPB2H0Size_toMinRank {k n : Nat} (g : Cell k n) :
    exactLeafPB2H0Size g.toMinRank = exactLeafPB2H0Size g := by
  unfold exactLeafPB2H0Size
  rw [toMinRank_mLen g]

/-- **Theorem K1 (monotonicity)**: Every exact guard DAG at rank `k ≥ b` remains exact at the
    minimum rank `b = g.blocks` (giving `S_DAG(b, g) ≤ S_DAG(k, g)` and
    `S_DAG^{leaf-P}(b, g) ≤ S_DAG^{leaf-P}(k, g)` for all `k ≥ b`). -/
theorem theorem_K1_ambient_rank_monotonicity {k n : Nat} (g : Cell k n) (d : Dag n) :
    IsExactGuardDag g d → IsExactGuardDag g.toMinRank d :=
  isExactGuardDag_toMinRank g d

/-- **Theorem K1 (unrestricted ambient-rank independence)**:
    `S_DAG(k, g) = S_DAG(b, g)` for all `k ≥ b ≥ 1` and every cell `g : Cell k n`. -/
theorem theorem_K1_unrestricted_rank_indep {k n : Nat} (g : Cell k n) (S : Nat) :
    (∃ d : Dag n, IsExactGuardDag g d ∧ d.size ≤ S) ↔
    (∃ d : Dag n, IsExactGuardDag g.toMinRank d ∧ d.size ≤ S) := by
  obtain ⟨⟨d1, hd1, hsz1⟩, hlo⟩ := theorem_I_exact_unrestricted g
  obtain ⟨⟨d2, hd2, hsz2⟩, hlo'⟩ := theorem_I_exact_unrestricted g.toMinRank
  have heq := exactUnrestrictedDagSize_toMinRank g
  constructor
  · intro ⟨d, hd, hle⟩
    have := hlo d hd
    exact ⟨d2, hd2, by omega⟩
  · intro ⟨d, hd, hle⟩
    have := hlo' d hd
    exact ⟨d1, hd1, by omega⟩

/-- **Theorem K1 (`leaf-P` ambient-rank independence for `b = 1`)**:
    `S_DAG^{leaf-P}(k, g) = S_DAG^{leaf-P}(1, g)` for all `k ≥ 1`. -/
theorem theorem_K1_leafP_rank_indep_b1 {k n : Nat} (g : Cell k n) (hb : g.blocks = 1) (S : Nat) :
    (∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size ≤ S) ↔
    (∃ d : Dag n, IsExactGuardDag g.toMinRank d ∧ d.IsLeafP ∧ d.size ≤ S) := by
  have ⟨hlo, d1, hd1, hlp1, hsz1⟩ := theorem_J_b1_exact g hb
  have ⟨hlo', d2, hd2, hlp2, hsz2⟩ := theorem_J_b1_exact g.toMinRank hb
  have heq := exactLeafPB1Size_toMinRank g
  constructor
  · intro ⟨d, hd, hlp, hle⟩; have := hlo d hd hlp; exact ⟨d2, hd2, hlp2, by omega⟩
  · intro ⟨d, hd, hlp, hle⟩; have := hlo' d hd hlp; exact ⟨d1, hd1, hlp1, by omega⟩

/-- **Theorem K1 (`leaf-P` ambient-rank independence for `b = 2, h = 0`)**:
    `S_DAG^{leaf-P}(k, g) = S_DAG^{leaf-P}(2, g)` for all `k ≥ 2`. -/
theorem theorem_K1_leafP_rank_indep_b2_h0 {k n : Nat} (g : Cell k n)
    (hb : g.blocks = 2) (hh : g.hLen = 0) (S : Nat) :
    (∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size ≤ S) ↔
    (∃ d : Dag n, IsExactGuardDag g.toMinRank d ∧ d.IsLeafP ∧ d.size ≤ S) := by
  have hh' : g.toMinRank.hLen = 0 := (toMinRank_hLen g).trans hh
  have ⟨hlo, d1, hd1, hlp1, hsz1⟩ := theorem_J_b2_h0_exact g hb hh
  have ⟨hlo', d2, hd2, hlp2, hsz2⟩ := theorem_J_b2_h0_exact g.toMinRank hb hh'
  have heq := exactLeafPB2H0Size_toMinRank g
  constructor
  · intro ⟨d, hd, hlp, hle⟩; have := hlo d hd hlp; exact ⟨d2, hd2, hlp2, by omega⟩
  · intro ⟨d, hd, hlp, hle⟩; have := hlo' d hd hlp; exact ⟨d1, hd1, hlp1, by omega⟩

/-! ### 2. Theorem K2: `{⊥, ⊤}` Constant-Wire DAGs (`DagConst`) & Elimination -/

/-- A DAG wire reference additionally permitting zero-cost constants `⊥` and `⊤`. -/
inductive DagConstRef (n len : Nat) where
  | inp (v : Fin n) (neg : Bool)
  | gate (idx : Fin len) (neg : Bool)
  | cBot
  | cTop
  deriving DecidableEq, Repr

def DagConstRef.isLeafP {n len : Nat} : DagConstRef n len → Prop
  | .gate _ f => f = false
  | _ => True

/-- Straight-line binary-gate DAG with zero-cost `{⊥, ⊤}` constant wires. -/
structure DagConst (n : Nat) where
  size : Nat
  isJoin : Fin size → Bool
  lhs : (i : Fin size) → DagConstRef n i.val
  rhs : (i : Fin size) → DagConstRef n i.val
  out : DagConstRef n size

def DagConst.IsLeafP {n : Nat} (d : DagConst n) : Prop :=
  (∀ i : Fin d.size, (d.lhs i).isLeafP ∧ (d.rhs i).isLeafP) ∧ d.out.isLeafP

def evalDagConstGate {k n : Nat} (x : Fin n → Mk k) (d : DagConst n) :
    (i : Nat) → i < d.size → Mk k
  | i, hi =>
      let evalR {m : Nat} (hm : m ≤ i) : DagConstRef n m → Mk k
        | .inp v f => Mk.invPBool f (x v)
        | .gate j f => Mk.invPBool f (evalDagConstGate x d j.val (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le j.isLt hm) (Nat.le_of_lt hi)))
        | .cBot => .bot
        | .cTop => .top
      let u := evalR (Nat.le_refl i) (d.lhs ⟨i, hi⟩)
      let v := evalR (Nat.le_refl i) (d.rhs ⟨i, hi⟩)
      if d.isJoin ⟨i, hi⟩ then Mk.join u v else Mk.meet u v
termination_by i => i

def evalDagConstRef {k n : Nat} (x : Fin n → Mk k) (d : DagConst n)
    {m : Nat} (hm : m ≤ d.size) : DagConstRef n m → Mk k
  | .inp v f => Mk.invPBool f (x v)
  | .gate j f => Mk.invPBool f (evalDagConstGate x d j.val (Nat.lt_of_lt_of_le j.isLt hm))
  | .cBot => .bot
  | .cTop => .top

theorem evalDagConstGate_eq {k n : Nat} (x : Fin n → Mk k) (d : DagConst n) (i : Fin d.size) :
    evalDagConstGate x d i.val i.isLt =
      if d.isJoin i then
        Mk.join (evalDagConstRef x d (Nat.le_of_lt i.isLt) (d.lhs i))
                (evalDagConstRef x d (Nat.le_of_lt i.isLt) (d.rhs i))
      else
        Mk.meet (evalDagConstRef x d (Nat.le_of_lt i.isLt) (d.lhs i))
                (evalDagConstRef x d (Nat.le_of_lt i.isLt) (d.rhs i)) := by
  conv => lhs; unfold evalDagConstGate
  cases d.lhs i <;> cases d.rhs i <;> rfl

def evalDagConst {k n : Nat} (x : Fin n → Mk k) (d : DagConst n) : Mk k :=
  evalDagConstRef x d (Nat.le_refl d.size) d.out

def IsExactGuardDagConst {k n : Nat} (g : Cell k n) (d : DagConst n) : Prop :=
  ∀ x : Word k n, evalDagConst (embed x) d =
    if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot

/-- Embed a constant-free `Dag n` into `DagConst n` preserving size, `IsLeafP`, and semantics. -/
def DagRef.toDagConstRef {n len : Nat} : DagRef n len → DagConstRef n len
  | .inp v f => .inp v f
  | .gate j f => .gate j f

def Dag.toDagConst {n : Nat} (d : Dag n) : DagConst n where
  size := d.size
  isJoin := d.isJoin
  lhs i := (d.lhs i).toDagConstRef
  rhs i := (d.rhs i).toDagConstRef
  out := d.out.toDagConstRef

theorem Dag.toDagConst_eval {k n : Nat} (x : Fin n → Mk k) (d : Dag n) :
    evalDagConst x d.toDagConst = evalDag x d := by
  have hg : ∀ (m : Nat) (hm : m < d.size), evalDagConstGate x d.toDagConst m hm = evalDagGate x d m hm := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm
        have hr : ∀ (r : DagRef n m),
            evalDagConstRef x d.toDagConst (Nat.le_of_lt hm) r.toDagConstRef = evalDagRef x d (Nat.le_of_lt hm) r := by
          intro r; cases r with
          | inp _ _ => rfl
          | gate j f => simp only [DagRef.toDagConstRef, evalDagConstRef, evalDagRef]; rw [ih j.val j.isLt (Nat.lt_trans j.isLt hm)]
        rw [evalDagConstGate_eq x d.toDagConst ⟨m, hm⟩, evalDagGate_eq x d ⟨m, hm⟩]
        change (if d.isJoin ⟨m, hm⟩ then
            Mk.join (evalDagConstRef x d.toDagConst (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩).toDagConstRef)
                    (evalDagConstRef x d.toDagConst (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩).toDagConstRef)
          else
            Mk.meet (evalDagConstRef x d.toDagConst (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩).toDagConstRef)
                    (evalDagConstRef x d.toDagConst (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩).toDagConstRef)) = _
        rw [hr (d.lhs ⟨m, hm⟩), hr (d.rhs ⟨m, hm⟩)]
  unfold evalDagConst evalDag
  change evalDagConstRef x d.toDagConst (Nat.le_refl _) d.out.toDagConstRef = evalDagRef x d (Nat.le_refl _) d.out
  cases d.out with
  | inp _ _ => rfl
  | gate j f => exact congrArg (Mk.invPBool f) (hg j.val j.isLt)

theorem Dag.toDagConst_isLeafP {n : Nat} {d : Dag n} (h : d.IsLeafP) : d.toDagConst.IsLeafP := by
  have hr : ∀ {m : Nat} (r : DagRef n m), r.isLeafP → r.toDagConstRef.isLeafP := fun r h' => by
    cases r <;> exact h'
  exact ⟨fun i => ⟨hr _ (h.1 i).1, hr _ (h.1 i).2⟩, hr _ h.2⟩

/-- Symbolic value during bottom-up `{⊥, ⊤}` constant elimination. -/
private inductive CVal (n : Nat) where
  | cBot
  | cTop
  | wire (r : WRef n)

private def CVal.invPBool {n : Nat} (f : Bool) : CVal n → CVal n
  | .cBot => .cBot
  | .cTop => .cTop
  | .wire (s, b) => .wire (s, xor f b)

private def CVal.wf {n : Nat} (m : Nat) : CVal n → Prop
  | .cBot | .cTop => True
  | .wire r => r.wf m

private def CVal.lp {n : Nat} : CVal n → Prop
  | .cBot | .cTop => True
  | .wire r => r.lp

private def CVal.eval {k n : Nat} (x : Fin n → Mk k) (gs : List (WGate n)) : CVal n → Mk k
  | .cBot => .bot
  | .cTop => .top
  | .wire r => evalWRef x gs r

private theorem CVal.wf_mono {n m1 m2 : Nat} (h : m1 ≤ m2) {v : CVal n} (hw : v.wf m1) : v.wf m2 := by
  cases v with | cBot | cTop => trivial | wire r => exact WRef.wf_mono h hw

private theorem CVal.eval_append {k n : Nat} (x : Fin n → Mk k) (gs suf : List (WGate n))
    {v : CVal n} (hw : v.wf gs.length) : CVal.eval x (gs ++ suf) v = CVal.eval x gs v := by
  cases v with | cBot | cTop => rfl | wire r => exact evalWRef_append_left x gs suf hw

private theorem CVal.eval_invPBool {k n : Nat} (x : Fin n → Mk k) (gs : List (WGate n))
    (f : Bool) (v : CVal n) :
    CVal.eval x gs (v.invPBool f) = Mk.invPBool f (CVal.eval x gs v) := by
  cases v with
  | cBot => simp [CVal.invPBool, CVal.eval, Mk.invPBool_bot]
  | cTop => simp [CVal.invPBool, CVal.eval, Mk.invPBool_top]
  | wire r => rcases r with ⟨s | j, b⟩ <;> simp [CVal.invPBool, CVal.eval, evalWRef, Mk.invPBool_invPBool]

private def substConstRef {n len : Nat} (fmap : Nat → CVal n) : DagConstRef n len → CVal n
  | .inp v f => .wire (.inl v, f)
  | .gate j f => (fmap j.val).invPBool f
  | .cBot => .cBot
  | .cTop => .cTop

private theorem substConstRef_wf {n len m : Nat} (fmap : Nat → CVal n)
    (hf : ∀ j < len, (fmap j).wf m) (r : DagConstRef n len) : (substConstRef fmap r).wf m := by
  cases r with
  | inp _ _ | cBot | cTop => trivial
  | gate j f =>
      have h := hf j.val j.isLt
      dsimp only [substConstRef]
      cases hfj : fmap j.val with
      | cBot | cTop => trivial
      | wire wr => rw [hfj] at h; rcases wr with ⟨_ | idx, b⟩ <;> exact h

private theorem substConstRef_lp {n len : Nat} (fmap : Nat → CVal n)
    (hf : ∀ j < len, (fmap j).lp) (r : DagConstRef n len) (hr : r.isLeafP) :
    (substConstRef fmap r).lp := by
  cases r with
  | inp _ _ | cBot | cTop => trivial
  | gate j f =>
      have hff : f = false := hr; subst hff
      have h := hf j.val j.isLt
      dsimp only [substConstRef]
      cases hfj : fmap j.val with
      | cBot | cTop => trivial
      | wire wr =>
          rw [hfj] at h; rcases wr with ⟨_ | idx, b⟩
          · trivial
          · dsimp only [CVal.invPBool, CVal.lp, WRef.lp] at h ⊢; simp [h]

private theorem eval_substConstRef {k n len : Nat} (x : Fin n → Mk k) (gs : List (WGate n))
    (fmap : Nat → CVal n) (r : DagConstRef n len) :
    CVal.eval x gs (substConstRef fmap r) =
      match r with
      | .inp v f => Mk.invPBool f (x v)
      | .gate j f => Mk.invPBool f (CVal.eval x gs (fmap j.val))
      | .cBot => .bot
      | .cTop => .top := by
  cases r with
  | inp _ _ | cBot | cTop => rfl
  | gate j f => exact CVal.eval_invPBool x gs f (fmap j.val)

private def elimBotTopLoop {n : Nat} (d : DagConst n) :
    (t : Nat) → t ≤ d.size → List (WGate n) × (Nat → CVal n)
  | 0, _ => ([], fun _ => .cBot)
  | t + 1, ht =>
      let prev := elimBotTopLoop d t (Nat.le_of_lt ht)
      let gs := prev.1
      let fmap := prev.2
      let i : Fin d.size := ⟨t, ht⟩
      let u := substConstRef fmap (d.lhs i)
      let v := substConstRef fmap (d.rhs i)
      if d.isJoin i then
        match u, v with
        | .cTop, _ | _, .cTop => (gs, fun j => if j = t then .cTop else fmap j)
        | .cBot, w | w, .cBot => (gs, fun j => if j = t then w else fmap j)
        | .wire ru, .wire rv => (gs ++ [⟨true, ru, rv⟩], fun j => if j = t then .wire (.inr gs.length, false) else fmap j)
      else
        match u, v with
        | .cBot, _ | _, .cBot => (gs, fun j => if j = t then .cBot else fmap j)
        | .cTop, w | w, .cTop => (gs, fun j => if j = t then w else fmap j)
        | .wire ru, .wire rv => (gs ++ [⟨false, ru, rv⟩], fun j => if j = t then .wire (.inr gs.length, false) else fmap j)

private theorem elimBotTopLoop_spec {n : Nat} (d : DagConst n) :
    (t : Nat) → (ht : t ≤ d.size) →
    let res := elimBotTopLoop d t ht
    res.1.length ≤ t ∧
    wfWList res.1 ∧
    (d.IsLeafP → lpWList res.1 ∧ ∀ j < t, (res.2 j).lp) ∧
    (∀ j < t, (res.2 j).wf res.1.length) ∧
    ∀ (k : Nat) (x : Fin n → Mk k) (j : Nat) (hj : j < t),
      CVal.eval x res.1 (res.2 j) = evalDagConstGate x d j (Nat.lt_of_lt_of_le hj ht)
  | 0, _ =>
      ⟨Nat.le_refl 0, wfWList_nil, fun _ => ⟨lpWList_nil, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
       fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | t + 1, ht => by
      obtain ⟨hlen, hwf, hlp, hfwf, hev⟩ := elimBotTopLoop_spec d t (Nat.le_of_lt ht)
      dsimp only [elimBotTopLoop]
      rcases hprev : elimBotTopLoop d t (Nat.le_of_lt ht) with ⟨gs, fmap⟩
      rw [hprev] at hlen hwf hlp hfwf hev
      dsimp only at hlen hwf hlp hfwf hev ⊢
      let i : Fin d.size := ⟨t, ht⟩
      have hu_wf : (substConstRef fmap (d.lhs i)).wf gs.length := substConstRef_wf fmap hfwf (d.lhs i)
      have hv_wf : (substConstRef fmap (d.rhs i)).wf gs.length := substConstRef_wf fmap hfwf (d.rhs i)
      have href : ∀ (k : Nat) (x : Fin n → Mk k) (r : DagConstRef n t),
          CVal.eval x gs (substConstRef fmap r) = evalDagConstRef x d (Nat.le_of_lt ht) r := by
        intro k x r; rw [eval_substConstRef]; cases r with
        | inp _ _ | cBot | cTop => rfl
        | gate j f => dsimp only [evalDagConstRef]; rw [hev k x j.val j.isLt]
      have hsame_out : ∀ (val : CVal n), val.wf gs.length →
          (d.IsLeafP → val.lp) →
          (∀ (k : Nat) (x : Fin n → Mk k), CVal.eval x gs val = evalDagConstGate x d t ht) →
          let res := (gs, fun j => if j = t then val else fmap j)
          res.1.length ≤ t + 1 ∧ wfWList res.1 ∧
          (d.IsLeafP → lpWList res.1 ∧ ∀ j < t + 1, (res.2 j).lp) ∧
          (∀ j < t + 1, (res.2 j).wf res.1.length) ∧
          ∀ (k : Nat) (x : Fin n → Mk k) (j : Nat) (hj : j < t + 1),
            CVal.eval x res.1 (res.2 j) = evalDagConstGate x d j (Nat.lt_of_lt_of_le hj ht) := by
        intro val hvw hvlp hvev
        refine ⟨by change gs.length ≤ t + 1; omega, hwf, ?_, ?_, ?_⟩
        · intro hdl; obtain ⟨hl1, hl2⟩ := hlp hdl
          exact ⟨hl1, fun j hj => by by_cases h : j = t; subst h; simpa using hvlp hdl; simp only [h, ite_false]; exact hl2 j (by omega)⟩
        · intro j hj; by_cases h : j = t
          · subst h; simpa using hvw
          · simp only [h, ite_false]; exact hfwf j (by omega)
        · intro k x j hj; by_cases h : j = t
          · subst h; simp only [ite_true]; exact hvev k x
          · simp only [h, ite_false]; exact hev k x j (by omega)
      have hpush_out : ∀ (isJ : Bool) (ru rv : WRef n),
          d.isJoin i = isJ →
          substConstRef fmap (d.lhs i) = .wire ru →
          substConstRef fmap (d.rhs i) = .wire rv →
          let gs' := gs ++ [⟨isJ, ru, rv⟩]
          let res := (gs', fun j => if j = t then .wire (.inr gs.length, false) else fmap j)
          res.1.length ≤ t + 1 ∧ wfWList res.1 ∧
          (d.IsLeafP → lpWList res.1 ∧ ∀ j < t + 1, (res.2 j).lp) ∧
          (∀ j < t + 1, (res.2 j).wf res.1.length) ∧
          ∀ (k : Nat) (x : Fin n → Mk k) (j : Nat) (hj : j < t + 1),
            CVal.eval x res.1 (res.2 j) = evalDagConstGate x d j (Nat.lt_of_lt_of_le hj ht) := by
        intro isJ ru rv hj_eq hu_eq hv_eq
        rw [hu_eq] at hu_wf; rw [hv_eq] at hv_wf
        refine ⟨by simp; omega, wfWList_snoc hwf hu_wf hv_wf, ?_, ?_, ?_⟩
        · intro hdl; obtain ⟨hl1, hl2⟩ := hlp hdl
          have hrulp : ru.lp := by have := substConstRef_lp fmap hl2 (d.lhs i) (hdl.1 i).1; rw [hu_eq] at this; exact this
          have hrvlp : rv.lp := by have := substConstRef_lp fmap hl2 (d.rhs i) (hdl.1 i).2; rw [hv_eq] at this; exact this
          exact ⟨lpWList_snoc hl1 hrulp hrvlp, fun j hj => by by_cases h : j = t; subst h; simp [CVal.lp, WRef.lp]; simp only [h, ite_false]; exact hl2 j (by omega)⟩
        · intro j hj; by_cases h : j = t
          · subst h; simp [CVal.wf, WRef.wf]
          · simp only [h, ite_false]; exact CVal.wf_mono (by simp) (hfwf j (by omega))
        · intro k x j hj; by_cases h : j = t
          · subst h; simp only [ite_true, CVal.eval, evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
            rw [evalWList_snoc_last x gs ⟨isJ, ru, rv⟩ hu_wf hv_wf, evalDagConstGate_eq x d i, hj_eq]
            have h1 : evalWRef x gs ru = evalDagConstRef x d (Nat.le_of_lt ht) (d.lhs i) := by
              have := href k x (d.lhs i); rw [hu_eq] at this; exact this
            have h2 : evalWRef x gs rv = evalDagConstRef x d (Nat.le_of_lt ht) (d.rhs i) := by
              have := href k x (d.rhs i); rw [hv_eq] at this; exact this
            rw [h1, h2]
          · simp only [h, ite_false]
            rw [CVal.eval_append x gs _ (hfwf j (by omega))]
            exact hev k x j (by omega)
      cases hji : d.isJoin i with
      | true =>
          simp only [ite_true]
          cases hu : substConstRef fmap (d.lhs i) with
          | cTop =>
              exact hsame_out .cTop trivial (fun _ => trivial) (fun k x => by
                rw [evalDagConstGate_eq x d i, hji]; simp only [ite_true]
                have := href k x (d.lhs i); rw [hu] at this; rw [← this, CVal.eval, Mk.join_top_left])
          | cBot =>
              cases hv : substConstRef fmap (d.rhs i) with
              | cTop =>
                  exact hsame_out .cTop trivial (fun _ => trivial) (fun k x => by
                    rw [evalDagConstGate_eq x d i, hji]; simp only [ite_true]
                    have := href k x (d.rhs i); rw [hv] at this; rw [← this, CVal.eval, Mk.join_top_right])
              | cBot =>
                  exact hsame_out .cBot trivial (fun _ => trivial) (fun k x => by
                    rw [evalDagConstGate_eq x d i, hji]; simp only [ite_true]
                    have h1 := href k x (d.lhs i); rw [hu] at h1
                    have h2 := href k x (d.rhs i); rw [hv] at h2
                    rw [← h1, ← h2]; exact (Mk.join_self .bot).symm)
              | wire rv =>
                  exact hsame_out (.wire rv) (hv ▸ hv_wf) (fun hdl => hv ▸ substConstRef_lp fmap (hlp hdl).2 (d.rhs i) (hdl.1 i).2) (fun k x => by
                    rw [evalDagConstGate_eq x d i, hji]; simp only [ite_true]
                    have h1 := href k x (d.lhs i); rw [hu] at h1
                    have h2 := href k x (d.rhs i); rw [hv] at h2
                    rw [← h1, ← h2, CVal.eval, Mk.join_bot_left])
          | wire ru =>
              cases hv : substConstRef fmap (d.rhs i) with
              | cTop =>
                  exact hsame_out .cTop trivial (fun _ => trivial) (fun k x => by
                    rw [evalDagConstGate_eq x d i, hji]; simp only [ite_true]
                    have := href k x (d.rhs i); rw [hv] at this; rw [← this, CVal.eval, Mk.join_top_right])
              | cBot =>
                  exact hsame_out (.wire ru) (hu ▸ hu_wf) (fun hdl => hu ▸ substConstRef_lp fmap (hlp hdl).2 (d.lhs i) (hdl.1 i).1) (fun k x => by
                    rw [evalDagConstGate_eq x d i, hji]; simp only [ite_true]
                    have h1 := href k x (d.lhs i); rw [hu] at h1
                    have h2 := href k x (d.rhs i); rw [hv] at h2
                    rw [← h1, ← h2, CVal.eval, Mk.join_bot_right])
              | wire rv => exact hpush_out true ru rv hji hu hv
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          cases hu : substConstRef fmap (d.lhs i) with
          | cBot =>
              exact hsame_out .cBot trivial (fun _ => trivial) (fun k x => by
                rw [evalDagConstGate_eq x d i, hji]; simp only [Bool.false_eq_true, ite_false]
                have := href k x (d.lhs i); rw [hu] at this; rw [← this, CVal.eval, Mk.meet_bot_left])
          | cTop =>
              cases hv : substConstRef fmap (d.rhs i) with
              | cBot =>
                  exact hsame_out .cBot trivial (fun _ => trivial) (fun k x => by
                    rw [evalDagConstGate_eq x d i, hji]; simp only [Bool.false_eq_true, ite_false]
                    have := href k x (d.rhs i); rw [hv] at this; rw [← this, CVal.eval, Mk.meet_bot_right])
              | cTop =>
                  exact hsame_out .cTop trivial (fun _ => trivial) (fun k x => by
                    rw [evalDagConstGate_eq x d i, hji]; simp only [Bool.false_eq_true, ite_false]
                    have h1 := href k x (d.lhs i); rw [hu] at h1
                    have h2 := href k x (d.rhs i); rw [hv] at h2
                    rw [← h1, ← h2]; exact (Mk.meet_self .top).symm)
              | wire rv =>
                  exact hsame_out (.wire rv) (hv ▸ hv_wf) (fun hdl => hv ▸ substConstRef_lp fmap (hlp hdl).2 (d.rhs i) (hdl.1 i).2) (fun k x => by
                    rw [evalDagConstGate_eq x d i, hji]; simp only [Bool.false_eq_true, ite_false]
                    have h1 := href k x (d.lhs i); rw [hu] at h1
                    have h2 := href k x (d.rhs i); rw [hv] at h2
                    rw [← h1, ← h2, CVal.eval, Mk.meet_top_left])
          | wire ru =>
              cases hv : substConstRef fmap (d.rhs i) with
              | cBot =>
                  exact hsame_out .cBot trivial (fun _ => trivial) (fun k x => by
                    rw [evalDagConstGate_eq x d i, hji]; simp only [Bool.false_eq_true, ite_false]
                    have := href k x (d.rhs i); rw [hv] at this; rw [← this, CVal.eval, Mk.meet_bot_right])
              | cTop =>
                  exact hsame_out (.wire ru) (hu ▸ hu_wf) (fun hdl => hu ▸ substConstRef_lp fmap (hlp hdl).2 (d.lhs i) (hdl.1 i).1) (fun k x => by
                    rw [evalDagConstGate_eq x d i, hji]; simp only [Bool.false_eq_true, ite_false]
                    have h1 := href k x (d.lhs i); rw [hu] at h1
                    have h2 := href k x (d.rhs i); rw [hv] at h2
                    rw [← h1, ← h2, CVal.eval, Mk.meet_top_right])
              | wire rv => exact hpush_out false ru rv hji hu hv

/-- General `{⊥, ⊤}` constant elimination for any non-constant `DagConst N`
    (reused directly by both Theorem K2 and Theorem K3!). -/
theorem elimBotTop_of_nonconst {k N : Nat} (d : DagConst N)
    (x1 x2 : Fin N → Mk k) (h1 : evalDagConst x1 d ≠ .bot) (h2 : evalDagConst x2 d ≠ .top) :
    ∃ d' : Dag N, d'.size ≤ d.size ∧ (d.IsLeafP → d'.IsLeafP) ∧
      ∀ (k' : Nat) (x : Fin N → Mk k'), evalDag x d' = evalDagConst x d := by
  obtain ⟨hlen, hwf, hlp, hfwf, hev⟩ := elimBotTopLoop_spec d d.size (Nat.le_refl _)
  let res := elimBotTopLoop d d.size (Nat.le_refl _)
  let outv := substConstRef res.2 d.out
  have hout_ev : ∀ (k' : Nat) (x : Fin N → Mk k'), CVal.eval x res.1 outv = evalDagConst x d := by
    intro k' x; rw [eval_substConstRef]; unfold evalDagConst
    cases d.out with
    | inp _ _ | cBot | cTop => rfl
    | gate j f => dsimp only [evalDagConstRef]; rw [hev k' x j.val j.isLt]
  have hout_wf : outv.wf res.1.length := substConstRef_wf res.2 hfwf d.out
  cases hov : outv with
  | cBot => exfalso; apply h1; rw [← hout_ev k x1, hov]; rfl
  | cTop => exfalso; apply h2; rw [← hout_ev k x2, hov]; rfl
  | wire outr =>
      have hov' : substConstRef res.2 d.out = .wire outr := hov
      rw [hov] at hout_wf
      refine ⟨compileDag res.1 hwf outr hout_wf, hlen, ?_, ?_⟩
      · intro hdl; obtain ⟨hl1, hl2⟩ := hlp hdl
        have hlp_o : outr.lp := by have := substConstRef_lp res.2 hl2 d.out hdl.2; rw [hov'] at this; exact this
        exact compileDag_isLeafP res.1 hwf hl1 outr hout_wf hlp_o
      · intro k' x
        have h1 := hout_ev k' x; rw [hov] at h1
        exact (eval_compileDag x res.1 hwf outr hout_wf).trans h1

private theorem cellOfWord_rep_eq {k n : Nat} (g : Cell k n) : cellOfWord g.rep = some g :=
  (word_matches_unique_cell g.rep g).mpr (sameCell_refl g.rep)

private theorem cellOfWord_none_ne {k n : Nat} (g : Cell k n) :
    cellOfWord (fun _ : Fin n => (none : RAtom k)) ≠ some g := by
  intro h
  have hsc := (word_matches_unique_cell _ g).mp h
  have h1 := (hsc.1 g.j0).mp rfl
  have h2 := g.repCoord_val ⟨0, g.hblocks_pos⟩
  change g.rep g.j0 = some _ at h2
  rw [h1] at h2; cases h2

/-- **Theorem K2 (`{⊥, ⊤}` Constant Elimination)**: Every exact guard DAG with `{⊥, ⊤}` constant
    wires can be transformed into a constant-free exact guard DAG of size `≤ d.size`, preserving
    `IsLeafP` and exact semantics on all words. -/
theorem theorem_K2_const_bot_top_elim {k n : Nat} (g : Cell k n) (d : DagConst n)
    (hd : IsExactGuardDagConst g d) :
    ∃ d' : Dag n, d'.size ≤ d.size ∧ (d.IsLeafP → d'.IsLeafP) ∧ IsExactGuardDag g d' := by
  have h1 : evalDagConst (embed g.rep) d ≠ .bot := by
    rw [hd g.rep, cellOfWord_rep_eq g]; simp
  have h2 : evalDagConst (embed (fun _ : Fin n => (none : RAtom k))) d ≠ .top := by
    rw [hd (fun _ => none)]
    have hne := cellOfWord_none_ne g
    have hdis : g.disjointSupport (fun _ : Fin n => (none : RAtom k)) := fun _ _ => rfl
    simp [hne, hdis]
  obtain ⟨d', hsz, hlp, hev⟩ := elimBotTop_of_nonconst d (embed g.rep) (embed (fun _ => none)) h1 h2
  exact ⟨d', hsz, hlp, fun x => (hev k (embed x)).trans (hd x)⟩

/-- **Theorem K2 (Exact Threshold Equivalence for `{⊥, ⊤}`)**:
    `S_DAG^{⊥,⊤}(k, g) = S_DAG(k, g)` and `S_DAG^{leaf-P, ⊥,⊤}(k, g) = S_DAG^{leaf-P}(k, g)`. -/
theorem theorem_K2_threshold_iff {k n : Nat} (g : Cell k n) (S : Nat) :
    ((∃ d : DagConst n, IsExactGuardDagConst g d ∧ d.size ≤ S) ↔
     (∃ d : Dag n, IsExactGuardDag g d ∧ d.size ≤ S)) ∧
    ((∃ d : DagConst n, IsExactGuardDagConst g d ∧ d.IsLeafP ∧ d.size ≤ S) ↔
     (∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size ≤ S)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro ⟨d, hd, hle⟩
    obtain ⟨d', hsz, _, hd'⟩ := theorem_K2_const_bot_top_elim g d hd
    exact ⟨d', hd', Nat.le_trans hsz hle⟩
  · intro ⟨d, hd, hle⟩
    exact ⟨d.toDagConst, fun x => (d.toDagConst_eval (embed x)).trans (hd x), hle⟩
  · intro ⟨d, hd, hlp, hle⟩
    obtain ⟨d', hsz, hlp', hd'⟩ := theorem_K2_const_bot_top_elim g d hd
    exact ⟨d', hd', hlp' hlp, Nat.le_trans hsz hle⟩
  · intro ⟨d, hd, hlp, hle⟩
    exact ⟨d.toDagConst, fun x => (d.toDagConst_eval (embed x)).trans (hd x), d.toDagConst_isLeafP hlp, hle⟩

/-! ### 3. Theorem K3: `{⊥, ⊤, e}` Augmentation (`DagExt`) Invariance & `leaf-P` Separation -/

/-- A DAG wire reference permitting zero-cost constants `{⊥, ⊤, e}`. -/
inductive DagExtRef (n len : Nat) where
  | inp (v : Fin n) (neg : Bool)
  | gate (idx : Fin len) (neg : Bool)
  | cBot
  | cTop
  | cNeut
  deriving DecidableEq, Repr

def DagExtRef.isLeafP {n len : Nat} : DagExtRef n len → Prop
  | .gate _ f => f = false
  | _ => True

/-- Constant-`e`-only wire restriction excluding `.cBot` and `.cTop` (L01). -/
def DagExtRef.EOnly {n len : Nat} : DagExtRef n len → Prop
  | .cBot | .cTop => False
  | _ => True

/-- Straight-line binary-gate DAG with zero-cost `{⊥, ⊤, e}` constant wires. -/
structure DagExt (n : Nat) where
  size : Nat
  isJoin : Fin size → Bool
  lhs : (i : Fin size) → DagExtRef n i.val
  rhs : (i : Fin size) → DagExtRef n i.val
  out : DagExtRef n size

namespace DagExt
def IsLeafP {n : Nat} (d : DagExt n) : Prop :=
  (∀ i : Fin d.size, (d.lhs i).isLeafP ∧ (d.rhs i).isLeafP) ∧ d.out.isLeafP

/-- A `DagExt` uses only the constant `e` (excluding `.cBot` and `.cTop` from all wires and output). -/
def EOnly {n : Nat} (d : DagExt n) : Prop :=
  (∀ i : Fin d.size, (d.lhs i).EOnly ∧ (d.rhs i).EOnly) ∧ d.out.EOnly
end DagExt

def evalDagExtGate {k n : Nat} (x : Fin n → Mk k) (d : DagExt n) :
    (i : Nat) → i < d.size → Mk k
  | i, hi =>
      let evalR {m : Nat} (hm : m ≤ i) : DagExtRef n m → Mk k
        | .inp v f => Mk.invPBool f (x v)
        | .gate j f => Mk.invPBool f (evalDagExtGate x d j.val (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le j.isLt hm) (Nat.le_of_lt hi)))
        | .cBot => .bot
        | .cTop => .top
        | .cNeut => .neut
      let u := evalR (Nat.le_refl i) (d.lhs ⟨i, hi⟩)
      let v := evalR (Nat.le_refl i) (d.rhs ⟨i, hi⟩)
      if d.isJoin ⟨i, hi⟩ then Mk.join u v else Mk.meet u v
termination_by i => i

def evalDagExtRef {k n : Nat} (x : Fin n → Mk k) (d : DagExt n)
    {m : Nat} (hm : m ≤ d.size) : DagExtRef n m → Mk k
  | .inp v f => Mk.invPBool f (x v)
  | .gate j f => Mk.invPBool f (evalDagExtGate x d j.val (Nat.lt_of_lt_of_le j.isLt hm))
  | .cBot => .bot
  | .cTop => .top
  | .cNeut => .neut

theorem evalDagExtGate_eq {k n : Nat} (x : Fin n → Mk k) (d : DagExt n) (i : Fin d.size) :
    evalDagExtGate x d i.val i.isLt =
      if d.isJoin i then
        Mk.join (evalDagExtRef x d (Nat.le_of_lt i.isLt) (d.lhs i))
                (evalDagExtRef x d (Nat.le_of_lt i.isLt) (d.rhs i))
      else
        Mk.meet (evalDagExtRef x d (Nat.le_of_lt i.isLt) (d.lhs i))
                (evalDagExtRef x d (Nat.le_of_lt i.isLt) (d.rhs i)) := by
  conv => lhs; unfold evalDagExtGate
  cases d.lhs i <;> cases d.rhs i <;> rfl

def evalDagExt {k n : Nat} (x : Fin n → Mk k) (d : DagExt n) : Mk k :=
  evalDagExtRef x d (Nat.le_refl d.size) d.out

def IsExactGuardDagExt {k n : Nat} (g : Cell k n) (d : DagExt n) : Prop :=
  ∀ x : Word k n, evalDagExt (embed x) d =
    if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot

/-- Embed `Dag n` into `DagExt n` preserving size, `IsLeafP`, and semantics. -/
def DagRef.toDagExtRef {n len : Nat} : DagRef n len → DagExtRef n len
  | .inp v f => .inp v f
  | .gate j f => .gate j f

def Dag.toDagExt {n : Nat} (d : Dag n) : DagExt n where
  size := d.size
  isJoin := d.isJoin
  lhs i := (d.lhs i).toDagExtRef
  rhs i := (d.rhs i).toDagExtRef
  out := d.out.toDagExtRef

theorem Dag.toDagExt_eval {k n : Nat} (x : Fin n → Mk k) (d : Dag n) :
    evalDagExt x d.toDagExt = evalDag x d := by
  have hg : ∀ (m : Nat) (hm : m < d.size), evalDagExtGate x d.toDagExt m hm = evalDagGate x d m hm := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm
        have hr : ∀ (r : DagRef n m),
            evalDagExtRef x d.toDagExt (Nat.le_of_lt hm) r.toDagExtRef = evalDagRef x d (Nat.le_of_lt hm) r := by
          intro r; cases r with
          | inp _ _ => rfl
          | gate j f => simp only [DagRef.toDagExtRef, evalDagExtRef, evalDagRef]; rw [ih j.val j.isLt (Nat.lt_trans j.isLt hm)]
        rw [evalDagExtGate_eq x d.toDagExt ⟨m, hm⟩, evalDagGate_eq x d ⟨m, hm⟩]
        change (if d.isJoin ⟨m, hm⟩ then
            Mk.join (evalDagExtRef x d.toDagExt (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩).toDagExtRef)
                    (evalDagExtRef x d.toDagExt (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩).toDagExtRef)
          else
            Mk.meet (evalDagExtRef x d.toDagExt (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩).toDagExtRef)
                    (evalDagExtRef x d.toDagExt (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩).toDagExtRef)) = _
        rw [hr (d.lhs ⟨m, hm⟩), hr (d.rhs ⟨m, hm⟩)]
  unfold evalDagExt evalDag
  change evalDagExtRef x d.toDagExt (Nat.le_refl _) d.out.toDagExtRef = evalDagRef x d (Nat.le_refl _) d.out
  cases d.out with
  | inp _ _ => rfl
  | gate j f => exact congrArg (Mk.invPBool f) (hg j.val j.isLt)

theorem Dag.toDagExt_isLeafP {n : Nat} {d : Dag n} (h : d.IsLeafP) : d.toDagExt.IsLeafP := by
  have hr : ∀ {m : Nat} (r : DagRef n m), r.isLeafP → r.toDagExtRef.isLeafP := fun r h' => by
    cases r <;> exact h'
  exact ⟨fun i => ⟨hr _ (h.1 i).1, hr _ (h.1 i).2⟩, hr _ h.2⟩

/-- Convert a `DagExt n` into a `DagConst (n + 1)` by routing `.cNeut` to pinned input `n`. -/
def DagExtRef.toPinConst {n len : Nat} : DagExtRef n len → DagConstRef (n + 1) len
  | .inp v f => .inp ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ f
  | .gate j f => .gate j f
  | .cBot => .cBot
  | .cTop => .cTop
  | .cNeut => .inp ⟨n, Nat.lt_succ_self n⟩ false

def DagExt.toPinConst {n : Nat} (d : DagExt n) : DagConst (n + 1) where
  size := d.size
  isJoin := d.isJoin
  lhs i := (d.lhs i).toPinConst
  rhs i := (d.rhs i).toPinConst
  out := d.out.toPinConst

theorem DagExt.toPinConst_eval {k n : Nat} (x : Word k n) (d : DagExt n) :
    evalDagConst (embed (padNeut 1 x)) d.toPinConst = evalDagExt (embed x) d := by
  have hg : ∀ (m : Nat) (hm : m < d.size),
      evalDagConstGate (embed (padNeut 1 x)) d.toPinConst m hm = evalDagExtGate (embed x) d m hm := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm
        have hr : ∀ (r : DagExtRef n m),
            evalDagConstRef (embed (padNeut 1 x)) d.toPinConst (Nat.le_of_lt hm) r.toPinConst =
            evalDagExtRef (embed x) d (Nat.le_of_lt hm) r := by
          intro r; cases r with
          | inp v f => simp [DagExtRef.toPinConst, evalDagConstRef, evalDagExtRef, embed, padNeut, v.isLt]
          | gate j f => simp only [DagExtRef.toPinConst, evalDagConstRef, evalDagExtRef]; rw [ih j.val j.isLt (Nat.lt_trans j.isLt hm)]
          | cBot => rfl
          | cTop => rfl
          | cNeut => simp [DagExtRef.toPinConst, evalDagConstRef, evalDagExtRef, embed, padNeut, embedAtom, Mk.invPBool]
        rw [evalDagConstGate_eq _ d.toPinConst ⟨m, hm⟩, evalDagExtGate_eq _ d ⟨m, hm⟩]
        change (if d.isJoin ⟨m, hm⟩ then
            Mk.join (evalDagConstRef (embed (padNeut 1 x)) d.toPinConst (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩).toPinConst)
                    (evalDagConstRef (embed (padNeut 1 x)) d.toPinConst (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩).toPinConst)
          else
            Mk.meet (evalDagConstRef (embed (padNeut 1 x)) d.toPinConst (Nat.le_of_lt hm) (d.lhs ⟨m, hm⟩).toPinConst)
                    (evalDagConstRef (embed (padNeut 1 x)) d.toPinConst (Nat.le_of_lt hm) (d.rhs ⟨m, hm⟩).toPinConst)) = _
        rw [hr (d.lhs ⟨m, hm⟩), hr (d.rhs ⟨m, hm⟩)]
  unfold evalDagConst evalDagExt
  change evalDagConstRef (embed (padNeut 1 x)) d.toPinConst (Nat.le_refl _) d.out.toPinConst = evalDagExtRef (embed x) d (Nat.le_refl _) d.out
  cases d.out with
  | inp v f => simp [DagExtRef.toPinConst, evalDagConstRef, evalDagExtRef, embed, padNeut, v.isLt]
  | gate j f => exact congrArg (Mk.invPBool f) (hg j.val j.isLt)
  | cBot => rfl
  | cTop => rfl
  | cNeut => simp [DagExtRef.toPinConst, evalDagConstRef, evalDagExtRef, embed, padNeut, embedAtom, Mk.invPBool]

theorem DagExt.toPinConst_isLeafP {n : Nat} {d : DagExt n} (h : d.IsLeafP) : d.toPinConst.IsLeafP := by
  have hr : ∀ {m : Nat} (r : DagExtRef n m), r.isLeafP → r.toPinConst.isLeafP := fun r h' => by
    cases r <;> exact h'
  exact ⟨fun i => ⟨hr _ (h.1 i).1, hr _ (h.1 i).2⟩, hr _ h.2⟩

/-- Eliminate `{⊥, ⊤}` from an exact `DagExt n` to obtain a pinned `Dag (n + 1)` with `p = 1`. -/
theorem elimBotTopDagExt {k n : Nat} (g : Cell k n) (d : DagExt n)
    (hd : IsExactGuardDagExt g d) :
    ∃ d' : Dag (n + 1), d'.size ≤ d.size ∧ (d.IsLeafP → d'.IsLeafP) ∧ IsExactGuardDagPin g 1 d' := by
  have h1 : evalDagConst (embed (padNeut 1 g.rep)) d.toPinConst ≠ .bot := by
    rw [d.toPinConst_eval, hd g.rep, cellOfWord_rep_eq g]; simp
  have h2 : evalDagConst (embed (padNeut 1 (fun _ : Fin n => (none : RAtom k)))) d.toPinConst ≠ .top := by
    rw [d.toPinConst_eval, hd (fun _ => none)]
    have hne := cellOfWord_none_ne g
    have hdis : g.disjointSupport (fun _ : Fin n => (none : RAtom k)) := fun _ _ => rfl
    simp [hne, hdis]
  obtain ⟨d', hsz, hlp, hev⟩ := elimBotTop_of_nonconst d.toPinConst
    (embed (padNeut 1 g.rep)) (embed (padNeut 1 (fun _ => none))) h1 h2
  refine ⟨d', hsz, fun h => hlp (d.toPinConst_isLeafP h), fun x => ?_⟩
  rw [hev k (embed (padNeut 1 x)), d.toPinConst_eval, hd x]

/-- **Theorem K3(a) (Exact `{⊥, ⊤, e}` Invariance for Unrestricted DAGs across ALL Signatures)**:
    `S_DAG^{⊥,⊤,e}(k, g) = S_DAG(k, g)` for every `k ≥ b ≥ 1` and every cell `g : Cell k n`. -/
theorem theorem_K3_const_e_invariance_unrestricted {k n : Nat} (g : Cell k n) :
    (∀ d : DagExt n, IsExactGuardDagExt g d → exactUnrestrictedDagSize g ≤ d.size) ∧
    (∀ S : Nat, (∃ d : DagExt n, IsExactGuardDagExt g d ∧ d.size ≤ S) ↔
                (∃ d : Dag n, IsExactGuardDag g d ∧ d.size ≤ S)) := by
  have hlo : ∀ d : DagExt n, IsExactGuardDagExt g d → exactUnrestrictedDagSize g ≤ d.size := by
    intro d hd
    obtain ⟨d', hsz, _, hd'⟩ := elimBotTopDagExt g d hd
    exact Nat.le_trans (theorem_I_lower_pin g d' hd') hsz
  refine ⟨hlo, fun S => ⟨?_, ?_⟩⟩
  · intro ⟨d, hd, hle⟩
    have := hlo d hd
    obtain ⟨d0, hd0, hsz0⟩ := (theorem_I_exact_unrestricted g).1
    exact ⟨d0, hd0, by omega⟩
  · intro ⟨d, hd, hle⟩
    exact ⟨d.toDagExt, fun x => (d.toDagExt_eval (embed x)).trans (hd x), hle⟩

/-- **Theorem K3(b) (`b = 1` `leaf-P` Invariance under `{⊥, ⊤, e}`)**:
    `S_DAG^{leaf-P, ⊥,⊤,e}(k, g) = S_DAG^{leaf-P}(k, g)` for every `b = 1` signature. -/
theorem theorem_K3_const_e_invariance_leafP_b1 {k n : Nat} (g : Cell k n) (hb : g.blocks = 1) :
    (∀ d : DagExt n, IsExactGuardDagExt g d → d.IsLeafP → exactLeafPB1Size g ≤ d.size) ∧
    (∀ S : Nat, (∃ d : DagExt n, IsExactGuardDagExt g d ∧ d.IsLeafP ∧ d.size ≤ S) ↔
                (∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size ≤ S)) := by
  have hlo : ∀ d : DagExt n, IsExactGuardDagExt g d → d.IsLeafP → exactLeafPB1Size g ≤ d.size := by
    intro d hd hlp
    obtain ⟨d', hsz, hlp', hd'⟩ := elimBotTopDagExt g d hd
    exact Nat.le_trans (theorem_J_b1_lower_pin g d' hd' (hlp' hlp) hb) hsz
  refine ⟨hlo, fun S => ⟨?_, ?_⟩⟩
  · intro ⟨d, hd, hlp, hle⟩
    have := hlo d hd hlp
    obtain ⟨d0, hd0, hlp0, hsz0⟩ := theorem_J_upper_b1 g hb
    exact ⟨d0, hd0, hlp0, by omega⟩
  · intro ⟨d, hd, hlp, hle⟩
    exact ⟨d.toDagExt, fun x => (d.toDagExt_eval (embed x)).trans (hd x), d.toDagExt_isLeafP hlp, hle⟩

/-- Explicit 12-gate boundary-safe `IsLeafP` `DagExt` witness for `b = 2, h = 0, m = 2`
    (Construction J2 with `.cNeut` replacing `E`). -/
def buildK3SepDag {n : Nat} (v0 v1 : Fin n) : DagExt n where
  size := 12
  isJoin i :=
    match i.val with
    | 0 | 1 | 2 | 6 | 8 | 11 => true
    | _ => false
  lhs i :=
    match h : i.val with
    | 0 => .inp v1 false
    | 1 => .inp v0 false
    | 2 => .inp v0 false
    | 3 => .gate ⟨1, by omega⟩ false
    | 4 => .gate ⟨3, by omega⟩ false
    | 5 => .inp v0 true
    | 6 => .cNeut
    | 7 => .inp v0 false
    | 8 => .gate ⟨7, by omega⟩ false
    | 9 => .inp v1 false
    | 10 => .inp v1 true
    | 11 => .gate ⟨9, by omega⟩ false
    | _ + 12 => absurd i.isLt (by omega)
  rhs i :=
    match h : i.val with
    | 0 => .inp v1 true
    | 1 => .inp v1 false
    | 2 => .inp v1 true
    | 3 => .gate ⟨2, by omega⟩ false
    | 4 => .gate ⟨0, by omega⟩ false
    | 5 => .gate ⟨4, by omega⟩ false
    | 6 => .gate ⟨5, by omega⟩ false
    | 7 => .gate ⟨6, by omega⟩ false
    | 8 => .gate ⟨5, by omega⟩ false
    | 9 => .gate ⟨8, by omega⟩ false
    | 10 => .gate ⟨8, by omega⟩ false
    | 11 => .gate ⟨10, by omega⟩ false
    | _ + 12 => absurd i.isLt (by omega)
  out := .gate ⟨11, by omega⟩ false

/-- **Theorem K3(c) (Strict Separation for `leaf-P` + `e` at `b = 2, h = 0, m = 2`)**:
    For every ambient rank `k ≥ 2` and every cell `g : Cell k n` with `b = 2, h = 0, m = 2`,
    there is an explicit **12-gate**, **constant-`e`-only** (`d.EOnly`), **boundary-safe**
    (`G(⊥^n) = ⊥`), `IsLeafP` `DagExt` exact guard strictly beating the constant-free `leaf-P`
    minimum `13` (strengthened to exact `11` gates for all `m = 2` and `2m + 6` for `m ≥ 3` in
    `RankAndDepth.theorem_F_leafP_const_e_exact`). -/
theorem theorem_K3_leafP_const_e_b2_h0_separation {k n : Nat} (g : Cell k n)
    (hb : g.blocks = 2) (hh : g.hLen = 0) (hm : g.mLen = 2) :
    ∃ d : DagExt n,
      IsExactGuardDagExt g d ∧ d.IsLeafP ∧ d.EOnly ∧
      evalDagExt (fun _ => (.bot : Mk k)) d = .bot ∧
      d.size = 12 ∧
      (∀ d0 : Dag n, IsExactGuardDag g d0 → d0.IsLeafP → d.size < d0.size) := by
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
  have hc0 : g.blockSize r0 = 1 := by have := g.blockSize_pos r0; have := g.blockSize_pos r1; omega
  have hc1 : g.blockSize r1 = 1 := by have := g.blockSize_pos r0; have := g.blockSize_pos r1; omega
  have hbl_eq : ∀ r : Fin g.blocks, g.blockSize r = 1 → g.blockList r = [g.repCoord r] := by
    intro r hc
    have hmem : g.repCoord r ∈ g.blockList r := List.mem_filter.mpr ⟨List.mem_finRange _, g.repCoord_inBlock r⟩
    cases hbl : g.blockList r with
    | nil => unfold Cell.blockSize at hc; rw [hbl] at hc; simp at hc
    | cons a tl =>
        cases tl with
        | cons _ _ => unfold Cell.blockSize at hc; rw [hbl] at hc; simp only [List.length_cons] at hc; omega
        | nil => rw [hbl] at hmem; cases hmem with | head => rfl | tail _ h => cases h
  let v0 := g.repCoord r0
  let v1 := g.repCoord r1
  let d := buildK3SepDag v0 v1
  -- Symbolic evaluation of `buildK3SepDag v0 v1` on any `y : Fin n → Mk k`!
  have hev : ∀ (y : Fin n → Mk k), evalDagExt y d =
      let u0 := y v0; let pu0 := Mk.invP u0
      let u1 := y v1; let pu1 := Mk.invP u1
      let t1 := Mk.join u1 pu1
      let c1 := Mk.join u0 u1
      let c2 := Mk.join u0 pu1
      let m' := Mk.meet (Mk.meet c1 c2) t1
      let q := Mk.meet pu0 m'
      let h1 := Mk.join .neut q
      let a := Mk.meet u0 h1
      let t0 := Mk.join a q
      Mk.join (Mk.meet u1 t0) (Mk.meet pu1 t0) := by
    intro y
    have g0 : evalDagExtGate y d 0 (by show 0 < 12; omega) = Mk.join (y v1) (Mk.invP (y v1)) := by
      rw [evalDagExtGate_eq y d ⟨0, by show 0 < 12; omega⟩]; rfl
    have g1 : evalDagExtGate y d 1 (by show 1 < 12; omega) = Mk.join (y v0) (y v1) := by
      rw [evalDagExtGate_eq y d ⟨1, by show 1 < 12; omega⟩]; rfl
    have g2 : evalDagExtGate y d 2 (by show 2 < 12; omega) = Mk.join (y v0) (Mk.invP (y v1)) := by
      rw [evalDagExtGate_eq y d ⟨2, by show 2 < 12; omega⟩]; rfl
    have g3 : evalDagExtGate y d 3 (by show 3 < 12; omega) = Mk.meet (Mk.join (y v0) (y v1)) (Mk.join (y v0) (Mk.invP (y v1))) := by
      rw [evalDagExtGate_eq y d ⟨3, by show 3 < 12; omega⟩]
      change Mk.meet (evalDagExtGate y d 1 (by show 1 < 12; omega)) (evalDagExtGate y d 2 (by show 2 < 12; omega)) = _
      rw [g1, g2]
    have g4 : evalDagExtGate y d 4 (by show 4 < 12; omega) = Mk.meet (Mk.meet (Mk.join (y v0) (y v1)) (Mk.join (y v0) (Mk.invP (y v1)))) (Mk.join (y v1) (Mk.invP (y v1))) := by
      rw [evalDagExtGate_eq y d ⟨4, by show 4 < 12; omega⟩]
      change Mk.meet (evalDagExtGate y d 3 (by show 3 < 12; omega)) (evalDagExtGate y d 0 (by show 0 < 12; omega)) = _
      rw [g3, g0]
    have g5 : evalDagExtGate y d 5 (by show 5 < 12; omega) = Mk.meet (Mk.invP (y v0)) (evalDagExtGate y d 4 (by show 4 < 12; omega)) := by
      rw [evalDagExtGate_eq y d ⟨5, by show 5 < 12; omega⟩]; rfl
    have g6 : evalDagExtGate y d 6 (by show 6 < 12; omega) = Mk.join .neut (evalDagExtGate y d 5 (by show 5 < 12; omega)) := by
      rw [evalDagExtGate_eq y d ⟨6, by show 6 < 12; omega⟩]; rfl
    have g7 : evalDagExtGate y d 7 (by show 7 < 12; omega) = Mk.meet (y v0) (evalDagExtGate y d 6 (by show 6 < 12; omega)) := by
      rw [evalDagExtGate_eq y d ⟨7, by show 7 < 12; omega⟩]; rfl
    have g8 : evalDagExtGate y d 8 (by show 8 < 12; omega) = Mk.join (evalDagExtGate y d 7 (by show 7 < 12; omega)) (evalDagExtGate y d 5 (by show 5 < 12; omega)) := by
      rw [evalDagExtGate_eq y d ⟨8, by show 8 < 12; omega⟩]; rfl
    have g9 : evalDagExtGate y d 9 (by show 9 < 12; omega) = Mk.meet (y v1) (evalDagExtGate y d 8 (by show 8 < 12; omega)) := by
      rw [evalDagExtGate_eq y d ⟨9, by show 9 < 12; omega⟩]; rfl
    have g10 : evalDagExtGate y d 10 (by show 10 < 12; omega) = Mk.meet (Mk.invP (y v1)) (evalDagExtGate y d 8 (by show 8 < 12; omega)) := by
      rw [evalDagExtGate_eq y d ⟨10, by show 10 < 12; omega⟩]; rfl
    have g11 : evalDagExtGate y d 11 (by show 11 < 12; omega) = Mk.join (evalDagExtGate y d 9 (by show 9 < 12; omega)) (evalDagExtGate y d 10 (by show 10 < 12; omega)) := by
      rw [evalDagExtGate_eq y d ⟨11, by show 11 < 12; omega⟩]; rfl
    unfold evalDagExt; change evalDagExtGate y d 11 (by show 11 < 12; omega) = _
    rw [g11, g10, g9, g8, g7, g6, g5, g4]
  have hlp : d.IsLeafP := by
    refine ⟨fun i => ?_, rfl⟩
    rcases i with ⟨iv, hiv⟩
    change iv < 12 at hiv
    match iv, hiv with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
        simp [d, buildK3SepDag, DagExtRef.isLeafP]
    | _ + 12, hm => exfalso; omega
  have heonly : d.EOnly := by
    refine ⟨fun i => ?_, trivial⟩
    rcases i with ⟨iv, hiv⟩
    change iv < 12 at hiv
    match iv, hiv with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
        simp [d, buildK3SepDag, DagExtRef.EOnly]
    | _ + 12, hm => exfalso; omega
  have hbot_safe : evalDagExt (fun _ => (.bot : Mk k)) d = .bot := by
    rw [hev]; simp [Mk.invP, Mk.join_self, Mk.meet_bot_left, Mk.join_bot_right, Mk.meet_bot_right]
  have hn2 : n = 2 := by have := g.hLen_add_mLen; omega
  have hv_ne : v0 ≠ v1 := fun h => hne01 (g.repCoord_inj h)
  have hall_v : ∀ i : Fin n, i = v0 ∨ i = v1 := fun i => by
    by_cases h0 : i = v0
    · exact Or.inl h0
    · right; apply Fin.ext
      have hne' : v0.val ≠ v1.val := fun h => hv_ne (Fin.ext h)
      have hni0 : i.val ≠ v0.val := fun h => h0 (Fin.ext h)
      omega
  have hg_v0 : g.rep v0 = some (g.blockOrbit r0, false) := g.repCoord_val r0
  have hg_v1 : g.rep v1 = some (g.blockOrbit r1, false) := g.repCoord_val r1
  have hgo_ne : g.blockOrbit r0 ≠ g.blockOrbit r1 := fun h =>
    hne01 (Fin.ext (by have := congrArg Fin.val h; dsimp [Cell.blockOrbit] at this; exact this))
  refine ⟨d, ?_, hlp, heonly, hbot_safe, rfl, fun d0 hd0 hlp0 => ?_⟩
  · -- Exactness of `d = buildK3SepDag v0 v1` via direct 2-coordinate case split on `(x v0, x v1)`!
    intro x
    rw [hev]; dsimp only
    cases hx0 : x v0 with
    | none =>
        cases hx1 : x v1 with
        | none =>
            have hdis : g.disjointSupport x := fun i _ => by
              rcases hall_v i with rfl | rfl; exact hx0; exact hx1
            have hnm : cellOfWord x ≠ some g := fun h => by
              have hsc := (word_matches_unique_cell x g).mp h
              have := (hsc.1 v0).mp hx0; rw [hg_v0] at this; cases this
            simp only [hnm, hdis, ite_false, ite_true, embed, hx0, hx1, embedAtom, Mk.invP, Mk.join_self, Mk.meet_self]
        | some ob1 =>
            rcases ob1 with ⟨o1, s1⟩
            have hnm : cellOfWord x ≠ some g := fun h => by
              have hsc := (word_matches_unique_cell x g).mp h
              have := (hsc.1 v0).mp hx0; rw [hg_v0] at this; cases this
            have hnd : ¬ g.disjointSupport x := fun h => by
              have := h v1 (g.repCoord_inB_false r1); rw [hx1] at this; cases this
            simp only [hnm, hnd, ite_false, embed, hx0, hx1, embedAtom, Mk.invP]
            have h11 : Mk.atom o1 s1 ≠ .atom o1 (!s1) := by intro h; injection h with _ hs; cases s1 <;> cases hs
            rw [Mk.join_ne_atoms (.atom o1 s1) (.atom o1 (!s1)) trivial trivial h11,
                Mk.join_ne_atoms .neut (.atom o1 s1) trivial trivial (fun h => nomatch h),
                Mk.join_ne_atoms .neut (.atom o1 (!s1)) trivial trivial (fun h => nomatch h),
                Mk.meet_self, Mk.meet_self, Mk.meet_top_right, Mk.join_self, Mk.meet_self, Mk.join_self,
                Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => nomatch h),
                Mk.meet_ne_atoms (.atom o1 (!s1)) .neut trivial trivial (fun h => nomatch h), Mk.join_self]
    | some ob0 =>
        rcases ob0 with ⟨o0, s0⟩
        cases hx1 : x v1 with
        | none =>
            have hnm : cellOfWord x ≠ some g := fun h => by
              have hsc := (word_matches_unique_cell x g).mp h
              have := (hsc.1 v1).mp hx1; rw [hg_v1] at this; cases this
            have hnd : ¬ g.disjointSupport x := fun h => by
              have := h v0 (g.repCoord_inB_false r0); rw [hx0] at this; cases this
            simp only [hnm, hnd, ite_false, embed, hx0, hx1, embedAtom, Mk.invP]
            rw [Mk.join_ne_atoms (.atom o0 s0) .neut trivial trivial (fun h => nomatch h),
                Mk.meet_self, Mk.join_self, Mk.join_self, Mk.meet_top_left,
                Mk.meet_ne_atoms (.atom o0 (!s0)) .neut trivial trivial (fun h => nomatch h),
                Mk.join_bot_right, Mk.join_bot_right,
                Mk.meet_ne_atoms (.atom o0 s0) .neut trivial trivial (fun h => nomatch h),
                Mk.meet_bot_right]
        | some ob1 =>
            rcases ob1 with ⟨o1, s1⟩
            by_cases ho_eq : o0 = o1
            · subst ho_eq
              have hnm : cellOfWord x ≠ some g := fun h => by
                have hsc := (word_matches_unique_cell x g).mp h
                exact hgo_ne ((hsc.2 v0 v1 o0 o0 s0 s1 (g.blockOrbit r0) (g.blockOrbit r1) false false hx0 hx1 hg_v0 hg_v1).1.mp rfl)
              have hnd : ¬ g.disjointSupport x := fun h => by
                have := h v0 (g.repCoord_inB_false r0); rw [hx0] at this; cases this
              simp only [hnm, hnd, ite_false, embed, hx0, hx1, embedAtom, Mk.invP]
              have h00 : Mk.atom o0 s0 ≠ .atom o0 (!s0) := by intro h; injection h with _ hs; cases s0 <;> cases hs
              have h11 : Mk.atom o0 s1 ≠ .atom o0 (!s1) := by intro h; injection h with _ hs; cases s1 <;> cases hs
              have hM : Mk.meet (Mk.join (Mk.atom o0 s0) (Mk.atom o0 s1))
                                (Mk.join (Mk.atom o0 s0) (Mk.atom o0 (!s1))) = .atom o0 s0 := by
                by_cases hs : s0 = s1
                · subst hs; rw [Mk.join_self, Mk.join_ne_atoms (.atom o0 s0) (.atom o0 (!s0)) trivial trivial h00, Mk.meet_top_right]
                · have hs1 : s1 = !s0 := by cases s0 <;> cases s1 <;> first | rfl | exact absurd rfl hs
                  subst hs1; simp only [Bool.not_not]
                  rw [Mk.join_ne_atoms (.atom o0 s0) (.atom o0 (!s0)) trivial trivial h00, Mk.join_self, Mk.meet_top_left]
              rw [hM, Mk.join_ne_atoms (.atom o0 s1) (.atom o0 (!s1)) trivial trivial h11, Mk.meet_top_right,
                  Mk.meet_ne_atoms (.atom o0 (!s0)) (.atom o0 s0) trivial trivial h00.symm,
                  Mk.join_bot_right, Mk.join_bot_right,
                  Mk.meet_ne_atoms (.atom o0 s0) .neut trivial trivial (fun h' => nomatch h'),
                  Mk.meet_bot_right, Mk.meet_bot_right, Mk.join_self]
            · have hsc : SameCell x g.rep := by
                refine ⟨fun i => ?_, fun i j oi oj bi bj oi' oj' bi' bj' hi hj hi' hj' => ?_⟩
                · rcases hall_v i with rfl | rfl
                  · simp [hx0, hg_v0]
                  · simp [hx1, hg_v1]
                · rcases hall_v i with rfl | rfl <;> rcases hall_v j with rfl | rfl
                  · rw [hx0] at hi hj; rw [hg_v0] at hi' hj'
                    injection hi with p1; injection p1 with ho1 hb1
                    injection hj with p2; injection p2 with ho2 hb2
                    injection hi' with p3; injection p3 with ho3 hb3
                    injection hj' with p4; injection p4 with ho4 hb4
                    subst ho1; subst hb1; subst ho2; subst hb2; subst ho3; subst hb3; subst ho4; subst hb4
                    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
                  · rw [hx0] at hi; rw [hx1] at hj; rw [hg_v0] at hi'; rw [hg_v1] at hj'
                    injection hi with p1; injection p1 with ho1 _
                    injection hj with p2; injection p2 with ho2 _
                    injection hi' with p3; injection p3 with ho3 _
                    injection hj' with p4; injection p4 with ho4 _
                    subst ho1; subst ho2; subst ho3; subst ho4
                    exact ⟨⟨fun h => absurd h ho_eq, fun h => absurd h hgo_ne⟩, fun h => absurd h ho_eq⟩
                  · rw [hx1] at hi; rw [hx0] at hj; rw [hg_v1] at hi'; rw [hg_v0] at hj'
                    injection hi with p1; injection p1 with ho1 _
                    injection hj with p2; injection p2 with ho2 _
                    injection hi' with p3; injection p3 with ho3 _
                    injection hj' with p4; injection p4 with ho4 _
                    subst ho1; subst ho2; subst ho3; subst ho4
                    exact ⟨⟨fun h => absurd h.symm ho_eq, fun h => absurd h.symm hgo_ne⟩, fun h => absurd h.symm ho_eq⟩
                  · rw [hx1] at hi hj; rw [hg_v1] at hi' hj'
                    injection hi with p1; injection p1 with ho1 hb1
                    injection hj with p2; injection p2 with ho2 hb2
                    injection hi' with p3; injection p3 with ho3 hb3
                    injection hj' with p4; injection p4 with ho4 hb4
                    subst ho1; subst hb1; subst ho2; subst hb2; subst ho3; subst hb3; subst ho4; subst hb4
                    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
              have hmatch : cellOfWord x = some g := (word_matches_unique_cell x g).mpr hsc
              simp only [hmatch, ite_true, embed, hx0, hx1, embedAtom, Mk.invP]
              have h00 : Mk.atom o0 s0 ≠ .atom o0 (!s0) := by intro h; injection h with _ hs; cases s0 <;> cases hs
              have h11 : Mk.atom o1 s1 ≠ .atom o1 (!s1) := by intro h; injection h with _ hs; cases s1 <;> cases hs
              have h01 : Mk.atom o0 s0 ≠ .atom o1 s1 := by intro h; injection h with ho _; exact ho_eq ho
              have h01' : Mk.atom o0 s0 ≠ .atom o1 (!s1) := by intro h; injection h with ho _; exact ho_eq ho
              rw [Mk.join_ne_atoms (.atom o1 s1) (.atom o1 (!s1)) trivial trivial h11,
                  Mk.join_ne_atoms (.atom o0 s0) (.atom o1 s1) trivial trivial h01,
                  Mk.join_ne_atoms (.atom o0 s0) (.atom o1 (!s1)) trivial trivial h01',
                  Mk.meet_self, Mk.meet_self, Mk.meet_top_right,
                  Mk.join_ne_atoms .neut (.atom o0 (!s0)) trivial trivial (fun h => nomatch h),
                  Mk.meet_top_right, Mk.join_ne_atoms (.atom o0 s0) (.atom o0 (!s0)) trivial trivial h00,
                  Mk.meet_top_right, Mk.meet_top_right,
                  Mk.join_ne_atoms (.atom o1 s1) (.atom o1 (!s1)) trivial trivial h11]
  · -- Strictly beats every constant-free `IsLeafP` guard DAG (`12 < 13 ≤ d0.size`).
    have hge := (theorem_J_b2_h0_exact g hb hh).1 d0 hd0 hlp0
    unfold exactLeafPB2H0Size at hge; simp only [hm, ite_true] at hge
    change 12 < d0.size; omega

end OddFlatCircuitComplexity
