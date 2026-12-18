/-
  OddFlatCircuitComplexity.Cells — Canonical signed orbit partitions via
  Restricted Growth Strings (RGS), computable `cellOfWord`, block lists,
  block representatives `repCoord`, partition-size identities, and cell
  characterization helpers.

  `SameCell`, `rgsCheckAux`, `Cell`, `Cell.inB`, `Cell.supp`, `Cell.isEven`,
  `Cell.isMixed`, `Cell.disjointSupport`, `Cell.repCoord`, `Cell.suppList`,
  `Cell.neutralList`, `Cell.blockList`, `Cell.blockSize`, `Cell.coordSign`,
  `normalizeWord`, and `cellOfWord` match Release #24 v1.0.1
  (DOI: 10.5281/zenodo.25265560) and Release #28 v1.0.0
  (DOI: 10.5281/zenodo.25371940) verbatim.

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatCircuitComplexity.Carrier

namespace OddFlatCircuitComplexity

/-! ### 1. Constructive `DecidableEq` on `Word` and `SameCell` relation -/

instance instDecEqBoolFn {n : Nat} : DecidableEq (Fin n → Bool) := fun f g =>
  if h : (List.finRange n).all (fun i => f i == g i) = true then
    isTrue (funext fun i => beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i)))
  else
    isFalse fun heq => h (List.all_eq_true.mpr fun i _ => beq_iff_eq.mpr (congrFun heq i))

instance instDecEqWord {k n : Nat} : DecidableEq (Word k n) := fun x y =>
  if h : (List.finRange n).all (fun i => decide (x i = y i)) = true then
    isTrue (funext fun i => decide_eq_true_iff.mp (List.all_eq_true.mp h i (List.mem_finRange i)))
  else
    isFalse fun heq => h (List.all_eq_true.mpr fun i _ => decide_eq_true_iff.mpr (congrFun heq i))

def SameCell {k n : Nat} (x y : Word k n) : Prop :=
  (∀ i : Fin n, x i = none ↔ y i = none) ∧
  (∀ i j : Fin n, ∀ oi oj bi bj oi' oj' bi' bj',
    x i = some (oi, bi) → x j = some (oj, bj) →
    y i = some (oi', bi') → y j = some (oj', bj') →
    (oi = oj ↔ oi' = oj') ∧ (oi = oj → (bi = bj ↔ bi' = bj')))

theorem sameCell_refl {k n : Nat} (w : Word k n) : SameCell w w :=
  ⟨fun _ => Iff.rfl, fun _ _ _ _ _ _ _ _ _ _ h1 h2 h1' h2' => by
    rw [h1] at h1'; rw [h2] at h2'
    injection h1' with hp1; injection hp1 with ho1 hb1
    injection h2' with hp2; injection hp2 with ho2 hb2
    subst ho1; subst hb1; subst ho2; subst hb2
    exact ⟨Iff.rfl, fun _ => Iff.rfl⟩⟩

/-! ### 2. Canonical RGS `Cell` representation -/

def rgsCheckAux {k n : Nat} (w : Word k n) : List (Fin n) → Nat → Option Nat
  | [], nb => some nb
  | i :: is, nb =>
      match w i with
      | none => rgsCheckAux w is nb
      | some (o, b) =>
          if o.val < nb then rgsCheckAux w is nb
          else if o.val = nb ∧ b = false then rgsCheckAux w is (nb + 1)
          else none

structure Cell (k n : Nat) where
  rep         : Word k n
  blocks      : Nat
  hblocks_pos : 0 < blocks
  hrgs        : rgsCheckAux rep (List.finRange n) 0 = some blocks

theorem Cell.ext {k n : Nat} {g1 g2 : Cell k n} (h : g1.rep = g2.rep) : g1 = g2 := by
  cases g1 with
  | mk rep1 b1 hp1 hr1 =>
      cases g2 with
      | mk rep2 b2 hp2 hr2 =>
          dsimp only at h; subst h
          have hb : b1 = b2 := Option.some.inj (hr1.symm.trans hr2)
          subst hb; rfl

instance instDecEqCell {k n : Nat} : DecidableEq (Cell k n) := fun g1 g2 =>
  if h : g1.rep = g2.rep then isTrue (Cell.ext h)
  else isFalse fun heq => h (congrArg Cell.rep heq)

def Cell.inB {k n : Nat} (g : Cell k n) (i : Fin n) : Bool := (g.rep i).isNone
def Cell.supp {k n : Nat} (g : Cell k n) (i : Fin n) : Bool := !(g.inB i)
def Cell.isEven {k n : Nat} (g : Cell k n) : Bool := (List.finRange n).all (fun i => !g.inB i)
def Cell.isMixed {k n : Nat} (g : Cell k n) : Bool := !g.isEven

def Cell.disjointSupport {k n : Nat} (g : Cell k n) (x : Word k n) : Prop :=
  ∀ j : Fin n, g.inB j = false → x j = none

instance instDecDisjointSupport {k n : Nat} (g : Cell k n) (x : Word k n) :
    Decidable (g.disjointSupport x) :=
  if h : (List.finRange n).all (fun j => g.inB j || (x j).isNone) = true then
    isTrue fun j hj => by
      have hall := List.all_eq_true.mp h j (List.mem_finRange j)
      rw [hj] at hall; cases hxj : x j <;> simp_all
  else
    isFalse fun hdisj => h (List.all_eq_true.mpr fun j _ => by
      cases hj : g.inB j <;> simp [hdisj j, hj])

def Cell.suppList {k n : Nat} (g : Cell k n) : List (Fin n) :=
  (List.finRange n).filter (fun i => !(g.inB i))

def Cell.neutralList {k n : Nat} (g : Cell k n) : List (Fin n) :=
  (List.finRange n).filter (fun i => g.inB i)

def Cell.hLen {k n : Nat} (g : Cell k n) : Nat := g.neutralList.length
def Cell.mLen {k n : Nat} (g : Cell k n) : Nat := g.suppList.length

def Cell.inBlock {k n : Nat} (g : Cell k n) (r : Fin g.blocks) (i : Fin n) : Bool :=
  match g.rep i with
  | some (o, _) => decide (o.val = r.val)
  | none => false

def Cell.blockList {k n : Nat} (g : Cell k n) (r : Fin g.blocks) : List (Fin n) :=
  (List.finRange n).filter (g.inBlock r)

def Cell.blockSize {k n : Nat} (g : Cell k n) (r : Fin g.blocks) : Nat :=
  (g.blockList r).length

def Cell.coordSign {k n : Nat} (g : Cell k n) (i : Fin n) : Bool :=
  match g.rep i with
  | some (_, s) => s
  | none => false

/-! ### 3. Properties of `rgsCheckAux` and block representatives -/

private theorem rgsCheckAux_mono {k n : Nat} (w : Word k n) :
    (l : List (Fin n)) → (nb r : Nat) → rgsCheckAux w l nb = some r → nb ≤ r
  | [], _, _, h => by injection h with heq; omega
  | i :: is, nb, r, h => by
      unfold rgsCheckAux at h
      cases hwi : w i with
      | none => rw [hwi] at h; exact rgsCheckAux_mono w is nb r h
      | some ob =>
          rcases ob with ⟨_, _⟩; rw [hwi] at h; dsimp only at h
          split at h
          · exact rgsCheckAux_mono w is nb r h
          · split at h
            · have := rgsCheckAux_mono w is (nb + 1) r h; omega
            · cases h

theorem rgsCheckAux_orbit_lt {k n : Nat} (w : Word k n) :
    (l : List (Fin n)) → (nb r : Nat) → rgsCheckAux w l nb = some r →
    ∀ i ∈ l, ∀ o b, w i = some (o, b) → o.val < r
  | [], _, _, _, _, hm, _, _, _ => by cases hm
  | a :: as, nb, r, h, i, hi, o, b, hwi => by
      unfold rgsCheckAux at h
      cases hwa : w a with
      | none =>
          rw [hwa] at h
          cases hi with
          | head => rw [hwa] at hwi; cases hwi
          | tail _ hm => exact rgsCheckAux_orbit_lt w as nb r h i hm o b hwi
      | some oba =>
          rcases oba with ⟨oa, ba⟩; rw [hwa] at h; dsimp only at h
          by_cases hlt : oa.val < nb
          · simp only [hlt, ite_true] at h
            cases hi with
            | head =>
                rw [hwa] at hwi; injection hwi with h1; injection h1 with ho _
                have := rgsCheckAux_mono w as nb r h; rw [← ho]; omega
            | tail _ hm => exact rgsCheckAux_orbit_lt w as nb r h i hm o b hwi
          · simp only [hlt, ite_false] at h
            by_cases heq : oa.val = nb ∧ ba = false
            · simp only [heq, and_self, ite_true] at h
              cases hi with
              | head =>
                  rw [hwa] at hwi; injection hwi with h1; injection h1 with ho _
                  have := rgsCheckAux_mono w as (nb + 1) r h; rw [← ho]; omega
              | tail _ hm => exact rgsCheckAux_orbit_lt w as (nb + 1) r h i hm o b hwi
            · simp only [heq, ite_false] at h; cases h

theorem rgsCheckAux_exists_rep {k n : Nat} (w : Word k n) :
    (l : List (Fin n)) → (nb r : Nat) → rgsCheckAux w l nb = some r →
    ∀ b : Nat, nb ≤ b → b < r →
    ∃ i ∈ l, ∃ o : Fin k, o.val = b ∧ w i = some (o, false)
  | [], _, _, h, _, hle, hlt => by injection h with heq; exfalso; omega
  | a :: as, nb, r, h, b, hle, hlt => by
      unfold rgsCheckAux at h
      cases hwa : w a with
      | none =>
          rw [hwa] at h
          obtain ⟨i, hi, o, ho, hwi⟩ := rgsCheckAux_exists_rep w as nb r h b hle hlt
          exact ⟨i, List.Mem.tail _ hi, o, ho, hwi⟩
      | some oba =>
          rcases oba with ⟨oa, ba⟩; rw [hwa] at h; dsimp only at h
          by_cases h1 : oa.val < nb
          · simp only [h1, ite_true] at h
            obtain ⟨i, hi, o, ho, hwi⟩ := rgsCheckAux_exists_rep w as nb r h b hle hlt
            exact ⟨i, List.Mem.tail _ hi, o, ho, hwi⟩
          · simp only [h1, ite_false] at h
            by_cases h2 : oa.val = nb ∧ ba = false
            · simp only [h2, and_self, ite_true] at h
              by_cases hbn : b = nb
              · exact ⟨a, List.Mem.head _, oa, h2.1.trans hbn.symm, by rw [hwa, h2.2]⟩
              · obtain ⟨i, hi, o, ho, hwi⟩ :=
                  rgsCheckAux_exists_rep w as (nb + 1) r h b (by omega) hlt
                exact ⟨i, List.Mem.tail _ hi, o, ho, hwi⟩
            · simp only [h2, ite_false] at h; cases h

theorem Cell.orbit_lt_blocks {k n : Nat} (g : Cell k n) (i : Fin n) (o : Fin k) (s : Bool)
    (h : g.rep i = some (o, s)) : o.val < g.blocks :=
  rgsCheckAux_orbit_lt g.rep (List.finRange n) 0 g.blocks g.hrgs i (List.mem_finRange i) o s h

theorem nonfixed_block_count_le {k n : Nat} (g : Cell k n) : g.blocks ≤ k := by
  have hb : g.blocks - 1 < g.blocks := by have := g.hblocks_pos; omega
  obtain ⟨_, _, o, ho, _⟩ :=
    rgsCheckAux_exists_rep g.rep (List.finRange n) 0 g.blocks g.hrgs (g.blocks - 1) (Nat.zero_le _) hb
  have := o.isLt; omega

private def findBlockCoord {k n : Nat} (w : Word k n) (b : Nat) : List (Fin n) → Option (Fin n)
  | [] => none
  | i :: is =>
      match w i with
      | some (o, false) => if o.val = b then some i else findBlockCoord w b is
      | _ => findBlockCoord w b is

private theorem findBlockCoord_spec {k n : Nat} (w : Word k n) (b : Nat) :
    (l : List (Fin n)) →
    (∃ i ∈ l, ∃ o : Fin k, o.val = b ∧ w i = some (o, false)) →
    ∃ i : Fin n, findBlockCoord w b l = some i ∧ ∃ o : Fin k, o.val = b ∧ w i = some (o, false)
  | [], ⟨_, hm, _⟩ => by cases hm
  | a :: as, hex => by
      unfold findBlockCoord
      cases hwa : w a with
      | none =>
          obtain ⟨i, hi, o, ho, hwi⟩ := hex
          cases hi with
          | head => rw [hwa] at hwi; cases hwi
          | tail _ hm => exact findBlockCoord_spec w b as ⟨i, hm, o, ho, hwi⟩
      | some oba =>
          rcases oba with ⟨oa, ba⟩
          cases ba with
          | true =>
              obtain ⟨i, hi, o, ho, hwi⟩ := hex
              cases hi with
              | head => rw [hwa] at hwi; cases hwi
              | tail _ hm => exact findBlockCoord_spec w b as ⟨i, hm, o, ho, hwi⟩
          | false =>
              dsimp only
              by_cases ho : oa.val = b
              · simp only [ho, ite_true]; exact ⟨a, rfl, oa, ho, hwa⟩
              · simp only [ho, ite_false]
                obtain ⟨i, hi, o, ho', hwi⟩ := hex
                cases hi with
                | head =>
                    rw [hwa] at hwi; injection hwi with h1; injection h1 with hoa _
                    rw [hoa] at ho; exact absurd ho' ho
                | tail _ hm => exact findBlockCoord_spec w b as ⟨i, hm, o, ho', hwi⟩

def Cell.repCoord {k n : Nat} (g : Cell k n) (b : Fin g.blocks) : Fin n :=
  match h : findBlockCoord g.rep b.val (List.finRange n) with
  | some i => i
  | none =>
      absurd h (by
        obtain ⟨i, hi, _⟩ := findBlockCoord_spec g.rep b.val (List.finRange n)
          (rgsCheckAux_exists_rep g.rep (List.finRange n) 0 g.blocks g.hrgs b.val (Nat.zero_le _) b.isLt)
        rw [hi]; intro hc; cases hc)

theorem Cell.repCoord_val {k n : Nat} (g : Cell k n) (b : Fin g.blocks) :
    g.rep (g.repCoord b) =
      some (⟨b.val, Nat.lt_of_lt_of_le b.isLt (nonfixed_block_count_le g)⟩, false) := by
  unfold Cell.repCoord
  obtain ⟨i, hi, o, ho, hwi⟩ := findBlockCoord_spec g.rep b.val (List.finRange n)
    (rgsCheckAux_exists_rep g.rep (List.finRange n) 0 g.blocks g.hrgs b.val (Nat.zero_le _) b.isLt)
  split
  · rename_i i' hi'
    have hii : i' = i := Option.some.inj (hi'.symm.trans hi)
    subst hii; rw [hwi]; congr 1; exact Prod.ext (Fin.ext ho) rfl
  · rename_i hnone; rw [hi] at hnone; cases hnone

theorem Cell.repCoord_inBlock {k n : Nat} (g : Cell k n) (b : Fin g.blocks) :
    g.inBlock b (g.repCoord b) = true := by
  simp [Cell.inBlock, g.repCoord_val b]

theorem Cell.repCoord_inB_false {k n : Nat} (g : Cell k n) (b : Fin g.blocks) :
    g.inB (g.repCoord b) = false := by
  simp [Cell.inB, g.repCoord_val b]

theorem Cell.repCoord_sign {k n : Nat} (g : Cell k n) (b : Fin g.blocks) :
    g.coordSign (g.repCoord b) = false := by
  simp [Cell.coordSign, g.repCoord_val b]

theorem Cell.repCoord_inj {k n : Nat} (g : Cell k n) {b1 b2 : Fin g.blocks}
    (h : g.repCoord b1 = g.repCoord b2) : b1 = b2 := by
  have h1 := g.repCoord_val b1; rw [h, g.repCoord_val b2] at h1
  injection h1 with hp; injection hp with ho _
  exact Fin.ext (congrArg (fun z : Fin k => z.val) ho).symm

def Cell.j0 {k n : Nat} (g : Cell k n) : Fin n := g.repCoord ⟨0, g.hblocks_pos⟩

theorem Cell.hj0 {k n : Nat} (g : Cell k n) : g.inB g.j0 = false :=
  g.repCoord_inB_false ⟨0, g.hblocks_pos⟩

/-- Orbit index in `Fin k` associated with block `r : Fin g.blocks`. -/
def Cell.blockOrbit {k n : Nat} (g : Cell k n) (r : Fin g.blocks) : Fin k :=
  ⟨r.val, Nat.lt_of_lt_of_le r.isLt (nonfixed_block_count_le g)⟩

/-- Every non-fixed atom produced at `g.rep` has orbit index `< g.blocks`. -/
def InRgExt {k n : Nat} (g : Cell k n) : Mk k → Prop
  | .bot      => True
  | .top      => True
  | .neut     => True
  | .atom o _ => o.val < g.blocks

/-! ### 4. Computable cell normalization `cellOfWord` -/

def buildOrbitReps {k n : Nat} (x : Word k n) : List (Fin n) → List (Fin n) → List (Fin n)
  | [], acc => acc
  | i :: is, acc =>
      match x i with
      | none => buildOrbitReps x is acc
      | some (o, _) =>
          if acc.any (fun r => match x r with | some (o', _) => decide (o' = o) | none => false)
          then buildOrbitReps x is acc
          else buildOrbitReps x is (acc ++ [i])

def orbitReps {k n : Nat} (x : Word k n) : List (Fin n) :=
  buildOrbitReps x (List.finRange n) []

private theorem buildOrbitReps_prefix {k n : Nat} (x : Word k n) :
    (l acc : List (Fin n)) → ∃ suf, buildOrbitReps x l acc = acc ++ suf
  | [], _ => ⟨[], by simp [buildOrbitReps]⟩
  | i :: is, acc => by
      unfold buildOrbitReps
      cases x i with
      | none => exact buildOrbitReps_prefix x is acc
      | some _ =>
          dsimp only; split
          · exact buildOrbitReps_prefix x is acc
          · obtain ⟨suf, hsuf⟩ := buildOrbitReps_prefix x is (acc ++ [i])
            exact ⟨i :: suf, by rw [hsuf, List.append_assoc]; rfl⟩

private theorem buildOrbitReps_nonnone {k n : Nat} (x : Word k n) :
    (l acc : List (Fin n)) → (∀ r ∈ acc, x r ≠ none) →
    ∀ r ∈ buildOrbitReps x l acc, x r ≠ none
  | [], _, h => h
  | i :: is, acc, h => by
      unfold buildOrbitReps
      cases hxi : x i with
      | none => exact buildOrbitReps_nonnone x is acc h
      | some _ =>
          dsimp only; split
          · exact buildOrbitReps_nonnone x is acc h
          · refine buildOrbitReps_nonnone x is (acc ++ [i]) fun r hr => ?_
            rcases List.mem_append.mp hr with ha | hb
            · exact h r ha
            · cases hb with
              | head => rw [hxi]; intro hc; cases hc
              | tail _ hm => cases hm

private theorem buildOrbitReps_distinct {k n : Nat} (x : Word k n) :
    (l acc : List (Fin n)) →
    acc.Pairwise (fun r1 r2 => ∀ o1 b1 o2 b2, x r1 = some (o1, b1) → x r2 = some (o2, b2) → o1 ≠ o2) →
    (buildOrbitReps x l acc).Pairwise
      (fun r1 r2 => ∀ o1 b1 o2 b2, x r1 = some (o1, b1) → x r2 = some (o2, b2) → o1 ≠ o2)
  | [], _, h => h
  | i :: is, acc, h => by
      unfold buildOrbitReps
      cases hxi : x i with
      | none => exact buildOrbitReps_distinct x is acc h
      | some ob =>
          rcases ob with ⟨o, _⟩; dsimp only
          by_cases hany : acc.any (fun r => match x r with | some (o', _) => decide (o' = o) | none => false) = true
          · simp only [hany, ite_true]; exact buildOrbitReps_distinct x is acc h
          · simp only [hany, Bool.false_eq_true, ite_false]
            apply buildOrbitReps_distinct x is (acc ++ [i])
            refine List.pairwise_append.mpr ⟨h, List.pairwise_singleton _ _, ?_⟩
            intro r hr y hy o1 _ o2 _ h1 h2 heq
            cases hy with
            | head =>
                rw [hxi] at h2; injection h2 with h2'; injection h2' with ho2 _
                exact hany (List.any_eq_true.mpr ⟨r, hr, by rw [h1]; exact decide_eq_true_iff.mpr (heq.trans ho2.symm)⟩)
            | tail _ hm => cases hm

private theorem buildOrbitReps_covers {k n : Nat} (x : Word k n) :
    (l acc : List (Fin n)) → ∀ i ∈ l, ∀ o b, x i = some (o, b) →
    ∃ r ∈ buildOrbitReps x l acc, ∃ br, x r = some (o, br)
  | [], _, _, hm, _, _, _ => by cases hm
  | a :: as, acc, i, hi, o, b, hxi => by
      unfold buildOrbitReps
      cases hxa : x a with
      | none =>
          cases hi with
          | head => rw [hxa] at hxi; cases hxi
          | tail _ hm => exact buildOrbitReps_covers x as acc i hm o b hxi
      | some oba =>
          rcases oba with ⟨oa, ba⟩; dsimp only
          by_cases hany : acc.any (fun r => match x r with | some (o', _) => decide (o' = oa) | none => false) = true
          · simp only [hany, ite_true]
            cases hi with
            | head =>
                rw [hxa] at hxi; injection hxi with h1; injection h1 with hoa _
                obtain ⟨r, hr, hmatch⟩ := List.any_eq_true.mp hany
                obtain ⟨suf, hsuf⟩ := buildOrbitReps_prefix x as acc
                cases hxr : x r with
                | none => rw [hxr] at hmatch; cases hmatch
                | some obr =>
                    rw [hxr] at hmatch
                    have hor : obr.1 = o := (decide_eq_true_iff.mp hmatch).trans hoa
                    exact ⟨r, by rw [hsuf]; exact List.mem_append_left suf hr, obr.2, by rw [hxr, ← hor]⟩
            | tail _ hm => exact buildOrbitReps_covers x as acc i hm o b hxi
          · simp only [hany, Bool.false_eq_true, ite_false]
            cases hi with
            | head =>
                rw [hxa] at hxi; injection hxi with h1; injection h1 with hoa _
                obtain ⟨suf, hsuf⟩ := buildOrbitReps_prefix x as (acc ++ [a])
                exact ⟨a, by rw [hsuf]; exact List.mem_append_left suf (List.mem_append_right acc (List.Mem.head _)),
                       ba, by rw [hxa, hoa]⟩
            | tail _ hm => exact buildOrbitReps_covers x as (acc ++ [a]) i hm o b hxi

private theorem orbitReps_length_le_k {k n : Nat} (x : Word k n) : (orbitReps x).length ≤ k := by
  cases h : orbitReps x with
  | nil => exact Nat.zero_le k
  | cons r0 _ =>
      have hr0_nn := buildOrbitReps_nonnone x (List.finRange n) [] (fun _ hm => by cases hm) r0
        (by change r0 ∈ orbitReps x; rw [h]; exact List.Mem.head _)
      have hkpos : 0 < k := by
        cases hxr0 : x r0 with
        | none => exact absurd hxr0 hr0_nn
        | some ob => exact Nat.lt_of_le_of_lt (Nat.zero_le _) ob.1.isLt
      let orbOf (r : Fin n) : Fin k := match x r with | some (o, _) => o | none => ⟨0, hkpos⟩
      have hgen : ∀ l : List (Fin n),
          l.Pairwise (fun r1 r2 => ∀ o1 b1 o2 b2, x r1 = some (o1, b1) → x r2 = some (o2, b2) → o1 ≠ o2) →
          (∀ r ∈ l, x r ≠ none) → (l.map orbOf).Nodup := by
        intro l hl hlnn; induction l with
        | nil => exact List.Pairwise.nil
        | cons a as ih =>
            rcases List.pairwise_cons.mp hl with ⟨ha, has⟩
            refine List.pairwise_cons.mpr ⟨?_, ih has (fun r hr => hlnn r (List.Mem.tail _ hr))⟩
            intro z hz heq; rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
            cases h1 : x a with
            | none => exact hlnn a (List.Mem.head _) h1
            | some ob1 =>
                cases h2 : x r with
                | none => exact hlnn r (List.Mem.tail _ hr) h2
                | some ob2 =>
                    simp only [orbOf, h1, h2] at heq
                    exact ha r hr ob1.1 ob1.2 ob2.1 ob2.2 h1 h2 heq
      have hle := nodup_fin_length_le ((orbitReps x).map orbOf)
        (hgen _ (buildOrbitReps_distinct x (List.finRange n) [] List.Pairwise.nil)
                (buildOrbitReps_nonnone x (List.finRange n) [] (fun _ hm => by cases hm)))
      rw [List.length_map, h] at hle; exact hle

def findRepIdx {k n : Nat} (x : Word k n) (o : Fin k) : List (Fin n) → Nat → Option (Nat × Bool)
  | [], _ => none
  | r :: rs, idx =>
      match x r with
      | some (o', b') => if o' = o then some (idx, b') else findRepIdx x o rs (idx + 1)
      | none => findRepIdx x o rs (idx + 1)

private theorem findRepIdx_spec {k n : Nat} (x : Word k n) (o : Fin k) :
    (l : List (Fin n)) → (off idx : Nat) → (b0 : Bool) →
    findRepIdx x o l off = some (idx, b0) →
    off ≤ idx ∧ idx < off + l.length ∧ ∃ hlt : idx - off < l.length, x l[idx - off] = some (o, b0)
  | [], _, _, _, h => by cases h
  | r :: rs, off, idx, b0, h => by
      unfold findRepIdx at h
      cases hxr : x r with
      | none =>
          rw [hxr] at h
          obtain ⟨h1, h2, hlt, hx⟩ := findRepIdx_spec x o rs (off + 1) idx b0 h
          have hsub : idx - off = (idx - (off + 1)) + 1 := by omega
          refine ⟨by omega, by simp; omega, by simp; omega, ?_⟩
          have : (r :: rs)[idx - off]'(by simp; omega) = rs[idx - (off + 1)]'hlt := by
            simp only [hsub, List.getElem_cons_succ]
          rw [this]; exact hx
      | some ob =>
          rcases ob with ⟨o', b'⟩; rw [hxr] at h; dsimp only at h
          by_cases heq : o' = o
          · simp only [heq, ite_true] at h
            injection h with hp; injection hp with hi hb
            subst hi; subst hb; subst heq
            exact ⟨Nat.le_refl _, by simp, by simp, by simpa using hxr⟩
          · simp only [heq, ite_false] at h
            obtain ⟨h1, h2, hlt, hx⟩ := findRepIdx_spec x o rs (off + 1) idx b0 h
            have hsub : idx - off = (idx - (off + 1)) + 1 := by omega
            refine ⟨by omega, by simp; omega, by simp; omega, ?_⟩
            have : (r :: rs)[idx - off]'(by simp; omega) = rs[idx - (off + 1)]'hlt := by
              simp only [hsub, List.getElem_cons_succ]
            rw [this]; exact hx

private theorem findRepIdx_of_mem {k n : Nat} (x : Word k n) (o : Fin k) :
    (l : List (Fin n)) → (off : Nat) → (∃ r ∈ l, ∃ br, x r = some (o, br)) →
    ∃ idx b0, findRepIdx x o l off = some (idx, b0)
  | [], _, ⟨_, hm, _⟩ => by cases hm
  | r :: rs, off, hex => by
      unfold findRepIdx
      cases hxr : x r with
      | none =>
          obtain ⟨u, hu, br, hxu⟩ := hex
          cases hu with
          | head => rw [hxr] at hxu; cases hxu
          | tail _ hm => exact findRepIdx_of_mem x o rs (off + 1) ⟨u, hm, br, hxu⟩
      | some ob =>
          rcases ob with ⟨o', _⟩; dsimp only
          by_cases heq : o' = o
          · simp [heq]
          · simp only [heq, ite_false]
            obtain ⟨u, hu, br, hxu⟩ := hex
            cases hu with
            | head => rw [hxr] at hxu; injection hxu with h1; injection h1 with ho _; exact absurd ho heq
            | tail _ hm => exact findRepIdx_of_mem x o rs (off + 1) ⟨u, hm, br, hxu⟩

private theorem findRepIdx_append_left {k n : Nat} (x : Word k n) (o : Fin k) :
    (l1 l2 : List (Fin n)) → (off : Nat) → (res : Nat × Bool) →
    findRepIdx x o l1 off = some res → findRepIdx x o (l1 ++ l2) off = some res
  | [], _, _, _, h => by cases h
  | r :: rs, l2, off, res, h => by
      simp only [List.cons_append, findRepIdx] at h ⊢
      cases hxr : x r with
      | none => rw [hxr] at h; exact findRepIdx_append_left x o rs l2 (off + 1) res h
      | some ob =>
          rcases ob with ⟨o', _⟩; rw [hxr] at h; dsimp only at h ⊢
          by_cases heq : o' = o
          · simp only [heq, ite_true] at h ⊢; exact h
          · simp only [heq, ite_false] at h ⊢; exact findRepIdx_append_left x o rs l2 (off + 1) res h

private theorem findRepIdx_append_new {k n : Nat} (x : Word k n) (o : Fin k) (b : Bool) (a : Fin n)
    (hxa : x a = some (o, b)) :
    (acc suf : List (Fin n)) → (off : Nat) →
    (∀ r ∈ acc, ∀ o' b', x r = some (o', b') → o' ≠ o) →
    findRepIdx x o (acc ++ a :: suf) off = some (off + acc.length, b)
  | [], _, _, _ => by simp [findRepIdx, hxa]
  | r :: rs, suf, off, hnot => by
      simp only [List.cons_append, findRepIdx]
      cases hxr : x r with
      | none =>
          rw [findRepIdx_append_new x o b a hxa rs suf (off + 1) (fun z hz => hnot z (List.Mem.tail _ hz))]
          simp only [List.length_cons]; congr 2; omega
      | some ob =>
          rcases ob with ⟨o', _⟩; dsimp only
          have hne : o' ≠ o := hnot r (List.Mem.head _) o' _ hxr
          simp only [hne, ite_false]
          rw [findRepIdx_append_new x o b a hxa rs suf (off + 1) (fun z hz => hnot z (List.Mem.tail _ hz))]
          simp only [List.length_cons]; congr 2; omega

def normalizeWord {k n : Nat} (x : Word k n) : Word k n := fun i =>
  match hxi : x i with
  | none => none
  | some (o, b) =>
      match hf : findRepIdx x o (orbitReps x) 0 with
      | some (idx, b0) =>
          have hlt : idx < k := by
            have := findRepIdx_spec x o (orbitReps x) 0 idx b0 hf
            have := orbitReps_length_le_k x; omega
          some (⟨idx, hlt⟩, xor b b0)
      | none =>
          absurd hf (by
            obtain ⟨_, _, hsome⟩ := findRepIdx_of_mem x o (orbitReps x) 0
              (buildOrbitReps_covers x (List.finRange n) [] i (List.mem_finRange i) o b hxi)
            rw [hsome]; intro hc; cases hc)

private theorem normalizeWord_none {k n : Nat} (x : Word k n) (i : Fin n)
    (hxi : x i = none) : normalizeWord x i = none := by
  unfold normalizeWord; split
  · rfl
  · rename_i h; rw [hxi] at h; cases h

private theorem normalizeWord_some_of_find {k n : Nat} (x : Word k n) (i : Fin n)
    (o : Fin k) (b b0 : Bool) (idx : Nat)
    (hxi : x i = some (o, b)) (hf : findRepIdx x o (orbitReps x) 0 = some (idx, b0)) :
    ∃ hlt : idx < k, normalizeWord x i = some (⟨idx, hlt⟩, xor b b0) := by
  have hlt : idx < k := by
    have := findRepIdx_spec x o (orbitReps x) 0 idx b0 hf
    have := orbitReps_length_le_k x; omega
  refine ⟨hlt, ?_⟩; unfold normalizeWord; split
  · rename_i h; rw [hxi] at h; cases h
  · rename_i o' b' h
    rw [hxi] at h; injection h with hp; injection hp with ho hb; subst ho; subst hb
    split
    · rename_i idx' b0' hf'
      rw [hf] at hf'; injection hf' with hp'; injection hp' with hi' hb0'; subst hi'; subst hb0'; rfl
    · rename_i hf'; rw [hf] at hf'; cases hf'

theorem normalizeWord_rgs {k n : Nat} (x : Word k n) :
    rgsCheckAux (normalizeWord x) (List.finRange n) 0 = some (orbitReps x).length := by
  have hgen : ∀ (l acc : List (Fin n)),
      (∃ suf, orbitReps x = buildOrbitReps x l acc ++ suf) →
      rgsCheckAux (normalizeWord x) l acc.length = some (buildOrbitReps x l acc).length := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons i is ih =>
        intro acc ⟨suf, hsuf⟩; unfold rgsCheckAux; unfold buildOrbitReps at hsuf ⊢
        cases hxi : x i with
        | none =>
            rw [hxi] at hsuf; rw [normalizeWord_none x i hxi]; exact ih acc ⟨suf, hsuf⟩
        | some ob =>
            rcases ob with ⟨o, b⟩; rw [hxi] at hsuf; dsimp only at hsuf ⊢
            by_cases hany : acc.any (fun r => match x r with | some (o', _) => decide (o' = o) | none => false) = true
            · simp only [hany, ite_true] at hsuf ⊢
              obtain ⟨r, hr, hmatch⟩ := List.any_eq_true.mp hany
              cases hxr : x r with
              | none => rw [hxr] at hmatch; cases hmatch
              | some obr =>
                  rw [hxr] at hmatch
                  have hor : obr.1 = o := decide_eq_true_iff.mp hmatch
                  obtain ⟨idx, b0, hf_acc⟩ := findRepIdx_of_mem x o acc 0 ⟨r, hr, obr.2, by rw [hxr, ← hor]⟩
                  have hsp := findRepIdx_spec x o acc 0 idx b0 hf_acc
                  obtain ⟨suf2, hsuf2⟩ := buildOrbitReps_prefix x is acc
                  have hf_full : findRepIdx x o (orbitReps x) 0 = some (idx, b0) := by
                    rw [hsuf, hsuf2, List.append_assoc]
                    exact findRepIdx_append_left x o acc (suf2 ++ suf) 0 (idx, b0) hf_acc
                  obtain ⟨hlt, hnorm⟩ := normalizeWord_some_of_find x i o b b0 idx hxi hf_full
                  rw [hnorm]; simp only [show idx < acc.length by omega, ite_true]
                  exact ih acc ⟨suf, hsuf⟩
            · simp only [hany, Bool.false_eq_true, ite_false] at hsuf ⊢
              obtain ⟨suf2, hsuf2⟩ := buildOrbitReps_prefix x is (acc ++ [i])
              have hnot : ∀ r ∈ acc, ∀ o' b', x r = some (o', b') → o' ≠ o := by
                intro r hr o' b' hxr heq; subst heq
                exact hany (List.any_eq_true.mpr ⟨r, hr, by rw [hxr]; exact decide_eq_true_iff.mpr rfl⟩)
              have hf_full : findRepIdx x o (orbitReps x) 0 = some (acc.length, b) := by
                have hpref : orbitReps x = acc ++ i :: (suf2 ++ suf) := by
                  rw [hsuf, hsuf2, List.append_assoc, List.append_assoc]; rfl
                rw [hpref]
                simpa only [Nat.zero_add] using findRepIdx_append_new x o b i hxi acc (suf2 ++ suf) 0 hnot
              obtain ⟨hlt, hnorm⟩ := normalizeWord_some_of_find x i o b b acc.length hxi hf_full
              rw [hnorm]
              have hxor : xor b b = false := by cases b <;> rfl
              simp only [Nat.lt_irrefl, ite_false, hxor, and_self, ite_true]
              rw [show acc.length + 1 = (acc ++ [i]).length by simp]
              exact ih (acc ++ [i]) ⟨suf, hsuf⟩
  exact hgen (List.finRange n) [] ⟨[], by simp [orbitReps]⟩

theorem sameCell_normalizeWord {k n : Nat} (x : Word k n) : SameCell x (normalizeWord x) := by
  constructor
  · intro i
    cases hxi : x i with
    | none => rw [normalizeWord_none x i hxi]
    | some ob =>
        obtain ⟨idx, b0, hf⟩ := findRepIdx_of_mem x ob.1 (orbitReps x) 0
          (buildOrbitReps_covers x (List.finRange n) [] i (List.mem_finRange i) ob.1 ob.2 hxi)
        obtain ⟨_, hnorm⟩ := normalizeWord_some_of_find x i ob.1 ob.2 b0 idx hxi hf
        rw [hnorm]; simp
  · intro i j oi oj bi bj oi' oj' bi' bj' hxi hxj hni hnj
    obtain ⟨idxi, b0i, hfi⟩ := findRepIdx_of_mem x oi (orbitReps x) 0
      (buildOrbitReps_covers x (List.finRange n) [] i (List.mem_finRange i) oi bi hxi)
    obtain ⟨_, hni'⟩ := normalizeWord_some_of_find x i oi bi b0i idxi hxi hfi
    obtain ⟨idxj, b0j, hfj⟩ := findRepIdx_of_mem x oj (orbitReps x) 0
      (buildOrbitReps_covers x (List.finRange n) [] j (List.mem_finRange j) oj bj hxj)
    obtain ⟨_, hnj'⟩ := normalizeWord_some_of_find x j oj bj b0j idxj hxj hfj
    rw [hni'] at hni; injection hni with h1; injection h1 with hoi' hbi'
    rw [hnj'] at hnj; injection hnj with h2; injection h2 with hoj' hbj'
    subst hoi'; subst hbi'; subst hoj'; subst hbj'
    have hspi := findRepIdx_spec x oi (orbitReps x) 0 idxi b0i hfi
    have hspj := findRepIdx_spec x oj (orbitReps x) 0 idxj b0j hfj
    constructor
    · constructor
      · intro heq; subst heq; rw [hfi] at hfj; injection hfj with hp; injection hp with hidx _; exact Fin.ext hidx
      · intro heq
        have hidx : idxi = idxj := congrArg Fin.val heq
        obtain ⟨hlt1, hx1⟩ := hspi.2.2; obtain ⟨hlt2, hx2⟩ := hspj.2.2
        simp only [Nat.sub_zero] at hx1 hx2
        have hsame : x (orbitReps x)[idxi] = x (orbitReps x)[idxj] := by subst hidx; rfl
        rw [hx1, hx2] at hsame; exact congrArg Prod.fst (Option.some.inj hsame)
    · intro heq; subst heq; rw [hfi] at hfj; injection hfj with hp; injection hp with _ hb0; subst hb0
      cases bi <;> cases bj <;> cases b0i <;> simp

theorem normalizeWord_eq_of_sameCell {k n : Nat} (x y : Word k n) (hxy : SameCell x y) :
    normalizeWord x = normalizeWord y := by
  have hreps_eq : orbitReps x = orbitReps y := by
    have hgen : ∀ (l acc : List (Fin n)), buildOrbitReps x l acc = buildOrbitReps y l acc := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons i is ih =>
          intro acc; unfold buildOrbitReps
          cases hxi : x i with
          | none => rw [(hxy.1 i).mp hxi]; exact ih acc
          | some obx =>
              rcases obx with ⟨ox, bx⟩
              cases hyi : y i with
              | none => have := (hxy.1 i).mpr hyi; rw [hxi] at this; cases this
              | some oby =>
                  rcases oby with ⟨oy, by_⟩; dsimp only
                  have hany_eq :
                      acc.any (fun r => match x r with | some (o', _) => decide (o' = ox) | none => false) =
                      acc.any (fun r => match y r with | some (o', _) => decide (o' = oy) | none => false) := by
                    have hmem : ∀ r ∈ acc,
                        (match x r with | some (o', _) => decide (o' = ox) | none => false) =
                        (match y r with | some (o', _) => decide (o' = oy) | none => false) := by
                      intro r _
                      cases hxr : x r with
                      | none => rw [(hxy.1 r).mp hxr]
                      | some obxr =>
                          cases hyr : y r with
                          | none => have := (hxy.1 r).mpr hyr; rw [hxr] at this; cases this
                          | some obyr =>
                              have hiff := (hxy.2 r i obxr.1 ox obxr.2 bx obyr.1 oy obyr.2 by_ hxr hxi hyr hyi).1
                              by_cases h1 : obxr.1 = ox
                              · simp [h1, hiff.mp h1]
                              · have h2 : obyr.1 ≠ oy := fun hc => h1 (hiff.mpr hc)
                                simp [h1, h2]
                    clear ih hxi hyi hxy
                    induction acc with
                    | nil => rfl
                    | cons r rs ihr => simp only [List.any_cons, hmem r (List.Mem.head _), ihr (fun z hz => hmem z (List.Mem.tail _ hz))]
                  rw [hany_eq]; split
                  · exact ih acc
                  · exact ih (acc ++ [i])
    exact hgen (List.finRange n) []
  funext i
  cases hxi : x i with
  | none => rw [normalizeWord_none x i hxi, normalizeWord_none y i ((hxy.1 i).mp hxi)]
  | some obx =>
      rcases obx with ⟨ox, bx⟩
      cases hyi : y i with
      | none => have := (hxy.1 i).mpr hyi; rw [hxi] at this; cases this
      | some oby =>
          rcases oby with ⟨oy, by_⟩
          obtain ⟨idxx, b0x, hfx⟩ := findRepIdx_of_mem x ox (orbitReps x) 0
            (buildOrbitReps_covers x (List.finRange n) [] i (List.mem_finRange i) ox bx hxi)
          obtain ⟨idxy, b0y, hfy⟩ := findRepIdx_of_mem y oy (orbitReps y) 0
            (buildOrbitReps_covers y (List.finRange n) [] i (List.mem_finRange i) oy by_ hyi)
          obtain ⟨_, hnx⟩ := normalizeWord_some_of_find x i ox bx b0x idxx hxi hfx
          obtain ⟨_, hny⟩ := normalizeWord_some_of_find y i oy by_ b0y idxy hyi hfy
          obtain ⟨hltx', hxr⟩ := (findRepIdx_spec x ox (orbitReps x) 0 idxx b0x hfx).2.2
          obtain ⟨hlty', hyr⟩ := (findRepIdx_spec y oy (orbitReps y) 0 idxy b0y hfy).2.2
          simp only [Nat.sub_zero] at hxr hyr
          have hidx_eq : idxx = idxy := by
            have hfind_eq : ∀ (l : List (Fin n)) (off : Nat),
                findRepIdx x ox l off = some (idxx, b0x) →
                findRepIdx y oy l off = some (idxy, b0y) → idxx = idxy := by
              intro l; induction l with
              | nil => intro _ h _; cases h
              | cons r rs ihr =>
                  intro off h1 h2; unfold findRepIdx at h1 h2
                  cases hxr0 : x r with
                  | none => rw [hxr0] at h1; rw [(hxy.1 r).mp hxr0] at h2; exact ihr (off + 1) h1 h2
                  | some obxr0 =>
                      cases hyr0 : y r with
                      | none => have := (hxy.1 r).mpr hyr0; rw [hxr0] at this; cases this
                      | some obyr0 =>
                          rw [hxr0] at h1; rw [hyr0] at h2; dsimp only at h1 h2
                          have hiff := (hxy.2 r i obxr0.1 ox obxr0.2 bx obyr0.1 oy obyr0.2 by_ hxr0 hxi hyr0 hyi).1
                          by_cases heq1 : obxr0.1 = ox
                          · simp only [heq1, hiff.mp heq1, ite_true] at h1 h2
                            injection h1 with p1; injection p1 with hi1 _
                            injection h2 with p2; injection p2 with hi2 _
                            exact hi1.symm.trans hi2
                          · have heq2 : obyr0.1 ≠ oy := fun hc => heq1 (hiff.mpr hc)
                            simp only [heq1, heq2, ite_false] at h1 h2
                            exact ihr (off + 1) h1 h2
            exact hfind_eq (orbitReps x) 0 hfx (hreps_eq ▸ hfy)
          have hbit_eq : xor bx b0x = xor by_ b0y := by
            let r := (orbitReps x)[idxx]'hltx'
            have hyr' : y r = some (oy, b0y) := by
              have : r = (orbitReps y)[idxy]'(by rw [← hreps_eq, ← hidx_eq]; exact hltx') := by
                simp only [r, hreps_eq, hidx_eq]
              rw [this]; exact hyr
            have hbit_iff := (hxy.2 r i ox ox b0x bx oy oy b0y by_ hxr hxi hyr' hyi).2 rfl
            cases bx <;> cases b0x <;> cases by_ <;> cases b0y <;> simp_all
          rw [hnx, hny]; congr 1; exact Prod.ext (Fin.ext hidx_eq) hbit_eq

theorem normalizeWord_of_rgs {k n : Nat} (w : Word k n) (r : Nat)
    (hr : rgsCheckAux w (List.finRange n) 0 = some r) :
    normalizeWord w = w := by
  have hreps : ∀ (l acc : List (Fin n)),
      rgsCheckAux w l acc.length = some r →
      (∀ (m : Nat) (hm : m < acc.length), ∃ o : Fin k, o.val = m ∧ w acc[m] = some (o, false)) →
      ∀ (m : Nat) (hm : m < (buildOrbitReps w l acc).length),
        ∃ o : Fin k, o.val = m ∧ w (buildOrbitReps w l acc)[m] = some (o, false) := by
    intro l; induction l with
    | nil => intro _ _ hacc; exact hacc
    | cons i is ih =>
        intro acc hcheck hacc; unfold rgsCheckAux at hcheck
        cases hwi : w i with
        | none => rw [hwi] at hcheck; simp only [buildOrbitReps, hwi]; exact ih acc hcheck hacc
        | some ob =>
            rcases ob with ⟨o, b⟩; rw [hwi] at hcheck; dsimp only at hcheck
            by_cases hlt : o.val < acc.length
            · simp only [hlt, ite_true] at hcheck
              have hany : acc.any (fun u => match w u with | some (o', _) => decide (o' = o) | none => false) = true := by
                obtain ⟨o', ho', hw'⟩ := hacc o.val hlt
                exact List.any_eq_true.mpr ⟨acc[o.val]'hlt, List.getElem_mem hlt, by rw [hw']; exact decide_eq_true_iff.mpr (Fin.ext ho')⟩
              simp only [buildOrbitReps, hwi, hany, ite_true]; exact ih acc hcheck hacc
            · simp only [hlt, ite_false] at hcheck
              by_cases hnew : o.val = acc.length ∧ b = false
              · simp only [hnew, and_self, ite_true] at hcheck
                have hnot : acc.any (fun u => match w u with | some (o', _) => decide (o' = o) | none => false) = false := by
                  rw [List.any_eq_false]; intro u hu
                  obtain ⟨⟨m, hm⟩, hmu⟩ := mem_exists_fin_getElem acc hu
                  obtain ⟨o', ho', hw'⟩ := hacc m hm
                  intro h; rw [← hmu, hw'] at h
                  have := congrArg Fin.val (decide_eq_true_iff.mp h); omega
                simp only [buildOrbitReps, hwi, hnot, Bool.false_eq_true, ite_false]
                have hlen' : (acc ++ [i]).length = acc.length + 1 := by simp
                apply ih (acc ++ [i]) (hlen'.symm ▸ hcheck)
                intro m hm
                by_cases hml : m < acc.length
                · obtain ⟨o', ho', hw'⟩ := hacc m hml
                  exact ⟨o', ho', by rw [List.getElem_append_left hml]; exact hw'⟩
                · have hmeq : m = acc.length := by simp at hm; omega
                  subst hmeq
                  exact ⟨o, hnew.1, by simp [hwi, hnew.2]⟩
              · simp only [hnew, ite_false] at hcheck; cases hcheck
  have hrep_at := hreps (List.finRange n) [] hr (fun _ hm => absurd hm (Nat.not_lt_zero _))
  funext i
  cases hwi : w i with
  | none => exact normalizeWord_none w i hwi
  | some ob =>
      rcases ob with ⟨o, b⟩
      obtain ⟨idx, b0, hf⟩ := findRepIdx_of_mem w o (orbitReps w) 0
        (buildOrbitReps_covers w (List.finRange n) [] i (List.mem_finRange i) o b hwi)
      obtain ⟨_, hnorm⟩ := normalizeWord_some_of_find w i o b b0 idx hwi hf
      have hsp := findRepIdx_spec w o (orbitReps w) 0 idx b0 hf
      obtain ⟨hidx_lt, hwx⟩ := hsp.2.2; simp only [Nat.sub_zero] at hwx
      have hidx_lt' : idx < (buildOrbitReps w (List.finRange n) []).length := by
        simpa only [Nat.sub_zero, orbitReps] using hidx_lt
      obtain ⟨o', ho', hw'⟩ := hrep_at idx hidx_lt'
      have hwx' : w ((buildOrbitReps w (List.finRange n) [])[idx]'hidx_lt') = some (o, b0) := hwx
      rw [hwx'] at hw'; injection hw' with hp; injection hp with hoo hbb
      rw [hnorm]; congr 1; apply Prod.ext
      · exact Fin.ext (ho'.symm.trans (congrArg Fin.val hoo.symm))
      · rw [show b0 = false from hbb]; cases b <;> rfl

def cellOfWord {k n : Nat} (x : Word k n) : Option (Cell k n) :=
  if h : 0 < (orbitReps x).length then
    some ⟨normalizeWord x, (orbitReps x).length, h, normalizeWord_rgs x⟩
  else none

theorem word_matches_unique_cell {k n : Nat} (x : Word k n) (g : Cell k n) :
    cellOfWord x = some g ↔ SameCell x g.rep := by
  constructor
  · intro h; unfold cellOfWord at h; split at h
    · injection h with hg
      have hrep : normalizeWord x = g.rep := congrArg Cell.rep hg
      rw [← hrep]; exact sameCell_normalizeWord x
    · cases h
  · intro hsc
    have hnorm_eq := (normalizeWord_eq_of_sameCell x g.rep hsc).trans (normalizeWord_of_rgs g.rep g.blocks g.hrgs)
    have hlen : (orbitReps x).length = g.blocks := by
      have h1 := normalizeWord_rgs x; rw [hnorm_eq, g.hrgs] at h1; exact Option.some.inj h1.symm
    unfold cellOfWord; simp only [hlen.symm ▸ g.hblocks_pos, dite_true]
    exact congrArg some (Cell.ext hnorm_eq)

theorem cellOfRepresentative {k n : Nat} (g : Cell k n) : cellOfWord g.rep = some g :=
  (word_matches_unique_cell g.rep g).mpr (sameCell_refl g.rep)

/-! ### 5. Partition-size identities and mismatch helpers -/

theorem Cell.hLen_add_mLen {k n : Nat} (g : Cell k n) : g.hLen + g.mLen = n := by
  simp only [Cell.hLen, Cell.mLen, Cell.neutralList, Cell.suppList, length_filter_eq_countP]
  have := countP_add_not g.inB (List.finRange n)
  rw [List.length_finRange] at this; exact this

theorem Cell.blockSize_pos {k n : Nat} (g : Cell k n) (r : Fin g.blocks) : 1 ≤ g.blockSize r := by
  simp only [Cell.blockSize, Cell.blockList, length_filter_eq_countP]
  have := (countP_pos_iff_exists (g.inBlock r) (List.finRange n)).mpr
    ⟨g.repCoord r, List.mem_finRange _, g.repCoord_inBlock r⟩
  omega

theorem Cell.sum_blockSize {k n : Nat} (g : Cell k n) :
    sumNat g.blockSize (List.finRange g.blocks) = g.mLen := by
  have h1 : ∀ r : Fin g.blocks, g.blockSize r =
      sumNat (fun i => if g.inBlock r i then 1 else 0) (List.finRange n) := fun r => by
    simp only [Cell.blockSize, Cell.blockList, length_filter_eq_countP, countP_eq_sumNat]
  rw [sumNat_congr g.blockSize _ _ (fun r _ => h1 r), sumNat_swap]
  simp only [Cell.mLen, Cell.suppList, length_filter_eq_countP, countP_eq_sumNat]
  apply sumNat_congr; intro i _
  cases hri : g.rep i with
  | none =>
      simp only [Cell.inB, hri, Option.isNone_none, Bool.not_true, Bool.false_eq_true, ite_false]
      apply (sumNat_eq_zero_iff _ _).mpr; intro r _
      simp [Cell.inBlock, hri]
  | some ob =>
      rcases ob with ⟨o, s⟩
      have hlt := g.orbit_lt_blocks i o s hri
      simp only [Cell.inB, hri, Option.isNone_some, Bool.not_false, ite_true]
      let r0 : Fin g.blocks := ⟨o.val, hlt⟩
      have heq := sumNat_congr
        (fun r : Fin g.blocks => if g.inBlock r i then 1 else 0)
        (fun r : Fin g.blocks => if r = r0 then 1 else 0)
        (List.finRange g.blocks)
        (fun r _ => by
          simp only [Cell.inBlock, hri, r0]
          by_cases h : r = ⟨o.val, hlt⟩
          · subst h; simp
          · have hv : r.val ≠ o.val := fun he => h (Fin.ext he)
            simp [Ne.symm hv, h])
      rw [heq, sumNat_ite_eq r0 1 (List.finRange g.blocks) (List.nodup_finRange _)]
      simp [List.mem_finRange]

theorem Cell.blocks_le_mLen {k n : Nat} (g : Cell k n) : g.blocks ≤ g.mLen := by
  have h1 := sumNat_le (fun _ : Fin g.blocks => 1) g.blockSize (List.finRange g.blocks)
    (fun r _ => g.blockSize_pos r)
  rw [sumNat_const, List.length_finRange, g.sum_blockSize, Nat.one_mul] at h1
  exact h1

theorem Cell.blocks_le_n {k n : Nat} (g : Cell k n) : g.blocks ≤ n := by
  have := g.blocks_le_mLen; have := g.hLen_add_mLen; omega

theorem Cell.b1_mLen_eq_blockSize {k n : Nat} (g : Cell k n) (hb : g.blocks = 1) :
    g.mLen = g.blockSize ⟨0, g.hblocks_pos⟩ := by
  rw [← g.sum_blockSize]
  cases g with
  | mk rep blocks hpos hrgs =>
      dsimp only at hb ⊢; subst hb
      simp [List.finRange, sumNat]

theorem Cell.inBlock_inB_false {k n : Nat} (g : Cell k n) {r : Fin g.blocks} {i : Fin n}
    (h : g.inBlock r i = true) : g.inB i = false := by
  unfold Cell.inBlock at h; unfold Cell.inB
  cases hri : g.rep i <;> simp_all

theorem Cell.embed_inB_true {k n : Nat} (g : Cell k n) {i : Fin n} (h : g.inB i = true) :
    g.rep i = none := by
  unfold Cell.inB at h; cases hri : g.rep i <;> simp_all

theorem Cell.inBlock_rep {k n : Nat} (g : Cell k n) {r : Fin g.blocks} {i : Fin n}
    (h : g.inBlock r i = true) :
    g.rep i = some (g.blockOrbit r, g.coordSign i) := by
  unfold Cell.inBlock at h; unfold Cell.coordSign Cell.blockOrbit
  cases hri : g.rep i with
  | none => rw [hri] at h; cases h
  | some ob =>
      rw [hri] at h; have hv : ob.1.val = r.val := decide_eq_true_iff.mp h
      simp only; congr 1; exact Prod.ext (Fin.ext hv) rfl

theorem Cell.blockList_ne_nil {k n : Nat} (g : Cell k n) (r : Fin g.blocks) :
    g.blockList r ≠ [] := by
  intro he; have := g.blockSize_pos r; unfold Cell.blockSize at this; rw [he] at this; cases this

theorem Cell.exists_neutral_of_hLen_pos {k n : Nat} (g : Cell k n) (hh : 1 ≤ g.hLen) :
    ∃ v : Fin n, g.inB v = true := by
  cases hn : g.neutralList with
  | nil => unfold Cell.hLen at hh; rw [hn] at hh; cases hh
  | cons v _ =>
      have hv : v ∈ g.neutralList := by rw [hn]; exact List.Mem.head _
      exact ⟨v, (List.mem_filter.mp hv).2⟩

theorem Cell.inB_false_of_hLen_zero {k n : Nat} (g : Cell k n) (hh : g.hLen = 0) (v : Fin n) :
    g.inB v = false := by
  unfold Cell.hLen Cell.neutralList at hh
  rw [length_filter_eq_countP, countP_eq_zero_iff] at hh
  exact hh v (List.mem_finRange v)

theorem not_disjoint_of_supp_some {k n : Nat} (g : Cell k n) {x : Word k n}
    {j : Fin n} (hj : g.inB j = false) (hx : x j ≠ none) : ¬ g.disjointSupport x :=
  fun hd => hx (hd j hj)

theorem not_match_of_support_diff {k n : Nat} (g : Cell k n) {x : Word k n}
    {i : Fin n} (h : (x i = none ∧ g.rep i ≠ none) ∨ (x i ≠ none ∧ g.rep i = none)) :
    cellOfWord x ≠ some g := by
  intro hm
  have hiff := ((word_matches_unique_cell x g).mp hm).1 i
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (hiff.mp h1)
  · exact h1 (hiff.mpr h2)

theorem not_match_of_orbit_merge {k n : Nat} (g : Cell k n) {x : Word k n}
    {i j : Fin n} {r1 r2 : Fin g.blocks} (hne : r1 ≠ r2)
    (hi : g.inBlock r1 i = true) (hj : g.inBlock r2 j = true)
    {o : Fin k} {s1 s2 : Bool} (hxi : x i = some (o, s1)) (hxj : x j = some (o, s2)) :
    cellOfWord x ≠ some g := by
  intro hm
  have hsc := (word_matches_unique_cell x g).mp hm
  have hri := g.inBlock_rep hi
  have hrj := g.inBlock_rep hj
  have heq := (hsc.2 i j o o s1 s2 (g.blockOrbit r1) (g.blockOrbit r2)
    (g.coordSign i) (g.coordSign j) hxi hxj hri hrj).1.mp rfl
  have hv : (g.blockOrbit r1).val = (g.blockOrbit r2).val := congrArg Fin.val heq
  exact hne (Fin.ext hv)

theorem not_match_of_block_inconsistent {k n : Nat} (g : Cell k n) {x : Word k n}
    {i j : Fin n} {r : Fin g.blocks}
    (hi : g.inBlock r i = true) (hj : g.inBlock r j = true)
    (hne : Mk.invPBool (g.coordSign i) (embed x i) ≠ Mk.invPBool (g.coordSign j) (embed x j)) :
    cellOfWord x ≠ some g := by
  intro hm
  have hsc := (word_matches_unique_cell x g).mp hm
  have hri := g.inBlock_rep hi
  have hrj := g.inBlock_rep hj
  cases hxi : x i with
  | none =>
      have := (hsc.1 i).mp hxi; rw [hri] at this; cases this
  | some obi =>
      cases hxj : x j with
      | none =>
          have := (hsc.1 j).mp hxj; rw [hrj] at this; cases this
      | some obj =>
          have hp := hsc.2 i j obi.1 obj.1 obi.2 obj.2 (g.blockOrbit r) (g.blockOrbit r)
            (g.coordSign i) (g.coordSign j) hxi hxj hri hrj
          have ho : obi.1 = obj.1 := hp.1.mpr rfl
          have hb := hp.2 ho
          apply hne
          simp only [embed, hxi, hxj, embedAtom, Mk.invPBool_atom, ho]
          congr 1
          cases h1 : obi.2 <;> cases h2 : obj.2 <;> cases h3 : g.coordSign i <;> cases h4 : g.coordSign j <;> simp_all

/-- Normalized coordinate value `y_j(x) = P^{s_j}(x_j)` on an atom word `x`. -/
def normVal {k n : Nat} (g : Cell k n) (x : Word k n) (j : Fin n) : Mk k :=
  Mk.invPBool (g.coordSign j) (embed x j)

theorem normVal_atom {k n : Nat} (g : Cell k n) (x : Word k n) (j : Fin n) :
    Mk.isCarrierAtom (normVal g x j) := by
  rw [normVal, embed, ← embedAtom_invPBool]
  exact embedAtom_isCarrierAtom _

theorem normVal_repCoord {k n : Nat} (g : Cell k n) (x : Word k n) (r : Fin g.blocks) :
    normVal g x (g.repCoord r) = embed x (g.repCoord r) := by
  simp [normVal, g.repCoord_sign r, Mk.invPBool]

theorem normVal_eq_neut_iff {k n : Nat} (g : Cell k n) (x : Word k n) (j : Fin n) :
    normVal g x j = .neut ↔ x j = none := by
  rw [normVal, embed, ← embedAtom_invPBool]
  cases h : x j <;> cases g.coordSign j <;> simp [invPRAtomBool, invPRAtom, embedAtom]

/-- Characterize `SameCell x g.rep` via `x|_B = e^h` and normalized values `normVal g x`. -/
theorem sameCell_iff_normVal {k n : Nat} (g : Cell k n) (x : Word k n) :
    SameCell x g.rep ↔
      (∀ v : Fin n, g.inB v = true → x v = none) ∧
      (∀ r : Fin g.blocks, ∀ j ∈ g.blockList r,
        normVal g x j = embed x (g.repCoord r)) ∧
      (∀ r : Fin g.blocks, Mk.isNonFixed (embed x (g.repCoord r))) ∧
      (∀ r1 r2 : Fin g.blocks, r1 ≠ r2 →
        ∀ o1 s1 o2 s2,
          embed x (g.repCoord r1) = .atom o1 s1 →
          embed x (g.repCoord r2) = .atom o2 s2 →
          o1 ≠ o2) := by
  constructor
  · intro hsc
    refine ⟨fun v hv => (hsc.1 v).mpr (g.embed_inB_true hv), ?_, ?_, ?_⟩
    · intro r j hj
      have hjb := (List.mem_filter.mp hj).2
      have hri := g.inBlock_rep hjb
      have hrr := g.repCoord_val r
      cases hxj : x j with
      | none => have := (hsc.1 j).mp hxj; rw [hri] at this; cases this
      | some obj =>
          cases hxr : x (g.repCoord r) with
          | none => have := (hsc.1 _).mp hxr; rw [hrr] at this; cases this
          | some obr =>
              have hp := hsc.2 j (g.repCoord r) obj.1 obr.1 obj.2 obr.2
                (g.blockOrbit r) ⟨r.val, Nat.lt_of_lt_of_le r.isLt (nonfixed_block_count_le g)⟩
                (g.coordSign j) false hxj hxr hri hrr
              have ho : obj.1 = obr.1 := hp.1.mpr (Fin.ext rfl)
              have hb := hp.2 ho
              simp only [normVal, embed, hxj, hxr, embedAtom, Mk.invPBool_atom, ho]
              cases h1 : obj.2 <;> cases h2 : obr.2 <;> cases h3 : g.coordSign j <;> simp_all
    · intro r
      cases hxr : x (g.repCoord r) with
      | none => have := (hsc.1 _).mp hxr; rw [g.repCoord_val r] at this; cases this
      | some obr => simp [embed, hxr, embedAtom, Mk.isNonFixed]
    · intro r1 r2 hne o1 s1 o2 s2 h1 h2 heq
      subst heq
      cases hx1 : x (g.repCoord r1) with
      | none => simp [embed, hx1, embedAtom] at h1
      | some ob1 =>
          cases hx2 : x (g.repCoord r2) with
          | none => simp [embed, hx2, embedAtom] at h2
          | some ob2 =>
              simp only [embed, hx1, hx2, embedAtom] at h1 h2
              injection h1 with ho1 _; injection h2 with ho2 _
              have hp := (hsc.2 _ _ ob1.1 ob2.1 ob1.2 ob2.2 _ _ false false hx1 hx2
                (g.repCoord_val r1) (g.repCoord_val r2)).1.mp (ho1.trans ho2.symm)
              have hv : r1.val = r2.val := congrArg (fun z : Fin k => z.val) hp
              exact hne (Fin.ext hv)
  · intro ⟨hB, hcls, hnf, hdiff⟩
    have hnone : ∀ i : Fin n, x i = none ↔ g.rep i = none := by
      intro i
      cases hri : g.rep i with
      | none => exact ⟨fun _ => rfl, fun _ => hB i (by simp [Cell.inB, hri])⟩
      | some ob =>
          let r : Fin g.blocks := ⟨ob.1.val, g.orbit_lt_blocks i ob.1 ob.2 hri⟩
          have hi_in : i ∈ g.blockList r := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [Cell.inBlock, hri, r]⟩
          constructor
          · intro hxi
            have he := hcls r i hi_in
            rw [(normVal_eq_neut_iff g x i).mpr hxi] at he
            have := hnf r; rw [← he] at this; cases this
          · intro hc; cases hc
    refine ⟨hnone, ?_⟩
    intro i j oi oj bi bj oi' oj' bi' bj' hxi hxj hri hrj
    let ri : Fin g.blocks := ⟨oi'.val, g.orbit_lt_blocks i oi' bi' hri⟩
    let rj : Fin g.blocks := ⟨oj'.val, g.orbit_lt_blocks j oj' bj' hrj⟩
    have hi_in : i ∈ g.blockList ri := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [Cell.inBlock, hri, ri]⟩
    have hj_in : j ∈ g.blockList rj := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [Cell.inBlock, hrj, rj]⟩
    have hci := hcls ri i hi_in
    have hcj := hcls rj j hj_in
    have hvi : normVal g x i = .atom oi (xor bi' bi) := by
      simp [normVal, embed, hxi, Cell.coordSign, hri, embedAtom, Mk.invPBool_atom]
    have hvj : normVal g x j = .atom oj (xor bj' bj) := by
      simp [normVal, embed, hxj, Cell.coordSign, hrj, embedAtom, Mk.invPBool_atom]
    rw [hvi] at hci; rw [hvj] at hcj
    have hro : oi = oj ↔ oi' = oj' := by
      constructor
      · intro heq
        by_cases hr : ri = rj
        · exact Fin.ext (congrArg (fun z : Fin g.blocks => z.val) hr)
        · exact absurd heq (hdiff ri rj hr _ _ _ _ hci.symm hcj.symm)
      · intro heq
        have hr : ri = rj := Fin.ext (congrArg (fun z : Fin k => z.val) heq)
        rw [hr] at hci
        have hm := hci.trans hcj.symm; injection hm
    refine ⟨hro, fun heq => ?_⟩
    have hr : ri = rj := Fin.ext (congrArg (fun z : Fin k => z.val) (hro.mp heq))
    rw [hr] at hci
    have hm := hci.trans hcj.symm; injection hm with _ hsb
    cases bi <;> cases bj <;> cases bi' <;> cases bj' <;> simp_all

/-- Lift a cell `g : Cell b n` into any larger ambient rank `k ≥ b`. -/
def liftAtom {k1 k2 : Nat} (hk : k1 ≤ k2) : RAtom k1 → RAtom k2
  | none => none
  | some (o, s) => some (⟨o.val, Nat.lt_of_lt_of_le o.isLt hk⟩, s)

def liftWord {k1 k2 n : Nat} (hk : k1 ≤ k2) (x : Word k1 n) : Word k2 n :=
  fun i => liftAtom hk (x i)

def liftMk {k1 k2 : Nat} (hk : k1 ≤ k2) : Mk k1 → Mk k2
  | .bot => .bot
  | .top => .top
  | .neut => .neut
  | .atom o s => .atom ⟨o.val, Nat.lt_of_lt_of_le o.isLt hk⟩ s

theorem liftMk_inj {k1 k2 : Nat} (hk : k1 ≤ k2) {u v : Mk k1}
    (h : liftMk hk u = liftMk hk v) : u = v := by
  cases u <;> cases v <;> simp [liftMk] at h ⊢
  exact ⟨Fin.ext h.1, h.2⟩

theorem liftMk_invPBool {k1 k2 : Nat} (hk : k1 ≤ k2) (f : Bool) (u : Mk k1) :
    liftMk hk (Mk.invPBool f u) = Mk.invPBool f (liftMk hk u) := by
  cases u <;> cases f <;> rfl

theorem liftMk_meet {k1 k2 : Nat} (hk : k1 ≤ k2) (u v : Mk k1) :
    liftMk hk (Mk.meet u v) = Mk.meet (liftMk hk u) (liftMk hk v) := by
  by_cases hu : u = .top
  · subst hu; rw [Mk.meet_top_left]; exact (Mk.meet_top_left _).symm
  · have hu' : liftMk hk u ≠ .top := fun h => hu (liftMk_inj hk h)
    by_cases hv : v = .top
    · subst hv; rw [Mk.meet_top_right]; exact (Mk.meet_top_right _).symm
    · have hv' : liftMk hk v ≠ .top := fun h => hv (liftMk_inj hk h)
      by_cases huv : u = v
      · subst huv; rw [Mk.meet_self, Mk.meet_self]
      · have huv' : liftMk hk u ≠ liftMk hk v := fun h => huv (liftMk_inj hk h)
        unfold Mk.meet; simp only [hu, hu', hv, hv', huv, huv', ite_false]; rfl

theorem liftMk_join {k1 k2 : Nat} (hk : k1 ≤ k2) (u v : Mk k1) :
    liftMk hk (Mk.join u v) = Mk.join (liftMk hk u) (liftMk hk v) := by
  by_cases hu : u = .bot
  · subst hu; rw [Mk.join_bot_left]; exact (Mk.join_bot_left _).symm
  · have hu' : liftMk hk u ≠ .bot := fun h => hu (liftMk_inj hk h)
    by_cases hv : v = .bot
    · subst hv; rw [Mk.join_bot_right]; exact (Mk.join_bot_right _).symm
    · have hv' : liftMk hk v ≠ .bot := fun h => hv (liftMk_inj hk h)
      by_cases huv : u = v
      · subst huv; rw [Mk.join_self, Mk.join_self]
      · have huv' : liftMk hk u ≠ liftMk hk v := fun h => huv (liftMk_inj hk h)
        unfold Mk.join; simp only [hu, hu', hv, hv', huv, huv', ite_false]; rfl

theorem liftMk_embedAtom {k1 k2 : Nat} (hk : k1 ≤ k2) (a : RAtom k1) :
    liftMk hk (embedAtom a) = embedAtom (liftAtom hk a) := by
  cases a with
  | none => rfl
  | some ob => rfl

/-- Project a cell `g : Cell k n` down to its minimal ambient rank `g.blocks`. -/
def Cell.toMinRankRep {k n : Nat} (g : Cell k n) : Word g.blocks n := fun i =>
  match h : g.rep i with
  | none => none
  | some (o, s) => some (⟨o.val, g.orbit_lt_blocks i o s h⟩, s)

theorem Cell.toMinRankRep_none {k n : Nat} (g : Cell k n) (i : Fin n)
    (h : g.rep i = none) : g.toMinRankRep i = none := by
  unfold Cell.toMinRankRep; split
  · rfl
  · rename_i _ _ h'; rw [h] at h'; cases h'

theorem Cell.toMinRankRep_some {k n : Nat} (g : Cell k n) (i : Fin n) (o : Fin k) (s : Bool)
    (h : g.rep i = some (o, s)) :
    g.toMinRankRep i = some (⟨o.val, g.orbit_lt_blocks i o s h⟩, s) := by
  unfold Cell.toMinRankRep; split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i o' s' h'; rw [h] at h'; injection h' with p; injection p with ho hs; subst ho; subst hs; rfl

def Cell.toMinRank {k n : Nat} (g : Cell k n) : Cell g.blocks n where
  rep := g.toMinRankRep
  blocks := g.blocks
  hblocks_pos := g.hblocks_pos
  hrgs := by
    have hgen : ∀ (l : List (Fin n)) (nb : Nat),
        rgsCheckAux g.toMinRankRep l nb = rgsCheckAux g.rep l nb := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons i is ih =>
          intro nb; unfold rgsCheckAux
          cases hgi : g.rep i with
          | none => rw [g.toMinRankRep_none i hgi]; exact ih nb
          | some ob =>
              rcases ob with ⟨o, b⟩
              rw [g.toMinRankRep_some i o b hgi]; dsimp only
              split
              · exact ih nb
              · split
                · exact ih (nb + 1)
                · rfl
    exact (hgen (List.finRange n) 0).trans g.hrgs

theorem liftWord_toMinRank_rep {k n : Nat} (g : Cell k n) :
    liftWord (nonfixed_block_count_le g) g.toMinRank.rep = g.rep := by
  funext i; simp only [liftWord, Cell.toMinRank]
  cases hgi : g.rep i with
  | none => rw [g.toMinRankRep_none i hgi]; rfl
  | some ob => rcases ob with ⟨o, s⟩; rw [g.toMinRankRep_some i o s hgi]; rfl

theorem sameCell_liftWord_iff {k1 k2 n : Nat} (hk : k1 ≤ k2) (x y : Word k1 n) :
    SameCell (liftWord hk x) (liftWord hk y) ↔ SameCell x y := by
  have hnone : ∀ (z : Word k1 n) (i : Fin n), liftWord hk z i = none ↔ z i = none := by
    intro z i; simp only [liftWord]; cases z i <;> simp [liftAtom]
  have hfin_iff : ∀ a b : Fin k1,
      (⟨a.val, Nat.lt_of_lt_of_le a.isLt hk⟩ : Fin k2) = ⟨b.val, Nat.lt_of_lt_of_le b.isLt hk⟩ ↔ a = b := by
    intro a b; constructor
    · intro h; exact Fin.ext (congrArg (fun z : Fin k2 => z.val) h)
    · intro h; exact Fin.ext (congrArg (fun z : Fin k1 => z.val) h)
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨fun i => (hnone x i).symm.trans ((h1 i).trans (hnone y i)), ?_⟩
    intro i j oi oj bi bj oi' oj' bi' bj' hxi hxj hyi hyj
    have hxi' : liftWord hk x i = some (⟨oi.val, Nat.lt_of_lt_of_le oi.isLt hk⟩, bi) := by simp [liftWord, hxi, liftAtom]
    have hxj' : liftWord hk x j = some (⟨oj.val, Nat.lt_of_lt_of_le oj.isLt hk⟩, bj) := by simp [liftWord, hxj, liftAtom]
    have hyi' : liftWord hk y i = some (⟨oi'.val, Nat.lt_of_lt_of_le oi'.isLt hk⟩, bi') := by simp [liftWord, hyi, liftAtom]
    have hyj' : liftWord hk y j = some (⟨oj'.val, Nat.lt_of_lt_of_le oj'.isLt hk⟩, bj') := by simp [liftWord, hyj, liftAtom]
    have hp := h2 i j _ _ bi bj _ _ bi' bj' hxi' hxj' hyi' hyj'
    exact ⟨(hfin_iff oi oj).symm.trans (hp.1.trans (hfin_iff oi' oj')), fun h => hp.2 ((hfin_iff oi oj).mpr h)⟩
  · intro ⟨h1, h2⟩
    refine ⟨fun i => (hnone x i).trans ((h1 i).trans (hnone y i).symm), ?_⟩
    intro i j oi oj bi bj oi' oj' bi' bj' hxi hxj hyi hyj
    cases hxi0 : x i with
    | none => rw [liftWord, hxi0] at hxi; cases hxi
    | some ob1 =>
        cases hxj0 : x j with
        | none => rw [liftWord, hxj0] at hxj; cases hxj
        | some ob2 =>
            cases hyi0 : y i with
            | none => rw [liftWord, hyi0] at hyi; cases hyi
            | some ob3 =>
                cases hyj0 : y j with
                | none => rw [liftWord, hyj0] at hyj; cases hyj
                | some ob4 =>
                    simp only [liftWord, hxi0, hxj0, hyi0, hyj0, liftAtom] at hxi hxj hyi hyj
                    injection hxi with p1; injection p1 with e1 eb1
                    injection hxj with p2; injection p2 with e2 eb2
                    injection hyi with p3; injection p3 with e3 eb3
                    injection hyj with p4; injection p4 with e4 eb4
                    subst e1; subst eb1; subst e2; subst eb2; subst e3; subst eb3; subst e4; subst eb4
                    have hp := h2 i j ob1.1 ob2.1 ob1.2 ob2.2 ob3.1 ob4.1 ob3.2 ob4.2 hxi0 hxj0 hyi0 hyj0
                    exact ⟨(hfin_iff ob1.1 ob2.1).trans (hp.1.trans (hfin_iff ob3.1 ob4.1).symm),
                           fun h => hp.2 ((hfin_iff ob1.1 ob2.1).mp h)⟩

theorem Cell.toMinRank_disjoint_iff {k n : Nat} (g : Cell k n) (x : Word g.blocks n) :
    g.disjointSupport (liftWord (nonfixed_block_count_le g) x) ↔ g.toMinRank.disjointSupport x := by
  have hinB : ∀ j : Fin n, g.inB j = g.toMinRank.inB j := by
    intro j; simp only [Cell.inB, Cell.toMinRank]
    cases h : g.rep j with
    | none => rw [g.toMinRankRep_none j h]; rfl
    | some ob => rcases ob with ⟨o, s⟩; rw [g.toMinRankRep_some j o s h]; rfl
  constructor
  · intro hd j hj
    have h := hd j (by rw [hinB]; exact hj)
    simp only [liftWord] at h; cases hxj : x j <;> simp [hxj, liftAtom] at h ⊢
  · intro hd j hj
    have h := hd j (by rw [← hinB]; exact hj)
    simp [liftWord, h, liftAtom]

end OddFlatCircuitComplexity
