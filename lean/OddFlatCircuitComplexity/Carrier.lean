/-
  OddFlatCircuitComplexity.Carrier — Odd flat carriers `M_k`, flat-lattice order
  `Mk.le` and monotonicity, atom words `Word k n`, orbit-merge and orbit-erase
  maps (`mergeMkMap`, `eraseMkMap`), and choice-free finite-list combinators.

  Core carrier definitions (`Mk`, `Mk.invP`, `Mk.invPBool`, `Mk.meet`,
  `Mk.join`, `RAtom`, `embedAtom`, `invPRAtom`, `Word`, `embed`, `mergeMkMap`,
  `mergeAtomMap`, `eraseMkMap`, `eraseAtomMap`, `sumNat`, `memDecList`,
  `allPairs`, `choose`) match Release #24 v1.0.1 (DOI: 10.5281/zenodo.25265560)
  and Release #28 v1.0.0 (DOI: 10.5281/zenodo.25371940) verbatim.

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

namespace OddFlatCircuitComplexity

/-! ### 1. Odd flat carrier `M_k` and flat-lattice algebra -/

inductive Mk (k : Nat) where
  | bot  : Mk k
  | top  : Mk k
  | neut : Mk k
  | atom : Fin k → Bool → Mk k
  deriving DecidableEq

namespace Mk

def invP {k : Nat} : Mk k → Mk k
  | .bot      => .bot
  | .top      => .top
  | .neut     => .neut
  | .atom j b => .atom j (!b)

def invPBool {k : Nat} (flip : Bool) (u : Mk k) : Mk k :=
  if flip then invP u else u

def meet {k : Nat} (u v : Mk k) : Mk k :=
  if u = .top then v
  else if v = .top then u
  else if u = v then u
  else .bot

def join {k : Nat} (u v : Mk k) : Mk k :=
  if u = .bot then v
  else if v = .bot then u
  else if u = v then u
  else .top

/-- Flat lattice partial order `⊥ ≤ c ≤ ⊤` on `M_k`. -/
def le {k : Nat} (u v : Mk k) : Prop :=
  u = .bot ∨ v = .top ∨ u = v

def isNonFixed {k : Nat} : Mk k → Prop
  | .atom _ _ => True
  | _         => False

def isCarrierAtom {k : Nat} : Mk k → Prop
  | .neut     => True
  | .atom _ _ => True
  | _         => False

def isNonFixedBool {k : Nat} : Mk k → Bool
  | .atom _ _ => true
  | _         => false

def isCarrierAtomBool {k : Nat} : Mk k → Bool
  | .neut     => true
  | .atom _ _ => true
  | _         => false

/-- Upward-closed filter `↑c = {c, ⊤}` for a carrier atom `c` (when `isCarrierAtom c`). -/
def inUp {k : Nat} (c u : Mk k) : Bool :=
  decide (u = c) || decide (u = .top)

theorem isNonFixed_iff_bool {k : Nat} (u : Mk k) :
    isNonFixed u ↔ isNonFixedBool u = true := by
  cases u <;> simp [isNonFixed, isNonFixedBool]

theorem isCarrierAtom_iff_bool {k : Nat} (u : Mk k) :
    isCarrierAtom u ↔ isCarrierAtomBool u = true := by
  cases u <;> simp [isCarrierAtom, isCarrierAtomBool]

instance instDecIsNonFixed {k : Nat} (u : Mk k) : Decidable (isNonFixed u) :=
  match u with
  | .atom _ _ => isTrue trivial
  | .bot      => isFalse (fun h => h)
  | .top      => isFalse (fun h => h)
  | .neut     => isFalse (fun h => h)

instance instDecIsCarrierAtom {k : Nat} (u : Mk k) : Decidable (isCarrierAtom u) :=
  match u with
  | .neut     => isTrue trivial
  | .atom _ _ => isTrue trivial
  | .bot      => isFalse (fun h => h)
  | .top      => isFalse (fun h => h)

theorem invP_invP {k : Nat} (u : Mk k) : invP (invP u) = u := by
  cases u with
  | bot | top | neut => rfl
  | atom _ b => cases b <;> rfl

theorem invP_inj {k : Nat} {a b : Mk k} (h : invP a = invP b) : a = b := by
  have h2 := congrArg invP h
  rw [invP_invP, invP_invP] at h2
  exact h2

theorem invPBool_invPBool {k : Nat} (b1 b2 : Bool) (u : Mk k) :
    invPBool b1 (invPBool b2 u) = invPBool (xor b1 b2) u := by
  cases b1 <;> cases b2 <;> simp [invPBool, invP_invP]

theorem invPBool_atom {k : Nat} (f s : Bool) (j : Fin k) :
    invPBool f (.atom j s) = .atom j (xor f s) := by
  cases f <;> cases s <;> rfl

theorem invPBool_neut {k : Nat} (f : Bool) : invPBool f (.neut : Mk k) = .neut := by
  cases f <;> rfl

theorem invPBool_bot {k : Nat} (f : Bool) : invPBool f (.bot : Mk k) = .bot := by
  cases f <;> rfl

theorem invPBool_top {k : Nat} (f : Bool) : invPBool f (.top : Mk k) = .top := by
  cases f <;> rfl

theorem invPBool_eq_bot_iff {k : Nat} (f : Bool) (u : Mk k) :
    invPBool f u = .bot ↔ u = .bot := by
  cases u <;> cases f <;> simp [invPBool, invP]

theorem invPBool_eq_top_iff {k : Nat} (f : Bool) (u : Mk k) :
    invPBool f u = .top ↔ u = .top := by
  cases u <;> cases f <;> simp [invPBool, invP]

theorem invPBool_eq_neut_iff {k : Nat} (f : Bool) (u : Mk k) :
    invPBool f u = .neut ↔ u = .neut := by
  cases u <;> cases f <;> simp [invPBool, invP]

theorem invP_ne_self_of_nonFixed {k : Nat} (u : Mk k) (hu : isNonFixed u) : invP u ≠ u := by
  cases u with
  | bot | top | neut => cases hu
  | atom _ b => intro h; cases b <;> simp [invP] at h

theorem isCarrierAtom_of_nonFixed {k : Nat} {u : Mk k} (hu : isNonFixed u) : isCarrierAtom u := by
  cases u with
  | atom _ _ => trivial
  | _ => cases hu

theorem isNonFixed_invP {k : Nat} {u : Mk k} (hu : isNonFixed u) : isNonFixed (invP u) := by
  cases u with
  | atom _ _ => trivial
  | _ => cases hu

theorem isCarrierAtom_invP_iff {k : Nat} (u : Mk k) :
    isCarrierAtom (invP u) ↔ isCarrierAtom u := by
  cases u <;> simp [invP, isCarrierAtom]

theorem isCarrierAtom_invPBool_iff {k : Nat} (f : Bool) (u : Mk k) :
    isCarrierAtom (invPBool f u) ↔ isCarrierAtom u := by
  cases f <;> simp [invPBool, isCarrierAtom_invP_iff]

theorem meet_top_left {k : Nat} (v : Mk k) : meet .top v = v := by simp [meet]

theorem meet_top_right {k : Nat} (u : Mk k) : meet u .top = u := by
  unfold meet; by_cases h : u = .top <;> simp [h]

theorem meet_bot_left {k : Nat} (v : Mk k) : meet .bot v = .bot := by
  unfold meet
  by_cases hv : v = .top
  · subst hv; simp
  · by_cases hbot : (.bot : Mk k) = v
    · simp [← hbot]
    · simp [hv, hbot]

theorem meet_bot_right {k : Nat} (u : Mk k) : meet u .bot = .bot := by
  unfold meet
  by_cases hu : u = .top
  · subst hu; simp
  · by_cases hbot : u = .bot
    · subst hbot; simp
    · simp [hu, hbot]

theorem meet_self {k : Nat} (u : Mk k) : meet u u = u := by
  unfold meet; by_cases h : u = .top <;> simp [h]

theorem meet_comm {k : Nat} (u v : Mk k) : meet u v = meet v u := by
  unfold meet
  by_cases hu : u = .top
  · subst hu; by_cases hv : v = .top <;> simp [hv]
  · by_cases hv : v = .top
    · subst hv; simp [hu]
    · by_cases huv : u = v
      · subst huv; simp [hu]
      · simp [hu, hv, huv, Ne.symm huv]

theorem meet_assoc {k : Nat} (u v w : Mk k) : meet (meet u v) w = meet u (meet v w) := by
  unfold meet
  by_cases hu : u = .top
  · subst hu; simp
  · by_cases hv : v = .top
    · subst hv; simp [hu]
    · by_cases hw : w = .top
      · subst hw; by_cases huv : u = v <;> simp [hu, hv, huv]
      · by_cases huv : u = v
        · subst huv; by_cases huw : u = w
          · subst huw; simp [hu]
          · simp [hu, hw, huw, eq_comm]
        · by_cases hvw : v = w
          · subst hvw; simp [hu, hv, huv]
          · simp [hu, hv, hw, huv, hvw, eq_comm]

theorem join_bot_left {k : Nat} (v : Mk k) : join .bot v = v := by simp [join]

theorem join_bot_right {k : Nat} (u : Mk k) : join u .bot = u := by
  unfold join; by_cases h : u = .bot <;> simp [h]

theorem join_top_left {k : Nat} (v : Mk k) : join .top v = .top := by
  unfold join
  by_cases hv : v = .bot
  · subst hv; simp
  · by_cases htop : (.top : Mk k) = v
    · simp [← htop]
    · simp [hv, htop]

theorem join_top_right {k : Nat} (u : Mk k) : join u .top = .top := by
  unfold join
  by_cases hu : u = .bot
  · subst hu; simp
  · by_cases htop : u = .top
    · subst htop; simp
    · simp [hu, htop]

theorem join_self {k : Nat} (u : Mk k) : join u u = u := by
  unfold join; by_cases h : u = .bot <;> simp [h]

theorem join_comm {k : Nat} (u v : Mk k) : join u v = join v u := by
  unfold join
  by_cases hu : u = .bot
  · subst hu; by_cases hv : v = .bot <;> simp [hv]
  · by_cases hv : v = .bot
    · subst hv; simp [hu]
    · by_cases huv : u = v
      · subst huv; simp [hu]
      · simp [hu, hv, huv, Ne.symm huv]

theorem join_meet_absorb {k : Nat} (u v : Mk k) : join u (meet u v) = u := by
  unfold meet join
  by_cases hu : u = .top
  · subst hu; by_cases hv : v = .bot <;> simp [hv]
  · by_cases hv : v = .top
    · subst hv; by_cases hub : u = .bot <;> simp [hub]
    · by_cases huv : u = v
      · subst huv; by_cases hub : u = .bot <;> simp [hub]
      · by_cases hub : u = .bot <;> simp [hu, hv, huv, hub]

theorem meet_ne_atoms {k : Nat} (u v : Mk k)
    (hu : isCarrierAtom u) (hv : isCarrierAtom v) (hne : u ≠ v) :
    meet u v = .bot := by
  have hut : u ≠ .top := by cases u with | top => cases hu | _ => intro h; cases h
  have hvt : v ≠ .top := by cases v with | top => cases hv | _ => intro h; cases h
  simp [meet, hut, hvt, hne]

theorem join_ne_atoms {k : Nat} (u v : Mk k)
    (hu : isCarrierAtom u) (hv : isCarrierAtom v) (hne : u ≠ v) :
    join u v = .top := by
  have hub : u ≠ .bot := by cases u with | bot => cases hu | _ => intro h; cases h
  have hvb : v ≠ .bot := by cases v with | bot => cases hv | _ => intro h; cases h
  simp [join, hub, hvb, hne]

theorem invP_meet {k : Nat} (u v : Mk k) : invP (meet u v) = meet (invP u) (invP v) := by
  have htop : ∀ w : Mk k, invP w = .top ↔ w = .top := by intro w; cases w <;> simp [invP]
  unfold meet
  by_cases hu : u = .top
  · subst hu; simp [invP]
  · by_cases hv : v = .top
    · subst hv; simp [invP, hu]
    · by_cases huv : u = v
      · subst huv; simp [htop, hu]
      · have hne : invP u ≠ invP v := fun h => huv (invP_inj h)
        have hut : invP u ≠ .top := fun h => hu ((htop u).mp h)
        have hvt : invP v ≠ .top := fun h => hv ((htop v).mp h)
        simp only [hu, hv, huv, hut, hvt, hne, ite_false]; rfl

theorem invP_join {k : Nat} (u v : Mk k) : invP (join u v) = join (invP u) (invP v) := by
  have hbot : ∀ w : Mk k, invP w = .bot ↔ w = .bot := by intro w; cases w <;> simp [invP]
  unfold join
  by_cases hu : u = .bot
  · subst hu; simp [invP]
  · by_cases hv : v = .bot
    · subst hv; simp [invP, hu]
    · by_cases huv : u = v
      · subst huv; simp [hbot, hu]
      · have hne : invP u ≠ invP v := fun h => huv (invP_inj h)
        have hub : invP u ≠ .bot := fun h => hu ((hbot u).mp h)
        have hvb : invP v ≠ .bot := fun h => hv ((hbot v).mp h)
        simp only [hu, hv, huv, hub, hvb, hne, ite_false]; rfl

theorem invPBool_meet {k : Nat} (f : Bool) (u v : Mk k) :
    invPBool f (meet u v) = meet (invPBool f u) (invPBool f v) := by
  cases f <;> simp [invPBool, invP_meet]

theorem invPBool_join {k : Nat} (f : Bool) (u v : Mk k) :
    invPBool f (join u v) = join (invPBool f u) (invPBool f v) := by
  cases f <;> simp [invPBool, invP_join]

theorem meet_eq_top_iff {k : Nat} (u v : Mk k) :
    meet u v = .top ↔ u = .top ∧ v = .top := by
  constructor
  · intro h; unfold meet at h
    by_cases hu : u = .top
    · simp only [hu, ite_true] at h; exact ⟨hu, h⟩
    · by_cases hv : v = .top
      · simp only [hu, hv, ite_true, ite_false] at h
      · by_cases huv : u = v
        · simp only [hv, huv, ite_true, ite_false] at h
        · simp only [hu, hv, huv, ite_false] at h; cases h
  · intro ⟨hu, hv⟩; rw [hu, hv]; rfl

theorem join_eq_bot_iff {k : Nat} (u v : Mk k) :
    join u v = .bot ↔ u = .bot ∧ v = .bot := by
  constructor
  · intro h; unfold join at h
    by_cases hu : u = .bot
    · simp only [hu, ite_true] at h; exact ⟨hu, h⟩
    · by_cases hv : v = .bot
      · simp only [hu, hv, ite_true, ite_false] at h
      · by_cases huv : u = v
        · simp only [hv, huv, ite_true, ite_false] at h
        · simp only [hu, hv, huv, ite_false] at h; cases h
  · intro ⟨hu, hv⟩; rw [hu, hv]; rfl

theorem meet_atom_cases {k : Nat} (u v : Mk k) (h : isCarrierAtom (meet u v)) :
    meet u v = u ∨ meet u v = v := by
  unfold meet at h ⊢
  by_cases hu : u = .top
  · simp [hu]
  · by_cases hv : v = .top
    · simp [hu, hv]
    · by_cases huv : u = v
      · simp [hv, huv]
      · simp only [hu, hv, huv, ite_false] at h; cases h

theorem join_atom_cases {k : Nat} (u v : Mk k) (h : isCarrierAtom (join u v)) :
    join u v = u ∨ join u v = v := by
  unfold join at h ⊢
  by_cases hu : u = .bot
  · simp [hu]
  · by_cases hv : v = .bot
    · simp [hu, hv]
    · by_cases huv : u = v
      · simp [hv, huv]
      · simp only [hu, hv, huv, ite_false] at h; cases h

/-! ### 2. Partial order `Mk.le` and monotonicity -/

theorem le_refl {k : Nat} (u : Mk k) : le u u := Or.inr (Or.inr rfl)

theorem le_bot_left {k : Nat} (u : Mk k) : le .bot u := Or.inl rfl

theorem le_top_right {k : Nat} (u : Mk k) : le u .top := Or.inr (Or.inl rfl)

theorem le_trans {k : Nat} {u v w : Mk k} (h1 : le u v) (h2 : le v w) : le u w := by
  rcases h1 with rfl | rfl | rfl
  · exact le_bot_left w
  · rcases h2 with h | rfl | rfl
    · cases h
    · exact le_top_right u
    · exact le_top_right u
  · exact h2

theorem le_bot_iff {k : Nat} {u : Mk k} : le u .bot ↔ u = .bot := by
  constructor
  · intro h; rcases h with rfl | h | rfl
    · rfl
    · cases h
    · rfl
  · intro h; subst h; exact le_bot_left .bot

theorem le_invP {k : Nat} {u v : Mk k} (h : le u v) : le (invP u) (invP v) := by
  rcases h with rfl | rfl | rfl
  · exact le_bot_left _
  · exact le_top_right _
  · exact le_refl _

theorem le_invPBool {k : Nat} (f : Bool) {u v : Mk k} (h : le u v) :
    le (invPBool f u) (invPBool f v) := by
  cases f
  · exact h
  · exact le_invP h

theorem le_join_left {k : Nat} (u v : Mk k) : le u (join u v) := by
  unfold join
  by_cases hu : u = .bot
  · subst hu; exact le_bot_left _
  · by_cases hv : v = .bot
    · simp [hu, hv, le_refl]
    · by_cases huv : u = v
      · simp [hv, huv, le_refl]
      · simp [hu, hv, huv, le_top_right]

theorem le_join_right {k : Nat} (u v : Mk k) : le v (join u v) := by
  rw [join_comm]; exact le_join_left v u

theorem meet_le_left {k : Nat} (u v : Mk k) : le (meet u v) u := by
  unfold meet
  by_cases hu : u = .top
  · subst hu; exact le_top_right _
  · by_cases hv : v = .top
    · simp [hu, hv, le_refl]
    · by_cases huv : u = v
      · simp [hv, huv, le_refl]
      · simp [hu, hv, huv, le_bot_left]

theorem meet_le_right {k : Nat} (u v : Mk k) : le (meet u v) v := by
  rw [meet_comm]; exact meet_le_left v u

theorem le_meet {k : Nat} {u1 u2 v1 v2 : Mk k} (hu : le u1 u2) (hv : le v1 v2) :
    le (meet u1 v1) (meet u2 v2) := by
  rcases hu with rfl | rfl | rfl
  · rw [meet_bot_left]; exact le_bot_left _
  · rw [meet_top_left]
    rcases hv with rfl | rfl | rfl
    · rw [meet_bot_right]; exact le_bot_left _
    · exact le_top_right _
    · exact meet_le_right u1 v1
  · rcases hv with rfl | rfl | rfl
    · rw [meet_bot_right]; exact le_bot_left _
    · rw [meet_top_right]; exact meet_le_left u1 v1
    · exact le_refl _

theorem le_join {k : Nat} {u1 u2 v1 v2 : Mk k} (hu : le u1 u2) (hv : le v1 v2) :
    le (join u1 v1) (join u2 v2) := by
  rcases hu with rfl | rfl | rfl
  · rw [join_bot_left]
    rcases hv with rfl | rfl | rfl
    · exact le_bot_left _
    · rw [join_top_right]; exact le_top_right _
    · exact le_join_right u2 v1
  · rw [join_top_left]; exact le_top_right _
  · rcases hv with rfl | rfl | rfl
    · rw [join_bot_right]; exact le_join_left u1 v2
    · rw [join_top_right]; exact le_top_right _
    · exact le_refl _

theorem join_strict_atoms {k : Nat} {u v : Mk k}
    (hu : u ≠ join u v) (hv : v ≠ join u v) :
    isCarrierAtom u ∧ isCarrierAtom v ∧ u ≠ v ∧ join u v = .top := by
  have hub : u ≠ .bot := fun h => by subst h; rw [join_bot_left] at hv; exact hv rfl
  have hvb : v ≠ .bot := fun h => by subst h; rw [join_bot_right] at hu; exact hu rfl
  have hut : u ≠ .top := fun h => by subst h; rw [join_top_left] at hu; exact hu rfl
  have hvt : v ≠ .top := fun h => by subst h; rw [join_top_right] at hv; exact hv rfl
  have huv : u ≠ v := fun h => by subst h; rw [join_self] at hu; exact hu rfl
  have hua : isCarrierAtom u := by cases u <;> simp_all [isCarrierAtom]
  have hva : isCarrierAtom v := by cases v <;> simp_all [isCarrierAtom]
  exact ⟨hua, hva, huv, join_ne_atoms u v hua hva huv⟩

theorem inUp_meet {k : Nat} (c p q : Mk k) (hc : isCarrierAtom c) :
    inUp c (meet p q) = (inUp c p && inUp c q) := by
  have hcb : c ≠ .bot := by cases c with | bot => cases hc | _ => intro h; cases h
  have hct : c ≠ .top := by cases c with | top => cases hc | _ => intro h; cases h
  unfold inUp meet
  by_cases hp : p = .top
  · subst hp; simp
  · by_cases hq : q = .top
    · subst hq; simp [hp]
    · by_cases hpq : p = q
      · subst hpq; simp [hp]
      · simp only [hp, hq, hpq, ite_false]
        by_cases hpc : p = c
        · subst hpc; simp [Ne.symm hpq, hcb.symm]
        · simp [hpc, hcb.symm]

theorem inUp_join_of_left {k : Nat} (c p q : Mk k) (hc : isCarrierAtom c)
    (hp : inUp c p = true) : inUp c (join p q) = true := by
  have hcb : c ≠ .bot := by cases c with | bot => cases hc | _ => intro h; cases h
  unfold inUp at hp ⊢
  simp only [Bool.or_eq_true, decide_eq_true_iff] at hp ⊢
  rcases hp with rfl | rfl
  · unfold join; simp only [hcb, ite_false]
    by_cases hq : q = .bot
    · simp [hq]
    · by_cases hpq : p = q <;> simp [hq, hpq]
  · exact Or.inr (join_top_left q)

theorem inUp_join_of_right {k : Nat} (c p q : Mk k) (hc : isCarrierAtom c)
    (hq : inUp c q = true) : inUp c (join p q) = true := by
  rw [join_comm]; exact inUp_join_of_left c q p hc hq

theorem inUp_join_false {k : Nat} {c p q : Mk k} (hc : isCarrierAtom c)
    (h : inUp c (join p q) = false) : inUp c p = false ∧ inUp c q = false := by
  constructor
  · cases hp : inUp c p
    · rfl
    · rw [inUp_join_of_left c p q hc hp] at h; cases h
  · cases hq : inUp c q
    · rfl
    · rw [inUp_join_of_right c p q hc hq] at h; cases h

theorem inUp_neut_invPBool {k : Nat} (f : Bool) (u : Mk k) :
    inUp .neut (invPBool f u) = inUp .neut u := by
  cases u <;> cases f <;> rfl

end Mk

/-! ### 3. Atom words and orbit-merge / orbit-erase maps -/

/-- Atom type `R_k = A_{nf,k} ⊔ {e}`, with `none` representing the fixed atom `e`. -/
abbrev RAtom (k : Nat) := Option (Fin k × Bool)

def embedAtom {k : Nat} : RAtom k → Mk k
  | none        => .neut
  | some (j, b) => .atom j b

def invPRAtom {k : Nat} : RAtom k → RAtom k
  | none        => none
  | some (j, b) => some (j, !b)

def invPRAtomBool {k : Nat} (flip : Bool) (a : RAtom k) : RAtom k :=
  if flip then invPRAtom a else a

theorem embedAtom_inj {k : Nat} {a b : RAtom k} (h : embedAtom a = embedAtom b) : a = b := by
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some _ => cases h
  | some jb1 =>
      cases b with
      | none => cases h
      | some jb2 =>
          cases jb1; cases jb2
          injection h with h1 h2
          rw [h1, h2]

theorem embedAtom_isCarrierAtom {k : Nat} (a : RAtom k) : Mk.isCarrierAtom (embedAtom a) := by
  cases a with
  | none => trivial
  | some jb => cases jb; trivial

theorem embedAtom_invP {k : Nat} (a : RAtom k) :
    embedAtom (invPRAtom a) = Mk.invP (embedAtom a) := by
  cases a with
  | none => rfl
  | some jb => cases jb; rfl

theorem embedAtom_invPBool {k : Nat} (f : Bool) (a : RAtom k) :
    embedAtom (invPRAtomBool f a) = Mk.invPBool f (embedAtom a) := by
  cases f <;> simp [invPRAtomBool, Mk.invPBool, embedAtom_invP]

abbrev Word (k n : Nat) := Fin n → RAtom k

def embed {k n : Nat} (x : Word k n) : Fin n → Mk k :=
  fun i => embedAtom (x i)

/-- Cross-class pair indicator: `flip = false` (same sign), `flip = true` (opposite sign). -/
def isDCrossPair {k : Nat} (i j : Nat) (flip : Bool) : Mk k → Mk k → Bool
  | .atom o1 s1, .atom o2 s2 =>
      decide (((o1.val = i ∧ o2.val = j) ∨ (o1.val = j ∧ o2.val = i)) ∧ xor s1 s2 = flip)
  | _, _ => false

/-- Merge orbit `oi` into orbit `oj` with sign twist `flip` on `R_k`. -/
def mergeAtomMap {k : Nat} (oi oj : Fin k) (flip : Bool) : RAtom k → RAtom k
  | none => none
  | some (o, s) => if o = oi then some (oj, xor s flip) else some (o, s)

/-- Merge orbit `oi` into orbit `oj` with sign twist `flip` on `M_k`. -/
def mergeMkMap {k : Nat} (oi oj : Fin k) (flip : Bool) : Mk k → Mk k
  | .bot => .bot
  | .top => .top
  | .neut => .neut
  | .atom o s => if o = oi then .atom oj (xor s flip) else .atom o s

/-- Collapse orbit `oi` to `e` on `R_k`. -/
def eraseAtomMap {k : Nat} (oi : Fin k) : RAtom k → RAtom k
  | none => none
  | some (o, s) => if o = oi then none else some (o, s)

/-- Collapse orbit `oi` to `e` on `M_k`. -/
def eraseMkMap {k : Nat} (oi : Fin k) : Mk k → Mk k
  | .bot => .bot
  | .top => .top
  | .neut => .neut
  | .atom o s => if o = oi then .neut else .atom o s

theorem mergeMkMap_invPBool {k : Nat} (oi oj : Fin k) (flip f : Bool) (u : Mk k) :
    mergeMkMap oi oj flip (Mk.invPBool f u) = Mk.invPBool f (mergeMkMap oi oj flip u) := by
  cases u with
  | bot | top | neut => cases f <;> rfl
  | atom o s =>
      simp only [Mk.invPBool_atom, mergeMkMap]
      by_cases h : o = oi
      · simp only [h, ite_true, Mk.invPBool_atom]
        cases f <;> cases s <;> cases flip <;> rfl
      · simp [h, Mk.invPBool_atom]

theorem mergeMkMap_embedAtom {k : Nat} (oi oj : Fin k) (flip : Bool) (a : RAtom k) :
    mergeMkMap oi oj flip (embedAtom a) = embedAtom (mergeAtomMap oi oj flip a) := by
  cases a with
  | none => rfl
  | some ob =>
      simp only [embedAtom, mergeMkMap, mergeAtomMap]
      by_cases h : ob.1 = oi <;> simp [h]

theorem mergeMkMap_isCarrierAtom {k : Nat} (oi oj : Fin k) (flip : Bool) {u : Mk k}
    (hu : Mk.isCarrierAtom u) : Mk.isCarrierAtom (mergeMkMap oi oj flip u) := by
  cases u with
  | bot | top => cases hu
  | neut => trivial
  | atom o s => simp only [mergeMkMap]; split <;> trivial

theorem mergeMkMap_eq_of_not_cross {k : Nat} {oi oj : Fin k} (hne : oi ≠ oj) (flip : Bool)
    (u v : Mk k) (hnc : isDCrossPair oi.val oj.val flip u v = false) :
    mergeMkMap oi oj flip (Mk.meet u v) = Mk.meet (mergeMkMap oi oj flip u) (mergeMkMap oi oj flip v) ∧
    mergeMkMap oi oj flip (Mk.join u v) = Mk.join (mergeMkMap oi oj flip u) (mergeMkMap oi oj flip v) := by
  have hne_atom : ∀ o1 s1 o2 s2,
      Mk.atom o1 s1 ≠ .atom o2 s2 →
      isDCrossPair oi.val oj.val flip (.atom o1 s1) (.atom o2 s2) = false →
      mergeMkMap oi oj flip (.atom o1 s1) ≠ mergeMkMap oi oj flip (.atom o2 s2) := by
    intro o1 s1 o2 s2 hne' hnc' heq
    simp only [mergeMkMap] at heq
    simp only [isDCrossPair, decide_eq_false_iff_not] at hnc'
    by_cases h1 : o1 = oi <;> by_cases h2 : o2 = oi
    · subst h1; subst h2; simp only [ite_true] at heq
      injection heq with _ hs
      have : s1 = s2 := by cases s1 <;> cases s2 <;> cases flip <;> first | rfl | cases hs
      subst this; exact hne' rfl
    · subst h1; simp only [ite_true, h2, ite_false] at heq
      injection heq with ho hs
      apply hnc'; refine ⟨Or.inl ⟨rfl, congrArg Fin.val ho.symm⟩, ?_⟩
      cases s1 <;> cases s2 <;> cases flip <;> first | rfl | cases hs
    · subst h2; simp only [h1, ite_false, ite_true] at heq
      injection heq with ho hs
      apply hnc'; refine ⟨Or.inr ⟨congrArg Fin.val ho, rfl⟩, ?_⟩
      cases s1 <;> cases s2 <;> cases flip <;> first | rfl | cases hs
    · simp only [h1, h2, ite_false] at heq; exact hne' heq
  constructor
  · cases u with
    | bot => simp [Mk.meet_bot_left, mergeMkMap]
    | top => simp [Mk.meet_top_left, mergeMkMap]
    | neut => cases v with
      | bot => simp [Mk.meet_bot_right, mergeMkMap]
      | top => simp [Mk.meet_top_right, mergeMkMap]
      | neut => simp [Mk.meet_self, mergeMkMap]
      | atom o s =>
          rw [Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h)]
          simp only [mergeMkMap]
          split <;> exact (Mk.meet_ne_atoms .neut (.atom _ _) trivial trivial (fun h => by cases h)).symm
    | atom o1 s1 => cases v with
      | bot => simp [Mk.meet_bot_right, mergeMkMap]
      | top => simp [Mk.meet_top_right, mergeMkMap]
      | neut =>
          rw [Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h)]
          simp only [mergeMkMap]
          split <;> exact (Mk.meet_ne_atoms (.atom _ _) .neut trivial trivial (fun h => by cases h)).symm
      | atom o2 s2 =>
          by_cases he : Mk.atom o1 s1 = .atom o2 s2
          · rw [he, Mk.meet_self, Mk.meet_self]
          · rw [Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial he]
            exact (Mk.meet_ne_atoms (mergeMkMap oi oj flip (.atom o1 s1)) (mergeMkMap oi oj flip (.atom o2 s2))
              (mergeMkMap_isCarrierAtom oi oj flip trivial)
              (mergeMkMap_isCarrierAtom oi oj flip trivial) (hne_atom o1 s1 o2 s2 he hnc)).symm
  · cases u with
    | bot => simp [Mk.join_bot_left, mergeMkMap]
    | top => simp [Mk.join_top_left, mergeMkMap]
    | neut => cases v with
      | bot => simp [Mk.join_bot_right, mergeMkMap]
      | top => simp [Mk.join_top_right, mergeMkMap]
      | neut => simp [Mk.join_self, mergeMkMap]
      | atom o s =>
          rw [Mk.join_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h)]
          simp only [mergeMkMap]
          split <;> exact (Mk.join_ne_atoms .neut (.atom _ _) trivial trivial (fun h => by cases h)).symm
    | atom o1 s1 => cases v with
      | bot => simp [Mk.join_bot_right, mergeMkMap]
      | top => simp [Mk.join_top_right, mergeMkMap]
      | neut =>
          rw [Mk.join_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h)]
          simp only [mergeMkMap]
          split <;> exact (Mk.join_ne_atoms (.atom _ _) .neut trivial trivial (fun h => by cases h)).symm
      | atom o2 s2 =>
          by_cases he : Mk.atom o1 s1 = .atom o2 s2
          · rw [he, Mk.join_self, Mk.join_self]
          · rw [Mk.join_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial he]
            exact (Mk.join_ne_atoms (mergeMkMap oi oj flip (.atom o1 s1)) (mergeMkMap oi oj flip (.atom o2 s2))
              (mergeMkMap_isCarrierAtom oi oj flip trivial)
              (mergeMkMap_isCarrierAtom oi oj flip trivial) (hne_atom o1 s1 o2 s2 he hnc)).symm

theorem eraseMkMap_invPBool {k : Nat} (oi : Fin k) (f : Bool) (u : Mk k) :
    eraseMkMap oi (Mk.invPBool f u) = Mk.invPBool f (eraseMkMap oi u) := by
  cases u with
  | bot | top | neut => cases f <;> rfl
  | atom o s =>
      simp only [Mk.invPBool_atom, eraseMkMap]
      by_cases h : o = oi <;> simp [h, Mk.invPBool_neut, Mk.invPBool_atom]

theorem eraseMkMap_embedAtom {k : Nat} (oi : Fin k) (a : RAtom k) :
    eraseMkMap oi (embedAtom a) = embedAtom (eraseAtomMap oi a) := by
  cases a with
  | none => rfl
  | some ob =>
      simp only [embedAtom, eraseMkMap, eraseAtomMap]
      by_cases h : ob.1 = oi <;> simp [h]

theorem eraseMkMap_isCarrierAtom {k : Nat} (oi : Fin k) {u : Mk k}
    (hu : Mk.isCarrierAtom u) : Mk.isCarrierAtom (eraseMkMap oi u) := by
  cases u with
  | bot | top => cases hu
  | neut => trivial
  | atom o s => simp only [eraseMkMap]; split <;> trivial

/-! ### 4. Choice-free finite-list and arithmetic combinators -/

def memDecList {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | a :: as => decide (x = a) || memDecList x as

theorem memDecList_eq_true {α : Type} [DecidableEq α] (x : α) :
    (l : List α) → (memDecList x l = true ↔ x ∈ l)
  | [] => by simp [memDecList]
  | a :: as => by
      simp only [memDecList, Bool.or_eq_true, decide_eq_true_iff, List.mem_cons, memDecList_eq_true x as]

theorem memDecList_eq_false {α : Type} [DecidableEq α] (x : α) (l : List α) :
    memDecList x l = false ↔ x ∉ l := by
  cases h : memDecList x l with
  | false =>
      constructor
      · intro _ hm; have := (memDecList_eq_true x l).mpr hm; rw [h] at this; cases this
      · intro _; rfl
  | true =>
      constructor
      · intro hc; cases hc
      · intro hnot; exact absurd ((memDecList_eq_true x l).mp h) hnot

theorem mem_exists_fin_getElem {α : Type} {x : α} :
    (l : List α) → x ∈ l → ∃ i : Fin l.length, l[i.val] = x
  | [], h => by cases h
  | _ :: as, h => by
      cases h with
      | head => exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
      | tail _ hm =>
          obtain ⟨⟨i, hi⟩, heq⟩ := mem_exists_fin_getElem as hm
          exact ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, heq⟩

def sumNat {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => f a + sumNat f as

theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat f [] = 0 := rfl

theorem sumNat_cons {α : Type} (f : α → Nat) (a : α) (as : List α) :
    sumNat f (a :: as) = f a + sumNat f as := rfl

theorem sumNat_append {α : Type} (f : α → Nat) :
    (l1 l2 : List α) → sumNat f (l1 ++ l2) = sumNat f l1 + sumNat f l2
  | [], _ => by simp [sumNat]
  | _ :: as, l2 => by simp only [List.cons_append, sumNat, sumNat_append f as l2]; omega

theorem sumNat_map {α β : Type} (g : α → β) (f : β → Nat) :
    (l : List α) → sumNat f (l.map g) = sumNat (fun a => f (g a)) l
  | [] => rfl
  | _ :: as => by simp only [List.map_cons, sumNat, sumNat_map g f as]

theorem sumNat_const {α : Type} (c : Nat) :
    (l : List α) → sumNat (fun _ => c) l = c * l.length
  | [] => rfl
  | _ :: as => by
      simp only [sumNat, List.length_cons, sumNat_const c as]
      rw [Nat.mul_succ]; omega

theorem sumNat_add {α : Type} (f g : α → Nat) :
    (l : List α) → sumNat (fun a => f a + g a) l = sumNat f l + sumNat g l
  | [] => rfl
  | _ :: as => by simp only [sumNat, sumNat_add f g as]; omega

theorem sumNat_mul_left {α : Type} (c : Nat) (f : α → Nat) :
    (l : List α) → sumNat (fun a => c * f a) l = c * sumNat f l
  | [] => by simp [sumNat]
  | a :: as => by simp only [sumNat, sumNat_mul_left c f as, Nat.mul_add]

theorem sumNat_le {α : Type} (f g : α → Nat) :
    (l : List α) → (∀ a ∈ l, f a ≤ g a) → sumNat f l ≤ sumNat g l
  | [], _ => Nat.zero_le _
  | a :: as, h => by
      have h1 := h a (List.Mem.head _)
      have h2 := sumNat_le f g as (fun x hx => h x (List.Mem.tail _ hx))
      simp only [sumNat]; omega

theorem sumNat_congr {α : Type} (f g : α → Nat) :
    (l : List α) → (∀ a ∈ l, f a = g a) → sumNat f l = sumNat g l
  | [], _ => rfl
  | a :: as, h => by
      simp only [sumNat, h a (List.Mem.head _),
                 sumNat_congr f g as (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumNat_swap {α β : Type} (f : α → β → Nat) :
    (la : List α) → (lb : List β) →
    sumNat (fun a => sumNat (f a) lb) la = sumNat (fun b => sumNat (fun a => f a b) la) lb
  | [], lb => by
      simp only [sumNat]
      induction lb with
      | nil => rfl
      | cons _ bs ih => rw [sumNat_cons, Nat.zero_add]; exact ih
  | a :: as, lb => by
      simp only [sumNat, sumNat_swap f as lb, sumNat_add]

theorem single_le_sumNat {α : Type} (f : α → Nat) {x : α} :
    (l : List α) → x ∈ l → f x ≤ sumNat f l
  | [], h => by cases h
  | _ :: as, h => by
      simp only [sumNat]
      cases h with
      | head => omega
      | tail _ hm => have := single_le_sumNat f as hm; omega

theorem sumNat_eq_zero_iff {α : Type} (f : α → Nat) :
    (l : List α) → (sumNat f l = 0 ↔ ∀ a ∈ l, f a = 0)
  | [] => ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | a :: as => by
      simp only [sumNat, Nat.add_eq_zero_iff, sumNat_eq_zero_iff f as]
      constructor
      · intro ⟨h1, h2⟩ x hx
        cases hx with | head => exact h1 | tail _ hm => exact h2 x hm
      · intro h; exact ⟨h a (List.Mem.head _), fun x hx => h x (List.Mem.tail _ hx)⟩

theorem sumNat_ite_eq {α : Type} [DecidableEq α] (c : α) (v : Nat) :
    (l : List α) → l.Nodup →
    sumNat (fun a => if a = c then v else 0) l = if c ∈ l then v else 0
  | [], _ => by simp [sumNat]
  | a :: as, hnd => by
      rcases List.pairwise_cons.mp hnd with ⟨hna, hnas⟩
      simp only [sumNat, sumNat_ite_eq c v as hnas, List.mem_cons]
      by_cases hac : a = c
      · subst hac
        have hnot : a ∉ as := fun hm => hna a hm rfl
        simp [hnot]
      · simp [hac, Ne.symm hac]

/-- Constructive `sumNat_ite_eq` without synthesizing `Decidable (c ∈ l)`. -/
theorem sumNat_ite_eq_of_mem {α : Type} [DecidableEq α] (c : α) (v : Nat) :
    (l : List α) → l.Nodup → c ∈ l →
    sumNat (fun a => if a = c then v else 0) l = v
  | [], _, hm => nomatch hm
  | a :: as, hnd, hm => by
      rcases List.pairwise_cons.mp hnd with ⟨hna, hnas⟩
      simp only [sumNat]
      by_cases hac : a = c
      · subst hac
        have hnot : a ∉ as := fun h => hna a h rfl
        have h0 : sumNat (fun x => if x = a then v else 0) as = 0 :=
          (sumNat_eq_zero_iff _ _).mpr (fun x hx => by
            have hne : x ≠ a := fun h => hnot (h ▸ hx)
            simp [hne])
        simp [h0]
      · have hcas : c ∈ as := by cases hm with | head => exact absurd rfl hac | tail _ h => exact h
        simp only [hac, ite_false, Nat.zero_add]
        exact sumNat_ite_eq_of_mem c v as hnas hcas

theorem sumNat_ite_eq_of_not_mem {α : Type} [DecidableEq α] (c : α) (v : Nat)
    (l : List α) (hnm : c ∉ l) :
    sumNat (fun a => if a = c then v else 0) l = 0 :=
  (sumNat_eq_zero_iff _ _).mpr (fun x hx => by
    have hne : x ≠ c := fun h => hnm (h ▸ hx)
    simp [hne])

theorem sumNat_ite_pair_eq {α : Type} [DecidableEq α] (c : α) (f : α → Nat)
    (l : List α) (hnd : l.Nodup) (hc : c ∈ l) :
    sumNat (fun a => if a = c then f a else 0) l = f c := by
  have hc' : sumNat (fun a => if a = c then f a else 0) l =
             sumNat (fun a => if a = c then f c else 0) l :=
    sumNat_congr _ _ l (fun a _ => by by_cases h : a = c <;> simp [h])
  rw [hc', sumNat_ite_eq c (f c) l hnd]; simp [hc]

theorem countP_eq_sumNat {α : Type} (p : α → Bool) :
    (l : List α) → l.countP p = sumNat (fun a => if p a then 1 else 0) l
  | [] => rfl
  | a :: as => by
      cases hp : p a <;> simp [sumNat, hp, countP_eq_sumNat p as] <;> omega

theorem countP_le_of_imp {α : Type} (p q : α → Bool) :
    (l : List α) → (∀ a ∈ l, p a = true → q a = true) → l.countP p ≤ l.countP q
  | [], _ => Nat.zero_le _
  | a :: as, h => by
      have h1 := h a (List.Mem.head _)
      have h2 := countP_le_of_imp p q as (fun x hx => h x (List.Mem.tail _ hx))
      cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem countP_or_add_and {α : Type} (p q : α → Bool) :
    (l : List α) →
    l.countP (fun a => p a || q a) + l.countP (fun a => p a && q a) =
    l.countP p + l.countP q
  | [] => rfl
  | a :: as => by
      have ih := countP_or_add_and p q as
      cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

theorem countP_add_not {α : Type} (p : α → Bool) :
    (l : List α) → l.countP p + l.countP (fun a => !p a) = l.length
  | [] => rfl
  | a :: as => by
      have ih := countP_add_not p as
      cases hp : p a <;> simp [hp] <;> omega

theorem countP_eq_beq {α : Type} [DecidableEq α] (c : α) (l : List α) (hnd : l.Nodup) :
    l.countP (fun a => decide (a = c)) = if c ∈ l then 1 else 0 := by
  rw [countP_eq_sumNat]
  simpa using sumNat_ite_eq c 1 l hnd

theorem countP_eq_beq_of_mem {α : Type} [DecidableEq α] (c : α) (l : List α)
    (hnd : l.Nodup) (hm : c ∈ l) :
    l.countP (fun a => decide (a = c)) = 1 := by
  rw [countP_eq_sumNat]
  have h1 := sumNat_ite_eq_of_mem c 1 l hnd hm
  simpa only [decide_eq_true_eq] using h1

theorem countP_pos_iff_exists {α : Type} (p : α → Bool) (l : List α) :
    0 < l.countP p ↔ ∃ a ∈ l, p a = true := by
  exact List.countP_pos_iff

theorem length_filter_eq_countP {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => rfl
  | cons a as ih => cases hp : p a <;> simp [hp, ih]

theorem filter_congr_mem {α : Type} (p q : α → Bool) :
    (l : List α) → (∀ x ∈ l, p x = q x) → l.filter p = l.filter q
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.filter_cons, h x (List.Mem.head _),
                 filter_congr_mem p q xs (fun y hy => h y (List.Mem.tail _ hy))]

theorem countP_eq_zero_iff {α : Type} (p : α → Bool) :
    (l : List α) → (l.countP p = 0 ↔ ∀ a ∈ l, p a = false)
  | [] => ⟨(fun _ _ h => by cases h), fun _ => rfl⟩
  | a :: as => by
      have ih := countP_eq_zero_iff p as
      cases hp : p a
      · simp only [List.countP_cons, hp, Bool.false_eq_true, ite_false, Nat.add_zero]
        exact ⟨fun h x hx => by cases hx with | head => exact hp | tail _ hm => exact ih.mp h x hm,
               fun h => ih.mpr (fun x hx => h x (List.Mem.tail _ hx))⟩
      · simp only [List.countP_cons, hp, ite_true]
        exact ⟨fun h => absurd h (Nat.succ_ne_zero _),
               fun h => by have := h a (List.Mem.head _); rw [hp] at this; cases this⟩

theorem countP_false_eq_zero {α : Type} :
    (l : List α) → l.countP (fun _ => false) = 0
  | [] => rfl
  | _ :: as => by simp only [List.countP_cons, Bool.false_eq_true, ite_false, Nat.add_zero]; exact countP_false_eq_zero as

theorem nodup_range_cf : (m : Nat) → (List.range m).Nodup
  | 0 => List.Pairwise.nil
  | m + 1 => by
      rw [List.range_succ]
      refine List.pairwise_append.mpr ⟨nodup_range_cf m, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      cases hb with
      | head => have := List.mem_range.mp ha; omega
      | tail _ hm => cases hm

theorem all_true_or_false {α : Type} (p : α → Bool) :
    (l : List α) → (∀ a ∈ l, p a = true) ∨ ∃ a ∈ l, p a = false
  | [] => Or.inl (fun _ h => by cases h)
  | a :: as =>
      match hpa : p a with
      | false => Or.inr ⟨a, List.Mem.head _, hpa⟩
      | true =>
          match all_true_or_false p as with
          | Or.inl h => Or.inl (fun x hx => by cases hx with | head => exact hpa | tail _ hm => exact h x hm)
          | Or.inr ⟨x, hx, hpx⟩ => Or.inr ⟨x, List.Mem.tail _ hx, hpx⟩

theorem length_filter_memDecList {α : Type} [DecidableEq α] :
    (s : List α) → s.Nodup →
    (u : List α) → u.Nodup → (∀ x ∈ s, x ∈ u) →
    (u.filter (fun x => memDecList x s)).length = s.length := by
  intro s; induction s with
  | nil =>
      intro _ u _ _
      rw [length_filter_eq_countP, show (fun x : α => memDecList x []) = (fun _ => false) from rfl, countP_false_eq_zero]; rfl
  | cons a as ih =>
      intro hs u hu hsub
      rcases List.pairwise_cons.mp hs with ⟨hna, has⟩
      have hstep : ∀ l : List α, l.Nodup → a ∈ l →
          (l.filter (fun x => memDecList x (a :: as))).length =
          1 + (l.filter (fun x => memDecList x as)).length := by
        intro l hl ham; induction l with
        | nil => cases ham
        | cons y ys ihy =>
            rcases List.pairwise_cons.mp hl with ⟨hny, hys⟩
            cases ham with
            | head =>
                have hnot_in : a ∉ as := fun h => hna a h rfl
                have htail : ys.filter (fun x => memDecList x (a :: as)) =
                             ys.filter (fun x => memDecList x as) :=
                  filter_congr_mem _ _ ys (fun z hz => by
                    have hza : z ≠ a := fun h => hny z hz h.symm
                    simp [memDecList, hza])
                have h1 : memDecList a (a :: as) = true := (memDecList_eq_true a _).mpr (List.Mem.head _)
                have h2 : memDecList a as = false := (memDecList_eq_false a as).mpr hnot_in
                simp only [List.filter_cons, h1, h2, htail, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
                omega
            | tail _ ham' =>
                have hiff : memDecList y (a :: as) = memDecList y as := by
                  simp [memDecList, fun h => hny a ham' h]
                simp only [List.filter_cons, hiff]
                have ihval := ihy hys ham'
                cases memDecList y as <;> simp <;> omega
      rw [hstep u hu (hsub a (List.Mem.head _)), ih has u hu (fun x hx => hsub x (List.Mem.tail _ hx))]
      simp only [List.length_cons]; omega

theorem nodup_map_of_inj {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    (l : List α) → l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: as, hnd => by
      rcases List.pairwise_cons.mp hnd with ⟨hna, hnas⟩
      refine List.pairwise_cons.mpr ⟨?_, nodup_map_of_inj f hinj as hnas⟩
      intro y hy heq
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      exact hna b hb (hinj a b heq)

theorem nodup_fin_length_le {k : Nat} (l : List (Fin k)) (hnd : l.Nodup) : l.length ≤ k := by
  have h1 := List.length_filter_le (fun x : Fin k => memDecList x l) (List.finRange k)
  rw [length_filter_memDecList l hnd (List.finRange k) (List.nodup_finRange k)
        (fun x _ => List.mem_finRange x), List.length_finRange] at h1
  exact h1

def allPairs {α : Type} : List α → List (α × α)
  | [] => []
  | i :: is => (is.map (fun j => (i, j))) ++ allPairs is

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_one : (m : Nat) → choose m 1 = m
  | 0 => rfl
  | m + 1 => by simp only [choose, choose_one m]; omega

theorem choose_two_mul_two : (m : Nat) → 2 * choose m 2 = m * (m - 1)
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
      have ih := choose_two_mul_two (m + 1)
      have h1 : choose (m + 2) 2 = (m + 1) + choose (m + 1) 2 := by
        simp [choose, choose_one]; omega
      rw [h1]
      have : (m + 2) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by
        rw [Nat.add_mul, Nat.mul_comm m (m + 1), Nat.add_comm]
      have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      have hsub2 : m + 2 - 1 = m + 1 := by omega
      rw [hsub1] at ih; rw [hsub2]
      omega

theorem allPairs_length {α : Type} :
    (l : List α) → (allPairs l).length = choose l.length 2
  | [] => rfl
  | _ :: ls => by
      simp only [allPairs, List.length_append, List.length_map, List.length_cons,
                 allPairs_length ls, choose, choose_one]

theorem finRange_pairwise (m : Nat) :
    (List.finRange m).Pairwise (fun u v : Fin m => u.val < v.val) := by
  induction m with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
      rw [List.finRange_succ]
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_,
        List.Pairwise.map _ (fun {u v} h => Nat.succ_lt_succ h) ih⟩
      rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
      exact Nat.zero_lt_succ z.val

theorem allPairs_mem_both {α : Type} :
    (l : List α) → ∀ p ∈ allPairs l, p.1 ∈ l ∧ p.2 ∈ l
  | [], _, h => by cases h
  | _ :: us, p, h => by
      simp only [allPairs, List.mem_append, List.mem_map] at h
      rcases h with ⟨v, hv, rfl⟩ | ht
      · exact ⟨List.Mem.head _, List.Mem.tail _ hv⟩
      · have ⟨h1, h2⟩ := allPairs_mem_both us p ht
        exact ⟨List.Mem.tail _ h1, List.Mem.tail _ h2⟩

theorem allPairs_lt_of_pairwise {m : Nat} {a b : Fin m} :
    (l : List (Fin m)) → l.Pairwise (fun u v => u.val < v.val) →
    (a, b) ∈ allPairs l → a.val < b.val
  | [], _, h => by cases h
  | _ :: us, hpw, h => by
      rcases List.pairwise_cons.mp hpw with ⟨hult, hus⟩
      simp only [allPairs, List.mem_append, List.mem_map] at h
      rcases h with ⟨v, hv, heq⟩ | ht
      · injection heq with h1 h2; rw [← h1, ← h2]; exact hult v hv
      · exact allPairs_lt_of_pairwise us hus ht

theorem mem_allPairs_of_lt {m : Nat} {a b : Fin m} :
    (l : List (Fin m)) → l.Pairwise (fun u v => u.val < v.val) →
    a ∈ l → b ∈ l → a.val < b.val → (a, b) ∈ allPairs l
  | [], _, ha, _, _ => by cases ha
  | _ :: us, hpw, ha, hb, hlt => by
      rcases List.pairwise_cons.mp hpw with ⟨hult, hus⟩
      simp only [allPairs, List.mem_append, List.mem_map]
      cases ha with
      | head =>
          cases hb with
          | head => exact absurd hlt (Nat.lt_irrefl _)
          | tail _ hbm => exact Or.inl ⟨b, hbm, rfl⟩
      | tail _ ham =>
          cases hb with
          | head => exact absurd hlt (Nat.lt_asymm (hult a ham))
          | tail _ hbm => exact Or.inr (mem_allPairs_of_lt us hus ham hbm hlt)

theorem allPairs_nodup_of_pairwise {m : Nat} :
    (l : List (Fin m)) → l.Pairwise (fun u v => u.val < v.val) → (allPairs l).Nodup
  | [], _ => List.Pairwise.nil
  | u :: us, hpw => by
      rcases List.pairwise_cons.mp hpw with ⟨hult, hus⟩
      refine List.pairwise_append.mpr ⟨?_, allPairs_nodup_of_pairwise us hus, ?_⟩
      · exact nodup_map_of_inj (fun v => (u, v)) (fun _ _ h => by injection h) us
          (hus.imp fun h heq => by subst heq; exact Nat.lt_irrefl _ h)
      · intro p hp q hq heq
        subst heq
        rcases List.mem_map.mp hp with ⟨v, _, rfl⟩
        have h1 := (allPairs_mem_both us (u, v) hq).1
        exact Nat.lt_irrefl _ (hult u h1)

/-- Cyclic shift `(i + d) mod b` on `Fin b`. -/
def cycShift {b : Nat} (hb : 0 < b) (i : Fin b) (d : Nat) : Fin b :=
  ⟨(i.val + d) % b, Nat.mod_lt _ hb⟩

/-- Indicator `Bool → Nat`. -/
def indNat (b : Bool) : Nat := if b then 1 else 0

end OddFlatCircuitComplexity
