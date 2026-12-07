import BorelGraphMission.EdgeGrid

/-! Changing one coordinate's parity protocol by swapping colors on matched squares. -/

namespace BorelGraphMission.FreeBorelIntegerAction

open Function Set

universe u

variable {X : Type u} [MeasurableSpace X] {n : ℕ} (A : FreeBorelIntegerAction n X)

def signedBasis (i : Fin n) (s : Bool) : Fin n → ℤ :=
  if s then integerBasisVector i else -integerBasisVector i

def step (i : Fin n) (s : Bool) (x : X) : X := A.act (signedBasis i s) x

@[simp] theorem step_step_not (i : Fin n) (s : Bool) (x : X) :
    A.step i (!s) (A.step i s x) = x := by
  cases s
  · exact A.act_neg_right _ _
  · exact A.act_neg_left _ _

theorem step_comm (i j : Fin n) (s t : Bool) (x : X) :
    A.step i s (A.step j t x) = A.step j t (A.step i s x) := by
  unfold step
  rw [← A.add_act, ← A.add_act, add_comm]

theorem step_within (i : Fin n) (s : Bool) (x : X) : A.Within 1 x (A.step i s x) := by
  refine ⟨signedBasis i s, ?_, rfl⟩
  intro j
  cases s <;> by_cases hij : j = i <;> simp [signedBasis, integerBasisVector, hij]

def IsAlternatingPhase (p : X → Fin n → Bool) : Prop :=
  ∀ x i s j, p (A.step i s x) j = if j = i then !p x j else p x j

def portBit (p : X → Fin n → Bool) (x : X) (i : Fin n) (s : Bool) : Bool :=
  if s then p x i else !p x i

theorem portBit_step {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    (x : X) (i : Fin n) (s : Bool) :
    portBit p (A.step i s x) i (!s) = portBit p x i s := by
  cases s <;> simp [portBit, hp x i _ i]

def phaseColor (p : X → Fin n → Bool) (x : X) (e : Fin n × Bool) : Fin n × Bool :=
  (e.1, portBit p x e.1 e.2)

omit [MeasurableSpace X] in
theorem phaseColor_injective (p : X → Fin n → Bool) (x : X) :
    Injective (phaseColor p x) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have hij : i = j := congrArg Prod.fst h
  subst j
  have he := congrArg Prod.snd h
  change portBit p x i s = portBit p x i t at he
  cases s <;> cases t <;> cases ph : p x i <;> simp_all [portBit]

def phaseMate (p : X → Fin n → Bool) (i : Fin n) (b : Bool) (x : X) : X :=
  A.step i (p x i == b) x

theorem phaseMate_of_portBit {p : X → Fin n → Bool} {x : X} {i : Fin n} {s b : Bool}
    (he : portBit p x i s = b) : A.phaseMate p i b x = A.step i s x := by
  subst b
  unfold phaseMate
  congr 1
  cases s <;> cases ph : p x i <;> simp [portBit, ph]

theorem phaseMate_involutive {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    (i : Fin n) (b : Bool) : Involutive (A.phaseMate p i b) := by
  intro x
  let s := p x i == b
  have hbit : portBit p x i s = b := by
    cases b <;> cases ph : p x i <;> simp [portBit, s, ph]
  rw [A.phaseMate_of_portBit hbit,
    A.phaseMate_of_portBit ((A.portBit_step hp x i s).trans hbit), A.step_step_not]

theorem phaseMate_comm {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    {i j : Fin n} (hne : i ≠ j) (b c : Bool) (x : X) :
    A.phaseMate p i b (A.phaseMate p j c x) = A.phaseMate p j c (A.phaseMate p i b x) := by
  unfold phaseMate
  rw [hp, hp]
  simp only [hne, hne.symm, if_false]
  exact A.step_comm _ _ _ _ _

def toggledPhase {X : Type u} {n : ℕ} (p : X → Fin n → Bool)
    (i : Fin n) (τ : X → Bool) (x : X) (j : Fin n) : Bool :=
  if j = i then (p x j ^^ τ x) else p x j

omit [MeasurableSpace X] in
theorem toggledPhase_portBit {p : X → Fin n → Bool} (i : Fin n) (τ : X → Bool)
    (x : X) (j : Fin n) (s : Bool) :
    portBit (toggledPhase p i τ) x j s =
      if j = i then (portBit p x j s ^^ τ x) else portBit p x j s := by
  by_cases hji : j = i
  · subst j
    cases s <;> cases h : p x i <;> cases ht : τ x <;>
      simp [toggledPhase, portBit, h, ht]
  · simp [toggledPhase,portBit,hji]

def flipAt (p : X → Fin n → Bool) (i : Fin n) (τ : X → Bool) (x : X) : Bool :=
  τ x != τ (A.phaseMate p i false x)

def switchedColor (p : X → Fin n → Bool) (i j : Fin n) (τ : X → Bool)
    (x : X) (e : Fin n × Bool) : Fin n × Bool :=
  (if A.flipAt p i τ x then Equiv.swap (i,τ x) (j,false) else Equiv.refl _)
    (phaseColor (toggledPhase p i τ) x e)

theorem switchedColor_injective (p : X → Fin n → Bool) (i j : Fin n)
    (τ : X → Bool) (x : X) :
    Injective (A.switchedColor p i j τ x) :=
  (if A.flipAt p i τ x then Equiv.swap (i,τ x) (j,false) else Equiv.refl _).injective.comp
    (phaseColor_injective _ _)

private theorem switchedColor_eval (p : X → Fin n → Bool) {i j : Fin n} (hij : i ≠ j)
    (τ : X → Bool) (x : X) (k : Fin n) (s : Bool) :
    A.switchedColor p i j τ x (k,s) =
      if k = i then
        if portBit p x k s then (i,!τ x)
        else if A.flipAt p i τ x then (j,false) else (i,τ x)
      else if k = j ∧ portBit p x k s = false then
        if A.flipAt p i τ x then (i,τ x) else (j,false)
      else (k,portBit p x k s) := by
  unfold switchedColor phaseColor
  rw [toggledPhase_portBit]
  by_cases hki : k = i
  · subst k
    simp only
    cases h : portBit p x i s
    · simp only [Bool.false_xor, Bool.false_eq_true, if_false]
      split
      · exact Equiv.swap_apply_left _ _
      · rfl
    · simp only [Bool.true_xor, if_true]
      split
      · apply Equiv.swap_apply_of_ne_of_ne
        · intro he
          have hb := congrArg Prod.snd he
          cases hτ : τ x <;> simp_all
        · exact fun he => hij (congrArg Prod.fst he)
      · rfl
  · rw [if_neg hki, if_neg hki]
    by_cases h : k = j ∧ portBit p x k s = false
    · obtain ⟨rfl,he⟩ := h
      simp only [he, and_self, if_true]
      split
      · exact Equiv.swap_apply_right _ _
      · rfl
    · rw [if_neg h]
      split
      · apply Equiv.swap_apply_of_ne_of_ne
        · exact fun he => hki (congrArg Prod.fst he)
        · exact fun he => h ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
      · rfl

private theorem flipAt_mate_self {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    (i : Fin n) (τ : X → Bool) (x : X) :
    A.flipAt p i τ (A.phaseMate p i false x) = A.flipAt p i τ x := by
  unfold flipAt
  rw [A.phaseMate_involutive hp]
  exact bne_comm

private theorem flipAt_mate_other {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    {i j : Fin n} (hij : i ≠ j) {τ : X → Bool}
    (hτ : ∀ x, τ (A.phaseMate p j false x) = τ x) (x : X) :
    A.flipAt p i τ (A.phaseMate p j false x) = A.flipAt p i τ x := by
  unfold flipAt
  rw [A.phaseMate_comm hp hij, hτ, hτ]

theorem switchedColor_consistent {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    {i j : Fin n} (hij : i ≠ j) {τ : X → Bool}
    (hi : ∀ x, τ (A.phaseMate p i true x) = τ x)
    (hj : ∀ x, τ (A.phaseMate p j false x) = τ x)
    (x : X) (k : Fin n) (s : Bool) :
    A.switchedColor p i j τ x (k,s) =
      A.switchedColor p i j τ (A.step k s x) (k,!s) := by
  rw [A.switchedColor_eval p hij, A.switchedColor_eval p hij, A.portBit_step hp]
  by_cases hk : k = i
  · subst k
    simp only
    cases he : portBit p x i s
    · rw [← A.phaseMate_of_portBit he]
      simp only [Bool.false_eq_true, if_false]
      rw [A.flipAt_mate_self hp]
      by_cases hflip : A.flipAt p i τ x = true
      · simp [hflip]
      · have hn : A.flipAt p i τ x = false := Bool.eq_false_of_not_eq_true hflip
        have hτ : τ x = τ (A.phaseMate p i false x) := by
          simpa [flipAt] using hn
        simp [hflip, hτ]
    · rw [← A.phaseMate_of_portBit he]
      simp [hi]
  · simp only [if_neg hk]
    by_cases hh : k = j ∧ portBit p x k s = false
    · rw [if_pos hh, if_pos hh]
      obtain ⟨rfl,he⟩ := hh
      rw [← A.phaseMate_of_portBit he, A.flipAt_mate_other hp hij hj, hj]
    · rw [if_neg hh, if_neg hh]

theorem switchedColor_eq_phase {p : X → Fin n → Bool} {i j : Fin n} {τ : X → Bool} {x : X}
    (h : τ (A.phaseMate p i false x) = τ x) :
    A.switchedColor p i j τ x = phaseColor (toggledPhase p i τ) x := by
  have he : A.flipAt p i τ x = false := by simp [flipAt,h]
  funext e
  simp [switchedColor, he]

end BorelGraphMission.FreeBorelIntegerAction
