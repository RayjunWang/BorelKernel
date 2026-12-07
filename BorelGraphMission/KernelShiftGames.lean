import BorelGraphMission.KernelFreeProduct

/-! The synchronized plays of the cyclic free-product partition game. -/
set_option autoImplicit false

namespace BorelGraphMission.KernelShift

open Set

universe u

abbrev Rounds (M : Type u) := ℕ → M × M
abbrev FirstStrategy (M : Type u) := (k : ℕ) → (Fin k → M × M) → M
abbrev SecondStrategy (M : Type u) := (k : ℕ) → (Fin k → M × M) → M → M

def PlaysFirst {M : Type u} (s : FirstStrategy M) (p : Rounds M) : Prop :=
  ∀ k, (p k).1 = s k (fun j => p j.val)

def PlaysSecond {M : Type u} (s : SecondStrategy M) (p : Rounds M) : Prop :=
  ∀ k, (p k).2 = s k (fun j => p j.val) (p k).1

/-- Move values outside the current level or outside the player's coordinates
are ignored. -/
def decode {n : ℕ} (i : Fin n) (p : Rounds (Config n)) : Config n :=
  fun c => if owner c = i then (p (level c)).1 c else (p (level c)).2 c

def FirstWins {n : ℕ} (i : Fin n) (A : Set (Config n)) : Prop :=
  ∃ s : FirstStrategy (Config n), ∀ p, PlaysFirst s p → decode i p ∉ A

def SecondWins {n : ℕ} (i : Fin n) (A : Set (Config n)) : Prop :=
  ∃ s : SecondStrategy (Config n), ∀ p, PlaysSecond s p → decode i p ∈ A

private def firstRounds {n : ℕ} (s : Fin n → FirstStrategy (Config n))
    (k : ℕ) : Fin n → Config n × Config n :=
  let first (i : Fin n) := s i k (fun j => firstRounds s j.val i)
  fun i => (first i, fun c => first (owner c) c)
termination_by k
decreasing_by exact Fin.isLt _

private theorem playsFirst_firstRounds {n : ℕ} (s : Fin n → FirstStrategy (Config n))
    (i : Fin n) : PlaysFirst (s i) (fun k => firstRounds s k i) := by
  intro k
  change (firstRounds s k i).1 = s i k (fun j => firstRounds s j.val i)
  rw [firstRounds]

private theorem decode_firstRounds {n : ℕ} (s : Fin n → FirstStrategy (Config n))
    (i : Fin n) :
    decode i (fun k => firstRounds s k i) = fun c =>
      (firstRounds s (level c) (owner c)).1 c := by
  funext c
  simp only [decode]
  split
  · rename_i h
    rw [h]
  · conv_lhs => rw [firstRounds]
    conv_rhs => rw [firstRounds]

private def secondRounds {n : ℕ} (i : Fin n) (s : SecondStrategy (Config n))
    (z : Factor → Fin 3) (k : ℕ) : Factor → Config n × Config n :=
  fun a =>
    let first (c : Coord n) :=
      if rootCoord i c then z (a⁻¹ * (splitWord i c.1).head)
      else if _h : level (tailCoord i c) < k then
        (secondRounds i s z (level (tailCoord i c))
          ((splitWord i c.1).head⁻¹ * a)).2 (tailCoord i c)
      else 0
    (first, s k (fun j => secondRounds i s z j.val a) first)
termination_by k
decreasing_by all_goals first | exact Fin.isLt _ | assumption

private theorem playsSecond_secondRounds {n : ℕ} (i : Fin n) (s : SecondStrategy (Config n))
    (z : Factor → Fin 3) (a : Factor) : PlaysSecond s (fun k => secondRounds i s z k a) := by
  intro k
  change (secondRounds i s z k a).2 =
    s k (fun j => secondRounds i s z j.val a) (secondRounds i s z k a).1
  rw [secondRounds]

private def secondOutcome {n : ℕ} (i : Fin n) (s : SecondStrategy (Config n))
    (z : Factor → Fin 3) : Config n :=
  fun c => if rootCoord i c then z (splitWord i c.1).head
    else (secondRounds i s z (level (tailCoord i c))
      ((splitWord i c.1).head⁻¹)).2 (tailCoord i c)

private theorem decode_secondRounds {n : ℕ} (i : Fin n) (s : SecondStrategy (Config n))
    (z : Factor → Fin 3) (a : Factor) :
    decode i (fun k => secondRounds i s z k a) = shift (letter i a) (secondOutcome i s z) := by
  funext c
  have hval : (letter i a)⁻¹ * c.1 = letter i a⁻¹ * c.1 := by rw [map_inv]
  simp only [decode, shift, hval, secondOutcome, rootCoord_lmul, tailCoord_lmul, splitWord_lmul]
  change (if owner c = i then (secondRounds i s z (level c) a).1 c
    else (secondRounds i s z (level c) a).2 c) =
      (if rootCoord i c then z (a⁻¹ * (splitWord i c.1).head)
      else (secondRounds i s z (level (tailCoord i c))
        ((a⁻¹ * (splitWord i c.1).head)⁻¹)).2 (tailCoord i c))
  by_cases hroot : rootCoord i c
  · rw [if_pos hroot, if_pos (rootCoord_owner hroot)]
    conv_lhs => rw [secondRounds]
    simp only [if_pos hroot]
  · rw [if_neg hroot]
    by_cases hown : owner c = i
    · rw [if_pos hown]
      have hlt := level_tailCoord_lt hown hroot
      conv_lhs => rw [secondRounds]
      simp [hroot, hlt]
    · rw [if_neg hown, tailCoord_eq_of_owner_ne hown, splitWord_of_owner_ne hown]
      simp

private theorem secondOutcome_letter {n : ℕ} (i : Fin n) (s : SecondStrategy (Config n))
    (z : Factor → Fin 3) (a : Factor) :
    secondOutcome i s z (letter i a, i) = z a := by
  have h : rootCoord i (letter i a, i) := by simp [rootCoord, splitWord_letter]
  simp [secondOutcome, h, splitWord_letter]

/-- For a partition of all configurations, determinacy of the cyclic-factor
games supplies a whole monochromatic factor orbit with arbitrary given
values on its three factor coordinates. -/
theorem monochromatic_factor_of_determined {n : ℕ}
    (c : Config n → Fin n)
    (hdet : ∀ i, FirstWins i (c ⁻¹' {i}) ∨ SecondWins i (c ⁻¹' {i})) :
    ∃ i : Fin n, ∀ z : Factor → Fin 3, ∃ x : Config n,
      (∀ a : Factor, c (shift (letter i a) x) = i) ∧
      (∀ a : Factor, x (letter i a, i) = z a) := by
  classical
  have hsome : ∃ i : Fin n, SecondWins i (c ⁻¹' {i}) := by
    by_contra! hno
    have hfirst : ∀ i : Fin n, FirstWins i (c ⁻¹' {i}) :=
      fun i => (hdet i).resolve_right (hno i)
    choose s hs using hfirst
    let x : Config n := fun b => (firstRounds s (level b) (owner b)).1 b
    have hno' := hs (c x) (fun k => firstRounds s k (c x)) (playsFirst_firstRounds s (c x))
    rw [decode_firstRounds] at hno'
    exact hno' rfl
  obtain ⟨i, s, hs⟩ := hsome
  refine ⟨i, fun z => ⟨secondOutcome i s z, fun a => ?_, secondOutcome_letter i s z⟩⟩
  have h := hs (fun k => secondRounds i s z k a) (playsSecond_secondRounds i s z a)
  rw [decode_secondRounds] at h
  exact h

end BorelGraphMission.KernelShift
