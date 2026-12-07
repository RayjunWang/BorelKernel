import BorelGraphMission.SingleMap
import BorelGraphMission.KernelInduction

/-! For one map, first hitting times of a recurrent independent set give three colors. -/

set_option autoImplicit false

namespace BorelGraphMission

universe u

open Set
open scoped Function

variable {X : Type u}

theorem singleMapDigraph_arc_iff (f : X → X) (x y : X) :
    (singleMapDigraph f).Arc x y ↔ x ≠ y ∧ f x = y := by
  constructor
  · rintro ⟨hne, _, he⟩
    exact ⟨hne, he⟩
  · rintro ⟨hne, he⟩
    exact ⟨hne, 0, he⟩

theorem singleMapDigraph_measurablePredecessors [MeasurableSpace X] [MeasurableEq X]
    (f : X → X) (hf : Measurable f) : (singleMapDigraph f).MeasurablePredecessors := by
  intro S hS
  have he : (singleMapDigraph f).kernelPred S = (f ⁻¹' S) \ {x | x = f x} := by
    ext x
    constructor
    · rintro ⟨_, hy, hxy⟩
      obtain ⟨hne, rfl⟩ := (singleMapDigraph_arc_iff f _ _).mp hxy
      exact ⟨hy, hne⟩
    · rintro ⟨hx, hne⟩
      exact ⟨f x, hx, (singleMapDigraph_arc_iff f _ _).mpr ⟨hne, rfl⟩⟩
  rw [he]
  exact (hf hS).diff (measurableSet_eq_fun measurable_id hf)

theorem singleMapDigraph_reaches_iff_iterate_mem_imp (f : X → X) {A : Set X} {x : X}
    (h : (singleMapDigraph f).Reaches x A) : ∃ n : ℕ, f^[n] x ∈ A := by
  obtain ⟨_, n, _, w, _, hx, hw, hs⟩ := h
  have hi (i : Fin (n + 1)) : w i = f^[i.val] x := by
    induction i using Fin.induction with
    | zero => simpa using hx
    | succ i ih =>
      rw [Fin.val_succ, Function.iterate_succ_apply']
      exact ((singleMapDigraph_arc_iff f _ _).mp (hs i)).2.symm.trans (congrArg f ih)
  exact ⟨n, (hi (Fin.last n)) ▸ hw⟩

theorem singleMapDigraph_hasColoring_three_of_recurrent [MeasurableSpace X] (f : X → X)
    (hf : Measurable f) (A : Set X) (hA : MeasurableSet A)
    (hi : (singleMapDigraph f).IsIndependent A)
    (hr : ∀ x : X, (singleMapDigraph f).Reaches x A) :
    (singleMapDigraph f).HasColoring 3 := by
  classical
  have hhit (x : X) : ∃ n : ℕ, f^[n] x ∈ A :=
    singleMapDigraph_reaches_iff_iterate_mem_imp f (hr x)
  let d (x : X) := Nat.find (hhit x)
  have hd (x : X) : f^[d x] x ∈ A := Nat.find_spec (hhit x)
  have hmin (x : X) (m : ℕ) (h : f^[m] x ∈ A) : d x ≤ m := Nat.find_min' (hhit x) h
  have hzero (x : X) : d x = 0 ↔ x ∈ A := by
    constructor
    · intro h
      simpa [h] using hd x
    · intro h
      exact Nat.eq_zero_of_le_zero (hmin x 0 (by simpa using h))
  have hnext (x : X) (hx : x ∉ A) : d x = d (f x) + 1 := by
    have h₁ : d x ≤ d (f x) + 1 := hmin x _ (by
      rw [Function.iterate_succ_apply]
      exact hd (f x))
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (fun h => hx ((hzero x).mp h))
    have h₂ : d (f x) ≤ k := hmin _ _ (by
      have hh := hd x
      rw [hk, Function.iterate_succ_apply] at hh
      exact hh)
    omega
  have hm : Measurable d := measurable_find hhit (fun n => (hf.iterate n) hA)
  let color (r : ℕ) : Fin 3 :=
    if r = 0 then 0 else ⟨r % 2 + 1, by omega⟩
  have hg : Measurable (color ∘ d) := (measurable_of_countable color).comp hm
  refine ⟨color ∘ d, fun i => hg (measurableSet_singleton i), ?_⟩
  intro x y hxy
  obtain ⟨hne, hef⟩ := (singleMapDigraph_arc_iff f x y).mp hxy
  by_cases hx : x ∈ A
  · have hy : d y ≠ 0 := fun h => hi hx ((hzero y).mp h) hxy
    intro he
    have hv := congrArg Fin.val he
    simp [color, (hzero x).mpr hx, hy] at hv
  · have heq : d x = d y + 1 := hef ▸ hnext x hx
    intro he
    have hv := congrArg Fin.val he
    by_cases hy : d y = 0
    · simp [heq, hy, color] at hv
    · have hx' : d x ≠ 0 := by omega
      simp [color, hy, hx'] at hv
      omega

/-- Wang, Proposition 3.2. Finite Borel colorability is equivalent to a Borel
three-coloring and to each of the three independent recurrence conditions. -/
theorem singleFunctionColoringRecurrent {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] (f : X → X) (hf : Measurable f)
    (_hCountable : ∀ y : X, (f ⁻¹' {y}).Countable) :
    let D := mapDigraph (fun _ : Fin 1 => f)
    (D.FinitelyColorable ↔ D.HasColoring 3) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧
      ∃ d : ℕ, ∀ x, D.ReachesWithin x A d) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsQuasiKernel A) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧
      ∀ x, D.Reaches x A) := by
  let D := singleMapDigraph f
  change
    (D.FinitelyColorable ↔ D.HasColoring 3) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧
      ∃ d : ℕ, ∀ x, D.ReachesWithin x A d) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsQuasiKernel A) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧
      ∀ x, D.Reaches x A)
  have h₁₄ : D.FinitelyColorable → ∃ A : Set X, MeasurableSet A ∧ D.IsQuasiKernel A :=
    D.existsQuasiKernel_of_measurablePredecessors (singleMapDigraph_measurablePredecessors f hf)
  have h₄₃ : (∃ A : Set X, MeasurableSet A ∧ D.IsQuasiKernel A) →
      ∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧
        ∃ d : ℕ, ∀ x, D.ReachesWithin x A d := by
    rintro ⟨A, hm, hi, hr⟩
    exact ⟨A, hm, hi, 2, hr⟩
  have h₃₅ : (∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧
      ∃ d : ℕ, ∀ x, D.ReachesWithin x A d) →
      ∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧ ∀ x, D.Reaches x A := by
    rintro ⟨A, hm, hi, d, hr⟩
    exact ⟨A, hm, hi, fun x => ⟨d, hr x⟩⟩
  have h₅₂ : (∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧ ∀ x, D.Reaches x A) →
      D.HasColoring 3 := by
    rintro ⟨A, hm, hi, hr⟩
    exact singleMapDigraph_hasColoring_three_of_recurrent f hf A hm hi hr
  have h₂₁ : D.HasColoring 3 → D.FinitelyColorable := fun h => ⟨3, h⟩
  exact ⟨⟨h₅₂ ∘ h₃₅ ∘ h₄₃ ∘ h₁₄, h₂₁⟩, ⟨h₄₃ ∘ h₁₄, h₂₁ ∘ h₅₂ ∘ h₃₅⟩,
    ⟨h₁₄, h₂₁ ∘ h₅₂ ∘ h₃₅ ∘ h₄₃⟩, ⟨h₃₅ ∘ h₄₃ ∘ h₁₄, h₂₁ ∘ h₅₂⟩⟩

end BorelGraphMission
