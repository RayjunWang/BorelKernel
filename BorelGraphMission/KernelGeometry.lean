import BorelGraphMission.Core
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! Short directed paths and operations on induced digraphs. -/

set_option autoImplicit false

namespace BorelGraphMission.Digraph

universe u

open Set

variable {X : Type u} (D : Digraph X)

/-- Predecessors of a vertex set. -/
def kernelPred (S : Set X) : Set X := {x | ∃ y ∈ S, D.Arc x y}

/-- The measurability property of predecessor sets used in the induction. -/
def MeasurablePredecessors [MeasurableSpace X] : Prop :=
  ∀ S : Set X, MeasurableSet S → MeasurableSet (D.kernelPred S)

theorem reachesWithin_mono {S T : Set X} {n m : ℕ} {x : X}
    (hST : S ⊆ T) (hnm : n ≤ m) (h : D.ReachesWithin x S n) :
    D.ReachesWithin x T m := by
  obtain ⟨l, hl, w, hw, hx, hs, ha⟩ := h
  exact ⟨l, hl.trans hnm, w, hw, hx, hST hs, ha⟩

theorem reachesWithin_self {S : Set X} {x : X} (h : x ∈ S) (n : ℕ) :
    D.ReachesWithin x S n := by
  refine ⟨0, Nat.zero_le n, fun _ => x, fun i j _ => ?_, rfl, h, ?_⟩
  · exact Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
  · exact Fin.elim0

theorem reachesWithin_next {S : Set X} {x y : X} (hxy : D.Arc x y) (hy : y ∈ S) :
    D.ReachesWithin x S 1 := by
  have hne : x ≠ y := fun h => D.loopless y (h ▸ hxy)
  refine ⟨1, le_rfl, ![x, y], ?_, rfl, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · exact hy
  · intro i
    fin_cases i
    exact hxy

theorem reachesWithin_next_next {S : Set X} {x y z : X}
    (hxy : D.Arc x y) (hyz : D.Arc y z) (hz : z ∈ S) : D.ReachesWithin x S 2 := by
  by_cases hxz : x = z
  · exact D.reachesWithin_self (hxz.symm ▸ hz) 2
  have hne₁ : x ≠ y := fun h => D.loopless y (h ▸ hxy)
  have hne₂ : y ≠ z := fun h => D.loopless z (h ▸ hyz)
  refine ⟨2, le_rfl, ![x, y, z], ?_, rfl, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · exact hz
  · intro i
    fin_cases i
    · exact hxy
    · exact hyz

theorem reachesWithin_one_iff {S : Set X} {x : X} :
    D.ReachesWithin x S 1 ↔ x ∈ S ∨ x ∈ D.kernelPred S := by
  constructor
  · rintro ⟨l, hl, w, _, hx, hw, ha⟩
    interval_cases l
    · exact Or.inl (hx ▸ hw)
    · right
      exact ⟨w 1, hw, hx ▸ ha 0⟩
  · rintro (hx | ⟨y, hy, hxy⟩)
    · exact D.reachesWithin_self hx 1
    · exact D.reachesWithin_next hxy hy

theorem reachesWithin_two_iff {S : Set X} {x : X} :
    D.ReachesWithin x S 2 ↔
      x ∈ S ∨ x ∈ D.kernelPred S ∨ x ∈ D.kernelPred (D.kernelPred S) := by
  constructor
  · rintro ⟨l, hl, w, _, hx, hw, ha⟩
    interval_cases l
    · exact Or.inl (hx ▸ hw)
    · exact Or.inr (Or.inl ⟨w 1, hw, hx ▸ ha 0⟩)
    · exact Or.inr (Or.inr ⟨w 1, ⟨w 2, hw, ha 1⟩, hx ▸ ha 0⟩)
  · rintro (hx | ⟨y, hy, hxy⟩ | ⟨y, ⟨z, hz, hyz⟩, hxy⟩)
    · exact D.reachesWithin_self hx 2
    · exact D.reachesWithin_mono Subset.rfl (by decide) (D.reachesWithin_next hxy hy)
    · exact D.reachesWithin_next_next hxy hyz hz

theorem reachesWithin_induce_image {S : Set X} {T : Set S} {x : S} {k : ℕ}
    (h : (D.induce S).ReachesWithin x T k) :
    D.ReachesWithin x.val (Subtype.val '' T) k := by
  obtain ⟨l, hl, w, hinj, hx, ht, ha⟩ := h
  exact ⟨l, hl, fun i => (w i).val, Subtype.val_injective.comp hinj,
    congrArg Subtype.val hx, mem_image_of_mem _ ht, ha⟩

theorem independent_induce_image {S : Set X} {T : Set S}
    (h : (D.induce S).IsIndependent T) :
    D.IsIndependent (Subtype.val '' T) := by
  rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  exact h hx hy

theorem independent_induce {S T : Set X} (h : D.IsIndependent T) :
    (D.induce S).IsIndependent (Subtype.val ⁻¹' T) := by
  intro x y hx hy
  exact h hx hy

theorem isBorel_induce [MeasurableSpace X] (h : D.IsBorel) (S : Set X) :
    (D.induce S).IsBorel := by
  have hm : Measurable (fun z : S × S => (z.1.val, z.2.val)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)
  exact hm h

theorem isLocallyCountable_induce (h : D.IsLocallyCountable) (S : Set X) :
    (D.induce S).IsLocallyCountable := by
  intro x
  exact (h x.val).preimage Subtype.val_injective

theorem measurablePredecessors_induce [MeasurableSpace X] (h : D.MeasurablePredecessors)
    {S : Set X} (hS : MeasurableSet S) : (D.induce S).MeasurablePredecessors := by
  intro T hT
  have hh : (D.induce S).kernelPred T = Subtype.val ⁻¹' D.kernelPred (Subtype.val '' T) := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨y, mem_image_of_mem _ hy, hxy⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      exact ⟨y, hy, hxy⟩
  rw [hh]
  exact measurable_subtype_coe (h _ (hS.subtype_image hT))

theorem hasColoring_induce [MeasurableSpace X] {k : ℕ}
    (h : D.HasColoring k) (S : Set X) : (D.induce S).HasColoring k := by
  obtain ⟨c, hm, hp⟩ := h
  exact ⟨c ∘ Subtype.val, fun i => measurable_subtype_coe (hm i), fun x y => hp x y⟩

theorem finitelyColorable_induce [MeasurableSpace X] (h : D.FinitelyColorable)
    (S : Set X) : (D.induce S).FinitelyColorable := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, D.hasColoring_induce hk S⟩

theorem hasColoring_of_independent [MeasurableSpace X] (h : D.IsIndependent univ) :
    D.HasColoring 1 := by
  refine ⟨fun _ => 0, ?_, fun x y hxy => (h (mem_univ x) (mem_univ y) hxy).elim⟩
  intro i
  rw [Subsingleton.elim i (0 : Fin 1)]
  simp

theorem arc_not_of_outdegreeLE_zero (h : D.OutdegreeLE 0) {x y : X} : ¬ D.Arc x y := by
  intro hxy
  have he : ({ z | D.Arc x z } : Set X) = ∅ := encard_eq_zero.mp (by simpa using h x)
  exact (Set.eq_empty_iff_forall_notMem.mp he y) hxy

/-- An outgoing arc that leaves the induced set uses one place in the degree bound. -/
theorem outdegreeLE_induce_of_missing (n : ℕ) (h : D.OutdegreeLE (n + 1)) (S : Set X)
    (hmiss : ∀ x : S, ∃ y : X, y ∉ S ∧ D.Arc x.val y) :
    (D.induce S).OutdegreeLE n := by
  intro x
  obtain ⟨y, hy, hxy⟩ := hmiss x
  let F : Set X := {z | D.Arc x.val z}
  have hinder : ({z : S | (D.induce S).Arc x z} : Set S).encard ≤ (F \ {y}).encard := by
    apply encard_le_encard_of_injOn (f := Subtype.val)
    · intro z hz
      exact ⟨hz, fun he => hy (Set.mem_singleton_iff.mp he ▸ z.property)⟩
    · exact Subtype.val_injective.injOn
  have hl : (F \ {y}).encard + 1 ≤ (n : ℕ∞) + 1 := by
    rw [encard_diff_singleton_add_one (show y ∈ F from hxy)]
    simpa only [Nat.cast_add, Nat.cast_one] using h x.val
  have he : (F \ {y}).encard ≤ (n : ℕ∞) := by
    exact WithTop.le_of_add_le_add_right (by simp : (1 : ℕ∞) ≠ ⊤) hl
  exact hinder.trans he

end BorelGraphMission.Digraph
