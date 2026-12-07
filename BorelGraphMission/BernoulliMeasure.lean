import BorelGraphMission.BernoulliShift
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Independence.InfinitePi

/-! Finite-coordinate approximation and independence for the binary product measure. -/

namespace BorelGraphMission
namespace BernoulliMeasure

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal symmDiff

variable {n : ℕ} (base : Measure Bool) [IsProbabilityMeasure base]

instance probability : IsProbabilityMeasure (binaryBernoulli n base) := by
  unfold binaryBernoulli
  infer_instance

theorem shift_preserving (g : FreeGroup (Fin n)) :
    MeasurePreserving (binaryRightShift g) (binaryBernoulli n base) (binaryBernoulli n base) := by
  refine ⟨measurable_pi_lambda _ fun i => measurable_pi_apply (i * g), ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (mul_left_injective g)

theorem cylinder_approximation {K : Set (BinaryShift n)}
    (hK : NullMeasurableSet K (binaryBernoulli n base)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (I : Finset (FreeGroup (Fin n))) (S : Set (I → Bool)), MeasurableSet S ∧
      binaryBernoulli n base (cylinder I S ∆ K) < ε := by
  obtain ⟨K', hKm, hEq⟩ := hK
  have huniv : (univ : Set (BinaryShift n)) ∈ measurableCylinders (fun _ => Bool) := by
    rw [mem_measurableCylinders]
    exact ⟨∅, univ, MeasurableSet.univ, (cylinder_univ _).symm⟩
  have hcover : ∃ D : Set (Set (BinaryShift n)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ => Bool) ∧ binaryBernoulli n base (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr huniv, by simp⟩
  obtain ⟨C, hC, hError⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hcover generateFrom_measurableCylinders.symm hKm hε
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders C).mp hC
  refine ⟨I, S, hS, ?_⟩
  have he : cylinder I S ∆ K =ᵐ[binaryBernoulli n base] cylinder I S ∆ K' := by
    filter_upwards [hEq] with x hx
    change (x ∈ K) = (x ∈ K') at hx
    exact congrArg (fun p : Prop => (x ∈ cylinder I S ∧ ¬ p) ∨ (p ∧ x ∉ cylinder I S)) hx
  exact (measure_congr he).trans_lt hError

theorem probability_inter_cylinders {I J : Finset (FreeGroup (Fin n))} (hIJ : Disjoint I J)
    {S : Set (I → Bool)} {T : Set (J → Bool)} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    binaryBernoulli n base (cylinder I S ∩ cylinder J T) =
      binaryBernoulli n base (cylinder I S) * binaryBernoulli n base (cylinder J T) := by
  have hCoord : iIndepFun (fun (i : FreeGroup (Fin n)) (x : BinaryShift n) => x i)
      (binaryBernoulli n base) :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h := hCoord.indepFun_finset I J hIJ fun i => measurable_pi_apply i
  exact ((indepFun_iff_indepSet_preimage (by fun_prop) (by fun_prop)).mp h S T hS hT).measure_inter_eq_mul

theorem shift_cylinder {I : Finset (FreeGroup (Fin n))} (S : Set (I → Bool))
    (hS : MeasurableSet S) (g : FreeGroup (Fin n)) :
    ∃ T : Set ((I.map ⟨fun i => i * g, mul_left_injective g⟩) → Bool),
      MeasurableSet T ∧
      binaryRightShift g ⁻¹' cylinder I S = cylinder (I.map ⟨fun i => i * g, mul_left_injective g⟩) T := by
  let e : FreeGroup (Fin n) ↪ FreeGroup (Fin n) := ⟨fun i => i * g, mul_left_injective g⟩
  let j (i : I) : I.map e := ⟨e i, Finset.mem_map.mpr ⟨i, i.property, rfl⟩⟩
  refine ⟨(fun x i => x (j i)) ⁻¹' S, (measurable_pi_lambda _ fun i =>
    measurable_pi_apply (j i)) hS, ?_⟩
  rfl

end BernoulliMeasure
end BorelGraphMission
