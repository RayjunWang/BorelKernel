import BorelGraphMission.BernoulliFreeMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Finite-coordinate labels approximate an almost-everywhere Bernoulli kernel. -/

namespace BorelGraphMission
namespace BernoulliMeasure

open MeasureTheory Set
open scoped BigOperators symmDiff

variable {n : ℕ} (base : Measure Bool) [IsProbabilityMeasure base]
local notation "ν" => binaryBernoulli n base

def violation (A : Set (BinaryShift n)) : Set (BinaryShift n) :=
  {x | ¬ (x ∈ A ↔ ∀ i : Fin n, binaryRightShift (FreeGroup.of i) x ∉ A)}

theorem violation_measurable {A : Set (BinaryShift n)} (hA : MeasurableSet A) :
    MeasurableSet (violation A) := by
  have he : violation A =
      A ∆ (⋂ i : Fin n, binaryRightShift (FreeGroup.of i) ⁻¹' Aᶜ) := by
    ext x
    simp only [violation, mem_setOf_eq, mem_symmDiff, mem_iInter, mem_preimage, mem_compl_iff]
    tauto
  rw [he]
  exact hA.symmDiff (MeasurableSet.iInter fun i =>
    (measurable_pi_lambda _ fun j => measurable_pi_apply (j * FreeGroup.of i)) hA.compl)

theorem law_of_ae_kernel (hn : 0 < n) (hPos : 0 < base {true}) (hLtOne : base {true} < 1)
    (h : HasBernoulliKernelAE n base) :
    ∃ K : Set (BinaryShift n), NullMeasurableSet K ν ∧
      ∀ᵐ x ∂ν, x ∈ K ↔ ∀ i : Fin n, binaryRightShift (FreeGroup.of i) x ∉ K := by
  obtain ⟨K, _, hm, hLaw⟩ := h
  refine ⟨K, hm, ?_⟩
  filter_upwards [ae_freePart base hn hPos hLtOne, hLaw] with x hf hRule
  exact hRule hf

theorem kernel_density {K : Set (BinaryShift n)} (hn : 0 < n)
    (hK : NullMeasurableSet K ν)
    (hLaw : ∀ᵐ x ∂ν, x ∈ K ↔ ∀ i : Fin n, binaryRightShift (FreeGroup.of i) x ∉ K) :
    0 < (ν).real K ∧ (ν).real K < 1 := by
  have hZero : ν K ≠ 0 := by
    intro hK0
    have hOut := measure_eq_zero_iff_ae_notMem.mp hK0
    have hall : ∀ᵐ x ∂ν, ∀ i : Fin n, binaryRightShift (FreeGroup.of i) x ∉ K :=
      ae_all_iff.mpr fun i =>
        (shift_preserving base (FreeGroup.of i)).quasiMeasurePreserving.ae hOut
    have hf : ∀ᵐ _ ∂ν, False := by
      filter_upwards [hOut, hall, hLaw] with x hx hAll hEq
      exact hx (hEq.mpr hAll)
    have h0 : ν = 0 := by simpa using hf
    have h1 := congrArg (fun m : Measure (BinaryShift n) => m univ) h0
    simpa using h1
  have hComp : ν Kᶜ ≠ 0 := by
    intro hK0
    have hIn : ∀ᵐ x ∂ν, x ∈ K := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hK0] with x hx
      simpa using hx
    let i : Fin n := ⟨0,hn⟩
    have hShift := (shift_preserving base (FreeGroup.of i)).quasiMeasurePreserving.ae hIn
    have hf : ∀ᵐ _ ∂ν, False := by
      filter_upwards [hIn, hShift, hLaw] with x hx hs hEq
      exact (hEq.mp hx i) hs
    have h0 : ν = 0 := by simpa using hf
    have h1 := congrArg (fun m : Measure (BinaryShift n) => m univ) h0
    simpa using h1
  have hp : 0 < (ν).real K := ENNReal.toReal_pos hZero (measure_ne_top _ _)
  have hq : 0 < (ν).real Kᶜ := ENNReal.toReal_pos hComp (measure_ne_top _ _)
  have hSum := measureReal_add_measureReal_compl₀ hK
  rw [probReal_univ] at hSum
  exact ⟨hp, by linarith only [hSum, hq]⟩

theorem approximate_law {K A : Set (BinaryShift n)} (hK : NullMeasurableSet K ν)
    (hA : MeasurableSet A)
    (hLaw : ∀ᵐ x ∂ν, x ∈ K ↔ ∀ i : Fin n, binaryRightShift (FreeGroup.of i) x ∉ K) :
    (ν).real (violation A) ≤ (n + 1 : ℝ) * (ν).real (A ∆ K) := by
  classical
  let E := A ∆ K
  let E' (i : Fin n) := binaryRightShift (FreeGroup.of i) ⁻¹' E
  have hSubset : violation A ⊆ (E ∪ (⋃ i, E' i)) ∪ violation K := by
    intro x hx
    by_contra h
    simp only [mem_union, not_or, mem_iUnion, not_exists] at h
    have h0 : x ∈ A ↔ x ∈ K := by
      have hn := h.1.1
      change x ∉ A ∆ K at hn
      simp only [mem_symmDiff, not_or] at hn
      tauto
    have hN (i : Fin n) : binaryRightShift (FreeGroup.of i) x ∈ A ↔
        binaryRightShift (FreeGroup.of i) x ∈ K := by
      have hh := h.1.2 i
      change binaryRightShift (FreeGroup.of i) x ∉ A ∆ K at hh
      simp only [mem_symmDiff, not_or] at hh
      tauto
    have hGood : x ∈ K ↔ ∀ i : Fin n, binaryRightShift (FreeGroup.of i) x ∉ K := by
      simpa [violation] using h.2
    apply hx
    exact h0.trans (hGood.trans (forall_congr' fun i => (hN i).not.symm))
  have hNull : (ν).real (violation K) = 0 := by
    have he : ν (violation K) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hLaw] with x hx
      exact fun h => h hx
    rw [measureReal_def, he, ENNReal.toReal_zero]
  have hEach (i : Fin n) : (ν).real (E' i) = (ν).real E :=
    (shift_preserving base (FreeGroup.of i)).measureReal_preimage (hA.nullMeasurableSet.symmDiff hK)
  calc
    (ν).real (violation A) ≤ (ν).real ((E ∪ ⋃ i, E' i) ∪ violation K) := measureReal_mono hSubset
    _ ≤ (ν).real (E ∪ ⋃ i, E' i) := by
      simpa only [hNull, add_zero] using (measureReal_union_le (μ := ν) (E ∪ ⋃ i, E' i) (violation K))
    _ ≤ (ν).real E + ∑ i, (ν).real (E' i) :=
      (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_iUnion_fintype_le E'))
    _ = _ := by simp [hEach, nsmul_eq_mul, E]; ring

/-- Markov's inequality for the number of events in a finite family. -/
theorem real_measure_large_count {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] (Q : I → Set Ω)
    (hQ : ∀ i, MeasurableSet (Q i)) (a : ℝ) (ha : 0 < a) :
    P.real {ω | a < (∑ i, (Q i).indicator (fun _ => (1:ℝ)) ω)} ≤
      (∑ i, P.real (Q i)) / a := by
  classical
  let f (i : I) (ω : Ω) := (Q i).indicator (fun _ => (1:ℝ)) ω
  let total (ω : Ω) := ∑ i, f i ω
  have hInt (i : I) : Integrable (f i) P :=
    (integrable_const (1 : ℝ)).indicator (hQ i)
  have hT : Integrable total P := integrable_finset_sum _ fun i _ => hInt i
  have hNonneg : 0 ≤ᵐ[P] total := Filter.Eventually.of_forall fun ω =>
    Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hAverage : (∫ ω, total ω ∂P) = ∑ i, P.real (Q i) := by
    simp only [total, integral_finset_sum _ (fun i _ => hInt i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [f, integral_indicator_const, hQ]
  have hBound := mul_meas_ge_le_integral_of_nonneg hNonneg hT a
  rw [hAverage] at hBound
  apply (le_div_iff₀ ha).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) ha.le).trans hBound
  intro ω h
  change a ≤ total ω
  exact le_of_lt h

end BernoulliMeasure
end BorelGraphMission
