import Mathlib.Probability.Moments.SubGaussian

/-! Concentration for disagreement with a fixed labeling on independent probes. -/

namespace BorelGraphMission.BernoulliMeasure

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

theorem measure_mismatch_le_exp {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : I → Ω → Bool}
    (hg : ∀ i, Measurable (g i)) (hi : iIndepFun g μ) (a : I → Bool)
    {δ : ℝ} (hδ : 0 ≤ δ) (hCard : 0 < Fintype.card I)
    (hMean : ∀ i, δ ≤ μ.real {ω | g i ω ≠ a i}) :
    μ.real {ω | (∑ i, if g i ω ≠ a i then (1 : ℝ) else 0) ≤ δ * Fintype.card I / 2}
      ≤ Real.exp (-(δ ^ 2 * Fintype.card I / 2)) := by
  classical
  let b (i : I) (value : Bool) : ℝ := if value ≠ a i then -1 else 0
  let Y (i : I) (ω : Ω) := b i (g i ω)
  let X (i : I) (ω : Ω) := Y i ω - ∫ z, Y i z ∂μ
  have hY (i : I) : Measurable (Y i) := (measurable_of_finite (b i)).comp (hg i)
  have hInd : iIndepFun X μ :=
    hi.comp (fun i value => b i value - ∫ z, Y i z ∂μ) (fun i => measurable_of_finite _)
  have hYbound (i : I) : ∀ᵐ ω ∂μ, Y i ω ∈ Icc (-1 : ℝ) 0 := by
    filter_upwards [] with ω
    by_cases h : g i ω = a i <;> simp [Y, b, h]
  have hConst : ((‖(0 : ℝ) - (-1)‖₊ / 2) ^ 2) = (1 / 4 : ℝ≥0) := by
    apply NNReal.eq
    push_cast
    norm_num
  have hSub (i : I) : HasSubgaussianMGF (X i) (1 / 4) μ := by
    rw [← hConst]
    exact hasSubgaussianMGF_of_mem_Icc (hY i).aemeasurable (hYbound i)
  have hInt (i : I) : (∫ z, Y i z ∂μ) = -μ.real {z | g i z ≠ a i} := by
    have hMeas : MeasurableSet {z | g i z ≠ a i} := (measurableSet_eq_fun (hg i) measurable_const).compl
    have hIndicat : Y i = {z | g i z ≠ a i}.indicator (fun _ => (-1 : ℝ)) := by
      funext ω
      simp [Y, b, Set.indicator]
    rw [hIndicat, integral_indicator_const _ hMeas]
    simp
  have hSum (ω : Ω) :
      ∑ i, X i ω =
        (∑ i, μ.real {z | g i z ≠ a i}) - ∑ i, if g i ω ≠ a i then (1 : ℝ) else 0 := by
    have hpt (i : I) :
        X i ω = μ.real {z | g i z ≠ a i} - if g i ω ≠ a i then (1 : ℝ) else 0 := by
      change Y i ω - (∫ z, Y i z ∂μ) = _
      rw [hInt]
      by_cases h : g i ω = a i <;> simp [Y, b, h]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib]
  have hMeanSum : δ * Fintype.card I ≤ ∑ i, μ.real {z | g i z ≠ a i} := by
    calc
      δ * Fintype.card I = ∑ _ : I, δ := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hMean i
  have hNonneg : 0 ≤ δ * Fintype.card I / 2 := by positivity
  have hHoeffding := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hInd
    (s := Finset.univ) (c := fun _ => (1 / 4 : ℝ≥0)) (fun i _ => hSub i) hNonneg
  have hDenom : (↑(∑ _ : I, (1 / 4 : ℝ≥0)) : ℝ) = Fintype.card I / 4 := by
    simp [nsmul_eq_mul, div_eq_mul_inv]
  have hExponent :
      -(δ * Fintype.card I / 2) ^ 2 / (2 * (Fintype.card I / 4 : ℝ))
        = -(δ ^ 2 * Fintype.card I / 2) := by
    have hCard' : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast hCard.ne'
    field_simp; ring
  have hSubset :
      {ω | (∑ i, if g i ω ≠ a i then (1 : ℝ) else 0) ≤ δ * Fintype.card I / 2} ⊆
      {ω | δ * Fintype.card I / 2 ≤ ∑ i, X i ω} := by
    intro ω hω
    change (∑ i, if g i ω ≠ a i then (1 : ℝ) else 0) ≤ δ * Fintype.card I / 2 at hω
    change δ * Fintype.card I / 2 ≤ ∑ i, X i ω
    rw [hSum]
    linarith
  simp only [hDenom, hExponent] at hHoeffding
  exact (measureReal_mono (μ := μ) hSubset).trans hHoeffding

end BorelGraphMission.BernoulliMeasure

