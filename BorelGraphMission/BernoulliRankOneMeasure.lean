import BorelGraphMission.BernoulliFreeMeasure

/-! The rank-one measure obstruction follows from independence of separated cylinders. -/

namespace BorelGraphMission
namespace BernoulliMeasure

open MeasureTheory Set
open scoped symmDiff

variable (base : Measure Bool) [IsProbabilityMeasure base]
local notation "μ" => binaryBernoulli 1 base

private def gen : FreeGroup (Fin 1) := FreeGroup.of 0

private theorem odd_pow_injective : Function.Injective (fun k : ℕ => gen ^ (2 * k + 1)) := by
  have hgen : FreeGroup.mulEquivIntOfUnique gen = Multiplicative.ofAdd (1 : ℤ) := by
    simp [gen, FreeGroup.mulEquivIntOfUnique, FreeGroup.equivIntOfUnique]
  intro a b h
  have h' := congrArg (fun g : FreeGroup (Fin 1) =>
    (FreeGroup.mulEquivIntOfUnique g).toAdd) h
  simp only [map_pow, hgen, Int.toAdd_pow] at h'
  change (1 : ℤ) * ((2 * a + 1 : ℕ) : ℤ) = 1 * ((2 * b + 1 : ℕ) : ℤ) at h'
  omega

private theorem exists_disjoint_odd (I : Finset (FreeGroup (Fin 1))) :
    ∃ k : ℕ, Disjoint I (I.map ⟨fun i => i * gen ^ (2 * k + 1), mul_left_injective _⟩) := by
  classical
  let D := ((I : Set (FreeGroup (Fin 1))) ×ˢ (I : Set (FreeGroup (Fin 1)))).image
      (fun ij => ij.1⁻¹ * ij.2)
  have hD : D.Finite := (I.finite_toSet.prod I.finite_toSet).image _
  obtain ⟨g, ⟨k, rfl⟩, hg⟩ := (infinite_range_of_injective odd_pow_injective).exists_notMem_finite hD
  refine ⟨k, ?_⟩
  rw [Finset.disjoint_left]
  intro j hj hj'
  obtain ⟨i, hi, hiEq⟩ := Finset.mem_map.mp hj'
  apply hg
  refine ⟨(i, j), ⟨hi, hj⟩, ?_⟩
  change i * gen ^ (2 * k + 1) = j at hiEq
  change i⁻¹ * j = gen ^ (2 * k + 1)
  rw [← hiEq, inv_mul_cancel_left]

theorem rankOne_no_bernoulli_kernel (hPos : 0 < base {true}) (hLtOne : base {true} < 1) :
    ¬ HasBernoulliKernelAE 1 base := by
  classical
  rintro ⟨K, _, hK, hLaw⟩
  have hFlip : ∀ᵐ x ∂μ, x ∈ K ↔ binaryRightShift gen x ∉ K := by
    filter_upwards [ae_freePart base (by decide : 0 < 1) hPos hLtOne, hLaw] with x hx hRule
    refine ⟨fun h => ((hRule hx).mp h) 0, fun h => (hRule hx).mpr fun i => ?_⟩
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [hi, gen] using h
  have hTwice : ∀ᵐ x ∂μ, binaryRightShift (gen ^ 2) x ∈ K ↔ x ∈ K := by
    filter_upwards [hFlip, (shift_preserving base gen).quasiMeasurePreserving.ae hFlip]
      with x hx hxx
    rw [pow_two, ← binaryRightShift_mul]
    tauto
  have hEven (k : ℕ) : ∀ᵐ x ∂μ, binaryRightShift (gen ^ (2 * k)) x ∈ K ↔ x ∈ K := by
    induction k with
    | zero => simp [binaryRightShift_one]
    | succ k ih =>
      filter_upwards [ih, (shift_preserving base (gen ^ (2 * k))).quasiMeasurePreserving.ae hTwice]
        with x hx hxx
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, ← binaryRightShift_mul]
      exact hxx.trans hx
  have hOdd (k : ℕ) : ∀ᵐ x ∂μ, binaryRightShift (gen ^ (2 * k + 1)) x ∈ K ↔ x ∉ K := by
    filter_upwards [hFlip, (shift_preserving base gen).quasiMeasurePreserving.ae (hEven k)]
      with x hx hxx
    rw [pow_add, pow_one, ← binaryRightShift_mul]
    exact hxx.trans (by tauto)
  have hComp : binaryRightShift gen ⁻¹' K =ᵐ[μ] Kᶜ := by
    filter_upwards [hOdd 0] with x hx
    apply propext
    simpa using hx
  have hHalf : (μ).real K = (1 / 2 : ℝ) := by
    have hOne := measureReal_add_measureReal_compl₀ hK
    have hSame := measureReal_congr hComp
    rw [(shift_preserving base gen).measureReal_preimage hK] at hSame
    rw [probReal_univ] at hOne
    calc
      (μ).real K = ((μ).real K + (μ).real K) / 2 := by ring
      _ = ((μ).real K + (μ).real Kᶜ) / 2 :=
        congrArg (fun x : ℝ => ((μ).real K + x) / 2) hSame
      _ = 1 / 2 := congrArg (fun x : ℝ => x / 2) hOne
  obtain ⟨I, S, hS, hdist⟩ :=
    cylinder_approximation_real base hK (show (0 : ℝ) < 1 / 16 by norm_num)
  let C : Set (BinaryShift 1) := cylinder I S
  have hCm : MeasurableSet C := hS.cylinder I
  have hBig : (7 / 16 : ℝ) < (μ).real C := by
    linarith [real_le_add_symmDiff μ K C]
  obtain ⟨k, hk⟩ := exists_disjoint_odd I
  let g := gen ^ (2 * k + 1)
  let T := binaryRightShift g
  obtain ⟨S', hS', hshift⟩ := shift_cylinder S hS g
  have hProd : (μ).real (C ∩ T ⁻¹' C) = (μ).real C * (μ).real C := by
    have hProb : (μ).real (C ∩ T ⁻¹' C) = (μ).real C * (μ).real (T ⁻¹' C) := by
      change (μ).real (C ∩ binaryRightShift g ⁻¹' cylinder I S) = _
      rw [hshift, show C = cylinder I S from rfl]
      exact real_inter_cylinders base hk hS hS'
    rw [hProb, (shift_preserving base g).measureReal_preimage hCm.nullMeasurableSet]
  have hNull : (μ).real (K ∩ T ⁻¹' K) = 0 := by
    have hzero : μ (K ∩ T ⁻¹' K) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hOdd k] with x hx
      exact fun ⟨h₁,h₂⟩ => hx.mp h₂ h₁
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
  have hSubset : C ∩ T ⁻¹' C ⊆ ((C ∆ K) ∪ T ⁻¹' (C ∆ K)) ∪ (K ∩ T ⁻¹' K) := by
    intro x ⟨hx, htx⟩
    by_cases h₁ : x ∈ K
    · by_cases h₂ : T x ∈ K
      · exact Or.inr ⟨h₁,h₂⟩
      · exact Or.inl (Or.inr (Or.inl ⟨htx,h₂⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hx,h₁⟩))
  have hBound : (μ).real (C ∩ T ⁻¹' C) ≤
      (μ).real (C ∆ K) + (μ).real (T ⁻¹' (C ∆ K)) + (μ).real (K ∩ T ⁻¹' K) :=
    (measureReal_mono hSubset).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  rw [hNull, add_zero, hProd,
    (shift_preserving base g).measureReal_preimage (hCm.nullMeasurableSet.symmDiff hK)] at hBound
  have hdist' : (μ).real (C ∆ K) < 1 / 16 := hdist
  nlinarith

end BernoulliMeasure
end BorelGraphMission
