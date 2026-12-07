import BorelGraphMission.BernoulliMeasure
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Tactic.Linarith

/-! A binary Bernoulli shift of a nontrivial free group is essentially free. -/

namespace BorelGraphMission
namespace BernoulliMeasure

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal symmDiff

variable {n : ℕ} (base : Measure Bool) [IsProbabilityMeasure base]
local notation "μ" => binaryBernoulli n base

theorem freeGroup_countable (n : ℕ) : Countable (FreeGroup (Fin n)) :=
  (show Function.Surjective (@FreeGroup.mk (Fin n)) from Quot.mk_surjective).countable

theorem freeGroup_infinite (hn : 0 < n) : Infinite (FreeGroup (Fin n)) := by
  let i : Fin n := ⟨0, hn⟩
  let T : FreeGroup (Fin n) →* Multiplicative ℤ := FreeGroup.lift (fun _ => Multiplicative.ofAdd 1)
  have hT : T (FreeGroup.of i) = Multiplicative.ofAdd (1 : ℤ) := by simp [T]
  apply Infinite.of_injective (fun k : ℕ => (FreeGroup.of i : FreeGroup (Fin n)) ^ k)
  intro a b he
  have h := congrArg (fun g => (T g).toAdd) he
  simp only [map_pow, hT, Int.toAdd_pow] at h
  change (1 : ℤ) * (a : ℤ) = 1 * (b : ℤ) at h
  omega

theorem cylinder_approximation_real {K : Set (BinaryShift n)}
    (hK : NullMeasurableSet K μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset (FreeGroup (Fin n))) (S : Set (I → Bool)), MeasurableSet S ∧
      (μ).real (cylinder I S ∆ K) < ε := by
  obtain ⟨I, S, hm, hdist⟩ := cylinder_approximation base hK (ENNReal.ofReal_pos.mpr hε)
  refine ⟨I, S, hm, ?_⟩
  rw [measureReal_def, ← ENNReal.toReal_ofReal hε.le]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hdist

theorem real_le_add_symmDiff {W : Type*} [MeasurableSpace W] (P : Measure W) [IsFiniteMeasure P]
    (s t : Set W) : P.real s ≤ P.real t + P.real (t ∆ s) := by
  refine (measureReal_mono (s₂ := t ∪ (t ∆ s)) ?_).trans (measureReal_union_le _ _)
  intro x hs
  by_cases ht : x ∈ t
  · exact Or.inl ht
  · exact Or.inr (Or.inr ⟨hs, ht⟩)

theorem real_inter_cylinders {I J : Finset (FreeGroup (Fin n))} (hIJ : Disjoint I J)
    {S : Set (I → Bool)} {T : Set (J → Bool)} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    (μ).real (cylinder I S ∩ cylinder J T) =
      (μ).real (cylinder I S) * (μ).real (cylinder J T) := by
  simp only [measureReal_def, probability_inter_cylinders base hIJ hS hT, ENNReal.toReal_mul]

private theorem measure_disagreement (a b : FreeGroup (Fin n)) (hab : a ≠ b) :
    μ {x | x a = true ∧ x b = false} = base {true} * base {false} := by
  have hCoord : iIndepFun (fun (i : FreeGroup (Fin n)) (x : BinaryShift n) => x i) μ :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h := (indepFun_iff_indepSet_preimage (measurable_pi_apply a) (measurable_pi_apply b)).mp
    (hCoord.indepFun hab) {true} {false} (MeasurableSet.singleton _) (MeasurableSet.singleton _)
  have hEval (i : FreeGroup (Fin n)) (z : Bool) : μ ((fun x => x i) ⁻¹' {z}) = base {z} := by
    have he := Measure.infinitePi_map_eval (fun _ : FreeGroup (Fin n) => base) i
    calc
      μ ((fun x => x i) ⁻¹' {z}) = ((μ).map (fun x => x i)) {z} :=
        (Measure.map_apply (measurable_pi_apply i) (MeasurableSet.singleton _)).symm
      _ = base {z} := congrArg (fun m : Measure Bool => m {z}) he
  change μ ((fun x => x a) ⁻¹' {true} ∩ (fun x => x b) ⁻¹' {false}) = _
  rw [h.measure_inter_eq_mul, hEval, hEval]

private theorem agreement_null (hn : 0 < n)
    (hPos : 0 < base {true}) (hLtOne : base {true} < 1)
    (g : FreeGroup (Fin n)) (hg : g ≠ 1) :
    μ {x | binaryRightShift g x = x} = 0 := by
  classical
  let F : Set (BinaryShift n) := {x | binaryRightShift g x = x}
  have hm : MeasurableSet F := by
    letI := freeGroup_countable n
    have he : F = ⋂ i : FreeGroup (Fin n), {x : BinaryShift n | x (i * g) = x i} := by
      ext x
      simp [F, binaryRightShift, funext_iff]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      measurableSet_eq_fun (measurable_pi_apply (i * g)) (measurable_pi_apply i)
  let p : ℝ := (μ).real F
  let q : ℝ := (base {true} * base {false}).toReal
  have hFalse : 0 < base {false} := by
    have he : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> decide
    rw [he, prob_compl_eq_one_sub (MeasurableSet.singleton true)]
    exact tsub_pos_of_lt hLtOne
  have hq : 0 < q := ENNReal.toReal_pos (mul_ne_zero hPos.ne' hFalse.ne')
    (ENNReal.mul_ne_top (measure_ne_top base _) (measure_ne_top base _))
  by_contra hNonzero
  have hp : 0 < p := ENNReal.toReal_pos hNonzero (measure_ne_top μ F)
  let ε := p * q / 4
  have hε : 0 < ε := div_pos (mul_pos hp hq) (by norm_num)
  obtain ⟨I, S, hSm, hdist⟩ := cylinder_approximation_real base hm.nullMeasurableSet hε
  let C : Set (BinaryShift n) := cylinder I S
  letI : Infinite (FreeGroup (Fin n)) := freeGroup_infinite hn
  obtain ⟨a, ha⟩ := (I ∪ I.image (fun i => i * g⁻¹)).exists_notMem
  have haI : a ∉ I := fun hi => ha (Finset.mem_union_left _ hi)
  have hagI : a * g ∉ I := by
    intro hi
    apply ha
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hi, by simp⟩)
  have hne : a ≠ a * g := fun hh => hg (mul_left_cancel (by simpa only [mul_one] using hh.symm))
  let J : Finset (FreeGroup (Fin n)) := {a, a * g}
  let E : Set (BinaryShift n) := {x | x a = true ∧ x (a * g) = false}
  have hJ : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro b hb hbj
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hbj
    rcases hbj with rfl | rfl
    · exact haI hb
    · exact hagI hb
  let a₁ : J := ⟨a, by simp [J]⟩
  let a₂ : J := ⟨a * g, by simp [J]⟩
  let T : Set (J → Bool) := {x | x a₁ = true ∧ x a₂ = false}
  have hTm : MeasurableSet T := by
    change MeasurableSet ((fun x : J → Bool => x a₁) ⁻¹' {true} ∩
      (fun x : J → Bool => x a₂) ⁻¹' {false})
    exact (measurable_pi_apply a₁ (MeasurableSet.singleton true)).inter
      (measurable_pi_apply a₂ (MeasurableSet.singleton false))
  have hE : μ E = base {true} * base {false} := measure_disagreement base a (a * g) hne
  have hqE : (μ).real E = q := by simp only [measureReal_def, hE, q]
  have hq₁ : q ≤ 1 := by rw [← hqE]; exact measureReal_le_one
  have hnotF : E ⊆ Fᶜ := by
    intro x ⟨h₁, h₂⟩ hx
    have h := congrFun hx a
    change x (a * g) = x a at h
    rw [h₁, h₂] at h
    contradiction
  have hCE : C ∩ E ⊆ C ∆ F := fun _ hx => Or.inl ⟨hx.1, hnotF hx.2⟩
  have hprod : (μ).real (C ∩ E) = (μ).real C * q := by
    rw [← hqE]
    exact real_inter_cylinders base hJ hSm hTm
  have hdist' : (μ).real (C ∆ F) < ε := hdist
  have hsmall : (μ).real C * q < ε := hprod ▸ (measureReal_mono hCE).trans_lt hdist'
  have hlarge : p < (μ).real C + ε :=
    by linarith [real_le_add_symmDiff μ F C]
  have hlarge' := mul_lt_mul_of_pos_right hlarge hq
  have hεq : ε * q ≤ ε := mul_le_of_le_one_right hε.le hq₁
  change p * q < ((μ).real C + ε) * q at hlarge'
  rw [add_mul] at hlarge'
  have hHalf : p * q < ε + ε := by linarith
  have he : ε + ε = (p * q) / 2 := by
    dsimp [ε]
    ring
  rw [he] at hHalf
  exact (not_lt_of_ge (div_le_self (mul_pos hp hq).le (by norm_num))) hHalf

theorem ae_freePart (hn : 0 < n) (hPos : 0 < base {true}) (hLtOne : base {true} < 1) :
    ∀ᵐ x ∂μ, x ∈ binaryFreePart n := by
  letI := freeGroup_countable n
  have h (g : {g : FreeGroup (Fin n) // g ≠ 1}) : ∀ᵐ x ∂μ, binaryRightShift g.val x ≠ x := by
    rw [ae_iff]
    convert agreement_null base hn hPos hLtOne g.val g.property using 2
    ext x
    simp
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact fun g hg => hx ⟨g,hg⟩

end BernoulliMeasure
end BorelGraphMission
