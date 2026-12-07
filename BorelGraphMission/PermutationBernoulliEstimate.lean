import BorelGraphMission.BernoulliLocalApproximants
import BorelGraphMission.PermutationKernels
import BorelGraphMission.ProbeConcentration

/-! Few approximately legal labelings are inconsistent with locally generated random labels. -/

namespace BorelGraphMission
namespace BernoulliMeasure

open MeasureTheory ProbabilityTheory Set PermutationKernels
open scoped BigOperators symmDiff

theorem false_of_reliable_local_labels
    {Ω V P : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V] [Fintype P]
    {n r : ℕ} {δ : ℝ} {ν : Measure Ω} [IsProbabilityMeasure ν]
    (σ : PermutationGraph n V) (index : P → V)
    (coarse : P → Ω → Bool) (fine : Ω → Finset V)
    (hFine : ∀ x : V, MeasurableSet {s | x ∈ fine s})
    (hCoarse : ∀ i, Measurable (coarse i)) (hInd : iIndepFun coarse ν)
    (hr : 0 < r) (hδ : 0 < δ) (hP : 0 < Fintype.card P)
    (hError : ∑ x : V, ν.real {s | x ∈ fine s ∆ nor σ (fine s)} ≤ (r : ℝ) / 8)
    (hClose : ∀ i, ν.real {s | coarse i s ≠ decide (index i ∈ fine s)} ≤ δ / 16)
    (hMarginal : ∀ i (b : Bool), δ ≤ ν.real {s | coarse i s ≠ b})
    (hFew : (Fintype.card (NearKernels σ r) : ℝ) *
        Real.exp (-(δ ^ 2 * Fintype.card P / 2)) < 1 / 4) :
    False := by
  classical
  let err (s : Ω) := fine s ∆ nor σ (fine s)
  let tooManyErrors : Set Ω := {s | r < (err s).card}
  have hErrMeas (x : V) : MeasurableSet {s | x ∈ err s} := by
    have he : {s | x ∈ err s} =
        {s | x ∈ fine s} ∆ (⋂ i : Fin n, {s | σ i x ∈ fine s}ᶜ) := by
      ext s
      simp [err, nor, Finset.mem_symmDiff, mem_symmDiff]
    rw [he]
    exact (hFine x).symmDiff (MeasurableSet.iInter fun i => (hFine (σ i x)).compl)
  have hErrCount (s : Ω) : (∑ x : V, {t | x ∈ err t}.indicator (fun _ => (1:ℝ)) s) =
      ((err s).card : ℝ) := by
    have hu : Finset.univ.filter (fun x => x ∈ err s) = err s := by
      ext x
      simp
    simp only [Set.indicator, mem_setOf_eq]
    rw [← Finset.sum_filter, hu]
    simp
  have hErrProb : ν.real tooManyErrors ≤ 1 / 8 := by
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    have h := real_measure_large_count (P := ν) (fun x => {s | x ∈ err s}) hErrMeas r hr'
    have he : {s | (r : ℝ) <
        ∑ x : V, {t | x ∈ err t}.indicator (fun _ => (1:ℝ)) s} = tooManyErrors := by
      ext s
      simpa only [tooManyErrors, mem_setOf_eq, hErrCount, Nat.cast_lt]
    rw [he] at h
    apply h.trans
    apply (div_le_iff₀ hr').mpr
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hError
  let far (s : Ω) : ℝ := ∑ i : P, if coarse i s ≠ decide (index i ∈ fine s) then 1 else 0
  let a : ℝ := δ * Fintype.card P / 2
  let tooFar : Set Ω := {s | a < far s}
  have ha : 0 < a := by dsimp [a]; positivity
  have hFineBool (i : P) : Measurable (fun s => decide (index i ∈ fine s)) := by
    apply measurable_to_countable' 
    intro b
    cases b
    · convert (hFine (index i)).compl using 1
      ext s
      by_cases hs : index i ∈ fine s <;> simp [hs]
    · convert hFine (index i) using 1
      ext s
      simp
  have hFarMeas (i : P) : MeasurableSet {s | coarse i s ≠ decide (index i ∈ fine s)} :=
    (measurableSet_eq_fun (hCoarse i) (hFineBool i)).compl
  have hFarProb : ν.real tooFar ≤ 1 / 8 := by
    have h := real_measure_large_count (P := ν)
      (fun i => {s | coarse i s ≠ decide (index i ∈ fine s)}) hFarMeas a ha
    change ν.real tooFar ≤ _
    simp only [Set.indicator, mem_setOf_eq] at h
    refine h.trans ?_
    apply (div_le_iff₀ ha).mpr
    calc
      _ ≤ ∑ _ : P, δ / 16 := Finset.sum_le_sum fun i _ => hClose i
      _ = _ := by simp [a, nsmul_eq_mul]; ring
  let close (A : NearKernels σ r) : Set Ω :=
    {s | ∑ i : P, (if coarse i s ≠ decide (index i ∈ A.val) then (1:ℝ) else 0) ≤ a}
  have hCloseProb : ν.real (⋃ A, close A) < 1/4 := by
    have hA (A : NearKernels σ r) : ν.real (close A) ≤
        Real.exp (-(δ ^ 2 * Fintype.card P / 2)) :=
      measure_mismatch_le_exp hCoarse hInd
        (fun i => decide (index i ∈ A.val)) hδ.le hP (fun i => hMarginal i _)
    calc
      _ ≤ ∑ A, ν.real (close A) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : NearKernels σ r, Real.exp (-(δ ^ 2 * Fintype.card P / 2)) :=
        Finset.sum_le_sum fun A _ => hA A
      _ < _ := by simpa [nsmul_eq_mul] using hFew
  have hCover : (univ : Set Ω) ⊆ (tooManyErrors ∪ tooFar) ∪ ⋃ A, close A := by
    intro s _
    by_cases he : s ∈ tooManyErrors
    · exact Or.inl (Or.inl he)
    · by_cases hf : s ∈ tooFar
      · exact Or.inl (Or.inr hf)
      · have hValid : (err s).card ≤ r := le_of_not_gt he
        have hMatch : far s ≤ a := le_of_not_gt hf
        exact Or.inr (mem_iUnion.mpr ⟨⟨fine s, hValid⟩, hMatch⟩)
  have hOne : (1:ℝ) ≤ ν.real tooManyErrors + ν.real tooFar + ν.real (⋃ A, close A) := by
    have h := (measureReal_mono (μ := ν) hCover).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
    simpa only [probReal_univ] using h
  linarith only [hOne, hErrProb, hFarProb, hCloseProb]

end BernoulliMeasure
end BorelGraphMission
