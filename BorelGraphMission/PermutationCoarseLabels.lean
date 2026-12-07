import BorelGraphMission.PermutationLabels

/-! Measurable, independent bits from a supported coarse labeling. -/

set_option autoImplicit false

namespace BorelGraphMission.PermutationKernels

open Set Function MeasureTheory ProbabilityTheory
open scoped symmDiff

universe u

variable {n : ℕ} {V : Type u}

/-- The bit obtained by applying a shift event to the seeds around a center. -/
noncomputable def bit (σ : PermutationGraph n V) (E : Set (BinaryShift n))
    (x : V) (s : V → Bool) : Bool :=
  @decide _ (Classical.propDecidable (pullback σ s x ∈ E))

@[simp] theorem bit_eq_true (σ : PermutationGraph n V) (E : Set (BinaryShift n))
    (x : V) (s : V → Bool) : bit σ E x s = true ↔ pullback σ s x ∈ E := by
  simp [bit]

@[simp] theorem bit_eq_false (σ : PermutationGraph n V) (E : Set (BinaryShift n))
    (x : V) (s : V → Bool) : bit σ E x s = false ↔ pullback σ s x ∉ E := by
  simp [bit]

theorem measurable_bit (σ : PermutationGraph n V) (E : Set (BinaryShift n))
    (x : V) (hE : MeasurableSet E) : Measurable (bit σ E x) := by
  apply measurable_to_bool
  have he : (bit σ E x) ⁻¹' {true} = (fun s => pullback σ s x) ⁻¹' E := by
    ext s
    simp
  rw [he]
  exact measurable_pullback σ x hE

theorem measurable_eventLabeling_mem [Fintype V] (σ : PermutationGraph n V)
    (E : Set (BinaryShift n)) (x : V) (hE : MeasurableSet E) :
    MeasurableSet {s | x ∈ eventLabeling σ E s} := by
  simpa only [mem_eventLabeling] using measurable_pullback σ x hE

theorem bit_eq_decide_eventLabeling [Fintype V] [DecidableEq V] (σ : PermutationGraph n V)
    (E : Set (BinaryShift n)) (x : V) (s : V → Bool) :
    bit σ E x s = decide (x ∈ eventLabeling σ E s) := by
  by_cases h : pullback σ s x ∈ E <;> simp [h]

theorem bits_independent [DecidableEq V] (σ : PermutationGraph n V)
    (base : Measure Bool) [IsProbabilityMeasure base] {I : Finset (FreeGroup (Fin n))}
    (P : Finset V) (E : Set (BinaryShift n)) (hdep : DependsOn I E)
    (hpair : (P : Set V).Pairwise (fun x y => Disjoint (probeSupport σ I x) (probeSupport σ I y)))
    (hinj : ∀ x ∈ P, Injective (fun g : I => eval σ g.val x)) :
    iIndepFun (fun (x : P) => bit σ E x.val) (Measure.infinitePi (fun _ : V => base)) := by
  classical
  have he : (fun (x : P) => bit σ E x.val) =
      fun (x : P) s => decide (probe σ I x.val s ∈ supportEvent I E) := by
    funext x s
    have h := mem_supportEvent_iff hdep (pullback σ s x.val)
    change probe σ I x.val s ∈ supportEvent I E ↔ pullback σ s x.val ∈ E at h
    by_cases hs : pullback σ s x.val ∈ E
    · simp [hs, h.mpr hs]
    · simp [hs, h.not.mpr hs]
  rw [he]
  exact probes_event_independent σ I P base hpair hinj (supportEvent I E)

/-- At an injective local chart the probability of two bits disagreeing equals
the Bernoulli measure of the corresponding symmetric difference. -/
theorem probability_bits_disagree (σ : PermutationGraph n V) (base : Measure Bool)
    [IsProbabilityMeasure base] {I : Finset (FreeGroup (Fin n))}
    (x : V) {E F : Set (BinaryShift n)} (hE : DependsOn I E) (hF : DependsOn I F)
    (hinj : Injective (fun g : I => eval σ g.val x)) :
    (Measure.infinitePi (fun _ : V => base)).real {s | bit σ E x s ≠ bit σ F x s} =
      (binaryBernoulli n base).real (E ∆ F) := by
  have hdep : DependsOn I (E ∆ F) := (hE.symmDiff hF).mono (by simp)
  have he : {s | bit σ E x s ≠ bit σ F x s} = {s | pullback σ s x ∈ E ∆ F} := by
    ext s
    by_cases he : pullback σ s x ∈ E <;> by_cases hf : pullback σ s x ∈ F <;>
      simp [bit, Set.mem_symmDiff, he, hf]
  rw [he, measureReal_def, probability_event_pullback σ base x hdep hinj, measureReal_def]

/-- If both label outcomes have density at least δ, then a fixed bit has
mismatch probability at least δ at an injective local chart. -/
theorem bit_marginal_lower_bound (σ : PermutationGraph n V) (base : Measure Bool)
    [IsProbabilityMeasure base] {I : Finset (FreeGroup (Fin n))}
    (x : V) {E : Set (BinaryShift n)} (hE : DependsOn I E)
    (hinj : Injective (fun g : I => eval σ g.val x)) {δ : ℝ}
    (h₁ : δ ≤ (binaryBernoulli n base).real E)
    (h₀ : δ ≤ (binaryBernoulli n base).real Eᶜ) (a : Bool) :
    δ ≤ (Measure.infinitePi (fun _ : V => base)).real {s | bit σ E x s ≠ a} := by
  cases a
  · have he : {s | bit σ E x s ≠ false} = {s | pullback σ s x ∈ E} := by
      ext s
      simp
    rw [he, measureReal_def, probability_event_pullback σ base x hE hinj]
    exact h₁
  · have he : {s | bit σ E x s ≠ true} = {s | pullback σ s x ∈ Eᶜ} := by
      ext s
      simp
    rw [he, measureReal_def, probability_event_pullback σ base x hE.compl hinj]
    exact h₀

end BorelGraphMission.PermutationKernels
