import BorelGraphMission.BernoulliModel
import BorelGraphMission.PermutationProbes

/-! Transferring cylinder event probabilities to finite permutation models. -/

set_option autoImplicit false

namespace BorelGraphMission.PermutationKernels

open Set Function MeasureTheory
open scoped ENNReal symmDiff

universe u

variable {n : ℕ} {V : Type u}

/-- Read the seeds at translates of a center as a configuration of the free shift. -/
def pullback (σ : PermutationGraph n V) (s : V → Bool) (x : V) : BinaryShift n :=
  fun g => s (eval σ g x)

theorem measurable_pullback (σ : PermutationGraph n V) (x : V) :
    Measurable (fun s => pullback σ s x) :=
  measurable_pi_lambda _ fun g => measurable_pi_apply (eval σ g x)

theorem pullback_mul (σ : PermutationGraph n V) (s : V → Bool) (x : V)
    (g : FreeGroup (Fin n)) :
    pullback σ s (eval σ g x) = binaryRightShift g (pullback σ s x) := by
  funext h
  simp only [pullback, binaryRightShift, map_mul]
  rfl

@[simp] theorem pullback_generator (σ : PermutationGraph n V) (s : V → Bool) (x : V)
    (i : Fin n) :
    pullback σ s (σ i x) = binaryRightShift (FreeGroup.of i) (pullback σ s x) := by
  simpa only [eval_gen] using pullback_mul σ s x (FreeGroup.of i)

/-- An event depends on a support if agreeing on the support preserves membership. -/
def DependsOn (I : Finset (FreeGroup (Fin n))) (E : Set (BinaryShift n)) : Prop :=
  ∀ x y : BinaryShift n, (∀ g ∈ I, x g = y g) → (x ∈ E ↔ y ∈ E)

theorem DependsOn.mono {I J : Finset (FreeGroup (Fin n))} {E : Set (BinaryShift n)}
    (hE : DependsOn I E) (hIJ : I ⊆ J) : DependsOn J E := by
  intro x y h
  exact hE x y (fun g hg => h g (hIJ hg))

theorem DependsOn.compl {I : Finset (FreeGroup (Fin n))} {E : Set (BinaryShift n)}
    (hE : DependsOn I E) : DependsOn I Eᶜ :=
  fun x y h => (hE x y h).not

theorem DependsOn.symmDiff {I J : Finset (FreeGroup (Fin n))}
    {E F : Set (BinaryShift n)} (hE : DependsOn I E) (hF : DependsOn J F) :
    DependsOn (I ∪ J) (E ∆ F) := by
  intro x y h
  have h₁ := hE x y (fun g hg => h g (Finset.mem_union_left J hg))
  have h₂ := hF x y (fun g hg => h g (Finset.mem_union_right I hg))
  simp only [Set.mem_symmDiff]
  tauto

def supportRestriction (I : Finset (FreeGroup (Fin n))) (x : BinaryShift n) : I → Bool :=
  fun g => x g.val

def extendByFalse (I : Finset (FreeGroup (Fin n))) (v : I → Bool) : BinaryShift n :=
  fun g => if hg : g ∈ I then v ⟨g, hg⟩ else false

/-- The finite event associated with a supported cylinder event. -/
def supportEvent (I : Finset (FreeGroup (Fin n))) (E : Set (BinaryShift n)) : Set (I → Bool) :=
  extendByFalse I ⁻¹' E

theorem measurable_supportRestriction (I : Finset (FreeGroup (Fin n))) :
    Measurable (supportRestriction I) :=
  measurable_pi_lambda _ fun g => measurable_pi_apply g.val

theorem measurable_supportEvent (I : Finset (FreeGroup (Fin n))) (E : Set (BinaryShift n)) :
    MeasurableSet (supportEvent I E) :=
  (supportEvent I E).to_countable.measurableSet

theorem mem_supportEvent_iff {I : Finset (FreeGroup (Fin n))} {E : Set (BinaryShift n)}
    (hE : DependsOn I E) (x : BinaryShift n) :
    supportRestriction I x ∈ supportEvent I E ↔ x ∈ E :=
  hE (extendByFalse I (supportRestriction I x)) x (fun g hg => by
    simp [extendByFalse, supportRestriction, hg])

/-- Restricting a Bernoulli configuration to distinct coordinates gives the
product law on those coordinates. -/
theorem supportLaw (base : Measure Bool) [IsProbabilityMeasure base]
    (I : Finset (FreeGroup (Fin n))) :
    (binaryBernoulli n base).map (supportRestriction I) = Measure.infinitePi (fun _ : I => base) :=
  Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective

theorem probability_supportEvent (base : Measure Bool) [IsProbabilityMeasure base]
    {I : Finset (FreeGroup (Fin n))} {E : Set (BinaryShift n)} (hE : DependsOn I E) :
    Measure.infinitePi (fun _ : I => base) (supportEvent I E) = binaryBernoulli n base E := by
  rw [← supportLaw base I, Measure.map_apply (measurable_supportRestriction I)
    (measurable_supportEvent I E)]
  congr 1
  ext x
  exact mem_supportEvent_iff hE x

/-- At a center whose translates on the support are distinct, any supported
event has the same probability as in the Bernoulli shift. -/
theorem probability_event_pullback (σ : PermutationGraph n V) (base : Measure Bool)
    [IsProbabilityMeasure base] {I : Finset (FreeGroup (Fin n))} (x : V)
    {E : Set (BinaryShift n)} (hE : DependsOn I E)
    (hinj : Injective (fun g : I => eval σ g.val x)) :
    Measure.infinitePi (fun _ : V => base) {s | pullback σ s x ∈ E} =
      binaryBernoulli n base E := by
  have he : {s | pullback σ s x ∈ E} = probe σ I x ⁻¹' supportEvent I E := by
    ext s
    exact (mem_supportEvent_iff hE (pullback σ s x)).symm
  rw [he, ← Measure.map_apply (measurable_probe σ I x) (measurable_supportEvent I E),
    probe_map_infinitePi σ I base x hinj, probability_supportEvent base hE]

/-- Coordinates needed to evaluate the NOR equation for a supported event. -/
def norSupport (I : Finset (FreeGroup (Fin n))) : Finset (FreeGroup (Fin n)) :=
  I ∪ Finset.univ.biUnion (fun i : Fin n => I.image (fun g => g * FreeGroup.of i))

theorem subset_norSupport (I : Finset (FreeGroup (Fin n))) : I ⊆ norSupport I :=
  Finset.subset_union_left

theorem mem_norSupport_mul {I : Finset (FreeGroup (Fin n))} {g : FreeGroup (Fin n)}
    (hg : g ∈ I) (i : Fin n) : g * FreeGroup.of i ∈ norSupport I :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hg⟩)

/-- Agreement on the label support and its generator translates fixes whether
the kernel membership equation holds. -/
theorem dependsOn_nor_violation {I : Finset (FreeGroup (Fin n))} {E : Set (BinaryShift n)}
    (hE : DependsOn I E) : DependsOn (norSupport I)
      {x | ¬ (x ∈ E ↔ ∀ i : Fin n, binaryRightShift (FreeGroup.of i) x ∉ E)} := by
  intro x y hxy
  have h₀ := hE x y (fun g hg => hxy g (subset_norSupport I hg))
  have hᵢ (i : Fin n) : binaryRightShift (FreeGroup.of i) x ∈ E ↔
      binaryRightShift (FreeGroup.of i) y ∈ E :=
    hE _ _ (fun g hg => hxy _ (mem_norSupport_mul hg i))
  exact ((iff_congr h₀ (forall_congr' fun i => (hᵢ i).not))).not

/-- The finite label set obtained from a cylinder event. -/
noncomputable def eventLabeling [Fintype V] (σ : PermutationGraph n V)
    (E : Set (BinaryShift n)) (s : V → Bool) : Finset V := by
  classical
  exact Finset.univ.filter fun x => pullback σ s x ∈ E

@[simp] theorem mem_eventLabeling [Fintype V] (σ : PermutationGraph n V)
    (E : Set (BinaryShift n)) (s : V → Bool) (x : V) :
    x ∈ eventLabeling σ E s ↔ pullback σ s x ∈ E := by
  classical
  simp [eventLabeling]

/-- The failed NOR equations on the finite model are exactly pullbacks of
the shift violation event. -/
theorem mem_eventLabeling_error [Fintype V] [DecidableEq V] (σ : PermutationGraph n V)
    (E : Set (BinaryShift n)) (s : V → Bool) (x : V) :
    x ∈ eventLabeling σ E s ∆ nor σ (eventLabeling σ E s) ↔
      ¬ (pullback σ s x ∈ E ↔ ∀ i : Fin n,
        binaryRightShift (FreeGroup.of i) (pullback σ s x) ∉ E) := by
  have hn : x ∈ nor σ (eventLabeling σ E s) ↔
      ∀ i : Fin n, binaryRightShift (FreeGroup.of i) (pullback σ s x) ∉ E := by
    simp only [nor, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_eventLabeling, pullback_generator]
  rw [Finset.mem_symmDiff, mem_eventLabeling, hn]
  tauto

end BorelGraphMission.PermutationKernels
