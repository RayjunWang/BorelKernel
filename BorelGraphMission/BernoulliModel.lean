import BorelGraphMission.Core
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Order

/-! Kernels on the free part of the binary Bernoulli shift. -/

namespace BorelGraphMission

open MeasureTheory Set

/-- Binary configurations indexed by the free group on `n` generators. -/
abbrev BinaryShift (n : ℕ) := FreeGroup (Fin n) → Bool

/-- The right-coordinate convention in Wang, Section 2. -/
def binaryRightShift {n : ℕ} (g : FreeGroup (Fin n)) (x : BinaryShift n) : BinaryShift n :=
  fun h => x (h * g)

/-- Configurations with trivial stabilizer under the Bernoulli shift. -/
def binaryFreePart (n : ℕ) : Set (BinaryShift n) :=
  {x | ∀ g : FreeGroup (Fin n), g ≠ 1 → binaryRightShift g x ≠ x}

/-- The directed Schreier graph with arcs in the positive free-generator directions. -/
def binaryFreeShiftDigraph (n : ℕ) : Digraph (binaryFreePart n) where
  Arc x y := ∃ i : Fin n, binaryRightShift (FreeGroup.of i) x.val = y.val
  loopless x := by
    rintro ⟨i, hi⟩
    exact x.property (FreeGroup.of i) (FreeGroup.of_ne_one i) hi

/-- A set has the Baire property if its symmetric difference with an open set is meagre. -/
def HasBaireProperty {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ IsMeagre ((A \ U) ∪ (U \ A))

/-- The product of a common binary probability measure over the free group. -/
noncomputable def binaryBernoulli (n : ℕ) (base : Measure Bool) : Measure (BinaryShift n) :=
  Measure.infinitePi (fun _ : FreeGroup (Fin n) => base)

/-- A kernel measurable in the completion of the Bernoulli measure, with
the kernel membership equation imposed almost everywhere on the free part. -/
def HasBernoulliKernelAE (n : ℕ) (base : Measure Bool) : Prop :=
  ∃ K : Set (BinaryShift n), K ⊆ binaryFreePart n ∧
    NullMeasurableSet K (binaryBernoulli n base) ∧
    ∀ᵐ x ∂ binaryBernoulli n base, x ∈ binaryFreePart n →
      (x ∈ K ↔ ∀ i : Fin n, binaryRightShift (FreeGroup.of i) x ∉ K)

end BorelGraphMission
