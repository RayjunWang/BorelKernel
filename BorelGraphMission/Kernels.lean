import BorelGraphMission.CountableProjection
import BorelGraphMission.KernelBrooks
import BorelGraphMission.KernelRoundDeterminacy
import BorelGraphMission.KernelSingleFunction

/-! Borel kernels, recurrent independent sets, and dominating sets. -/

namespace BorelGraphMission

universe u

theorem Digraph.measurablePredecessors_of_locallyCountable {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] (D : Digraph X)
    (hBorel : D.IsBorel) (hLocallyCountable : D.IsLocallyCountable) :
    D.MeasurablePredecessors := by
  intro S hS
  exact measurableSet_exists_rel (fun x y => y ∈ S ∧ D.Arc x y)
    ((measurable_snd hS).inter hBorel)
    (fun x => (hLocallyCountable x).mono fun _ hy => Or.inl hy.2)

/-- Wang, Theorems 1.1 and 4.2. If a finite Borel coloring exists, the triangular
palette suffices. -/
theorem boundedOutdegreeTriangular {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (D : Digraph X) (hBorel : D.IsBorel) (hLocallyCountable : D.IsLocallyCountable)
    (n : ℕ) (hOutdegree : D.OutdegreeLE n) (hColor : D.FinitelyColorable) :
    D.HasColoring ((n + 1) * (n + 2) / 2) := by
  exact Digraph.hasColoring_triangular_of_measurablePredecessors n D
    (D.measurablePredecessors_of_locallyCountable hBorel hLocallyCountable) hOutdegree hColor

/-- Wang, Theorems 1.2 and 3.1. The kernel set is independent and every vertex
can reach it by a directed path of length at most two. -/
theorem existsBorelQuasiKernel {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (D : Digraph X) (hBorel : D.IsBorel) (hLocallyCountable : D.IsLocallyCountable)
    (hColor : D.FinitelyColorable) :
    ∃ A : Set X, MeasurableSet A ∧ D.IsQuasiKernel A := by
  exact D.existsQuasiKernel_of_measurablePredecessors
    (D.measurablePredecessors_of_locallyCountable hBorel hLocallyCountable) hColor

/-- Wang, Theorem 4.1. A palette of size `n+1` suffices on a Borel dominating set. -/
theorem existsBorelPartiteDominatingSet {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X]
    (D : Digraph X) (hBorel : D.IsBorel) (hLocallyCountable : D.IsLocallyCountable)
    (n : ℕ) (hOutdegree : D.OutdegreeLE n) (hColor : D.FinitelyColorable) :
    D.HasBorelPartiteDominatingSet (n + 1) := by
  exact Digraph.existsPartiteDominatingSet_of_measurablePredecessors n D
    (D.measurablePredecessors_of_locallyCountable hBorel hLocallyCountable) hOutdegree hColor

/-- Wang, sharpness remark after Theorem 4.1. For each positive `n`, a
finitely Borel-colorable example of exact out-degree `n` has no Borel
dominating set with an `n`-coloring. -/
theorem borelPartiteDominatingSetSharp (n : ℕ) (hn : 0 < n) :
    ∃ (X : Type) (m : MeasurableSpace X),
      letI : MeasurableSpace X := m
      StandardBorelSpace X ∧
      ∃ D : Digraph X, D.IsBorel ∧ D.IsLocallyCountable ∧ D.OutdegreeLE n ∧
        (∀ x : X, Nat.card {y : X // D.Arc x y} = n) ∧ D.FinitelyColorable ∧
        ¬ D.HasBorelPartiteDominatingSet n := by
  exact KernelShift.sharp_of_borel_round_determinacy n hn KernelShift.borel_round_determinacy

end BorelGraphMission
