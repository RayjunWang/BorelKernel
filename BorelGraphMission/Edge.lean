import BorelGraphMission.EdgeBounds
import BorelGraphMission.EdgeColoring
import BorelGraphMission.EdgeRankOne
import BorelGraphMission.EdgeWeilacher

/-! OpenProblem statements from Section 6 of `Kernel.tex`. -/

namespace BorelGraphMission

universe u

/-- Kernel.tex, Theorem 6.1. The uniform bound on the free part is sharp.
When `2 ≤ k`, the upper bound holds on the full space. -/
theorem sharp_borel_edge_bound (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (∀ q : ℕ, UniformEdgeBound.{u} n k q ↔ max 3 (n * (k + 1)) ≤ q) ∧
    (2 ≤ k → ∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X]
      (f : Fin n → X → X), (∀ i, Measurable (f i)) → (∀ i, FiberBound (f i) k) →
      HasBorelEdgeColoring (mapDigraph f) (n * (k + 1))) := by
  exact sharp_borel_edge_bound_of_integerActionEdgeColoring
    kst_borelColoring_of_degreeBound weilacher_integerAction_edgeColoring
      uniformEdgeBound_one_one_not_two n k hn hk

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

/-- Kernel.tex, Proposition 6.5. Exact fibers give regular degree on the free part
and attain the uniform bound outside the single-injection case. -/
theorem exact_fibers_regular_free_part {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (f : Fin n → X → X) (hf : ∀ i, Measurable (f i))
    (hcomm : ∀ i j, Function.Commute (f i) (f j))
    (hexact : ∀ i, HasExactFibers (f i) k) (hfree : (forwardFree f).Nonempty) :
    (∀ x : forwardFree f,
      ({y | ((mapDigraph f).induce (forwardFree f)).Adj x y} : Set (forwardFree f)).encard =
        n * (k + 1)) ∧
    ((n, k) ≠ (1, 1) → ∀ q : ℕ,
      HasBorelEdgeColoring ((mapDigraph f).induce (forwardFree f)) q ↔ n * (k + 1) ≤ q) := by
  exact exact_fibers_regular_free_part_of_integerActionEdgeColoring
    kst_borelColoring_of_degreeBound weilacher_integerAction_edgeColoring
      hn hk f hf hcomm hexact hfree

end BorelGraphMission
