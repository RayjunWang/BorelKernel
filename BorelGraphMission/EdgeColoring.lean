import BorelGraphMission.EdgeOneMap
import BorelGraphMission.DegreeColoring

namespace BorelGraphMission

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

/-- Kernel.tex, Theorem 6.2. A single map with fibers of size at most (k ≥ 2)
has a Borel proper edge coloring with (k+1) colors. -/
theorem borel_edge_color_one (f : X → X) (hf : Measurable f) (k : ℕ)
    (hk : 2 ≤ k) (hbound : FiberBound f k) :
    HasBorelEdgeColoring (mapDigraph (fun _ : Fin 1 => f)) (k + 1) :=
  borel_edge_color_one_of_kst kst_borelColoring_of_degreeBound f hf k hk hbound

/-- Kernel.tex, Corollary 6.3. The fiber bound can vary with the map. -/
theorem borel_edge_color_sum {n : ℕ} (f : Fin n → X → X) (hf : ∀ i, Measurable (f i))
    (k : Fin n → ℕ) (hk : ∀ i, 2 ≤ k i) (hbound : ∀ i, FiberBound (f i) (k i)) :
    HasBorelEdgeColoring (mapDigraph f) (∑ i, (k i + 1)) :=
  edge_coloring_of_single_colorings f hf (fun i => k i + 1)
    (fun i => borel_edge_color_one (f i) (hf i) (k i) (hk i) (hbound i))

end BorelGraphMission
