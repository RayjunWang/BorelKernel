import BorelGraphMission.KernelRichardson
import Mathlib.Combinatorics.SimpleGraph.Coloring.VertexColoring
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Reducing finite domination to partitions into classes with even closed walks. -/

set_option autoImplicit false

namespace BorelGraphMission.Digraph

open Set

universe u

variable {X : Type u} (D : Digraph X)

/-- The undirected graph obtained by forgetting the direction of each arc. -/
def simpleGraph : SimpleGraph X where
  Adj := D.Adj
  symm _ _ := Or.symm
  loopless := ⟨fun x h => h.elim (D.loopless x) (D.loopless x)⟩

theorem hasEvenClosedWalks_of_bipartition (c : X → Bool)
    (hc : ∀ ⦃x y⦄, D.Arc x y → c x ≠ c y) : D.EvenClosedWalks := by
  have h {k : ℕ} {x y : X} (p : D.KernelWalk k x y) : c x = c y ↔ Even k := by
    induction p with
    | nil => simp
    | @cons k x y z hxy p ih =>
      have hne := hc hxy
      rw [Nat.even_add_one, ← ih]
      cases hx : c x <;> cases hy : c y <;> cases hz : c z <;> simp_all
  exact fun _ _ p => (h p).mp rfl

private def pairedPalette {n : ℕ} (i : Fin (2 * n)) : Fin n :=
  ⟨i.val / 2, by have hi := i.isLt; omega⟩

/-- Pairing the colors of a proper coloring gives classes with bipartite underlying graphs. -/
theorem exists_evenClosedWalk_partition_of_coloring {n : ℕ}
    (c : X → Fin (2 * n)) (hc : ∀ ⦃x y⦄, D.Arc x y → c x ≠ c y) :
    ∃ f : X → Fin n, ∀ i : Fin n, (D.induce (f ⁻¹' {i})).EvenClosedWalks := by
  refine ⟨pairedPalette ∘ c, fun i => ?_⟩
  apply (D.induce ((pairedPalette ∘ c) ⁻¹' {i})).hasEvenClosedWalks_of_bipartition
    (fun x => decide ((c x.val).val % 2 = 0))
  intro x y hxy he
  have heq : (c x.val).val / 2 = (c y.val).val / 2 :=
    congrArg Fin.val (x.property.trans y.property.symm : pairedPalette (c x.val) =
      pairedPalette (c y.val))
  have hpar : (c x.val).val % 2 = (c y.val).val % 2 := by
    by_cases hx : (c x.val).val % 2 = 0
    · have hy : (c y.val).val % 2 = 0 := of_decide_eq_true (he.symm.trans (decide_eq_true hx))
      omega
    · have hy : (c y.val).val % 2 ≠ 0 := of_decide_eq_false (he.symm.trans (decide_eq_false hx))
      omega
  exact hc hxy (Fin.ext (by omega))

/-- Taking a kernel in each class gives a dominating set with those class colors. -/
theorem exists_partite_dominating_of_evenClosedWalk_partition [Finite X] {n : ℕ}
    (f : X → Fin n) (hf : ∀ i : Fin n, (D.induce (f ⁻¹' {i})).EvenClosedWalks) :
    ∃ (A : Set X) (c : A → Fin n),
      (∀ x y : A, D.Arc x.val y.val → c x ≠ c y) ∧
      ∀ x, D.ReachesWithin x A 1 := by
  classical
  choose K hK using fun i => (D.induce (f ⁻¹' {i})).exists_kernel_of_evenClosedWalks (hf i)
  let A : Set X := ⋃ i : Fin n, Subtype.val '' K i
  have hAi (x : X) (hx : x ∈ A) (i : Fin n) (hi : f x = i) :
      (⟨x, hi⟩ : f ⁻¹' {i}) ∈ K i := by
    subst i
    obtain ⟨i, ⟨y, hy⟩, hk, rfl⟩ := mem_iUnion.mp hx
    change f y = i at hy
    subst i
    exact hk
  refine ⟨A, f ∘ Subtype.val, ?_, ?_⟩
  · intro x y hxy he
    exact (hK (f x.val)).1 (hAi x.val x.property _ rfl)
      (hAi y.val y.property _ he.symm) hxy
  · intro x
    have hreach := (hK (f x)).2 ⟨x, rfl⟩
    exact D.reachesWithin_mono (subset_iUnion (fun i => Subtype.val '' K i) (f x))
      le_rfl (D.reachesWithin_induce_image hreach)

end BorelGraphMission.Digraph
