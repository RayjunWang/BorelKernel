import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.SymmDiff

/-! Counting approximate kernels in finite permutation digraphs. -/

namespace BorelGraphMission
namespace PermutationKernels

open scoped symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- The graph is specified by one permutation for each positive generator. -/
abbrev PermutationGraph (n : ℕ) (V : Type*) := Fin n → Equiv.Perm V

/-- The next application of the NOR equation to a tuple of vertex labels. -/
def nor (σ : PermutationGraph n V) (A : Finset V) : Finset V :=
  Finset.univ.filter fun x => ∀ i, σ i x ∉ A

abbrev ErrorSets (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) :=
  {E : Finset V // E.card ≤ r}

abbrev NearKernels (σ : PermutationGraph n V) (r : ℕ) :=
  {A : Finset V // (A ∆ nor σ A).card ≤ r}

private noncomputable def representative (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) :
    Finset V := by
  classical
  exact if h : ∃ A : Finset V, A.card = m then h.choose else ∅

private theorem card_representative (A : Finset V) : (representative V A.card).card = A.card := by
  classical
  have h : ∃ B : Finset V, B.card = A.card := ⟨A, rfl⟩
  simpa only [representative, dif_pos h] using h.choose_spec

private noncomputable def normalizeLabels (A : Finset V) : Equiv.Perm V :=
  (Equiv.Perm.exists_map_finset_eq A (representative V A.card) (card_representative A).symm).choose

private theorem normalized_membership (A : Finset V) (x : V) :
    normalizeLabels A x ∈ representative V A.card ↔ x ∈ A := by
  have h := (Equiv.Perm.exists_map_finset_eq A (representative V A.card)
    (card_representative A).symm).choose_spec
  change A.map (normalizeLabels A).toEmbedding = _ at h
  rw [← h, Finset.mem_map_equiv, Equiv.symm_apply_apply]

private noncomputable def normalizeGraph (σ : PermutationGraph n V) (A : Finset V) :
    PermutationGraph n V := fun i => (σ i).trans (normalizeLabels A)

private theorem nor_normalized (σ : PermutationGraph n V) (A : Finset V) :
    nor (normalizeGraph σ A) (representative V A.card) = nor σ A := by
  ext x
  simp only [nor, Finset.mem_filter, Finset.mem_univ, true_and, normalizeGraph,
    Equiv.trans_apply, normalized_membership]

/-- Postcompose every generator by a permutation sending the label set to a
fixed representative of its cardinality. The normalized graph preserves the
NOR output. Given it and the error set, recover the original labeling and
then the original graph. -/
theorem nearKernel_pair_count (r : ℕ) :
    Fintype.card (Σ σ : PermutationGraph n V, NearKernels σ r) ≤
      (Fintype.card V + 1) * (Fintype.card (PermutationGraph n V) * Fintype.card (ErrorSets V r)) := by
  classical
  let encode (p : Σ σ : PermutationGraph n V, NearKernels σ r) :
      Fin (Fintype.card V + 1) × (PermutationGraph n V × ErrorSets V r) :=
    (⟨p.2.val.card, Nat.lt_succ_of_le (Finset.card_le_univ p.2.val)⟩,
      normalizeGraph p.1 p.2.val, ⟨p.2.val ∆ nor p.1 p.2.val, p.2.property⟩)
  have hInject : Function.Injective encode := by
    rintro ⟨σ,A,hA⟩ ⟨τ,B,hB⟩ he
    have hCard : A.card = B.card := congrArg (fun p => p.1.val) he
    have hGraph : normalizeGraph σ A = normalizeGraph τ B := congrArg (fun p => p.2.1) he
    have hError : A ∆ nor σ A = B ∆ nor τ B := congrArg (fun p => p.2.2.val) he
    have hNor : nor σ A = nor τ B := by
      rw [← nor_normalized σ A, ← nor_normalized τ B, hGraph, hCard]
    rw [← hNor] at hError
    have heq : A = B := by
      simpa only [symmDiff_symmDiff_cancel_right] using
        congrArg (fun E : Finset V => E ∆ nor σ A) hError
    subst B
    have hστ : σ = τ := by
      funext i
      ext x
      apply (normalizeLabels A).injective
      exact congrArg (fun g : PermutationGraph n V => g i x) hGraph
    subst τ
    rfl
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective encode hInject

end PermutationKernels
end BorelGraphMission
