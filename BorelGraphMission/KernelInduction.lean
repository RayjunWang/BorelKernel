import BorelGraphMission.KernelColoring

/-! Quasi-kernels, partite domination, and the triangular coloring bound. -/

set_option autoImplicit false

namespace BorelGraphMission

universe u

open Set

/-- A Borel dominating set with a proper Borel coloring using the stated palette. -/
def Digraph.HasBorelPartiteDominatingSet {X : Type u} [MeasurableSpace X]
    (D : Digraph X) (r : ℕ) : Prop :=
  ∃ A : Set X, MeasurableSet A ∧ (D.induce A).HasColoring r ∧
    ∀ x, D.ReachesWithin x A 1

namespace Digraph

theorem existsQuasiKernel_of_measurablePredecessors_color (k : ℕ) :
    ∀ {X : Type u} [MeasurableSpace X] (D : Digraph X),
      D.MeasurablePredecessors → D.HasColoring k →
        ∃ A : Set X, MeasurableSet A ∧ D.IsQuasiKernel A := by
  induction k with
  | zero =>
    intro X _ D _ hcolor
    obtain ⟨c, _, _⟩ := hcolor
    refine ⟨∅, MeasurableSet.empty, ?_, ?_⟩
    · intro x
      exact Fin.elim0 (c x)
    · intro x
      exact Fin.elim0 (c x)
  | succ k ih =>
    intro X _ D hpred hcolor
    obtain ⟨c, hcm, hcp⟩ := hcolor
    let A : Set X := c ⁻¹' {0}
    have hAm : MeasurableSet A := hcm 0
    have hAi : D.IsIndependent A := by
      intro x y hx hy hxy
      exact hcp x y hxy ((show c x = 0 from hx).trans (show c y = 0 from hy).symm)
    let T : Set X := Aᶜ ∩ (D.kernelPred A)ᶜ
    have hTm : MeasurableSet T := hAm.compl.inter (hpred A hAm).compl
    have hTc : (D.induce T).HasColoring k :=
      D.hasColoring_induce_succ_avoids_zero c hcm hcp fun _ hx => hx.1
    obtain ⟨B', hB'm, hBi, hBr⟩ := ih (D.induce T) (D.measurablePredecessors_induce hpred hTm) hTc
    let B : Set X := Subtype.val '' B'
    have hBm : MeasurableSet B := hTm.subtype_image hB'm
    have hBT : B ⊆ T := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hBi' : D.IsIndependent B := D.independent_induce_image hBi
    let M : Set X := (A \ D.kernelPred B) ∪ B
    refine ⟨M, (hAm.diff (hpred B hBm)).union hBm, ?_, ?_⟩
    · intro x y hx hy hxy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hAi hx.1 hy.1 hxy
      · exact hx.2 ⟨y, hy, hxy⟩
      · exact (hBT hx).2 ⟨y, hy.1, hxy⟩
      · exact hBi' hx hy hxy
    · intro x
      by_cases hxt : x ∈ T
      · exact D.reachesWithin_mono (fun _ hb => Or.inr hb) le_rfl
          (D.reachesWithin_induce_image (hBr ⟨x, hxt⟩))
      by_cases hxa : x ∈ A
      · by_cases hxb : x ∈ D.kernelPred B
        · obtain ⟨y, hy, hxy⟩ := hxb
          exact D.reachesWithin_mono Subset.rfl (by decide) (D.reachesWithin_next hxy (Or.inr hy : y ∈ M))
        · exact D.reachesWithin_self (Or.inl ⟨hxa, hxb⟩ : x ∈ M) 2
      · have hxp : x ∈ D.kernelPred A := by
          by_contra hx
          exact hxt ⟨hxa, hx⟩
        obtain ⟨y, hya, hxy⟩ := hxp
        by_cases hyb : y ∈ D.kernelPred B
        · obtain ⟨z, hz, hyz⟩ := hyb
          exact D.reachesWithin_next_next hxy hyz (Or.inr hz : z ∈ M)
        · exact D.reachesWithin_mono Subset.rfl (by decide)
            (D.reachesWithin_next hxy (Or.inl ⟨hya, hyb⟩ : y ∈ M))

theorem existsQuasiKernel_of_measurablePredecessors {X : Type u} [MeasurableSpace X]
    (D : Digraph X) (hpred : D.MeasurablePredecessors) (hcolor : D.FinitelyColorable) :
    ∃ A : Set X, MeasurableSet A ∧ D.IsQuasiKernel A := by
  obtain ⟨k, hk⟩ := hcolor
  exact existsQuasiKernel_of_measurablePredecessors_color k D hpred hk

theorem existsPartiteDominatingSet_of_measurablePredecessors (n : ℕ) :
    ∀ {X : Type u} [MeasurableSpace X] (D : Digraph X),
      D.MeasurablePredecessors → D.OutdegreeLE n → D.FinitelyColorable →
      D.HasBorelPartiteDominatingSet (n + 1) := by
  induction n with
  | zero =>
    intro X _ D _ hdegree _
    refine ⟨univ, MeasurableSet.univ, ?_, fun x => D.reachesWithin_self (mem_univ x) 1⟩
    apply (D.induce univ).hasColoring_of_independent
    intro x y _ _
    exact D.arc_not_of_outdegreeLE_zero hdegree
  | succ n ih =>
    intro X _ D hpred hdegree hcolor
    obtain ⟨A, hAm, hAi, hAr⟩ := D.existsQuasiKernel_of_measurablePredecessors hpred hcolor
    let T : Set X := Aᶜ ∩ (D.kernelPred A)ᶜ
    have hTm : MeasurableSet T := hAm.compl.inter (hpred A hAm).compl
    have hTn : (D.induce T).OutdegreeLE n := by
      apply D.outdegreeLE_induce_of_missing n hdegree T
      intro x
      rcases D.reachesWithin_two_iff.mp (hAr x) with ha | hp | ⟨y, hy, hxy⟩
      · exact (x.property.1 ha).elim
      · exact (x.property.2 hp).elim
      · exact ⟨y, fun h => h.2 hy, hxy⟩
    obtain ⟨B', hB'm, hBc, hBr⟩ := ih (D.induce T) (D.measurablePredecessors_induce hpred hTm)
      hTn (D.finitelyColorable_induce hcolor T)
    let B : Set X := Subtype.val '' B'
    have hBm : MeasurableSet B := hTm.subtype_image hB'm
    have hBT : B ⊆ T := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hAB : Disjoint B A := Set.disjoint_left.mpr fun _ hb ha => (hBT hb).1 ha
    have hAc : (D.induce A).HasColoring 1 := by
      apply (D.induce A).hasColoring_of_independent
      intro x y _ _
      exact hAi x.property y.property
    let M : Set X := B ∪ A
    refine ⟨M, hBm.union hAm, D.hasColoring_induce_union_disjoint hBm hAm hAB
      (D.hasColoring_induce_image hBc) hAc, ?_⟩
    intro x
    by_cases hxt : x ∈ T
    · exact D.reachesWithin_mono (fun _ hb => Or.inl hb) le_rfl
        (D.reachesWithin_induce_image (hBr ⟨x, hxt⟩))
    by_cases hxa : x ∈ A
    · exact D.reachesWithin_self (Or.inr hxa : x ∈ M) 1
    · have hxp : x ∈ D.kernelPred A := by
        by_contra hx
        exact hxt ⟨hxa, hx⟩
      obtain ⟨y, hy, hxy⟩ := hxp
      exact D.reachesWithin_next hxy (Or.inr hy : y ∈ M)

theorem hasColoring_triangular_of_measurablePredecessors (n : ℕ) :
    ∀ {X : Type u} [MeasurableSpace X] (D : Digraph X),
      D.MeasurablePredecessors → D.OutdegreeLE n → D.FinitelyColorable →
      D.HasColoring ((n + 1) * (n + 2) / 2) := by
  induction n with
  | zero =>
    intro X _ D _ hdegree _
    apply D.hasColoring_of_independent
    intro x y _ _
    exact D.arc_not_of_outdegreeLE_zero hdegree
  | succ n ih =>
    intro X _ D hpred hdegree hcolor
    obtain ⟨M, hMm, hMc, hMr⟩ :=
      existsPartiteDominatingSet_of_measurablePredecessors (n + 1) D hpred hdegree hcolor
    have hCn : (D.induce Mᶜ).OutdegreeLE n := by
      apply D.outdegreeLE_induce_of_missing n hdegree Mᶜ
      intro x
      rcases D.reachesWithin_one_iff.mp (hMr x) with hm | ⟨y, hy, hxy⟩
      · exact (x.property hm).elim
      · exact ⟨y, fun hc => hc hy, hxy⟩
    have hCc := ih (D.induce Mᶜ) (D.measurablePredecessors_induce hpred hMm.compl)
      hCn (D.finitelyColorable_induce hcolor _)
    have hd : Disjoint M Mᶜ := disjoint_compl_right
    have h := D.hasColoring_induce_union_disjoint hMm hMm.compl hd hMc hCc
    rw [union_compl_self] at h
    have ht : (n + 1 + 1) + (n + 1) * (n + 2) / 2 =
        (n + 1 + 1) * (n + 1 + 2) / 2 := by
      have he : (n + 1 + 1) * (n + 1 + 2) =
          2 * (n + 1 + 1) + (n + 1) * (n + 2) := by
        simp only [Nat.mul_add, Nat.add_mul]
        omega
      rw [he]
      omega
    rw [← ht]
    exact D.hasColoring_of_induce_univ h

end Digraph
end BorelGraphMission
