import BorelGraphMission.BernoulliShift
import BorelGraphMission.BernoulliCategory
import BorelGraphMission.BernoulliNoKernel
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.LocallyCompactRegular

namespace BorelGraphMission

open MeasureTheory Set

/-- Wang, Theorem 5.1, positive Baire assertion. The topology on the free
part is inherited from the product of discrete binary spaces. -/
theorem freeShiftBaireKernel (n : ℕ) (hn : 2 ≤ n) :
    ∃ A : Set (binaryFreePart n), HasBaireProperty A ∧ (binaryFreeShiftDigraph n).IsKernel A :=
  BernoulliCategory.exists_baire_kernel n hn

private def rankOneGen : FreeGroup (Fin 1) := FreeGroup.of 0

private theorem rankOneOdd_injective :
    Function.Injective (fun n : ℕ => rankOneGen ^ (2 * n + 1)) := by
  have hgen : FreeGroup.mulEquivIntOfUnique rankOneGen = Multiplicative.ofAdd (1 : ℤ) := by
    simp [rankOneGen, FreeGroup.mulEquivIntOfUnique, FreeGroup.equivIntOfUnique]
  intro a b hab
  have h := congrArg (fun g : FreeGroup (Fin 1) =>
    (FreeGroup.mulEquivIntOfUnique g).toAdd) hab
  simp only [map_pow, hgen, Int.toAdd_pow] at h
  change (1 : ℤ) * ((2 * a + 1 : ℕ) : ℤ) = 1 * ((2 * b + 1 : ℕ) : ℤ) at h
  omega

private theorem binaryFreePart_rankOne_dense : Dense (binaryFreePart 1) := by
  classical
  haveI : Infinite (FreeGroup (Fin 1)) := Infinite.of_injective _ rankOneOdd_injective
  haveI : Countable (FreeGroup (Fin 1)) :=
    Countable.of_equiv ℤ FreeGroup.equivIntOfUnique.symm
  let moved (g : {g : FreeGroup (Fin 1) // g ≠ 1}) : Set (BinaryShift 1) :=
    {x | binaryRightShift g.val x ≠ x}
  have heq : binaryFreePart 1 = ⋂ g, moved g := by
    ext x
    simp [binaryFreePart, moved, Subtype.forall]
  rw [heq]
  refine dense_iInter_of_isOpen (fun g => ?_) fun g => ?_
  · exact isOpen_ne_fun (binaryRightShift_continuous g.val) continuous_id
  · rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨x, hx⟩ := hUne
    obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.mp hU x hx
    obtain ⟨a, ha⟩ := (I ∪ I.image (fun i => i * g.val⁻¹)).exists_notMem
    have haI : a ∉ I := fun hai => ha (Finset.mem_union_left _ hai)
    have hagI : a * g.val ∉ I := by
      intro hag
      apply ha
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hag, ?_⟩)
      simp
    have hne : a * g.val ≠ a := fun h =>
      g.property (mul_left_cancel (b := g.val) (c := 1) (h.trans (mul_one a).symm))
    let y : BinaryShift 1 := fun i => if i = a then true else if i = a * g.val then false else x i
    refine ⟨y, hI (fun i hi => ?_), fun hfixed => ?_⟩
    · have hi₁ : i ≠ a := fun h => haI (h ▸ hi)
      have hi₂ : i ≠ a * g.val := fun h => hagI (h ▸ hi)
      simpa [y, hi₁, hi₂] using (hu i hi).2
    · have := congrFun hfixed a
      simp [binaryRightShift, y, hne] at this

private theorem binaryFreePart_rankOne_gdelta : IsGδ (binaryFreePart 1) := by
  haveI : Countable (FreeGroup (Fin 1)) :=
    Countable.of_equiv ℤ FreeGroup.equivIntOfUnique.symm
  let moved (g : {g : FreeGroup (Fin 1) // g ≠ 1}) : Set (BinaryShift 1) :=
    {x | binaryRightShift g.val x ≠ x}
  have heq : binaryFreePart 1 = ⋂ g, moved g := by
    ext x
    simp [binaryFreePart, moved, Subtype.forall]
  rw [heq]
  exact IsGδ.iInter_of_isOpen fun g => isOpen_ne_fun (binaryRightShift_continuous g.val) continuous_id

private theorem rankOneOdd_overlap (U : Set (binaryFreePart 1)) (hU : IsOpen U)
    (hne : U.Nonempty) :
    ∃ k : ℕ, (U ∩ freeShift (rankOneGen ^ (2 * k + 1)) ⁻¹' U).Nonempty := by
  classical
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x, hx⟩ := hne
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.mp hV x.val hx
  let T := ((I : Set (FreeGroup (Fin 1))) ×ˢ (I : Set (FreeGroup (Fin 1)))).image
    (fun ij => ij.1⁻¹ * ij.2)
  have hT : T.Finite := (I.finite_toSet.prod I.finite_toSet).image _
  obtain ⟨g, ⟨k, rfl⟩, hg⟩ := (infinite_range_of_injective rankOneOdd_injective).exists_notMem_finite hT
  let g := rankOneGen ^ (2 * k + 1)
  have hdisj (i : FreeGroup (Fin 1)) (hi : i ∈ I) : i * g ∉ I := by
    intro hig
    apply hg
    refine ⟨(i, i * g), ⟨hi, hig⟩, ?_⟩
    simp [g]
  let y : BinaryShift 1 := fun i => if i ∈ I then x.val i else x.val (i * g⁻¹)
  have hy₁ : y ∈ V := hI fun i hi => by
    change i ∈ I at hi
    simpa [y, hi] using (hu i hi).2
  have hy₂ : binaryRightShift g y ∈ V := hI fun i hi => by
    simpa [binaryRightShift, y, hdisj i hi] using (hu i hi).2
  obtain ⟨z, hz, hzfree⟩ := binaryFreePart_rankOne_dense.inter_open_nonempty
    (V ∩ binaryRightShift g ⁻¹' V) (hV.inter (hV.preimage (binaryRightShift_continuous g)))
    ⟨y, hy₁, hy₂⟩
  exact ⟨k, ⟨⟨z, hzfree⟩, hz.1, hz.2⟩⟩

/-- Wang, Theorem 5.1, negative Baire assertion in rank one. -/
theorem freeShiftRankOneNoBaireKernel :
    ¬ ∃ A : Set (binaryFreePart 1), HasBaireProperty A ∧ (binaryFreeShiftDigraph 1).IsKernel A := by
  classical
  haveI : BaireSpace (binaryFreePart 1) :=
    binaryFreePart_rankOne_gdelta.baireSpace_of_dense binaryFreePart_rankOne_dense
  rintro ⟨A, ⟨U, hU, hM⟩, hK⟩
  have hflip (x : binaryFreePart 1) : x ∈ A ↔ freeShift rankOneGen x ∉ A := by
    constructor
    · intro hx hy
      exact hK.1 hx hy ⟨0, rfl⟩
    · intro hy
      obtain ⟨l, hl, w, _, hw0, hwlast, hArc⟩ := hK.2 x
      have hLength : l = 0 ∨ l = 1 := by omega
      rcases hLength with rfl | rfl
      · exact hw0 ▸ hwlast
      · obtain ⟨i, hi⟩ := hArc 0
        have heq : freeShift rankOneGen x = w 1 := by
          apply Subtype.ext
          have hi₀ : i = 0 := Subsingleton.elim _ _
          simpa only [freeShift, rankOneGen, hi₀, ← hw0] using hi
        exact (hy (heq.symm ▸ hwlast)).elim
  have htwice (x : binaryFreePart 1) : freeShift (rankOneGen ^ 2) x ∈ A ↔ x ∈ A := by
    rw [pow_two, ← freeShift_mul]
    have h₁ := hflip x
    have h₂ := hflip (freeShift rankOneGen x)
    tauto
  have heven (k : ℕ) (x : binaryFreePart 1) :
      freeShift (rankOneGen ^ (2 * k)) x ∈ A ↔ x ∈ A := by
    induction k with
    | zero => simp [freeShift_one]
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, ← freeShift_mul, htwice, ih]
  have hodd (k : ℕ) (x : binaryFreePart 1) :
      freeShift (rankOneGen ^ (2 * k + 1)) x ∈ A ↔ x ∉ A := by
    rw [pow_add, pow_one, ← freeShift_mul, heven]
    have h := hflip x
    tauto
  obtain hne | he : U.Nonempty ∨ U = ∅ := Or.comm.mp U.eq_empty_or_nonempty
  · obtain ⟨k, hW⟩ := rankOneOdd_overlap U hU hne
    let T := freeShiftHomeomorph (rankOneGen ^ (2 * k + 1))
    have hop := hU.inter (hU.preimage T.continuous)
    have hM' := hM.preimage_of_isOpenMap T.continuous T.isOpenMap
    apply not_isMeagre_of_isOpen hop hW
    apply (hM.union hM').mono
    intro x hx
    by_cases hxa : x ∈ A
    · exact Or.inr (Or.inr ⟨hx.2, (hodd k x).not.mpr (not_not_intro hxa)⟩)
    · exact Or.inl (Or.inr ⟨hx.1, hxa⟩)
  · subst U
    have hmA : IsMeagre A := by simpa using hM
    let T := freeShiftHomeomorph rankOneGen
    have hmT := hmA.preimage_of_isOpenMap T.continuous T.isOpenMap
    have hne : (univ : Set (binaryFreePart 1)).Nonempty := by
      obtain ⟨x, hx⟩ := binaryFreePart_rankOne_dense.nonempty
      exact ⟨⟨x, hx⟩, trivial⟩
    apply not_isMeagre_of_isOpen isOpen_univ hne
    apply (hmA.union hmT).mono
    intro x _
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · exact Or.inr (not_not.mp (mt (hflip x).mpr hx))

end BorelGraphMission
