import BorelGraphMission.EdgeBounds
import BorelGraphMission.Bernoulli
import BorelGraphMission.KernelGeometry

/-! A Borel two-edge-coloring of a bilateral shift would give a Baire kernel. -/

namespace BorelGraphMission

open Function Set Topology

universe u

private def rankOneStep : FreeGroup (Fin 1) := FreeGroup.of 0

private abbrev RankOneSpace := binaryFreePart 1

private abbrev RankOneLift := ULift.{u} RankOneSpace

private def rankOneShift (x : RankOneLift.{u}) : RankOneLift.{u} :=
  ⟨freeShift rankOneStep x.down⟩

private theorem rankOneStep_pow_inj : Injective (fun m : ℕ => rankOneStep ^ m) := by
  have hgen : FreeGroup.mulEquivIntOfUnique rankOneStep = Multiplicative.ofAdd (1 : ℤ) := by
    simp [rankOneStep, FreeGroup.mulEquivIntOfUnique, FreeGroup.equivIntOfUnique]
  intro a b he
  have hh := congrArg (fun w : FreeGroup (Fin 1) => (FreeGroup.mulEquivIntOfUnique w).toAdd) he
  simp only [map_pow, hgen, Int.toAdd_pow] at hh
  change (1 : ℤ) * (a : ℤ) = 1 * (b : ℤ) at hh
  omega

private theorem rankOneShift_iterate (m : ℕ) (x : RankOneLift.{u}) :
    (rankOneShift^[m] x).down = freeShift (rankOneStep ^ m) x.down := by
  induction m with
  | zero => simp [freeShift_one]
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← freeShift_mul]
    change freeShift rankOneStep (rankOneShift^[m] x).down = _
    rw [ih]

private theorem rankOneShift_free (x : RankOneLift.{u}) :
    x ∈ forwardFree (fun _ : Fin 1 => rankOneShift) := by
  intro a b he
  have he' : rankOneShift^[a 0] x = rankOneShift^[b 0] x := he
  have h := congrArg ULift.down he'
  rw [rankOneShift_iterate, rankOneShift_iterate] at h
  have hh := congrArg (freeShift ((rankOneStep ^ (b 0))⁻¹)) h
  rw [freeShift_mul, freeShift_mul, inv_mul_cancel, freeShift_one] at hh
  have hgroup : (rankOneStep ^ (b 0))⁻¹ * (rankOneStep ^ (a 0)) = 1 := by
    by_contra hg
    exact x.down.property _ hg (congrArg Subtype.val hh)
  have hpow : rankOneStep ^ (a 0) = rankOneStep ^ (b 0) := (inv_mul_eq_one.mp hgroup).symm
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact rankOneStep_pow_inj hpow

private theorem rankOneShift_inj : Injective (rankOneShift.{u}) := by
  intro x y h
  apply ULift.ext
  exact (freeShiftHomeomorph rankOneStep).injective (congrArg ULift.down h)

private theorem rankOneShift_ne (x : RankOneLift.{u}) : rankOneShift x ≠ x := by
  intro he
  exact x.down.property rankOneStep (FreeGroup.of_ne_one _)
    (congrArg (fun y : RankOneLift.{u} => y.down.val) he)

private theorem rankOneShift_ne_twice (x : RankOneLift.{u}) :
    rankOneShift (rankOneShift x) ≠ x := by
  intro he
  have hh := congrArg ULift.down he
  change freeShift rankOneStep (freeShift rankOneStep x.down) = x.down at hh
  rw [freeShift_mul, ← pow_two] at hh
  have hg : rankOneStep ^ 2 ≠ 1 := fun h =>
    (by decide : (2 : ℕ) ≠ 0) (rankOneStep_pow_inj (h.trans (pow_zero _).symm))
  exact x.down.property _ hg (congrArg Subtype.val hh)

theorem uniformEdgeBound_one_one_not_two : ¬ UniformEdgeBound.{u} 1 1 2 := by
  haveI : Countable (FreeGroup (Fin 1)) := Countable.of_equiv ℤ FreeGroup.equivIntOfUnique.symm
  have hFP : MeasurableSet (binaryFreePart 1) := by
    have he : binaryFreePart 1 =
        ⋂ g : {g : FreeGroup (Fin 1) | g ≠ 1}, {x | binaryRightShift g.val x ≠ x} := by
      ext x
      simp [binaryFreePart, Subtype.forall]
    rw [he]
    exact MeasurableSet.iInter fun g =>
      (measurableSet_eq_fun (binaryRightShift_continuous g.val).measurable measurable_id).compl
  have hStd : StandardBorelSpace RankOneSpace := hFP.standardBorel
  letI : StandardBorelSpace RankOneLift.{u} := by
    obtain ⟨t,b,p⟩ := hStd
    letI : TopologicalSpace RankOneSpace := t
    letI : BorelSpace RankOneSpace := b
    letI : PolishSpace RankOneSpace := p
    letI : PolishSpace RankOneLift.{u} := Homeomorph.ulift.isClosedEmbedding.polishSpace
    infer_instance
  have hm : Measurable (rankOneShift.{u}) :=
    (measurable_up : Measurable (ULift.up : RankOneSpace → RankOneLift.{u})).comp
      ((freeShiftHomeomorph rankOneStep).continuous.measurable.comp
      measurable_down)
  have hb : FiberBound (rankOneShift.{u}) 1 := fun y =>
    Set.encard_le_one_iff.mpr fun _ _ h₁ h₂ => rankOneShift_inj (h₁.trans h₂.symm)
  intro h
  let f (_ : Fin 1) := rankOneShift.{u}
  obtain ⟨c, hcm, hcs, hcp⟩ := h RankOneLift.{u} f (fun _ => hm)
    (fun _ _ => Function.Commute.refl _) (fun _ => hb)
  let D := (mapDigraph f).induce (forwardFree f)
  let lift (x : RankOneSpace) : forwardFree f := ⟨ULift.up x, rankOneShift_free (ULift.up x)⟩
  have hlift : Measurable lift :=
    (measurable_up : Measurable (ULift.up : RankOneSpace → RankOneLift.{u})).subtype_mk
  let T := freeShift rankOneStep
  have hT : Measurable T := (freeShiftHomeomorph rankOneStep).continuous.measurable
  have harc (x : RankOneSpace) : D.Arc (lift x) (lift (T x)) :=
    ⟨(rankOneShift_ne (ULift.up x)).symm, 0, rfl⟩
  let E (x : RankOneSpace) : OrderedEdge D := ⟨(lift x,lift (T x)), .inl (harc x)⟩
  have hE : Measurable E := by
    change Measurable (fun x : RankOneSpace =>
      (⟨(lift x,lift (T x)), .inl (harc x)⟩ : {e : forwardFree f × forwardFree f | D.Adj e.1 e.2}))
    exact (hlift.prodMk (hlift.comp hT)).subtype_mk
  let A : Set RankOneSpace := (c ∘ E) ⁻¹' {(0 : Fin 2)}
  have hA : MeasurableSet A := (hcm.comp hE) (measurableSet_singleton _)
  apply freeShiftRankOneNoBaireKernel
  refine ⟨A, ?_, ?_⟩
  · obtain ⟨U,hU,hAU⟩ := hA.residualEq_isOpen
    refine ⟨U,hU,Filter.mem_of_superset hAU ?_⟩
    intro x hx
    change (x ∈ A) = (x ∈ U) at hx
    intro he
    exact he.elim (fun h => h.2 (hx.mp h.1)) (fun h => h.2 (hx.mpr h.1))
  · have hd (x : RankOneSpace) : c (E x) ≠ c (E (T x)) := by
      have hne : lift x ≠ lift (T (T x)) := fun he =>
        rankOneShift_ne_twice (ULift.up x) (congrArg Subtype.val he.symm)
      have hh := hcp (lift (T x)) (lift x) (lift (T (T x))) (.inr (harc x)) (.inl (harc (T x))) hne
      have hs : c ⟨(lift (T x), lift x), .inr (harc x)⟩ = c (E x) := hcs (E x)
      rw [hs] at hh
      exact hh
    have harc' {x y : RankOneSpace} (h : (binaryFreeShiftDigraph 1).Arc x y) : T x = y := by
      obtain ⟨i,hi⟩ := h
      rw [Subsingleton.elim i (0 : Fin 1)] at hi
      exact Subtype.ext hi
    constructor
    · intro x y hx hy hxy
      exact hd x ((show c (E x) = 0 from hx).trans
        ((harc' hxy).symm ▸ (show c (E y) = 0 from hy)).symm)
    · intro x
      apply (binaryFreeShiftDigraph 1).reachesWithin_one_iff.mpr
      by_cases hx : x ∈ A
      · exact .inl hx
      · apply Or.inr
        refine ⟨T x, ?_, 0, rfl⟩
        by_contra hTx
        exact hd x ((Fin.eq_one_of_ne_zero _ hx).trans (Fin.eq_one_of_ne_zero _ hTx).symm)

end BorelGraphMission
