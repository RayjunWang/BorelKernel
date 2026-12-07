import BorelGraphMission.EdgeAnchors
import BorelGraphMission.EdgeGridPhase

/-! The standard-generator case of Weilacher's edge-coloring theorem. -/

namespace BorelGraphMission.FreeBorelIntegerAction

open Function Set
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
variable {n : ℕ} (A : FreeBorelIntegerAction n X)

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem prefixPhase_full (p q : X → Fin n → Bool) : prefixPhase p q n = q := by
  funext x i
  exact if_pos i.isLt

theorem exists_measurable_portColoring (hn : 2 ≤ n) :
    ∃ c : X → Port n → Port n, Measurable c ∧ A.ValidPortColoring c := by
  let N := 5*n+2
  let R := 2*N+1
  obtain ⟨S,hSm,hS,hT⟩ := A.grid_asymptotic_separation R
  let T : Set X := Sᶜ
  let U := A.vicinity 1 S
  have hUm : MeasurableSet U := A.vicinity_measurable 1 hSm
  let inner := A.anchor (show 2*N ≤ R by dsimp [R]; omega) hS
  let outer := A.anchor (N := 0) (show 2*0 ≤ R by omega) hT
  have him : Measurable inner := A.anchor_measurable _ hSm hS
  have hom : Measurable outer := A.anchor_measurable _ hSm.compl hT
  have hiOrb (x : X) : A.orbitRelation (inner x) x := A.anchor_orbit _ hS x
  have hoOrb (x : X) : A.orbitRelation (outer x) x := A.anchor_orbit _ hT x
  let c (x : X) := A.interpolate hn U (A.globalPhase (inner x)) (A.globalPhase (outer x)) n x
  have phaseProperties (a b : X) :=
    A.interpolate_properties hn U (A.globalPhase_alternating a) (A.globalPhase_alternating b) n le_rfl
  have hcm : Measurable c := by
    let localColor (x : X) := A.interpolate hn U (A.localPhase (inner x)) (A.localPhase (outer x)) n x
    have hc : c = localColor := by
      funext x
      let O : Set X := {y | A.orbitRelation x y}
      have hO : ∀ y ∈ O, ∀ i s, A.step i s y ∈ O := fun _ hy i s => A.orbitClosed hy i s
      have hp : EqOn (A.globalPhase (inner x)) (A.localPhase (inner x)) O :=
        fun _ hy => A.globalPhase_eq_local (A.orbitRelation_trans (hiOrb x) hy)
      have hq : EqOn (A.globalPhase (outer x)) (A.localPhase (outer x)) O :=
        fun _ hy => A.globalPhase_eq_local (A.orbitRelation_trans (hoOrb x) hy)
      exact A.interpolate_congr hO hn U hp hq n (A.orbitRelation_refl x)
    rw [hc]
    have hp : Measurable (fun z : (X × X) × X => A.localPhase z.1.1 z.2) :=
      A.localPhase_measurable.comp (measurable_fst.fst.prodMk measurable_snd)
    have hq : Measurable (fun z : (X × X) × X => A.localPhase z.1.2 z.2) :=
      A.localPhase_measurable.comp (measurable_fst.snd.prodMk measurable_snd)
    have hm := A.interpolate_measurable_param (p := fun z : X × X => A.localPhase z.1)
      (q := fun z : X × X => A.localPhase z.2) hn hUm hp hq n
    exact hm.comp ((him.prodMk hom).prodMk measurable_id)
  refine ⟨c,hcm,fun x => (phaseProperties (inner x) (outer x)).1.1 x,?_⟩
  intro x i s
  let y := A.step i s x
  have hxy : A.Within 1 x y := A.step_within _ _ _
  change c x (i,s) = c y (i,!s)
  have hip {x y : X} (hx : x ∈ A.vicinity N S) (hy : y ∈ A.vicinity N S)
      (hxy : A.Within 1 x y) : inner x = inner y :=
    A.anchor_congr_near _ (by rfl) hS hx hy hxy
  have hop {x y : X} (hx : x ∈ T) (hy : y ∈ T) (hxy : A.Within 1 x y) :
      outer x = outer y :=
    A.anchor_congr_near _ (by dsimp [R]; omega) hT
      (A.subset_vicinity 0 T hx) (A.subset_vicinity 0 T hy) hxy
  have hInner x (hx : x ∈ U) : c x = phaseColor (A.globalPhase (inner x)) x :=
    (phaseProperties (inner x) (outer x)).2.1 x hx
  have hOuter x (hx : x ∉ A.vicinity (5*n) U) :
      c x = phaseColor (A.globalPhase (outer x)) x := by
    simpa only [prefixPhase_full] using (phaseProperties (inner x) (outer x)).2.2 x hx
  have hUsub : U ⊆ A.vicinity N S := A.vicinity_mono (by dsimp [N]; omega) Subset.rfl
  have hNearOuter {x y : X} (hx : x ∉ A.vicinity N S) (hxy : A.Within 1 x y) :
      y ∉ A.vicinity (5*n) U := by
    intro hy
    obtain ⟨z,hz,hzy⟩ := A.vicinity_vicinity_subset 1 (5*n) S hy
    exact hx ⟨z,hz,A.within_mono (by dsimp [N]; omega)
      (A.within_add hzy (A.within_symm hxy))⟩
  by_cases hs : x ∈ S ∨ y ∈ S
  · have hUx : x ∈ U := hs.elim (fun hx => A.subset_vicinity 1 S hx) fun hy =>
      ⟨y,hy,A.within_symm hxy⟩
    have hUy : y ∈ U := hs.elim (fun hx => ⟨x,hx,hxy⟩) (fun hy => A.subset_vicinity 1 S hy)
    rw [hInner x hUx,hInner y hUy, ← hip (hUsub hUx) (hUsub hUy) hxy]
    exact (A.phaseColor_valid (A.globalPhase_alternating (inner x))).2 x i s
  · have htX : x ∈ T := fun h => hs (.inl h)
    have htY : y ∈ T := fun h => hs (.inr h)
    have ho := hop htX htY hxy
    by_cases h : x ∈ A.vicinity N S ∧ y ∈ A.vicinity N S
    · have hi := hip h.1 h.2 hxy
      change A.interpolate hn U (A.globalPhase (inner x)) (A.globalPhase (outer x)) n x (i,s) =
        A.interpolate hn U (A.globalPhase (inner y)) (A.globalPhase (outer y)) n y (i,!s)
      rw [← hi, ← ho]
      exact (phaseProperties (inner x) (outer x)).1.2 x i s
    · have hxny : x ∉ A.vicinity (5*n) U ∧ y ∉ A.vicinity (5*n) U := by
        by_cases hx : x ∈ A.vicinity N S
        · have hy : y ∉ A.vicinity N S := fun hy => h ⟨hx,hy⟩
          exact ⟨hNearOuter hy (A.within_symm hxy), hNearOuter hy (A.within_refl 1 y)⟩
        · exact ⟨hNearOuter hx (A.within_refl 1 x), hNearOuter hx hxy⟩
      rw [hOuter x hxny.1, hOuter y hxny.2, ← ho]
      exact (A.phaseColor_valid (A.globalPhase_alternating (outer x))).2 x i s

private theorem signedBasis_inj :
    Injective (fun e : Port n => signedBasis e.1 e.2) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have hi : i = j := by
    by_contra hn
    have he := congrFun h i
    change signedBasis i s i = signedBasis j t i at he
    cases s <;> cases t <;> simp [signedBasis,integerBasisVector,hn] at he
  subst j
  have he := congrFun h i
  change signedBasis i s i = signedBasis i t i at he
  cases s <;> cases t
  · rfl
  · simp [signedBasis,integerBasisVector] at he
  · simp [signedBasis,integerBasisVector] at he
  · rfl

private abbrev GridDigraph := mapDigraph (fun j : Fin n => A.act (integerBasisVector j))

omit [StandardBorelSpace X] in
private theorem hasPort (e : OrderedEdge A.GridDigraph) :
    ∃ p : Port n, A.step p.1 p.2 e.val.1 = e.val.2 := by
  rcases e.property with ⟨_,i,hi⟩ | ⟨_,i,hi⟩
  · exact ⟨(i,true),hi⟩
  · refine ⟨(i,false), ?_⟩
    change A.act (-integerBasisVector i) e.val.1 = e.val.2
    rw [← hi,A.act_neg_left]

private noncomputable def edgePort (e : OrderedEdge A.GridDigraph) : Port n :=
  (A.hasPort e).choose

omit [StandardBorelSpace X] in
private theorem edgePort_spec (e : OrderedEdge A.GridDigraph) :
    A.step (A.edgePort e).1 (A.edgePort e).2 e.val.1 = e.val.2 :=
  (A.hasPort e).choose_spec

private theorem edgePort_unique (e : OrderedEdge A.GridDigraph) (p : Port n)
    (hp : A.step p.1 p.2 e.val.1 = e.val.2) : A.edgePort e = p :=
  signedBasis_inj (A.act_free_injective e.val.1 ((A.edgePort_spec e).trans hp.symm))

private theorem edgePort_measurable : Measurable A.edgePort := by
  apply measurable_to_countable'
  intro p
  have he : A.edgePort ⁻¹' {p} = {e | A.step p.1 p.2 e.val.1 = e.val.2} := by
    ext e
    change A.edgePort e = p ↔ A.step p.1 p.2 e.val.1 = e.val.2
    exact ⟨fun h => h ▸ A.edgePort_spec e, A.edgePort_unique e p⟩
  rw [he]
  have hm : Measurable (Subtype.val : OrderedEdge A.GridDigraph → X × X) := measurable_subtype_coe
  exact measurableSet_eq_fun ((A.measurable_act (signedBasis p.1 p.2)).comp hm.fst) hm.snd

theorem hasBorelEdgeColoring_of_portColoring (c : X → Port n → Port n)
    (hm : Measurable c) (hc : A.ValidPortColoring c) : HasBorelEdgeColoring A.GridDigraph (2*n) := by
  let g (e : OrderedEdge A.GridDigraph) := c e.val.1 (A.edgePort e)
  have hme : Measurable (Subtype.val : OrderedEdge A.GridDigraph → X × X) := measurable_subtype_coe
  have hgm : Measurable g :=
    (measurable_of_countable (fun f : (Port n → Port n) × Port n => f.1 f.2)).comp
      ((hm.comp hme.fst).prodMk A.edgePort_measurable)
  let toFin : Port n ≃ Fin (2*n) := Fintype.equivFinOfCardEq (by simp [Port,Nat.mul_comm])
  refine ⟨toFin ∘ g, (measurable_of_countable toFin).comp hgm, ?_, ?_⟩
  · intro e
    apply congrArg toFin
    let p := A.edgePort e
    have hp := A.edgePort_spec e
    have hswap : A.edgePort (orderedEdgeSwap A.GridDigraph e) = (p.1,!p.2) := by
      apply A.edgePort_unique
      change A.step p.1 (!p.2) e.val.2 = e.val.1
      rw [← hp,A.step_step_not]
    change c e.val.2 (A.edgePort (orderedEdgeSwap A.GridDigraph e)) = c e.val.1 p
    rw [hswap, ← hp]
    exact (hc.2 e.val.1 p.1 p.2).symm
  · intro x y z hxy hxz hyz he
    let e : OrderedEdge A.GridDigraph := ⟨(x,y),hxy⟩
    let e' : OrderedEdge A.GridDigraph := ⟨(x,z),hxz⟩
    have hh : c x (A.edgePort e) = c x (A.edgePort e') := toFin.injective he
    have hp := hc.1 x hh
    have h₁ := A.edgePort_spec e
    rw [hp] at h₁
    exact hyz (h₁.symm.trans (A.edgePort_spec e'))

end FreeBorelIntegerAction

universe u

/-- Weilacher's exact Borel edge coloring for free integer actions, with the
standard generators and rank at least two. -/
theorem weilacher_integerAction_edgeColoring {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (n : ℕ) (hn : 2 ≤ n) (A : FreeBorelIntegerAction n X) :
    HasBorelEdgeColoring (mapDigraph (fun i : Fin n => A.act (integerBasisVector i))) (2 * n) := by
  obtain ⟨c,hm,hc⟩ := A.exists_measurable_portColoring hn
  exact A.hasBorelEdgeColoring_of_portColoring c hm hc

end BorelGraphMission
