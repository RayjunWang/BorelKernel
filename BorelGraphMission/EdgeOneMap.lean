import BorelGraphMission.EdgePropagation
import BorelGraphMission.EdgeRegularity

/-! Borel edge coloring of the graph of one finitely-to-one map. -/

namespace BorelGraphMission

open Function Set EdgeBoundary
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

private theorem edgeColoring_of_sourceColor (f : X → X) (hf : Measurable f)
    {q : ℕ} (c : X → Fin q) (hc : Measurable c)
    (hcycle : ∀ x y, f x = y → f y = x → c x = c y)
    (hsiblings : ∀ x y z, f y = x → f z = x →
      y ≠ x → z ≠ x → y ≠ z → c y ≠ c z)
    (hturn : ∀ x y, f y = x → y ≠ x → f x ≠ x → y ≠ f x → c y ≠ c x) :
    HasBorelEdgeColoring (singleMapDigraph f) q := by
  let D := singleMapDigraph f
  let g (e : OrderedEdge D) := if f e.val.1 = e.val.2 then c e.val.1 else c e.val.2
  have hv : Measurable (Subtype.val : OrderedEdge D → X × X) := measurable_subtype_coe
  have hg : Measurable g := Measurable.ite (measurableSet_eq_fun (hf.comp hv.fst) hv.snd)
    (hc.comp hv.fst) (hc.comp hv.snd)
  have hout {x y : X} (hxy : D.Adj x y) (h : f x = y) : g ⟨(x,y),hxy⟩ = c x := if_pos h
  have hin {x y : X} (hxy : D.Adj x y) (h : f y = x) : g ⟨(x,y),hxy⟩ = c y := by
    by_cases h' : f x = y
    · exact (hout hxy h').trans (hcycle x y h' h)
    · exact if_neg h'
  refine ⟨g,hg,?_,?_⟩
  · intro e
    obtain ⟨⟨x,y⟩,he⟩ := e
    rcases ((singleMapDigraph_adj f x y).mp he).2 with h | h
    · exact (hin he.symm h).trans (hout he h).symm
    · exact (hout he.symm h).trans (hin he h).symm
  · intro x y z hxy hxz hneq
    obtain ⟨hyn, hy | hy⟩ := (singleMapDigraph_adj f x y).mp hxy
    · obtain ⟨hzn, hz | hz⟩ := (singleMapDigraph_adj f x z).mp hxz
      · exact (hneq (hy.symm.trans hz)).elim
      · rw [hout hxy hy, hin hxz hz]
        exact (hturn x z hz hzn.symm (hy.trans_ne hyn.symm) (hy.symm ▸ hneq.symm)).symm
    · obtain ⟨hzn, hz | hz⟩ := (singleMapDigraph_adj f x z).mp hxz
      · rw [hin hxy hy, hout hxz hz]
        exact hturn x y hy hyn.symm (hz.trans_ne hzn.symm) (hz.symm ▸ hneq)
      · rw [hin hxy hy, hin hxz hz]
        exact hsiblings x y z hy hz hyn.symm hzn.symm hneq

theorem borel_edge_color_one_of_kst
    (hKST : ∀ {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
      (D : Digraph Y), D.IsBorel → (d : ℕ) →
        (∀ x : Y, ({y : Y | D.Adj x y} : Set Y).encard ≤ d) → D.HasColoring (d + 1))
    (f : X → X) (hf : Measurable f) (k : ℕ) (hk : 2 ≤ k) (hbound : FiberBound f k) :
    HasBorelEdgeColoring (singleMapDigraph f) (k + 1) := by
  let b (x : X) : Fin k := ⟨childRank f x, childRank_lt f hbound x⟩
  have hb : Measurable b := by
    apply measurable_to_countable'
    intro a
    have he : b ⁻¹' {a} = (childRank f) ⁻¹' {a.val} := by
      ext x
      change b x = a ↔ childRank f x = a.val
      exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    rw [he]
    exact childRank_measurable f hf hbound (measurableSet_singleton _)
  have hbi (v : X) : InjOn (fun x => (b x).val) {x | f x = v} :=
    childRank_injOn f hbound v
  let S := edgeOrbitCore f (fun x => (b x).val)
  have hS : MapsTo f S S := edgeOrbitCore_map f _
  have hSm : MeasurableSet S := edgeOrbitCore_measurable f hf _
    ((measurable_of_countable Fin.val).comp hb)
  letI : StandardBorelSpace S := hSm.standardBorel
  let d := coreMap hS
  have hdi : Injective d := fun x y he =>
    Subtype.ext (edgeOrbitCore_injOn f _ hbi x.property y.property (congrArg Subtype.val he))
  have hdm := coreMap_measurable hS hf
  have hcolor : HasBorelEdgeColoring (singleMapDigraph d) (k+1) :=
    (edge_coloring_three_of_degreeTwo hKST (singleMapDigraph d)
    (singleMapDigraph_borel d hdm) (singleMapDigraph_degree_le_two d hdi)).mono (by omega)
  obtain ⟨c,hcm,hcs,hcp⟩ := hcolor
  let A := extendOrbitColors f hf b hb hbound hS c hcm
  let C := A.color
  have hout {v w : S} (h : f v.val = w.val) (hne : v ≠ w) :
      C v.val = c ⟨(v,w), (singleMapDigraph_adj d _ _).mpr ⟨hne,.inl (Subtype.ext h)⟩⟩ :=
    (A.atCore v).trans (coreOutgoingColor_eq hS c v w h hne)
  have hin {v w : S} (h : f w.val = v.val) (hne : v ≠ w) :
      C w.val = c ⟨(v,w), (singleMapDigraph_adj d _ _).mpr ⟨hne,.inr (Subtype.ext h)⟩⟩ := by
    exact (hout h hne.symm).trans (hcs _).symm
  have hentry {x : X} (hx : x ∉ S) (hx' : f x ∈ S) :
      C x = entryColor hS c ⟨x,hx,hx'⟩ := A.atEntry ⟨x,hx,hx'⟩
  have havoids {x : X} (hx : x ∉ S) {v : S} (h : f x = v.val) :
      ¬ coreUses hS c v (C x) := by
    let e : Entry f S := ⟨x, hx, h.symm ▸ v.property⟩
    have hv : entryParent e = v := Subtype.ext h
    change ¬ coreUses hS c v (A.color e.val)
    rw [A.atEntry e, ← hv]
    exact entryColor_avoids hS hbound c e
  refine edgeColoring_of_sourceColor f hf C A.measurable ?_ ?_ ?_
  · intro x y hxy hyx
    by_cases hne : x = y
    · rw [hne]
    · have hx : x ∈ S := by
        apply Or.inl
        refine ⟨2, by decide, ?_⟩
        change f^[2] x = x
        rw [Function.iterate_succ_apply', Function.iterate_one, hxy, hyx]
      let v : S := ⟨x,hx⟩
      let w : S := ⟨y,hxy ▸ hS hx⟩
      have hvw : v ≠ w := fun h => hne (congrArg Subtype.val h)
      exact (hout hxy hvw).trans (hin hyx hvw).symm
  · intro x y z hy hz hyn hzn hyz
    by_cases hx : x ∈ S
    · let v : S := ⟨x,hx⟩
      by_cases hys : y ∈ S <;> by_cases hzs : z ∈ S
      · exact (hyz (edgeOrbitCore_injOn f _ hbi hys hzs (hy.trans hz.symm))).elim
      · let w : S := ⟨y,hys⟩
        have hvw : v ≠ w := fun h => hyn (congrArg Subtype.val h.symm)
        intro he
        exact havoids hzs (v := v) hz ⟨w, (singleMapDigraph_adj d _ _).mpr
          ⟨hvw,.inr (Subtype.ext hy)⟩, (hin hy hvw).symm.trans he⟩
      · let w : S := ⟨z,hzs⟩
        have hvw : v ≠ w := fun h => hzn (congrArg Subtype.val h.symm)
        intro he
        exact havoids hys (v := v) hy ⟨w, (singleMapDigraph_adj d _ _).mpr
          ⟨hvw,.inr (Subtype.ext hz)⟩, (hin hz hvw).symm.trans he.symm⟩
      · intro he
        rw [hentry hys (hy.symm ▸ hx), hentry hzs (hz.symm ▸ hx)] at he
        exact hyz (congrArg Subtype.val (entryColor_inj hS hbound c _ _ (hy.trans hz.symm) he))
    · change A.color y ≠ A.color z
      rw [A.propagate y (hy.symm ▸ hx), A.propagate z (hz.symm ▸ hx), hy, hz]
      intro he
      exact hyz (hbi x hy hz (congrArg Fin.val (Fin.succAbove_right_injective he)))
  · intro x y hy hyn hfx hyfx
    by_cases hx : x ∈ S
    · let v : S := ⟨x,hx⟩
      let w : S := ⟨f x,hS hx⟩
      have hvw : v ≠ w := fun h => hfx (congrArg Subtype.val h.symm)
      by_cases hys : y ∈ S
      · let z : S := ⟨y,hys⟩
        have hvz : v ≠ z := fun h => hyn (congrArg Subtype.val h.symm)
        have hzw : z ≠ w := fun h => hyfx (congrArg Subtype.val h)
        rw [hin hy hvz, hout rfl hvw]
        exact hcp v z w _ _ hzw
      · intro he
        exact havoids hys (v := v) hy ⟨w, (singleMapDigraph_adj d _ _).mpr
          ⟨hvw,.inl rfl⟩, (hout rfl hvw).symm.trans he.symm⟩
    · change A.color y ≠ A.color x
      rw [A.propagate y (hy.symm ▸ hx), hy]
      exact Fin.succAbove_ne _ _

end BorelGraphMission
