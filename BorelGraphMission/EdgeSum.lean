import BorelGraphMission.SingleMap
import BorelGraphMission.EdgeCore
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-! Measurable combination of the edge palettes of a finite family of maps. -/

namespace BorelGraphMission

universe u

variable {X : Type u} {n : ℕ}

theorem singleMapDigraph_adj (f : X → X) (x y : X) :
    (singleMapDigraph f).Adj x y ↔ x ≠ y ∧ (f x = y ∨ f y = x) := by
  constructor
  · rintro (⟨hne, _, h⟩ | ⟨hne, _, h⟩)
    · exact ⟨hne, .inl h⟩
    · exact ⟨hne.symm, .inr h⟩
  · rintro ⟨hne, h | h⟩
    · exact .inl ⟨hne, 0, h⟩
    · exact .inr ⟨hne.symm, 0, h⟩

private def supported (f : Fin n → X → X) (i : Fin n)
    (e : OrderedEdge (mapDigraph f)) : Prop :=
  f i e.val.1 = e.val.2 ∨ f i e.val.2 = e.val.1

private theorem supported_swap (f : Fin n → X → X) (i : Fin n)
    (e : OrderedEdge (mapDigraph f)) :
    supported f i (orderedEdgeSwap (mapDigraph f) e) ↔ supported f i e :=
  or_comm

private theorem edges_ne (D : Digraph X) (e : OrderedEdge D) : e.val.1 ≠ e.val.2 := by
  intro he
  have hh : D.Arc e.val.2 e.val.2 ∨ D.Arc e.val.2 e.val.2 := by
    simpa only [Digraph.Adj, he] using e.property
  exact D.loopless _ (hh.elim id id)

private theorem exists_supported (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) :
    ∃ i, supported f i e := by
  rcases e.property with ⟨_, i, h⟩ | ⟨_, i, h⟩
  · exact ⟨i, .inl h⟩
  · exact ⟨i, .inr h⟩

private noncomputable def generators (f : Fin n → X → X)
    (e : OrderedEdge (mapDigraph f)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => supported f i e)

private theorem generators_mem (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) (i : Fin n) :
    i ∈ generators f e ↔ supported f i e := by
  classical
  simp [generators]

private theorem generators_nonempty (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) :
    (generators f e).Nonempty := by
  obtain ⟨i, hi⟩ := exists_supported f e
  exact ⟨i, (generators_mem f e i).2 hi⟩

private noncomputable def label (f : Fin n → X → X)
    (e : OrderedEdge (mapDigraph f)) : Fin n :=
  (generators f e).min' (generators_nonempty f e)

private theorem label_supported (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) :
    supported f (label f e) e :=
  (generators_mem f e _).mp (Finset.min'_mem _ _)

private theorem label_min (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f))
    (i : Fin n) (hi : supported f i e) : label f e ≤ i :=
  Finset.min'_le _ _ ((generators_mem f e i).mpr hi)

private theorem label_eq_iff (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) (i : Fin n) :
    label f e = i ↔ supported f i e ∧ ∀ j < i, ¬ supported f j e := by
  constructor
  · rintro rfl
    exact ⟨label_supported f e, fun j hlt hj => (not_lt_of_ge (label_min f e j hj)) hlt⟩
  · rintro ⟨hi, hmin⟩
    exact le_antisymm (label_min f e i hi) (le_of_not_gt
      (fun hlt => hmin _ hlt (label_supported f e)))

private theorem label_swap (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) :
    label f (orderedEdgeSwap (mapDigraph f) e) = label f e := by
  apply (label_eq_iff f _ _).mpr
  refine ⟨(supported_swap f _ e).mpr (label_supported f e), ?_⟩
  exact fun j hlt hj => (not_lt_of_ge (label_min f e j ((supported_swap f j e).mp hj))) hlt

variable [MeasurableSpace X] [StandardBorelSpace X]

private theorem measurableSet_supported (f : Fin n → X → X)
    (hf : ∀ i, Measurable (f i)) (i : Fin n) :
    MeasurableSet {e : OrderedEdge (mapDigraph f) | supported f i e} := by
  have h₁ : Measurable (fun e : OrderedEdge (mapDigraph f) => e.val.1) :=
    measurable_fst.comp measurable_subtype_coe
  have h₂ : Measurable (fun e : OrderedEdge (mapDigraph f) => e.val.2) :=
    measurable_snd.comp measurable_subtype_coe
  exact (measurableSet_eq_fun ((hf i).comp h₁) h₂).union
    (measurableSet_eq_fun ((hf i).comp h₂) h₁)

private theorem measurableSet_label_fiber (f : Fin n → X → X)
    (hf : ∀ i, Measurable (f i)) (i : Fin n) :
    MeasurableSet {e : OrderedEdge (mapDigraph f) | label f e = i} := by
  classical
  have hfiber :
      {e : OrderedEdge (mapDigraph f) | label f e = i} =
        {e | supported f i e} ∩
          ⋂ j : Fin n, if j < i then {e | supported f j e}ᶜ else Set.univ := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, label_eq_iff]
    rw [and_congr_right_iff]
    intro _
    constructor
    · intro h j
      by_cases hlt : j < i
      · simpa only [hlt, if_true, Set.mem_compl_iff, Set.mem_setOf_eq] using h j hlt
      · simp [hlt]
    · intro h j hlt
      simpa only [hlt, if_true, Set.mem_compl_iff, Set.mem_setOf_eq] using h j
  rw [hfiber]
  refine (measurableSet_supported f hf i).inter (MeasurableSet.iInter ?_)
  intro j
  split_ifs
  · exact (measurableSet_supported f hf j).compl
  · exact MeasurableSet.univ

private def toSingleEdge (f : Fin n → X → X) (i : Fin n)
    (e : OrderedEdge (mapDigraph f)) (he : supported f i e) :
    OrderedEdge (singleMapDigraph (f i)) :=
  ⟨e.val, (singleMapDigraph_adj _ _ _).mpr ⟨edges_ne _ e, he⟩⟩

/-- Choose the least generator of each unordered edge and use its own palette. -/
theorem edge_coloring_of_single_colorings (f : Fin n → X → X) (hf : ∀ i, Measurable (f i))
    (p : Fin n → ℕ) (hcolor : ∀ i, HasBorelEdgeColoring (singleMapDigraph (f i)) (p i)) :
    HasBorelEdgeColoring (mapDigraph f) (∑ i, p i) := by
  classical
  choose c hcM hcSym hcProper using hcolor
  let L : OrderedEdge (mapDigraph f) → Σ i : Fin n, Fin (p i) :=
    fun e => ⟨label f e, c (label f e) (toSingleEdge f (label f e) e (label_supported f e))⟩
  have L_on (e : OrderedEdge (mapDigraph f)) (i : Fin n) (h : label f e = i) :
      L e = ⟨i, c i (toSingleEdge f i e (h ▸ label_supported f e))⟩ := by
    subst i
    rfl
  let col : (Σ i : Fin n, Fin (p i)) ≃ Fin (∑ i, p i) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp)
  refine ⟨col ∘ L, ?_, ?_, ?_⟩
  · apply measurable_to_countable'
    intro a
    let i := (col.symm a).1
    let b : Fin (p i) := (col.symm a).2
    let S := {e : OrderedEdge (mapDigraph f) | label f e = i}
    let E : S → OrderedEdge (singleMapDigraph (f i)) :=
      fun e => toSingleEdge f i e.val (e.property ▸ label_supported f e.val)
    have hE : Measurable E := by
      change Measurable fun e : S =>
        (⟨e.val.val, (E e).property⟩ : {p : X × X // (singleMapDigraph (f i)).Adj p.1 p.2})
      exact (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    have hS : MeasurableSet S := measurableSet_label_fiber f hf i
    have hpre : ((col ∘ L) ⁻¹' {a}) = Subtype.val '' ((c i ∘ E) ⁻¹' {b}) := by
      ext e
      constructor
      · intro he
        change col (L e) = a at he
        have hL : L e = col.symm a := by rw [← he, Equiv.symm_apply_apply]
        have hl : label f e = i := congrArg Sigma.fst hL
        refine ⟨⟨e, hl⟩, ?_, rfl⟩
        change c i (toSingleEdge f i e _) = (col.symm a).2
        have htarget : col.symm a = (⟨i, b⟩ : Σ i : Fin n, Fin (p i)) := rfl
        exact eq_of_heq ((Sigma.mk.inj_iff.mp ((L_on e i hl).symm.trans
          (hL.trans htarget))).2)
      · rintro ⟨⟨e, he⟩, h, rfl⟩
        change col (L e) = a
        apply col.symm.injective
        rw [Equiv.symm_apply_apply]
        change label f e = i at he
        change c i (toSingleEdge f i e _) = (col.symm a).2 at h
        rw [L_on e i he, h]
    rw [hpre]
    exact (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr
      ((hcM i).comp hE (measurableSet_singleton b))
  · intro e
    apply congrArg col
    change L (orderedEdgeSwap (mapDigraph f) e) = L e
    have hp := L_on (orderedEdgeSwap (mapDigraph f) e) (label f e) (label_swap f e)
    exact hp.trans (congrArg (Sigma.mk (label f e)) (hcSym _ (toSingleEdge f _ e _)))
  · intro x y z hxy hxz hne he
    have hL := col.injective he
    let e : OrderedEdge (mapDigraph f) := ⟨(x,y), hxy⟩
    let e' : OrderedEdge (mapDigraph f) := ⟨(x,z), hxz⟩
    change L e = L e' at hL
    have hidx : label f e = label f e' := congrArg Sigma.fst hL
    let i := label f e
    have h₁ : supported f i e := label_supported f e
    have h₂ : supported f i e' := by
      change supported f (label f e) e'
      rw [hidx]
      exact label_supported f e'
    have heq : (Sigma.mk i (c i (toSingleEdge f i e h₁)) : Σ i : Fin n, Fin (p i)) =
        Sigma.mk i (c i (toSingleEdge f i e' h₂)) :=
      (L_on e i rfl).symm.trans (hL.trans (L_on e' i hidx.symm))
    exact hcProper i x y z (toSingleEdge f i e h₁).property
      (toSingleEdge f i e' h₂).property hne (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)

end BorelGraphMission
