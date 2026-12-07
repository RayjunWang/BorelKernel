import BorelGraphMission.EdgeSum
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! Color the edges of a graph of degree at most two by coloring its line graph. -/

namespace BorelGraphMission

open Function Set MeasureTheory

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

omit [StandardBorelSpace X] in
theorem Digraph.adj_measurableSet (D : Digraph X) (hD : D.IsBorel) :
    MeasurableSet {p : X × X | D.Adj p.1 p.2} :=
  hD.union (measurable_swap hD)

theorem singleMapDigraph_borel (f : X → X) (hf : Measurable f) :
    (singleMapDigraph f).IsBorel := by
  have h : {p : X × X | (singleMapDigraph f).Arc p.1 p.2} =
      {p : X × X | p.1 ≠ p.2} ∩ {p : X × X | f p.1 = p.2} := by
    ext p
    exact ⟨fun ⟨hne, _, heq⟩ => ⟨hne, heq⟩, fun ⟨hne, heq⟩ => ⟨hne, 0, heq⟩⟩
  rw [Digraph.IsBorel, h]
  exact (measurableSet_eq_fun measurable_fst measurable_snd).compl.inter
    (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)

private def increasingEdges (D : Digraph X) : Set (X × X) :=
  {p | D.Adj p.1 p.2 ∧ embeddingReal X p.1 < embeddingReal X p.2}

private theorem increasingEdges_measurable (D : Digraph X) (hD : D.IsBorel) :
    MeasurableSet (increasingEdges D) :=
  (D.adj_measurableSet hD).inter
    (measurableSet_lt ((measurable_embeddingReal X).comp measurable_fst)
      ((measurable_embeddingReal X).comp measurable_snd))

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem orderedEndpoints_ne (D : Digraph X) (e : OrderedEdge D) :
    e.val.1 ≠ e.val.2 := by
  intro h
  have he : D.Adj e.val.2 e.val.2 := h ▸ e.property
  rcases he with h | h <;> exact D.loopless _ h

private noncomputable def increasingEdge (D : Digraph X)
    (e : OrderedEdge D) : increasingEdges D :=
  if h : embeddingReal X e.val.1 < embeddingReal X e.val.2 then
    ⟨e.val, e.property, h⟩
  else
    ⟨e.val.swap, e.property.symm,
      lt_of_le_of_ne (le_of_not_gt h) (fun he =>
        orderedEndpoints_ne D e ((measurableEmbedding_embeddingReal X).injective he.symm))⟩

private theorem increasingEdge_measurable (D : Digraph X) :
    Measurable (increasingEdge D) := by
  apply Measurable.subtype_mk
  have he : (fun e : OrderedEdge D => (increasingEdge D e).val) =
      (fun e : OrderedEdge D =>
        if embeddingReal X e.val.1 < embeddingReal X e.val.2 then e.val else e.val.swap) := by
    funext e
    unfold increasingEdge
    split <;> simp_all
  change Measurable (fun e : OrderedEdge D => (increasingEdge D e).val)
  rw [he]
  apply Measurable.ite
  · have hm : Measurable (Subtype.val : OrderedEdge D → X × X) := measurable_subtype_coe
    exact measurableSet_lt ((measurable_embeddingReal X).comp hm.fst)
      ((measurable_embeddingReal X).comp hm.snd)
  · exact measurable_subtype_coe
  · exact measurable_swap.comp measurable_subtype_coe

private theorem increasingEdge_swap (D : Digraph X) (e : OrderedEdge D) :
    increasingEdge D (orderedEdgeSwap D e) = increasingEdge D e := by
  unfold increasingEdge
  by_cases h : embeddingReal X e.val.1 < embeddingReal X e.val.2
  · erw [dif_neg (not_lt_of_gt h), dif_pos h]
    exact Subtype.ext rfl
  · have hr : embeddingReal X e.val.2 < embeddingReal X e.val.1 :=
      lt_of_le_of_ne (le_of_not_gt h) (fun he =>
        orderedEndpoints_ne D e ((measurableEmbedding_embeddingReal X).injective he.symm))
    erw [dif_pos hr, dif_neg h]
    exact Subtype.ext rfl

private def incident (D : Digraph X) (x : X) (e : increasingEdges D) : Prop :=
  e.val.1 = x ∨ e.val.2 = x

private theorem incident_increasingEdge (D : Digraph X) (e : OrderedEdge D) (x : X) :
    incident D x (increasingEdge D e) ↔ e.val.1 = x ∨ e.val.2 = x := by
  unfold increasingEdge
  split_ifs
  · rfl
  · exact or_comm

private def lineDigraph (D : Digraph X) : Digraph (increasingEdges D) where
  Arc e e' := e ≠ e' ∧ (incident D e.val.1 e' ∨ incident D e.val.2 e')
  loopless _ h := h.1 rfl

private theorem lineDigraph_borel (D : Digraph X) : (lineDigraph D).IsBorel := by
  have hp : Measurable (Subtype.val : increasingEdges D → X × X) := measurable_subtype_coe
  have hl := hp.comp (measurable_fst : Measurable (Prod.fst : increasingEdges D × increasingEdges D → _))
  have hr := hp.comp (measurable_snd : Measurable (Prod.snd : increasingEdges D × increasingEdges D → _))
  change MeasurableSet {p : increasingEdges D × increasingEdges D | p.1 ≠ p.2 ∧
    ((p.2.val.1 = p.1.val.1 ∨ p.2.val.2 = p.1.val.1) ∨
      (p.2.val.1 = p.1.val.2 ∨ p.2.val.2 = p.1.val.2))}
  have hneq : MeasurableSet {p : increasingEdges D × increasingEdges D | p.1 ≠ p.2} := by
    have h : {p : increasingEdges D × increasingEdges D | p.1 ≠ p.2} =
      {p : increasingEdges D × increasingEdges D | p.1.val ≠ p.2.val} := by
      ext p
      exact not_congr ⟨congrArg Subtype.val, Subtype.ext⟩
    rw [h]
    exact (measurableSet_eq_fun hl hr).compl
  exact hneq.inter
    (((measurableSet_eq_fun hr.fst hl.fst).union (measurableSet_eq_fun hr.snd hl.fst)).union
      ((measurableSet_eq_fun hr.fst hl.snd).union (measurableSet_eq_fun hr.snd hl.snd)))

private theorem sameIncreasingEdge (D : Digraph X) (e e' : increasingEdges D)
    (h : e.val = e'.val ∨ e.val = e'.val.swap) : e = e' := by
  rcases h with h | h
  · exact Subtype.ext h
  · have hl := e.property.2
    rw [h] at hl
    exact (not_lt_of_gt e'.property.2 hl).elim

private noncomputable def otherEndpoint (D : Digraph X) (x : X) (e : increasingEdges D) : X := by
  classical
  exact if e.val.1 = x then e.val.2 else e.val.1

private theorem otherEndpoint_adj (D : Digraph X) (x : X) (e : increasingEdges D)
    (he : incident D x e) : D.Adj x (otherEndpoint D x e) := by
  unfold otherEndpoint
  split_ifs with hx
  · exact hx ▸ e.property.1
  · exact (he.resolve_left hx) ▸ e.property.1.symm

private theorem otherEndpoint_eq (D : Digraph X) (x : X) (e : increasingEdges D)
    (he : incident D x e) :
    e.val = (x, otherEndpoint D x e) ∨ e.val = (otherEndpoint D x e, x) := by
  unfold otherEndpoint
  split_ifs with hx
  · exact .inl (Prod.ext hx rfl)
  · exact .inr (Prod.ext rfl (he.resolve_left hx))

private theorem otherEndpoint_of_pair (D : Digraph X) (x y : X) (hxy : D.Adj x y) :
    otherEndpoint D x (increasingEdge D ⟨(x,y),hxy⟩) = y := by
  by_cases h : embeddingReal X x < embeddingReal X y
  · unfold increasingEdge
    erw [dif_pos h]
    simp [otherEndpoint]
  · unfold increasingEdge
    erw [dif_neg h]
    have hne := (orderedEndpoints_ne D ⟨(x,y),hxy⟩).symm
    simp [otherEndpoint, hne]

private theorem otherEndpoint_inj (D : Digraph X) (x : X) :
    InjOn (otherEndpoint D x) {e | incident D x e} := by
  intro a ha b hb he
  apply sameIncreasingEdge
  have h₁ := otherEndpoint_eq D x a ha
  have h₂ := otherEndpoint_eq D x b hb
  rw [he] at h₁
  rcases h₁ with ha' | ha' <;> rcases h₂ with hb' | hb'
  · exact .inl (ha'.trans hb'.symm)
  · exact .inr (ha'.trans (congrArg Prod.swap hb').symm)
  · exact .inr (ha'.trans (congrArg Prod.swap hb').symm)
  · exact .inl (ha'.trans hb'.symm)

private theorem lineDigraph_degree_two (D : Digraph X)
    (hDegree : ∀ x : X, ({y : X | D.Adj x y} : Set X).encard ≤ 2)
    (e : increasingEdges D) :
    ({e' | (lineDigraph D).Adj e e'} : Set (increasingEdges D)).encard ≤ 2 := by
  let halves (x : X) : Set (increasingEdges D) := {e' | incident D x e' ∧ e ≠ e'}
  have hcard (x : X) (hx : incident D x e) : (halves x).encard ≤ 1 := by
    let S : Set X := {y | D.Adj x y}
    let a := otherEndpoint D x e
    have ha : a ∈ S := otherEndpoint_adj D x e hx
    have hMap : Set.MapsTo (otherEndpoint D x) (halves x) (S \ {a}) := by
      intro e' he
      have hneq : otherEndpoint D x e' ≠ a :=
        fun h => he.2 ((otherEndpoint_inj D x he.1 hx h).symm)
      exact ⟨otherEndpoint_adj D x e' he.1, hneq⟩
    calc
      (halves x).encard ≤ (S \ {a}).encard :=
        Set.encard_le_encard_of_injOn hMap ((otherEndpoint_inj D x).mono fun _ h => h.1)
      _ = S.encard - 1 := Set.encard_diff_singleton_of_mem ha
      _ ≤ 1 := by
        have hs : S.encard - 1 ≤ 2 - 1 := tsub_le_tsub_right (hDegree x) 1
        simpa using hs
  have hSub : {e' | (lineDigraph D).Adj e e'} ⊆ halves e.val.1 ∪ halves e.val.2 := by
    intro e' he
    rcases he with ⟨hn, hl | hr⟩ | ⟨hn, hl | hr⟩
    · exact .inl ⟨hl, hn⟩
    · exact .inr ⟨hr, hn⟩
    · rcases hl with h | h
      · exact .inl ⟨.inl h.symm, hn.symm⟩
      · exact .inr ⟨.inl h.symm, hn.symm⟩
    · rcases hr with h | h
      · exact .inl ⟨.inr h.symm, hn.symm⟩
      · exact .inr ⟨.inr h.symm, hn.symm⟩
  calc
    _ ≤ (halves e.val.1 ∪ halves e.val.2).encard := Set.encard_le_encard hSub
    _ ≤ (halves e.val.1).encard + (halves e.val.2).encard := Set.encard_union_le _ _
    _ ≤ 1 + 1 := add_le_add (hcard _ (.inl rfl)) (hcard _ (.inr rfl))
    _ = 2 := by decide

theorem edge_coloring_three_of_degreeTwo
    (hKST : ∀ {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
      (D : Digraph Y), D.IsBorel → (d : ℕ) →
        (∀ x : Y, ({y : Y | D.Adj x y} : Set Y).encard ≤ d) → D.HasColoring (d + 1))
    (D : Digraph X) (hD : D.IsBorel)
    (hDegree : ∀ x : X, ({y : X | D.Adj x y} : Set X).encard ≤ 2) :
    HasBorelEdgeColoring D 3 := by
  letI : StandardBorelSpace (increasingEdges D) := (increasingEdges_measurable D hD).standardBorel
  obtain ⟨c, hm, hc⟩ := hKST (lineDigraph D) (lineDigraph_borel D) 2 (lineDigraph_degree_two D hDegree)
  have hcm : Measurable c := measurable_to_countable' hm
  refine ⟨c ∘ increasingEdge D, hcm.comp (increasingEdge_measurable D), ?_, ?_⟩
  · intro e
    change c (increasingEdge D (orderedEdgeSwap D e)) = c (increasingEdge D e)
    rw [increasingEdge_swap]
  · intro x y z hxy hxz hne
    let e := increasingEdge D ⟨(x,y), hxy⟩
    let e' := increasingEdge D ⟨(x,z), hxz⟩
    change c e ≠ c e'
    apply hc e e'
    have hx : incident D x e := (incident_increasingEdge D _ _).mpr (.inl rfl)
    have hx' : incident D x e' := (incident_increasingEdge D _ _).mpr (.inl rfl)
    have hy : otherEndpoint D x e = y := otherEndpoint_of_pair D x y hxy
    have hz : otherEndpoint D x e' = z := otherEndpoint_of_pair D x z hxz
    refine ⟨fun h => hne (hy.symm.trans ((congrArg (otherEndpoint D x) h).trans hz)), ?_⟩
    rcases hx with h | h
    · exact .inl (h.symm ▸ hx')
    · exact .inr (h.symm ▸ hx')

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem singleMapDigraph_degree_le_two (f : X → X) (hf : Injective f) (x : X) :
    ({y | (singleMapDigraph f).Adj x y} : Set X).encard ≤ 2 := by
  have hb : ({y | f y = x} : Set X).encard ≤ 1 :=
    Set.encard_le_one_iff.mpr (fun _ _ hy hz => hf (hy.trans hz.symm))
  have hSub : {y | (singleMapDigraph f).Adj x y} ⊆ {f x} ∪ {y | f y = x} := by
    intro y hy
    rcases ((singleMapDigraph_adj f x y).mp hy).2 with h | h
    · exact .inl h.symm
    · exact .inr h
  calc
    _ ≤ ({f x} ∪ {y | f y = x} : Set X).encard := Set.encard_le_encard hSub
    _ ≤ ({f x} : Set X).encard + ({y | f y = x} : Set X).encard := Set.encard_union_le _ _
    _ ≤ 1 + 1 := add_le_add (by simp) hb
    _ = 2 := by decide

end BorelGraphMission
