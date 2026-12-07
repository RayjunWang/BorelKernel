import BorelGraphMission.EdgeChildRanks
import BorelGraphMission.EdgeLineGraph
import Mathlib.Data.Finset.Sort

/-! Extend a proper coloring across the edges entering a forward-invariant set. -/

namespace BorelGraphMission

open Function Set MeasureTheory
open scoped Classical

universe u

namespace EdgeBoundary

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
variable {k : ℕ} {f : X → X} {S : Set X}

def coreMap (hS : MapsTo f S S) (x : S) : S := ⟨f x.val, hS x.property⟩

omit [StandardBorelSpace X] in
theorem coreMap_measurable (hS : MapsTo f S S) (hf : Measurable f) :
    Measurable (coreMap hS) :=
  (hf.comp measurable_subtype_coe).subtype_mk

def Entry (f : X → X) (S : Set X) : Set X := {x | x ∉ S ∧ f x ∈ S}

omit [StandardBorelSpace X] in
theorem entry_measurable (hf : Measurable f) (hS : MeasurableSet S) :
    MeasurableSet (Entry f S) := hS.compl.inter (hf hS)

def entryParent (x : Entry f S) : S := ⟨f x.val, x.property.2⟩

omit [StandardBorelSpace X] in
theorem entryParent_measurable (hf : Measurable f) :
    Measurable (entryParent : Entry f S → S) :=
  (hf.comp measurable_subtype_coe).subtype_mk

abbrev CoreEdge (hS : MapsTo f S S) := OrderedEdge (singleMapDigraph (coreMap hS))

def CoreNeighbors (hS : MapsTo f S S) (v : S) : Set S :=
  {w | (singleMapDigraph (coreMap hS)).Adj v w}

def coreUses (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1)) (v : S) (a : Fin (k+1)) : Prop :=
  ∃ w : S, ∃ h : w ∈ CoreNeighbors hS v, c ⟨(v,w),h⟩ = a

theorem coreUses_measurable (hS : MapsTo f S S) (hSm : MeasurableSet S)
    (hf : Measurable f) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (hc : Measurable c) (a : Fin (k+1)) :
    MeasurableSet {v | coreUses hS c v a} := by
  letI : StandardBorelSpace S := hSm.standardBorel
  let D := singleMapDigraph (coreMap hS)
  let T : Set (S × S) := {p | D.Adj p.1 p.2}
  have hTm : MeasurableSet T :=
    D.adj_measurableSet (singleMapDigraph_borel _ (coreMap_measurable hS hf))
  let P (v w : S) := ∃ h : w ∈ CoreNeighbors hS v, c ⟨(v,w),h⟩ = a
  apply measurableSet_exists_rel P
  · have he : {p : S × S | P p.1 p.2} =
        Subtype.val '' {e : T | c e = a} := by
      ext p
      exact ⟨fun ⟨h, hc⟩ => ⟨⟨p,h⟩, hc, rfl⟩,
        fun ⟨⟨q,hq⟩, hcol, he⟩ => by
          change q = p at he
          subst q
          exact ⟨hq, hcol⟩⟩
    rw [he]
    exact (MeasurableEmbedding.subtype_coe hTm).measurableSet_image.mpr
      (hc (measurableSet_singleton a))
  · intro v
    have hn : (CoreNeighbors hS v).Finite := by
      have h : CoreNeighbors hS v ⊆ {coreMap hS v} ∪
          Subtype.val ⁻¹' ({w | f w = v.val} : Set X) := by
        intro w hw
        rcases ((singleMapDigraph_adj (coreMap hS) v w).mp hw).2 with he | he
        · exact .inl he.symm
        · exact .inr (congrArg Subtype.val he)
      exact ((Set.finite_singleton _).union
        ((Set.finite_of_encard_le_coe (hbound v.val)).preimage Subtype.val_injective.injOn)).subset h
    exact hn.countable.mono fun _ hw => hw.choose

def External (f : X → X) (S : Set X) (v : X) : Set X := {x | x ∉ S ∧ f x = v}

noncomputable def externalEarlier (f : X → X) (S : Set X) (x : X) : Set X :=
  External f S (f x) ∩ {y | embeddingReal X y < embeddingReal X x}

noncomputable def externalRank (f : X → X) (S : Set X) (x : X) : ℕ :=
  (externalEarlier f S x).ncard

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem external_finite (hbound : FiberBound f k) (v : X) : (External f S v).Finite :=
  (Set.finite_of_encard_le_coe (hbound v)).subset fun _ h => h.2

theorem externalRank_lt (hbound : FiberBound f k) {x : X} (hx : x ∉ S) :
    externalRank f S x < (External f S (f x)).ncard := by
  have hh : externalEarlier f S x ⊂ External f S (f x) :=
    (Set.ssubset_iff_of_subset Set.inter_subset_left).mpr
      ⟨x, ⟨hx, rfl⟩, fun h => lt_irrefl (embeddingReal X x) h.2⟩
  exact Set.ncard_lt_ncard hh (external_finite hbound _)

theorem externalRank_injOn (hbound : FiberBound f k) (v : X) :
    InjOn (externalRank f S) (External f S v) := by
  have hlt (x y : X) (hx : x ∉ S) (hxy : f x = f y) (he : embeddingReal X x < embeddingReal X y) :
      externalRank f S x < externalRank f S y := by
    have hmono : externalEarlier f S x ⊆ externalEarlier f S y := by
      intro z hz
      exact ⟨⟨hz.1.1, hz.1.2.trans hxy⟩, hz.2.trans he⟩
    have hsub : externalEarlier f S x ⊂ externalEarlier f S y :=
      (Set.ssubset_iff_of_subset hmono).mpr
        ⟨x, ⟨⟨hx, hxy⟩, he⟩, fun hz => lt_irrefl (embeddingReal X x) hz.2⟩
    exact Set.ncard_lt_ncard hsub
      ((external_finite hbound (S := S) (f y)).subset Set.inter_subset_left)
  intro x hx y hy h
  have hxy : f x = f y := Eq.trans hx.2 hy.2.symm
  rcases lt_trichotomy (embeddingReal X x) (embeddingReal X y) with hltxy | heq | hltyx
  · exact ((hlt x y hx.1 hxy hltxy).ne h).elim
  · exact (measurableEmbedding_embeddingReal X).injective heq
  · exact ((hlt y x hy.1 hxy.symm hltyx).ne h.symm).elim

theorem externalRank_measurable (hf : Measurable f) (hSm : MeasurableSet S)
    (hbound : FiberBound f k) : Measurable (externalRank f S) := by
  apply measurable_sectionNcard
  · exact ((measurable_snd hSm.compl).inter
      (measurableSet_eq_fun (hf.comp measurable_snd) (hf.comp measurable_fst))).inter
        (measurableSet_lt ((measurable_embeddingReal X).comp measurable_snd)
          ((measurable_embeddingReal X).comp measurable_fst))
  · intro x
    exact (external_finite hbound (S := S) (f x)).subset Set.inter_subset_left

noncomputable def usedMask (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1))
    (v : S) (a : Fin (k+1)) : Bool :=
  decide (coreUses hS c v a)

theorem usedMask_measurable (hS : MapsTo f S S) (hSm : MeasurableSet S)
    (hf : Measurable f) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (hc : Measurable c) : Measurable (usedMask hS c) := by
  apply measurable_pi_iff.mpr
  intro a
  have hm := coreUses_measurable hS hSm hf hbound c hc a
  apply measurable_to_bool
  simpa [Set.preimage, usedMask] using hm

def availableColors {q : ℕ} (m : Fin q → Bool) : Finset (Fin q) :=
  Finset.univ.filter (fun a => m a = false)

private noncomputable def chooseColor (m : Fin (k+1) → Bool) (r : ℕ) : Fin (k+1) :=
  if h : r < (availableColors m).card then
    (Finset.orderIsoOfFin (availableColors m) rfl ⟨r,h⟩).val
  else 0

private theorem chooseColor_available {m : Fin (k+1) → Bool} {r : ℕ}
    (hr : r < (availableColors m).card) :
    m (chooseColor m r) = false := by
  unfold chooseColor
  rw [dif_pos hr]
  exact (Finset.mem_filter.mp
    (Finset.orderIsoOfFin (availableColors m) rfl ⟨r,hr⟩).property).2

private theorem chooseColor_injective {m : Fin (k+1) → Bool} {r s : ℕ}
    (hr : r < (availableColors m).card) (hs : s < (availableColors m).card)
    (h : chooseColor m r = chooseColor m s) : r = s := by
  unfold chooseColor at h
  rw [dif_pos hr, dif_pos hs] at h
  exact congrArg Fin.val ((Finset.orderIsoOfFin (availableColors m) rfl).injective (Subtype.ext h))

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem coreUses_encard (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1)) (v : S) :
    ({a | coreUses hS c v a} : Set (Fin (k+1))).encard ≤ (CoreNeighbors hS v).encard := by
  let g (w : CoreNeighbors hS v) : Fin (k+1) := c ⟨(v,w.val),w.property⟩
  have he : {a | coreUses hS c v a} = Set.range g := by
    ext a
    exact ⟨fun ⟨w,h,e⟩ => ⟨⟨w,h⟩,e⟩, fun ⟨w,e⟩ => ⟨w.val,w.property,e⟩⟩
  rw [he, ← Set.image_univ]
  exact (Set.encard_image_le _ _).trans_eq (Set.encard_univ _)

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem totalNeighbor_bound (hS : MapsTo f S S) (hbound : FiberBound f k) (v : S) :
    (CoreNeighbors hS v).encard + (External f S v.val).encard ≤ (k+1 : ℕ) := by
  let C := (Subtype.val : S → X) '' CoreNeighbors hS v
  have hC : C.encard = (CoreNeighbors hS v).encard :=
    Subtype.val_injective.encard_image _
  have hD : Disjoint C (External f S v.val) := by
    rw [Set.disjoint_left]
    intro x hx he
    obtain ⟨w,_,rfl⟩ := hx
    exact he.1 w.property
  have hsub : C ∪ External f S v.val ⊆ {f v.val} ∪ {x | f x = v.val} := by
    rintro x (⟨w,hw,rfl⟩ | hx)
    · rcases ((singleMapDigraph_adj (coreMap hS) v w).mp hw).2 with h | h
      · exact .inl (congrArg Subtype.val h.symm)
      · exact .inr (congrArg Subtype.val h)
    · exact .inr hx.2
  calc
    _ = (C ∪ External f S v.val).encard := by rw [Set.encard_union_eq hD, hC]
    _ ≤ ({f v.val} ∪ {x | f x = v.val}).encard := Set.encard_le_encard hsub
    _ ≤ ({f v.val} : Set X).encard + ({x | f x = v.val} : Set X).encard :=
      Set.encard_union_le _ _
    _ ≤ 1 + (k : ℕ∞) := add_le_add (by simp) (hbound v.val)
    _ = (k+1 : ℕ) := by simp [add_comm]

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem availableCard_le_compl (hS : MapsTo f S S) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (v : S) :
    (External f S v.val).ncard ≤ (availableColors (usedMask hS c v)).card := by
  let A := availableColors (usedMask hS c v)
  let U : Set (Fin (k+1)) := {a | coreUses hS c v a}
  have hU : U = (A : Set (Fin (k+1)))ᶜ := by
    ext a
    simp [U, A, availableColors, usedMask]
  have hAC := Set.encard_add_encard_compl (A : Set (Fin (k+1)))
  rw [← hU, Set.encard_coe_eq_coe_finsetCard, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hAC
  have ht := (add_le_add (coreUses_encard hS c v)
    (le_refl (External f S v.val).encard)).trans
    (totalNeighbor_bound hS hbound v)
  change U.encard + (External f S v.val).encard ≤ (k+1 : ℕ) at ht
  rw [← (external_finite hbound (S := S) v.val).cast_ncard_eq, ← hAC, add_comm (A.card : ℕ∞)] at ht
  have hfin : U.encard ≠ ⊤ := (Set.toFinite U).encard_lt_top.ne
  exact_mod_cast (ENat.add_le_add_iff_left hfin).mp ht

noncomputable def entryColor (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1))
    (x : Entry f S) : Fin (k+1) :=
  chooseColor (usedMask hS c (entryParent x)) (externalRank f S x.val)

private theorem entryColor_rank_lt (hS : MapsTo f S S) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (x : Entry f S) :
    externalRank f S x.val < (availableColors (usedMask hS c (entryParent x))).card :=
  (externalRank_lt hbound x.property.1).trans_le
    (availableCard_le_compl hS hbound c (entryParent x))

theorem entryColor_avoids (hS : MapsTo f S S) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (x : Entry f S) :
    ¬ coreUses hS c (entryParent x) (entryColor hS c x) := by
  have h := chooseColor_available (entryColor_rank_lt hS hbound c x)
  simpa [entryColor, usedMask] using h

theorem entryColor_inj (hS : MapsTo f S S) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (x y : Entry f S) (he : f x.val = f y.val)
    (h : entryColor hS c x = entryColor hS c y) : x = y := by
  have hep : entryParent x = entryParent y := Subtype.ext he
  have hxr := entryColor_rank_lt hS hbound c x
  have hyr := entryColor_rank_lt hS hbound c y
  unfold entryColor at h
  rw [hep] at h hxr
  apply Subtype.ext
  exact externalRank_injOn hbound (f y.val) ⟨x.property.1, he⟩ ⟨y.property.1, rfl⟩
    (chooseColor_injective hxr hyr h)

theorem entryColor_measurable (hS : MapsTo f S S) (hSm : MeasurableSet S)
    (hf : Measurable f) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (hc : Measurable c) :
    Measurable (entryColor hS c) :=
  (measurable_of_countable (fun p : (Fin (k+1) → Bool) × ℕ => chooseColor p.1 p.2)).comp
    (((usedMask_measurable hS hSm hf hbound c hc).comp (entryParent_measurable hf)).prodMk
      ((externalRank_measurable hf hSm hbound).comp measurable_subtype_coe))

end EdgeBoundary

end BorelGraphMission
