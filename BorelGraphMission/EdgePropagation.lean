import BorelGraphMission.EdgeBoundary
import BorelGraphMission.EdgeOrbit

/-! Propagate the edge colors outward from the forward-invariant core. -/

namespace BorelGraphMission

open Function Set EdgeBoundary
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
variable {k : ℕ} {f : X → X} {S : Set X}

noncomputable def coreOutgoingColor (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1))
    (v : S) : Fin (k+1) :=
  if h : v ≠ coreMap hS v then
    c ⟨(v,coreMap hS v), (singleMapDigraph_adj _ _ _).mpr ⟨h, .inl rfl⟩⟩
  else 0

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem coreOutgoingColor_eq (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1)) (v w : S)
    (hvw : f v.val = w.val) (hne : v ≠ w) :
    coreOutgoingColor hS c v =
      c ⟨(v,w), (singleMapDigraph_adj _ _ _).mpr ⟨hne, .inl (Subtype.ext hvw)⟩⟩ := by
  have hw : coreMap hS v = w := Subtype.ext hvw
  subst w
  exact dif_pos hne

theorem coreOutgoingColor_measurable (hS : MapsTo f S S) (hSm : MeasurableSet S)
    (hf : Measurable f) (c : CoreEdge hS → Fin (k+1)) (hc : Measurable c) :
    Measurable (coreOutgoingColor hS c) := by
  letI : StandardBorelSpace S := hSm.standardBorel
  let D := singleMapDigraph (coreMap hS)
  let T : Set S := {v | v ≠ coreMap hS v}
  let g (v : T) : CoreEdge hS :=
    ⟨(v.val,coreMap hS v.val), (singleMapDigraph_adj _ _ _).mpr ⟨v.property, .inl rfl⟩⟩
  have hm : MeasurableSet T := (measurableSet_eq_fun measurable_id (coreMap_measurable hS hf)).compl
  have hg : Measurable g := by
    change Measurable (fun v : T =>
      (⟨(v.val,coreMap hS v.val), (singleMapDigraph_adj _ _ _).mpr
        ⟨v.property, .inl rfl⟩⟩ : {p : S × S | D.Adj p.1 p.2}))
    exact (measurable_subtype_coe.prodMk
      ((coreMap_measurable hS hf).comp measurable_subtype_coe)).subtype_mk
  exact (hc.comp hg).dite (g := fun _ => 0) measurable_const hm

private noncomputable def colorFrom {T : Set X} (c : T → Fin (k+1)) (x : X) : Fin (k+1) :=
  if h : x ∈ T then c ⟨x,h⟩ else 0

omit [StandardBorelSpace X] in
private theorem colorFrom_measurable {T : Set X} (hT : MeasurableSet T)
    {c : T → Fin (k+1)} (hc : Measurable c) : Measurable (colorFrom c) :=
  hc.dite (g := fun _ => 0) measurable_const hT

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem colorFrom_of_mem {T : Set X} (c : T → Fin (k+1)) (x : T) :
    colorFrom c x.val = c x := dif_pos x.property

omit [MeasurableSpace X] [StandardBorelSpace X] in
noncomputable def coreDepth (f : X → X) (S : Set X) (x : orbitHits f S) : ℕ :=
  Nat.find x.property

omit [StandardBorelSpace X] in
private theorem coreDepth_measurable (hf : Measurable f) (hSm : MeasurableSet S) :
    Measurable (coreDepth f S) :=
  measurable_nat_find (fun j (x : orbitHits f S) => f^[j] x.val ∈ S)
    (fun j => (hf.iterate j |>.comp measurable_subtype_coe) hSm) Subtype.property

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem coreDepth_is_zero (x : orbitHits f S) : coreDepth f S x = 0 ↔ x.val ∈ S := by
  exact ⟨fun h => by
    have hhit : f^[coreDepth f S x] x.val ∈ S := Nat.find_spec x.property
    rw [h] at hhit
    exact hhit,
    fun hx => Nat.eq_zero_of_le_zero (Nat.find_min' x.property hx)⟩

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem coreDepth_parent {x y : orbitHits f S} (h : f x.val = y.val)
    (hx : x.val ∉ S) : coreDepth f S x = coreDepth f S y + 1 := by
  unfold coreDepth
  rw [Nat.find_eq_iff]
  constructor
  · rw [Function.iterate_succ_apply, h]
    exact Nat.find_spec y.property
  · intro m hm
    cases m with
    | zero => exact hx
    | succ m =>
      rw [Function.iterate_succ_apply, h]
      exact Nat.find_min y.property (Nat.lt_of_succ_lt_succ hm)

omit [MeasurableSpace X] [StandardBorelSpace X] in
private def depthColor (f : X → X) (b : X → Fin k) (c₀ c₁ : X → Fin (k+1)) :
    ℕ → X → Fin (k+1)
  | 0, x => c₀ x
  | 1, x => c₁ x
  | m+2, x => (depthColor f b c₀ c₁ (m+1) (f x)).succAbove (b x)

omit [StandardBorelSpace X] in
private theorem depthColor_measurable (hf : Measurable f) {b : X → Fin k} (hb : Measurable b)
    {c₀ c₁ : X → Fin (k+1)} (h₀ : Measurable c₀) (h₁ : Measurable c₁) (m : ℕ) :
    Measurable (depthColor f b c₀ c₁ m) := by
  induction m with
  | zero => exact h₀
  | succ m ih =>
    cases m with
    | zero => exact h₁
    | succ m =>
      exact (measurable_of_countable fun p : Fin (k+1) × Fin k => p.1.succAbove p.2).comp
        ((ih.comp hf).prodMk hb)

structure OrbitColors (f : X → X) (b : X → Fin k) (S : Set X)
    (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1)) where
  color : X → Fin (k+1)
  measurable : Measurable color
  atCore : ∀ x : S, color x.val = coreOutgoingColor hS c x
  atEntry : ∀ x : Entry f S, color x.val = entryColor hS c x
  propagate : ∀ x : X, f x ∉ S → color x = (color (f x)).succAbove (b x)

noncomputable def extendOrbitColors (f : X → X) (hf : Measurable f)
    (b : X → Fin k) (hb : Measurable b) (hbound : FiberBound f k)
    (hS : MapsTo f (edgeOrbitCore f (fun y => (b y).val)) (edgeOrbitCore f (fun y => (b y).val)))
    (c : CoreEdge hS → Fin (k+1)) (hc : Measurable c) :
    OrbitColors f b (edgeOrbitCore f (fun y => (b y).val)) hS c := by
  let S := edgeOrbitCore f (fun y => (b y).val)
  have hSm : MeasurableSet S := edgeOrbitCore_measurable f hf _ ((measurable_of_countable Fin.val).comp hb)
  let T := orbitHits f S
  have hTm : MeasurableSet T := orbitHits_measurable f hf hSm
  let c₀ := colorFrom (coreOutgoingColor hS c)
  let c₁ := colorFrom (entryColor hS c)
  let r (x : T) := depthColor f b c₀ c₁ (coreDepth f S x) x.val
  have hr : Measurable r := by
    have h₀ := colorFrom_measurable hSm (coreOutgoingColor_measurable hS hSm hf c hc)
    have h₁ := colorFrom_measurable (entry_measurable hf hSm)
      (entryColor_measurable hS hSm hf hbound c hc)
    have hm : Measurable (fun p : X × ℕ => depthColor f b c₀ c₁ p.2 p.1) :=
      measurable_from_prod_countable_left fun m => depthColor_measurable hf hb h₀ h₁ m
    exact hm.comp (measurable_subtype_coe.prodMk (coreDepth_measurable hf hSm))
  let g (x : X) := if hx : x ∈ T then r ⟨x,hx⟩ else firstChangeColor f b ⟨x,hx⟩
  have hg : Measurable g := hr.dite (firstChangeColor_measurable f hf b hb) hTm
  refine ⟨g,hg,?_,?_,?_⟩
  · intro x
    have hx : x.val ∈ T := orbitHits_of_mem x.property
    unfold g
    rw [dif_pos hx]
    change depthColor f b c₀ c₁ (coreDepth f S ⟨x.val,hx⟩) x.val = _
    rw [(coreDepth_is_zero ⟨x.val,hx⟩).mpr x.property]
    exact colorFrom_of_mem _ x
  · intro x
    have hx : x.val ∈ T := ⟨1, by simpa only [Function.iterate_one] using x.property.2⟩
    have hy : f x.val ∈ T := orbitHits_of_mem x.property.2
    unfold g
    rw [dif_pos hx]
    change depthColor f b c₀ c₁ (coreDepth f S ⟨x.val,hx⟩) x.val = _
    rw [coreDepth_parent (x := ⟨x.val,hx⟩) (y := ⟨f x.val,hy⟩) rfl x.property.1,
      (coreDepth_is_zero ⟨f x.val,hy⟩).mpr x.property.2]
    exact colorFrom_of_mem _ x
  · intro x hno
    by_cases hx : x ∈ T
    · have hy : f x ∈ T := (orbitHits_map_iff f S hS x).mpr hx
      have hnx : x ∉ S := fun h => hno (hS h)
      have hd : coreDepth f S ⟨f x,hy⟩ ≠ 0 := fun h =>
        hno ((coreDepth_is_zero ⟨f x,hy⟩).mp h)
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hd
      unfold g
      rw [dif_pos hx, dif_pos hy]
      change depthColor f b c₀ c₁ (coreDepth f S ⟨x,hx⟩) x =
        (depthColor f b c₀ c₁ (coreDepth f S ⟨f x,hy⟩) (f x)).succAbove (b x)
      rw [coreDepth_parent (x := ⟨x,hx⟩) (y := ⟨f x,hy⟩) rfl hnx, hm]
      rfl
    · have hy : f x ∉ T := fun h => hx ((orbitHits_map_iff f S hS x).mp h)
      unfold g
      rw [dif_neg hx, dif_neg hy]
      exact firstChangeColor_transition f b ⟨x,hx⟩

end BorelGraphMission
