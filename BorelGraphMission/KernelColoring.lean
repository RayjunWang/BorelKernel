import BorelGraphMission.KernelGeometry

/-! Combining colorings on induced digraphs and restricting their palettes. -/

set_option autoImplicit false

namespace BorelGraphMission.Digraph

universe u v

open Set

variable {X : Type u} [MeasurableSpace X] (D : Digraph X)

theorem measurable_map_of_fibers {Y : Type v} [MeasurableSpace Y] [Countable Y]
    {f : X → Y} (h : ∀ y, MeasurableSet (f ⁻¹' {y})) : Measurable f := by
  intro s _
  have hs : f ⁻¹' s = ⋃ y : s, f ⁻¹' ({y.val} : Set Y) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_singleton_iff, Subtype.exists]
    exact ⟨fun hx => ⟨f x, hx, rfl⟩, fun ⟨y, hy, hx⟩ => hx.symm ▸ hy⟩
  rw [hs]
  exact MeasurableSet.iUnion fun y => h y

theorem hasColoring_induce_succ_avoids_zero {k : ℕ} {S : Set X}
    (c : X → Fin (k + 1)) (hc : ∀ i, MeasurableSet (c ⁻¹' {i}))
    (hp : ∀ x y, D.Arc x y → c x ≠ c y)
    (hS : ∀ x ∈ S, c x ≠ 0) : (D.induce S).HasColoring k := by
  let g (x : S) : Fin k := (c x.val).pred (hS x x.property)
  have hg (x : S) : (g x).succ = c x.val := Fin.succ_pred _ _
  refine ⟨g, ?_, ?_⟩
  · intro i
    have he : g ⁻¹' {i} = Subtype.val ⁻¹' (c ⁻¹' {i.succ}) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, ← hg x]
      exact ⟨congrArg Fin.succ, fun h => Fin.succ_injective _ h⟩
    rw [he]
    exact measurable_subtype_coe (hc i.succ)
  · intro x y hxy he
    exact hp x y hxy ((hg x).symm.trans ((congrArg Fin.succ he).trans (hg y)))

theorem hasColoring_induce_union_disjoint {S T : Set X}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hd : Disjoint S T)
    {m n : ℕ} (hs : (D.induce S).HasColoring m) (ht : (D.induce T).HasColoring n) :
    (D.induce (S ∪ T)).HasColoring (m + n) := by
  classical
  obtain ⟨cS, hcS, hpS⟩ := hs
  obtain ⟨cT, hcT, hpT⟩ := ht
  let fS (x : S) : Fin (m + n) := Fin.castAdd n (cS x)
  let fT (x : T) : Fin (m + n) := Fin.natAdd m (cT x)
  let c (x : ↥(S ∪ T)) : Fin (m + n) :=
    if hx : x.val ∈ S then fS ⟨x.val, hx⟩
    else fT ⟨x.val, x.property.resolve_left hx⟩
  have hmS : Measurable fS :=
    (measurable_of_countable (Fin.castAdd n)).comp (measurable_map_of_fibers hcS)
  have hmT : Measurable fT :=
    (measurable_of_countable (Fin.natAdd m)).comp (measurable_map_of_fibers hcT)
  have hS_eq (x : ↥(S ∪ T)) (hx : x.val ∈ S) : c x = fS ⟨x.val, hx⟩ := dif_pos hx
  have hT_eq (x : ↥(S ∪ T)) (hx : x.val ∈ T) : c x = fT ⟨x.val, hx⟩ :=
    dif_neg (fun hx' => Set.disjoint_left.mp hd hx' hx)
  have hcSlt (x : S) : (fS x).val < m := (cS x).isLt
  have hcTge (x : T) : m ≤ (fT x).val := by simp [fT]
  refine ⟨c, ?_, ?_⟩
  · intro i
    have he : c ⁻¹' {i} = Subtype.val ⁻¹'
        ((Subtype.val '' (fS ⁻¹' {i})) ∪ (Subtype.val '' (fT ⁻¹' {i}))) := by
      ext x
      constructor
      · intro hx
        rcases x.property with hh | hh
        · exact Or.inl ⟨⟨x.val, hh⟩, (hS_eq x hh).symm.trans hx, rfl⟩
        · exact Or.inr ⟨⟨x.val, hh⟩, (hT_eq x hh).symm.trans hx, rfl⟩
      · rintro (⟨y, hy, ey⟩ | ⟨y, hy, ey⟩)
        · have hx : x.val ∈ S := ey ▸ y.property
          rw [mem_preimage, mem_singleton_iff, hS_eq x hx,
            show (⟨x.val, hx⟩ : S) = y from Subtype.ext ey.symm]
          exact hy
        · have hx : x.val ∈ T := ey ▸ y.property
          rw [mem_preimage, mem_singleton_iff, hT_eq x hx,
            show (⟨x.val, hx⟩ : T) = y from Subtype.ext ey.symm]
          exact hy
    rw [he]
    exact measurable_subtype_coe
      ((hS.subtype_image (hmS (measurableSet_singleton i))).union
        (hT.subtype_image (hmT (measurableSet_singleton i))))
  · intro x y hxy he
    rcases x.property with hx | hx <;> rcases y.property with hy | hy
    · rw [hS_eq x hx, hS_eq y hy] at he
      exact hpS ⟨x.val, hx⟩ ⟨y.val, hy⟩ hxy (Fin.castAdd_injective _ _ he)
    · have hl := hcSlt ⟨x.val, hx⟩
      have hr := hcTge ⟨y.val, hy⟩
      rw [hS_eq x hx, hT_eq y hy] at he
      rw [he] at hl
      omega
    · have hl := hcSlt ⟨y.val, hy⟩
      have hr := hcTge ⟨x.val, hx⟩
      rw [hT_eq x hx, hS_eq y hy] at he
      rw [← he] at hl
      omega
    · rw [hT_eq x hx, hT_eq y hy] at he
      apply hpT ⟨x.val, hx⟩ ⟨y.val, hy⟩ hxy
      apply Fin.ext
      have hval := congrArg Fin.val he
      simp only [fT, Fin.val_natAdd] at hval
      omega

theorem hasColoring_of_induce_univ {k : ℕ} (h : (D.induce univ).HasColoring k) :
    D.HasColoring k := by
  obtain ⟨c, hm, hp⟩ := h
  have he : Measurable (fun x : X => (⟨x, mem_univ x⟩ : ↥(univ : Set X))) :=
    measurable_id.subtype_mk
  exact ⟨fun x => c ⟨x, mem_univ x⟩, fun i => he (hm i),
    fun x y => hp ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩⟩

theorem hasColoring_induce_image {S : Set X} {T : Set S} {k : ℕ}
    (h : ((D.induce S).induce T).HasColoring k) :
    (D.induce (Subtype.val '' T)).HasColoring k := by
  obtain ⟨c, hm, hp⟩ := h
  have hS (x : ↥(Subtype.val '' T)) : x.val ∈ S := by
    obtain ⟨y, _, hy⟩ := x.property
    exact hy ▸ y.property
  have hT (x : ↥(Subtype.val '' T)) : (⟨x.val, hS x⟩ : S) ∈ T := by
    obtain ⟨y, hy, he⟩ := x.property
    exact (Subtype.ext he : y = ⟨x.val, hS x⟩) ▸ hy
  let e (x : ↥(Subtype.val '' T)) : T := ⟨⟨x.val, hS x⟩, hT x⟩
  have he : Measurable e := measurable_subtype_coe.subtype_mk.subtype_mk
  exact ⟨c ∘ e, fun i => he (hm i), fun x y => hp (e x) (e y)⟩

end BorelGraphMission.Digraph
