import BorelGraphMission.KernelInduction

/-! The triangle obstruction for an equivariant Borel partition. -/

set_option autoImplicit false

namespace BorelGraphMission

open Set

universe u

/-- The obstruction transfers from the Borel partition property of the action
to failure of a Borel partite dominating set. -/
theorem no_partiteDominatingSet_of_triangle_partition {X : Type u} [MeasurableSpace X]
    {n : ℕ} (f : Fin n → X → X) (hf : ∀ i, Measurable (f i))
    (hfixed : ∀ i x, f i x ≠ x)
    (hcycle : ∀ i x, f i (f i (f i x)) = x)
    (hpartition : ∀ c : X → Fin n, (∀ i, MeasurableSet (c ⁻¹' {i})) →
      ∃ x i, c x = i ∧ c (f i x) = i ∧ c (f i (f i x)) = i) :
    ¬ (mapDigraph f).HasBorelPartiteDominatingSet n := by
  classical
  let D := mapDigraph f
  rintro ⟨A, hA, ⟨c, hc, hproper⟩, hdom⟩
  let P (k : ℕ) (x : X) : Prop :=
    (∃ hx : x ∈ A, (c ⟨x, hx⟩).val = k) ∨
      (x ∉ A ∧ ∃ i : Fin n, i.val = k ∧ f i x ∈ A)
  have hP (k : ℕ) : MeasurableSet {x : X | P k x} := by
    have h₁ : MeasurableSet {x : X | ∃ hx : x ∈ A, (c ⟨x, hx⟩).val = k} := by
      by_cases hk : k < n
      · convert hA.subtype_image (hc ⟨k, hk⟩) using 1
        ext x
        constructor
        · rintro ⟨hx, h⟩
          exact ⟨⟨x, hx⟩, Fin.ext h, rfl⟩
        · rintro ⟨⟨x, hx⟩, h, rfl⟩
          exact ⟨hx, congrArg Fin.val h⟩
      · have he : {x : X | ∃ hx : x ∈ A, (c ⟨x, hx⟩).val = k} = ∅ := by
          ext x
          refine ⟨?_, fun h => h.elim⟩
          rintro ⟨hx, he⟩
          exact (hk (he ▸ (c ⟨x, hx⟩).isLt)).elim
        rw [he]
        exact MeasurableSet.empty
    have h₂ : MeasurableSet {x : X | ∃ i : Fin n, i.val = k ∧ f i x ∈ A} := by
      by_cases hk : k < n
      · convert hf ⟨k, hk⟩ hA using 1
        ext x
        constructor
        · rintro ⟨i, hi, hx⟩
          exact (Fin.ext hi : i = ⟨k, hk⟩) ▸ hx
        · exact fun hx => ⟨⟨k, hk⟩, rfl, hx⟩
      · have he : {x : X | ∃ i : Fin n, i.val = k ∧ f i x ∈ A} = ∅ := by
          ext x
          refine ⟨?_, fun h => h.elim⟩
          rintro ⟨i, he, _⟩
          exact (hk (he ▸ i.isLt)).elim
        rw [he]
        exact MeasurableSet.empty
    exact h₁.union (hA.compl.inter h₂)
  have hex (x : X) : ∃ k, P k x := by
    rcases D.reachesWithin_one_iff.mp (hdom x) with hx | ⟨y, hy, _, i, rfl⟩
    · exact ⟨_, Or.inl ⟨hx, rfl⟩⟩
    · by_cases hx : x ∈ A
      · exact ⟨_, Or.inl ⟨hx, rfl⟩⟩
      · exact ⟨_, Or.inr ⟨hx, i, rfl, hy⟩⟩
  have hPlt {k : ℕ} {x : X} (h : P k x) : k < n := by
    rcases h with ⟨hx, rfl⟩ | ⟨_, i, rfl, _⟩
    · exact (c ⟨x, hx⟩).isLt
    · exact i.isLt
  let L (x : X) : Fin n :=
    ⟨Nat.find (hex x), hPlt (Nat.find_spec (hex x))⟩
  have hLspec (x : X) : P (L x).val x := Nat.find_spec (hex x)
  have hLm (i : Fin n) : MeasurableSet (L ⁻¹' {i}) := by
    have hfind : Measurable (fun x => Nat.find (hex x)) := measurable_find hex hP
    convert hfind (measurableSet_singleton i.val) using 1
    ext x
    exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  have hmem {x : X} {i : Fin n} (hl : L x = i) (hx : x ∈ A) : c ⟨x, hx⟩ = i := by
    rw [← hl]
    rcases hLspec x with ⟨hx', hc'⟩ | ⟨hna, _⟩
    · exact Fin.ext hc'
    · exact (hna hx).elim
  have hstep {x : X} {i : Fin n} (hl : L x = i) (hl' : L (f i x) = i) :
      f i x ∈ A ↔ x ∉ A := by
    constructor
    · intro hy hx
      have harc : D.Arc x (f i x) := ⟨(hfixed i x).symm, i, rfl⟩
      exact (hproper ⟨x, hx⟩ ⟨f i x, hy⟩ harc)
        ((hmem hl hx).trans (hmem hl' hy).symm)
    · intro hx
      rcases hLspec x with ⟨hxa, _⟩ | ⟨_, j, hj, hja⟩
      · exact (hx hxa).elim
      · have he : j = i := Fin.ext (hj.trans (congrArg Fin.val hl))
        exact he ▸ hja
  obtain ⟨x, i, h₀, h₁, h₂⟩ := hpartition L hLm
  have h₃ : L (f i (f i (f i x))) = i := by simpa only [hcycle] using h₀
  have s₁ := hstep h₀ h₁
  have s₂ := hstep h₁ h₂
  have s₃ := hstep h₂ h₃
  rw [hcycle] at s₃
  tauto

/-- The directed 3-cycle is the sharpness witness at out-degree one. -/
theorem borelPartiteDominatingSetSharp_one :
    ∃ (X : Type) (m : MeasurableSpace X),
      letI : MeasurableSpace X := m
      StandardBorelSpace X ∧
      ∃ D : Digraph X, D.IsBorel ∧ D.IsLocallyCountable ∧ D.OutdegreeLE 1 ∧
        (∀ x : X, Nat.card {y : X // D.Arc x y} = 1) ∧ D.FinitelyColorable ∧
        ¬ D.HasBorelPartiteDominatingSet 1 := by
  let f : Fin 1 → Fin 3 → Fin 3 := fun _ x => x + 1
  let D := mapDigraph f
  have hfx (i : Fin 1) (x : Fin 3) : f i x ≠ x := by
    fin_cases x <;> decide
  have harc (x y : Fin 3) : D.Arc x y ↔ f 0 x = y := by
    constructor
    · rintro ⟨_, i, hi⟩
      rw [Subsingleton.elim i (0 : Fin 1)] at hi
      exact hi
    · rintro rfl
      exact ⟨(hfx 0 x).symm, 0, rfl⟩
  have hs (x : Fin 3) : {y | D.Arc x y} = {f 0 x} := by
    ext y
    exact (harc x y).trans eq_comm
  refine ⟨Fin 3, inferInstance, inferInstance, D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Set.to_countable _).measurableSet
  · exact fun x => Set.to_countable _
  · intro x
    rw [hs x, Set.encard_singleton]
    norm_num
  · intro x
    change Nat.card ↑{y | D.Arc x y} = 1
    rw [Nat.card_coe_set_eq, hs x, Set.ncard_singleton]
  · exact ⟨3, id, fun i => measurableSet_singleton i, fun x y h =>
      fun he => D.loopless y ((show x = y from he) ▸ h)⟩
  · apply no_partiteDominatingSet_of_triangle_partition f
      (fun i => measurable_of_countable (f i)) hfx
    · intro i x
      fin_cases x <;> decide
    · intro c _
      exact ⟨0, 0, Subsingleton.elim .., Subsingleton.elim .., Subsingleton.elim ..⟩

end BorelGraphMission
