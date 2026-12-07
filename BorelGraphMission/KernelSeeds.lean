import BorelGraphMission.KernelSeedColoring

/-! Borel seeds at fixed points and at collisions of two cyclic moves. -/

set_option autoImplicit false

namespace BorelGraphMission.KernelSeeds

open Set Function
open scoped Classical

universe u

variable {X : Type u} {n : ℕ} (f : Fin n → X → X)

abbrev SeedSets (X : Type u) (n : ℕ) := Fin n → Set X

def occupied (A : SeedSets X n) : Set X := ⋃ i, A i

def FixedSeeds (i : Fin n) : Set X :=
  {x | f i x = x ∧ ∀ j : Fin n, j < i → f j x ≠ x}

def Valid (A : SeedSets X n) : Prop :=
  ∀ i x, x ∈ A i → f i x = x ∨
    ∃ j, j ≠ i ∧ (f i x ∈ A j ∨ f i (f i x) ∈ A j)

def DisjointLabels (A : SeedSets X n) : Prop :=
  ∀ {i j x}, x ∈ A i → x ∈ A j → i = j

theorem fixedSeeds_valid : Valid f (FixedSeeds f) :=
  fun _ _ hx => Or.inl hx.1

theorem fixedSeeds_disjoint : DisjointLabels (FixedSeeds f) := by
  intro i j x hi hj
  rcases lt_trichotomy i j with h | rfl | h
  · exact (hj.2 i h hi.1).elim
  · rfl
  · exact (hi.2 j h hj.1).elim

theorem fixedSeeds_occupied {x : X} {i : Fin n} (h : f i x = x) :
    x ∈ occupied (FixedSeeds f) := by
  classical
  let s := Finset.univ.filter (fun j => f j x = x)
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image s id
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  refine mem_iUnion.mpr ⟨j, (Finset.mem_filter.mp hj).2, fun l hl hfx => ?_⟩
  exact hl.not_ge (hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩))

theorem fixedSeeds_measurable [MeasurableSpace X] [MeasurableEq X]
    (hf : ∀ i, Measurable (f i)) (i : Fin n) : MeasurableSet (FixedSeeds f i) := by
  have he :
      FixedSeeds f i = {x | f i x = x} ∩ ⋂ J : {j : Fin n // j < i}, {x | f J.val x ≠ x} := by
    ext x
    simp only [FixedSeeds, mem_setOf_eq, mem_inter_iff, mem_iInter, Subtype.forall]
  rw [he]
  exact (measurableSet_eq_fun (hf i) measurable_id).inter
    (MeasurableSet.iInter fun j => (measurableSet_eq_fun (hf j.val) measurable_id).compl)

abbrev Stage (n : ℕ) := ℕ × Fin n × Fin n

def Roots (c : X → ℕ) (stage : Stage n) (A : SeedSets X n) : Set X :=
  {x | c x = stage.1 ∧ stage.2.1 ≠ stage.2.2 ∧ f stage.2.1 x = f stage.2.2 x ∧
      f stage.2.1 x ≠ x ∧ x ∉ occupied A ∧ f stage.2.1 x ∉ occupied A}

def Extend (c : X → ℕ) (stage : Stage n) (A : SeedSets X n) (i : Fin n) : Set X :=
  A i ∪ (if i = stage.2.1 then Roots f c stage A else ∅) ∪
    (if i = stage.2.2 then f stage.2.1 '' Roots f c stage A else ∅)

theorem subset_extend (c : X → ℕ) (stage : Stage n) (A : SeedSets X n) (i : Fin n) :
    A i ⊆ Extend f c stage A i :=
  fun _ h => Or.inl (Or.inl h)

theorem mem_extend_iff (c : X → ℕ) (stage : Stage n) (A : SeedSets X n)
    (i : Fin n) (x : X) :
    x ∈ Extend f c stage A i ↔ x ∈ A i ∨
      (i = stage.2.1 ∧ x ∈ Roots f c stage A) ∨
      (i = stage.2.2 ∧ x ∈ f stage.2.1 '' Roots f c stage A) := by
  by_cases h1 : i = stage.2.1 <;> by_cases h2 : i = stage.2.2 <;>
    simp [Extend, h1, h2, or_assoc]

theorem extend_valid (c : X → ℕ) (stage : Stage n) (A : SeedSets X n)
    (hcycle : ∀ i x, f i (f i (f i x)) = x) (hA : Valid f A) :
    Valid f (Extend f c stage A) := by
  intro i x hx
  rcases (mem_extend_iff f c stage A i x).mp hx with h | ⟨rfl, h⟩ | ⟨rfl, ⟨y, hy, rfl⟩⟩
  · rcases hA i x h with hf | ⟨j, hj, hf | hf⟩
    · exact Or.inl hf
    · exact Or.inr ⟨j, hj, Or.inl (subset_extend f c stage A j hf)⟩
    · exact Or.inr ⟨j, hj, Or.inr (subset_extend f c stage A j hf)⟩
  · refine Or.inr ⟨stage.2.2, h.2.1.symm, Or.inl ?_⟩
    exact (mem_extend_iff f c stage A _ _).mpr (Or.inr (Or.inr
      ⟨rfl, mem_image_of_mem _ h⟩))
  · refine Or.inr ⟨stage.2.1, hy.2.1, Or.inr ?_⟩
    rw [hy.2.2.1, hcycle]
    exact (mem_extend_iff f c stage A _ _).mpr (Or.inr (Or.inl ⟨rfl, hy⟩))

theorem extend_disjoint (c : X → ℕ) (stage : Stage n) (A : SeedSets X n)
    (hcolor : ∀ x i, f i x ≠ x → c (f i x) ≠ c x) (hA : DisjointLabels A) :
    DisjointLabels (Extend f c stage A) := by
  let R := Roots f c stage A
  have hAleft (i : Fin n) : Disjoint (A i) R :=
    Set.disjoint_left.mpr fun x hx h => h.2.2.2.2.1 (mem_iUnion.mpr ⟨i, hx⟩)
  have hAright (i : Fin n) : Disjoint (A i) (f stage.2.1 '' R) :=
    Set.disjoint_left.mpr fun x hx ⟨y, h, he⟩ =>
      h.2.2.2.2.2 (mem_iUnion.mpr ⟨i, he.symm ▸ hx⟩)
  have hLR : Disjoint R (f stage.2.1 '' R) :=
    Set.disjoint_left.mpr fun x hx ⟨y, hy, he⟩ =>
      hcolor y stage.2.1 hy.2.2.2.1
        ((congrArg c (show f stage.2.1 y = x from he)).trans (hx.1.trans hy.1.symm))
  intro i j x hi hj
  rcases (mem_extend_iff f c stage A _ _).mp hi with h₁ | ⟨e₁, h₁⟩ | ⟨e₁, h₁⟩ <;>
    rcases (mem_extend_iff f c stage A _ _).mp hj with h₂ | ⟨e₂, h₂⟩ | ⟨e₂, h₂⟩
  · exact hA h₁ h₂
  · exact (Set.disjoint_left.mp (hAleft i) h₁ h₂).elim
  · exact (Set.disjoint_left.mp (hAright i) h₁ h₂).elim
  · exact (Set.disjoint_left.mp (hAleft j) h₂ h₁).elim
  · exact e₁.trans e₂.symm
  · exact (Set.disjoint_left.mp hLR h₁ h₂).elim
  · exact (Set.disjoint_left.mp (hAright j) h₂ h₁).elim
  · exact (Set.disjoint_left.mp hLR h₂ h₁).elim
  · exact e₁.trans e₂.symm

theorem extend_measurable [MeasurableSpace X] [MeasurableEq X]
    (hf : ∀ i, Measurable (f i)) (hcycle : ∀ i x, f i (f i (f i x)) = x)
    (c : X → ℕ) (hc : Measurable c) (stage : Stage n)
    (A : SeedSets X n) (hA : ∀ i, MeasurableSet (A i)) (i : Fin n) :
    MeasurableSet (Extend f c stage A i) := by
  let R := Roots f c stage A
  have hm : MeasurableSet (occupied A) := MeasurableSet.iUnion hA
  have hmNe : MeasurableSet {x : X | stage.2.1 ≠ stage.2.2} := by
    by_cases h : stage.2.1 = stage.2.2
    · have he : {x : X | stage.2.1 ≠ stage.2.2} = ∅ := by ext; simp [h]
      rw [he]
      exact MeasurableSet.empty
    · have he : {x : X | stage.2.1 ≠ stage.2.2} = univ := by ext; simp [h]
      rw [he]
      exact MeasurableSet.univ
  have hR : MeasurableSet R := by
    exact (hc (measurableSet_singleton stage.1)).inter (hmNe.inter
      ((measurableSet_eq_fun (hf stage.2.1) (hf stage.2.2)).inter
        ((measurableSet_eq_fun (hf stage.2.1) measurable_id).compl.inter
          (hm.compl.inter (hf stage.2.1 hm.compl)))))
  have hImage : f stage.2.1 '' R = (fun x => f stage.2.1 (f stage.2.1 x)) ⁻¹' R := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, hcycle] using hy
    · intro hx
      exact ⟨f stage.2.1 (f stage.2.1 x), hx, hcycle _ _⟩
  unfold Extend
  refine ((hA i).union ?_).union ?_
  · split_ifs
    · exact hR
    · exact MeasurableSet.empty
  · split_ifs
    · change MeasurableSet (f stage.2.1 '' R)
      rw [hImage]
      exact ((hf _).comp (hf _)) hR
    · exact MeasurableSet.empty

def stages (c : X → ℕ) (schedule : ℕ → Stage n) : ℕ → SeedSets X n
  | 0 => FixedSeeds f
  | k + 1 => Extend f c (schedule k) (stages c schedule k)

theorem stages_mono (c : X → ℕ) (schedule : ℕ → Stage n) (i : Fin n) :
    Monotone (fun k => stages f c schedule k i) :=
  monotone_nat_of_le_succ fun k => subset_extend f c (schedule k) (stages f c schedule k) i

/-- A Borel family of disjoint seeds meets every component that has a fixed
point or a collision of two distinct outgoing moves. -/
theorem exists_seeds [MeasurableSpace X] [StandardBorelSpace X]
    (hn : 0 < n) (hf : ∀ i, Measurable (f i)) (hcycle : ∀ i x, f i (f i (f i x)) = x) :
    ∃ A : SeedSets X n, (∀ i, MeasurableSet (A i)) ∧ DisjointLabels A ∧ Valid f A ∧
      (∀ i x, f i x = x → x ∈ occupied A) ∧
      (∀ i j x, i ≠ j → f i x = f j x →
        x ∈ occupied A ∨ f i x ∈ occupied A) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨c, hc, hp⟩ := exists_measurable_separating_color f hf
  obtain ⟨schedule, hs⟩ := exists_surjective_nat (Stage n)
  let S := stages f c schedule
  let A (i : Fin n) := ⋃ k, S k i
  have hm (k : ℕ) (i : Fin n) : MeasurableSet (S k i) := by
    induction k generalizing i with
    | zero => exact fixedSeeds_measurable f hf i
    | succ k ih => exact extend_measurable f hf hcycle c hc (schedule k) (S k) ih i
  have hd (k : ℕ) : DisjointLabels (S k) := by
    induction k with
    | zero => exact fixedSeeds_disjoint f
    | succ k ih => exact extend_disjoint f c (schedule k) (S k) hp ih
  have hv (k : ℕ) : Valid f (S k) := by
    induction k with
    | zero => exact fixedSeeds_valid f
    | succ k ih => exact extend_valid f c (schedule k) (S k) hcycle ih
  have hin (i : Fin n) (k : ℕ) : S k i ⊆ A i := subset_iUnion (fun k => S k i) k
  have hOcc (k : ℕ) : occupied (S k) ⊆ occupied A := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, hin i k hi⟩
  have hFix (i : Fin n) (x : X) (h : f i x = x) : x ∈ occupied A :=
    hOcc 0 (fixedSeeds_occupied f h)
  refine ⟨A, fun i => MeasurableSet.iUnion (fun k => hm k i), ?_, ?_, hFix, ?_⟩
  · intro i j x hi hj
    obtain ⟨k, hk⟩ := mem_iUnion.mp hi
    obtain ⟨l, hl⟩ := mem_iUnion.mp hj
    exact hd (max k l) (stages_mono f c schedule i (le_max_left _ _) hk)
      (stages_mono f c schedule j (le_max_right _ _) hl)
  · intro i x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    rcases hv k i x hk with he | ⟨j, hj, h | h⟩
    · exact Or.inl he
    · exact Or.inr ⟨j, hj, Or.inl (hin j k h)⟩
    · exact Or.inr ⟨j, hj, Or.inr (hin j k h)⟩
  · intro i j x hij he
    by_cases hfix : f i x = x
    · exact Or.inl (hFix i x hfix)
    by_contra! hnone
    obtain ⟨k, hk⟩ := hs (c x, i, j)
    have hr : x ∈ Roots f c (schedule k) (S k) := by
      rw [hk]
      exact ⟨rfl, hij, he, hfix, fun h => hnone.1 (hOcc k h), fun h => hnone.2 (hOcc k h)⟩
    have hadded : x ∈ S (k + 1) i := by
      change x ∈ Extend f c (schedule k) (S k) i
      exact (mem_extend_iff f c _ _ _ _).mpr (Or.inr (Or.inl ⟨by rw [hk], hr⟩))
    exact hnone.1 (hOcc (k + 1) (mem_iUnion.mpr ⟨i, hadded⟩))

end BorelGraphMission.KernelSeeds
