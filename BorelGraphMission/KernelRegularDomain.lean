import BorelGraphMission.KernelSeeds

/-! Extending a partition over the components reached from the Borel seeds. -/

set_option autoImplicit false

namespace BorelGraphMission.KernelSeeds

open Set Function
open scoped Classical

universe u

variable {X : Type u} {n : ℕ} (f : Fin n → X → X)

/-- Closed neighborhoods of the seeds in the graph of all cyclic moves. -/
def balls (S : Set X) : ℕ → Set X
  | 0 => S
  | k + 1 => balls S k ∪ ⋃ i : Fin n,
      (f i ⁻¹' balls S k) ∪ ((f i ∘ f i) ⁻¹' balls S k)

def reached (S : Set X) : Set X := ⋃ k, balls f S k

theorem balls_measurable [MeasurableSpace X] (hf : ∀ i, Measurable (f i))
    {S : Set X} (hS : MeasurableSet S) (k : ℕ) : MeasurableSet (balls f S k) := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    exact ih.union (MeasurableSet.iUnion fun i =>
      (hf i ih).union (((hf i).comp (hf i)) ih))

theorem reached_measurable [MeasurableSpace X] (hf : ∀ i, Measurable (f i))
    {S : Set X} (hS : MeasurableSet S) : MeasurableSet (reached f S) :=
  MeasurableSet.iUnion (balls_measurable f hf hS)

theorem used_subset_reached (S : Set X) : S ⊆ reached f S := by
  intro x hx
  exact mem_iUnion.mpr ⟨0, hx⟩

theorem preimage_reached {S : Set X} {x : X} (i : Fin n)
    (hx : f i x ∈ reached f S) : x ∈ reached f S := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨k + 1, Or.inr (mem_iUnion.mpr ⟨i, Or.inl hk⟩)⟩

theorem preimage2_reached {S : Set X} {x : X} (i : Fin n)
    (hx : f i (f i x) ∈ reached f S) : x ∈ reached f S :=
  preimage_reached f i (preimage_reached f i hx)

theorem image_reached (hcycle : ∀ i x, f i (f i (f i x)) = x)
    {S : Set X} {x : X} (i : Fin n) (hx : x ∈ reached f S) : f i x ∈ reached f S :=
  preimage2_reached f i (by rw [hcycle]; exact hx)

private theorem exists_bad_label [MeasurableSpace X] [StandardBorelSpace X]
    (hf : ∀ i, Measurable (f i)) (hcycle : ∀ i x, f i (f i (f i x)) = x)
    (A : SeedSets X n) (hm : ∀ i, MeasurableSet (A i))
    (hd : DisjointLabels A) (hvalid : Valid f A) :
    ∃ c : reached f (occupied A) → Fin n, Measurable c ∧
      ∀ (x : reached f (occupied A)) (i : Fin n), f i x.val ≠ x.val →
        c x = i →
        ∀ (hy : f i x.val ∈ reached f (occupied A))
          (hz : f i (f i x.val) ∈ reached f (occupied A)),
          c ⟨f i x.val, hy⟩ = i → c ⟨f i (f i x.val), hz⟩ = i → False := by
  classical
  let B := reached f (occupied A)
  let ball := balls f (occupied A)
  have hball (k : ℕ) : MeasurableSet (ball k) :=
    balls_measurable f hf (MeasurableSet.iUnion hm) k
  have hit (x : B) : ∃ k, x.val ∈ ball k := mem_iUnion.mp x.property
  let dist (x : B) := Nat.find (hit x)
  have hdMeas : Measurable dist := measurable_find hit (fun k => measurable_subtype_coe (hball k))
  have hdist (x : B) : x.val ∈ ball (dist x) := Nat.find_spec (hit x)
  have hmin (x : B) (k : ℕ) (hx : x.val ∈ ball k) : dist x ≤ k :=
    Nat.find_min' (hit x) hx
  let region (i : Fin n) : ℕ → Set X
    | 0 => A i
    | k + 1 => (f i ⁻¹' ball k) ∪ ((f i ∘ f i) ⁻¹' ball k)
  have hregion (i : Fin n) (k : ℕ) : MeasurableSet (region i k) := by
    cases k with
    | zero => exact hm i
    | succ k => exact (hf i (hball k)).union (((hf i).comp (hf i)) (hball k))
  have hlabel_exists (x : B) : ∃ i, x.val ∈ region i (dist x) := by
    have hx := hdist x
    cases h : dist x with
    | zero =>
      rw [h] at hx
      exact mem_iUnion.mp hx
    | succ k =>
      rw [h] at hx
      rcases hx with hball' | hnext
      · have hle := hmin x k hball'
        omega
      · exact mem_iUnion.mp hnext
  have hMeas (i : Fin n) : MeasurableSet {x : B | x.val ∈ region i (dist x)} := by
    have he : {x : B | x.val ∈ region i (dist x)} =
        ⋃ k : ℕ, (dist ⁻¹' {k}) ∩ (Subtype.val ⁻¹' region i k) := by
      ext x
      exact ⟨fun hx => mem_iUnion.mpr ⟨dist x, rfl, hx⟩,
        fun hx => by
          obtain ⟨k, (he : dist x = k), hy⟩ := mem_iUnion.mp hx
          change x.val ∈ region i (dist x)
          rw [he]
          exact hy⟩
    rw [he]
    exact MeasurableSet.iUnion fun k =>
      (hdMeas (measurableSet_singleton k)).inter (measurable_subtype_coe (hregion i k))
  let P (k : ℕ) (x : B) : Prop := ∃ i : Fin n, i.val = k ∧ x.val ∈ region i (dist x)
  have hP (k : ℕ) : MeasurableSet {x : B | P k x} := by
    by_cases hk : k < n
    · convert hMeas ⟨k, hk⟩ using 1
      ext x
      exact ⟨fun ⟨i, hi, hx⟩ => (Fin.ext hi : i = ⟨k, hk⟩) ▸ hx,
        fun hx => ⟨⟨k, hk⟩, rfl, hx⟩⟩
    · have he : {x : B | P k x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ⟨i, hi, _⟩ =>
        hk (hi ▸ i.isLt)
      rw [he]
      exact MeasurableSet.empty
  have hex (x : B) : ∃ k, P k x := by
    obtain ⟨i, hi⟩ := hlabel_exists x
    exact ⟨i.val, i, rfl, hi⟩
  let color (x : B) : Fin n := ⟨Nat.find (hex x), by
    obtain ⟨i, hi, _⟩ := Nat.find_spec (hex x)
    exact hi ▸ i.isLt⟩
  have hc : Measurable color := Digraph.measurable_map_of_fibers fun i => by
    have hh : Measurable (fun x => Nat.find (hex x)) := measurable_find hex hP
    convert hh (measurableSet_singleton i.val) using 1
    ext x
    change color x = i ↔ (color x).val = i.val
    exact ⟨congrArg Fin.val, Fin.ext⟩
  have hcSpec (x : B) : x.val ∈ region (color x) (dist x) := by
    obtain ⟨i, h, hx⟩ := Nat.find_spec (hex x)
    exact (Fin.ext h : i = color x) ▸ hx
  let step (i : Fin n) (x : B) : B := ⟨f i x.val, image_reached f hcycle i x.property⟩
  have step3 (i : Fin n) (x : B) : step i (step i (step i x)) = x :=
    Subtype.ext (hcycle i x.val)
  have step_ne_fixed (i : Fin n) (x : B) (hx : f i x.val ≠ x.val) :
      ∀ y : B, y = x ∨ y = step i x ∨ y = step i (step i x) → f i y.val ≠ y.val := by
    rintro y (rfl | rfl | rfl) h
    · exact hx h
    · exact hx (by
        have h' : f i (f i x.val) = f i x.val := h
        have h'' := congrArg (f i) h'
        rw [hcycle, h'] at h''
        exact h''.symm)
    · have h' : f i (f i (f i x.val)) = f i (f i x.val) := h
      rw [hcycle] at h'
      exact hx ((congrArg (f i) h').trans (hcycle i x.val))
  have c_seed (i : Fin n) (x : B) (hx : x.val ∈ A i) : color x = i := by
    have hz : dist x = 0 := Nat.eq_zero_of_le_zero (hmin x 0 (mem_iUnion.mpr ⟨i, hx⟩))
    have h := hcSpec x
    rw [hz] at h
    exact hd h hx
  have rank_progress (i : Fin n) (x : B) (h : color x = i) :
      x.val ∈ A i ∨ dist (step i x) < dist x ∨ dist (step i (step i x)) < dist x := by
    have hspec := hcSpec x
    rw [h] at hspec
    cases hd : dist x with
    | zero =>
      rw [hd] at hspec
      exact Or.inl hspec
    | succ k =>
      rw [hd] at hspec
      change f i x.val ∈ ball k ∨ f i (f i x.val) ∈ ball k at hspec
      rcases hspec with h | h
      · exact Or.inr (Or.inl (Nat.lt_succ_of_le (hmin (step i x) k h)))
      · exact Or.inr (Or.inr (Nat.lt_succ_of_le (hmin (step i (step i x)) k h)))
  have seed_conflict (i : Fin n) (x : B) (hx : f i x.val ≠ x.val)
      (hs : x.val ∈ A i) (hy : color (step i x) = i)
      (hz : color (step i (step i x)) = i) : False := by
    rcases hvalid i x.val hs with he | ⟨j, hj, hm | hm⟩
    · exact hx he
    · exact hj ((c_seed j (step i x) hm).symm.trans hy)
    · exact hj ((c_seed j (step i (step i x)) hm).symm.trans hz)
  refine ⟨color, hc, fun x i hfree h0 _ _ h1 h2 => ?_⟩
  have hp0 := rank_progress i x h0
  have hp1 := rank_progress i (step i x) h1
  have hp2 := rank_progress i (step i (step i x)) h2
  have he := step3 i x
  rw [he] at hp1 hp2
  rcases hp0 with hs | hp0
  · exact seed_conflict i x hfree hs h1 h2
  rcases hp1 with hs | hp1
  · exact seed_conflict i (step i x) (step_ne_fixed i x hfree _ (Or.inr (Or.inl rfl)))
      hs h2 (he.symm ▸ h0)
  rcases hp2 with hs | hp2
  · have he' := congrArg (step i) he
    exact seed_conflict i (step i (step i x))
      (step_ne_fixed i x hfree _ (Or.inr (Or.inr rfl))) hs (he.symm ▸ h0) (he'.symm ▸ h1)
  omega

/-- On the unreached invariant Borel subset every cyclic move is fixed-point free and
distinct from the other moves. Every Borel partition on that subset extends to the
whole space without creating a new monochromatic three-element factor orbit. -/
theorem exists_regular_domain [MeasurableSpace X] [StandardBorelSpace X]
    (hn : 0 < n) (hf : ∀ i, Measurable (f i)) (hcycle : ∀ i x, f i (f i (f i x)) = x) :
    ∃ U : Set X, MeasurableSet U ∧
      (∀ i x, x ∈ U → f i x ∈ U) ∧
      (∀ i x, x ∈ U → f i x ≠ x) ∧
      (∀ x ∈ U, Injective (fun i => f i x)) ∧
      ∀ c : U → Fin n, (∀ i, MeasurableSet (c ⁻¹' {i})) →
        ∃ d : X → Fin n, (∀ i, MeasurableSet (d ⁻¹' {i})) ∧
          (∀ x : U, d x.val = c x) ∧
          ∀ x i, f i x ≠ x → d x = i → d (f i x) = i →
            d (f i (f i x)) = i → x ∈ U := by
  classical
  obtain ⟨A, hm, hd, hvalid, hfixed, hcollide⟩ := exists_seeds f hn hf hcycle
  let B := reached f (occupied A)
  let U := Bᶜ
  have hBm : MeasurableSet B := reached_measurable f hf (MeasurableSet.iUnion hm)
  have hUm : MeasurableSet U := hBm.compl
  have hClosed (i : Fin n) (x : X) (hx : x ∈ U) : f i x ∈ U :=
    fun h => hx (preimage_reached f i h)
  have hNoFix (i : Fin n) (x : X) (hx : x ∈ U) : f i x ≠ x :=
    fun h => hx (used_subset_reached f _ (hfixed i x h))
  have hInj (x : X) (hx : x ∈ U) : Injective (fun i => f i x) := by
    intro i j he
    by_contra hn
    rcases hcollide i j x hn he with h | h
    · exact hx (used_subset_reached f _ h)
    · exact (hClosed i x hx) (used_subset_reached f _ h)
  obtain ⟨b, hbm, hb⟩ := exists_bad_label f hf hcycle A hm hd hvalid
  refine ⟨U, hUm, hClosed, hNoFix, hInj, fun c hc => ?_⟩
  let d (x : X) : Fin n := if hx : x ∈ B then b ⟨x, hx⟩ else c ⟨x, hx⟩
  have hdm (i : Fin n) : MeasurableSet (d ⁻¹' {i}) := by
    have he : (d ⁻¹' {i}) = (Subtype.val '' (b ⁻¹' {i})) ∪ (Subtype.val '' (c ⁻¹' {i})) := by
      ext x
      by_cases hx : x ∈ B
      · exact ⟨fun he => Or.inl ⟨⟨x, hx⟩, by simpa [d, hx] using (show d x = i from he), rfl⟩,
          fun he => by
            rcases he with ⟨y, hy, rfl⟩ | ⟨y, _, rfl⟩
            · simpa [d, y.property] using hy
            · exact (y.property hx).elim⟩
      · exact ⟨fun he => Or.inr ⟨⟨x, hx⟩, by simpa [d, hx] using (show d x = i from he), rfl⟩,
          fun he => by
            rcases he with ⟨y, _, rfl⟩ | ⟨y, hy, rfl⟩
            · exact (hx y.property).elim
            · simpa [d, show y.val ∉ B from y.property] using hy⟩
    rw [he]
    exact (hBm.subtype_image (hbm (measurableSet_singleton i))).union
      (hUm.subtype_image (hc i))
  refine ⟨d, hdm, (fun x => dif_neg x.property), fun x i hfree h0 h1 h2 hx => ?_⟩
  have hy : f i x ∈ B := image_reached f hcycle i hx
  have hz : f i (f i x) ∈ B := image_reached f hcycle i hy
  exact hb ⟨x, hx⟩ i hfree (by simpa [d, hx] using h0) hy hz
    (by simpa [d, hy] using h1) (by simpa [d, hz] using h2)

end BorelGraphMission.KernelSeeds
