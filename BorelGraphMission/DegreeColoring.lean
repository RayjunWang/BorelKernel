import BorelGraphMission.CountableProjection
import Mathlib.Order.Disjointed
import Mathlib.Data.Finset.Max

set_option autoImplicit false

namespace BorelGraphMission

open Set Function

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

private theorem measurableAdj (D : Digraph X) (hD : D.IsBorel) :
    MeasurableSet {z : X × X | D.Adj z.1 z.2} :=
  hD.union (measurable_swap hD)

private theorem independentPartition (D : Digraph X) (hD : D.IsBorel)
    (hFinite : ∀ x : X, {y | D.Adj x y}.Finite) :
    ∃ A : ℕ → Set X, (∀ i, MeasurableSet (A i)) ∧
      (∀ i, D.IsIndependent (A i)) ∧
      (∀ x : X, ∃ i, x ∈ A i) ∧ Pairwise (Disjoint on A) := by
  classical
  obtain ⟨U, hUm, hSep⟩ :=
    exists_seq_separating X MeasurableSet.univ (univ : Set X)
  let signature (n : ℕ) (x : X) (i : Fin n) : Bool := decide (x ∈ U i)
  have hSig (n : ℕ) (s : Fin n → Bool) :
      MeasurableSet {x | signature n x = s} := by
    have hset : {x | signature n x = s} =
        ⋂ i : Fin n, {x | signature n x i = s i} := by
      ext x
      simp [funext_iff]
    rw [hset]
    refine MeasurableSet.iInter fun i => ?_
    cases hs : s i
    · convert (hUm i).compl using 1
      ext x
      by_cases hx : x ∈ U i <;> simp [signature, hs, hx]
    · simpa [signature, hs] using hUm i
  let classes (a : Σ n : ℕ, Fin n → Bool) : Set X :=
    {x | signature a.1 x = a.2 ∧ ∀ y, D.Adj x y → signature a.1 y ≠ a.2}
  have hClass (a : Σ n : ℕ, Fin n → Bool) : MeasurableSet (classes a) := by
    have hProjection := measurableSet_exists_rel
      (fun x y => D.Adj x y ∧ signature a.1 y = a.2)
      ((measurableAdj D hD).inter (measurable_snd (hSig a.1 a.2)))
      (fun x => (hFinite x).countable.mono fun _ hy => hy.1)
    convert (hSig a.1 a.2).inter hProjection.compl using 1
    ext x
    simp [classes]
  have hCover (x : X) : ∃ a, x ∈ classes a := by
    have hDiff (y : {y | D.Adj x y}) :
        ∃ i : ℕ, (x ∈ U i) ≠ (y.val ∈ U i) := by
      by_contra! hn
      have hxy := hSep x (mem_univ _) y.val (mem_univ _) fun i => iff_of_eq (hn i)
      rcases y.property with h | h
      · exact D.loopless x (by simpa only [hxy] using h)
      · exact D.loopless x (by simpa only [hxy] using h)
    letI := (hFinite x).fintype
    choose index hIndex using hDiff
    let n : ℕ := Finset.univ.sup index + 1
    refine ⟨⟨n, signature n x⟩, rfl, ?_⟩
    intro y hy heq
    let z : {y | D.Adj x y} := ⟨y, hy⟩
    have hi : index z < n := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ z))
    have hs := congrFun heq ⟨index z, hi⟩
    exact hIndex z (propext (by simpa [signature, z, decide_eq_decide, iff_comm] using hs))
  have hInd (a : Σ n : ℕ, Fin n → Bool) : D.IsIndependent (classes a) := by
    intro x y hx hy hxy
    exact hx.2 y (Or.inl hxy) hy.1
  obtain ⟨codes, hCodes⟩ := exists_surjective_nat (Σ n : ℕ, Fin n → Bool)
  let C : ℕ → Set X := fun i => classes (codes i)
  let A : ℕ → Set X := disjointed C
  refine ⟨A, ?_, ?_, ?_, disjoint_disjointed C⟩
  · intro i
    rw [show A i = C i ∩ ⋂ j < i, (C j)ᶜ from disjointed_eq_inter_compl C i]
    exact (hClass _).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hClass _).compl)
  · intro i x y hx hy
    exact hInd _ (disjointed_subset C i hx) (disjointed_subset C i hy)
  · intro x
    obtain ⟨a, ha⟩ := hCover x
    obtain ⟨j, rfl⟩ := hCodes a
    have hx : x ∈ ⋃ i, C i := mem_iUnion.mpr ⟨j, ha⟩
    rw [← iUnion_disjointed] at hx
    exact mem_iUnion.mp hx

private noncomputable def chooseColor {d : ℕ} (P : Fin (d + 1) → Prop)
    (hP : ∃ a, P a) : Fin (d + 1) := by
  classical
  exact (Finset.univ.filter P).min'
    (let ⟨a, ha⟩ := hP
     ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩)

private theorem chooseColor_spec {d : ℕ} (P : Fin (d + 1) → Prop)
    (hP : ∃ a, P a) (a : Fin (d + 1)) :
    chooseColor P hP = a ↔ P a ∧ ∀ b < a, ¬ P b := by
  classical
  unfold chooseColor
  have hm := Finset.min'_mem (Finset.univ.filter P)
    (let ⟨a, ha⟩ := hP
     ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩)
  constructor
  · intro he
    rw [he] at hm
    refine ⟨(Finset.mem_filter.mp hm).2, fun b hb hPb => ?_⟩
    have hle := Finset.min'_le (Finset.univ.filter P) b (Finset.mem_filter.mpr ⟨by simp, hPb⟩)
    rw [he] at hle
    exact (not_lt_of_ge hle) hb
  · rintro ⟨ha, hLower⟩
    apply le_antisymm (Finset.min'_le _ a (Finset.mem_filter.mpr ⟨by simp, ha⟩))
    exact le_of_not_gt fun h => hLower _ h (Finset.mem_filter.mp hm).2

variable {d : ℕ}

private theorem greedyStep (D : Digraph X) (hD : D.IsBorel)
    (hDegree : ∀ x : X, {y | D.Adj x y}.encard ≤ d) (S : Set X)
    (hS : MeasurableSet S) (f : X → Fin (d + 1))
    (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) :
    ∃ g : X → Fin (d + 1), (∀ a, MeasurableSet (g ⁻¹' {a})) ∧
      ∀ x y, y ∈ S → D.Adj x y → g x ≠ f y := by
  classical
  let P (x : X) (a : Fin (d + 1)) := ¬ ∃ y ∈ S, D.Adj x y ∧ f y = a
  have hFinite (x : X) := Set.finite_of_encard_le_coe (hDegree x)
  have hAvailable (x : X) : ∃ a, P x a := by
    let neighbors := (hFinite x).toFinset
    have hcard : neighbors.card ≤ d := by
      have hx := hDegree x
      rw [(hFinite x).encard_eq_coe_toFinset_card] at hx
      exact_mod_cast hx
    have hlt : (neighbors.image f).card < (Finset.univ : Finset (Fin (d + 1))).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (Finset.card_image_le.trans hcard)
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨a, ?_⟩
    rintro ⟨y, _, hy, rfl⟩
    exact ha (Finset.mem_image.mpr ⟨y, (hFinite x).mem_toFinset.mpr hy, rfl⟩)
  let g (x : X) := chooseColor (P x) (hAvailable x)
  have hP (a : Fin (d + 1)) : MeasurableSet {x | P x a} := by
    have hm := measurableSet_exists_rel (fun x y => y ∈ S ∧ D.Adj x y ∧ f y = a)
      ((measurable_snd hS).inter ((measurableAdj D hD).inter (measurable_snd (hf a))))
      (fun x => (hFinite x).countable.mono fun _ hy => hy.2.1)
    exact hm.compl
  refine ⟨g, ?_, ?_⟩
  · intro a
    convert (hP a).inter (MeasurableSet.iInter fun b : Fin (d + 1) =>
      MeasurableSet.iInter fun _ : b < a => (hP b).compl) using 1
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_setOf_eq, mem_iInter, mem_compl_iff]
    exact chooseColor_spec (P x) (hAvailable x) a
  · intro x y hy hAdj heq
    have hUse := ((chooseColor_spec (P x) (hAvailable x) (g x)).mp rfl).1
    exact hUse ⟨y, hy, hAdj, heq.symm⟩

/-- A Borel graph of degree bounded by d admits a Borel (d+1)-coloring. -/
theorem kst_borelColoring_of_degreeBound {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (D : Digraph X) (hBorel : D.IsBorel) (d : ℕ)
    (hDegree : ∀ x : X, ({y : X | D.Adj x y} : Set X).encard ≤ d) :
    D.HasColoring (d + 1) := by
  classical
  obtain ⟨A, hAm, hAi, hCover, hDisj⟩ :=
    independentPartition D hBorel (fun x => Set.finite_of_encard_le_coe (hDegree x))
  let prev (i : ℕ) : Set X := ⋃ j : ℕ, ⋃ (_ : j < i), A j
  have hPrev (i : ℕ) : MeasurableSet (prev i) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hAm j
  let C := {f : X → Fin (d + 1) // ∀ a, MeasurableSet (f ⁻¹' {a})}
  let chooseStep (i : ℕ) (f : C) :=
    greedyStep D hBorel hDegree (prev i) (hPrev i) f.val f.property
  let update (i : ℕ) (f : C) : C := by
    let g := (chooseStep i f).choose
    refine ⟨(A i).piecewise g f.val, fun a => ?_⟩
    have he : (A i).piecewise g f.val ⁻¹' {a} =
        (A i ∩ g ⁻¹' {a}) ∪ ((A i)ᶜ ∩ f.val ⁻¹' {a}) := by
      ext x
      by_cases hx : x ∈ A i <;> simp [Set.piecewise, hx]
    rw [he]
    exact ((hAm i).inter ((chooseStep i f).choose_spec.1 a)).union
      ((hAm i).compl.inter (f.property a))
  let stages : ℕ → C := Nat.rec ⟨fun _ => 0, fun _ => measurable_const (MeasurableSet.singleton _)⟩
    update
  have hFixed (x : X) (i : ℕ) (hi : x ∈ A i) (j : ℕ) (hj : i + 1 ≤ j) :
      (stages j).val x = (stages (i + 1)).val x := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases heq : i = j
      · subst j
        rfl
      · have hx : x ∉ A j := fun hx => (Set.disjoint_left.mp (hDisj heq)) hi hx
        change (A j).piecewise (chooseStep j (stages j)).choose (stages j).val x = _
        rw [Set.piecewise_eq_of_notMem _ _ _ hx]
        exact ih (by omega)
  let index (x : X) := (hCover x).choose
  have hIndex (x : X) : x ∈ A (index x) := (hCover x).choose_spec
  have hIndexEq (x : X) (i : ℕ) : x ∈ A i ↔ index x = i := by
    constructor
    · intro hi
      by_contra hn
      exact Set.disjoint_left.mp (hDisj hn) (hIndex x) hi
    · intro hi
      exact hi ▸ hIndex x
  let f (x : X) := (stages (index x + 1)).val x
  have hValue (x : X) (i : ℕ) (hi : x ∈ A i) :
      f x = (stages (i + 1)).val x := by
    simp only [f, (hIndexEq x i).mp hi]
  refine ⟨f, ?_, ?_⟩
  · intro a
    have he : f ⁻¹' {a} = ⋃ i, A i ∩ (stages (i + 1)).val ⁻¹' {a} := by
      ext x
      constructor
      · intro hx
        exact mem_iUnion.mpr ⟨index x, hIndex x, hx⟩
      · intro hx
        obtain ⟨i, hi, ha⟩ := mem_iUnion.mp hx
        change f x = a
        rw [hValue x i hi]
        exact ha
    rw [he]
    exact MeasurableSet.iUnion fun i => (hAm i).inter ((stages (i + 1)).property a)
  · have hLater (x y : X) (hAdj : D.Adj x y) (hlt : index y < index x) : f x ≠ f y := by
      have hy : y ∈ prev (index x) := mem_iUnion.mpr ⟨index y, mem_iUnion.mpr ⟨hlt, hIndex y⟩⟩
      have h := (chooseStep (index x) (stages (index x))).choose_spec.2 x y hy hAdj
      have hx : f x = (chooseStep (index x) (stages (index x))).choose x := by
        change (A (index x)).piecewise _ _ x = _
        exact Set.piecewise_eq_of_mem _ _ _ (hIndex x)
      rw [hx]
      exact h.trans_eq (hFixed y (index y) (hIndex y) (index x) hlt)
    intro x y hxy
    rcases lt_trichotomy (index x) (index y) with hl | he | hg
    · exact Ne.symm (hLater y x (Or.inr hxy) hl)
    · exact (hAi (index x) (hIndex x) (he.symm ▸ hIndex y) hxy).elim
    · exact hLater x y (Or.inl hxy) hg

end BorelGraphMission
