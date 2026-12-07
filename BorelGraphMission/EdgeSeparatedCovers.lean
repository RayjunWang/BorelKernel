import BorelGraphMission.EdgeSeparation
import Mathlib.Data.List.Range

/-! Bounded multicolor covers yield Borel asymptotic separation index at most one.
This is the construction of Conley, Jackson, Marks, Seward, and Tucker-Drob
in *Borel asymptotic dimension and hyperfinite equivalence relations*,
Lemmas 4.5 and 4.7 and Theorem 4.8(a). -/

namespace BorelGraphMission.FreeBorelIntegerAction

open Function Set Relation
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] {n : ℕ} (A : FreeBorelIntegerAction n X)

private def scaleSaturation (a : ℕ → ℕ) (V : ℕ → Set X) (i : ℕ) (T : Set X) : Set X :=
  A.saturation (2*a i) (A.vicinity (2*a i) (V i)) T

private def applySaturations (a : ℕ → ℕ) (V : ℕ → Set X)
    (indices : List ℕ) (T : Set X) : Set X :=
  indices.foldr (A.scaleSaturation a V) T

private theorem applySaturations_extensive (a : ℕ → ℕ) (V : ℕ → Set X)
    (indices : List ℕ) (T : Set X) : T ⊆ A.applySaturations a V indices T := by
  induction indices with
  | nil => exact Subset.rfl
  | cons i is ih =>
    exact ih.trans (A.saturation_extensive _ _ _)

private theorem applySaturations_upper (a b : ℕ → ℕ) (V : ℕ → Set X)
    (hV : ∀ i, A.BoundedComponents (6*a i) (V i) (b i))
    (indices : List ℕ) (T : Set X) :
    A.applySaturations a V indices T ⊆
      A.vicinity ((indices.map (fun i => 4*a i + b i)).sum) T := by
  induction indices with
  | nil => exact A.subset_vicinity 0 T
  | cons i is ih =>
    have hv : A.BoundedComponents (2*a i) (A.vicinity (2*a i) (V i)) (4*a i+b i) := by
      have h : A.BoundedComponents (2*a i) (A.vicinity (2*a i) (V i))
          ((2*a i) + b i + (2*a i)) :=
        A.boundedComponents_vicinity Subset.rfl (by simpa [show (2*a i)+(2*a i)+(2*a i) = 6*a i by omega] using hV i)
      simpa only [show (2*a i)+b i+(2*a i) = 4*a i+b i by omega] using h
    have hsub := (A.saturation_subset_vicinity hv (A.applySaturations a V is T)).trans
      ((A.vicinity_mono le_rfl ih).trans (A.vicinity_vicinity_subset _ _ _))
    simpa only [applySaturations, List.foldr_cons, scaleSaturation, List.map_cons, List.sum_cons,
      Nat.add_comm (4*a i+b i)] using hsub

private theorem applySaturations_measurable (a : ℕ → ℕ) (V : ℕ → Set X)
    (hV : ∀ i, MeasurableSet (V i)) (indices : List ℕ) {T : Set X}
    (hT : MeasurableSet T) : MeasurableSet (A.applySaturations a V indices T) := by
  induction indices with
  | nil => exact hT
  | cons i is ih =>
    exact A.saturation_measurable _ (A.vicinity_measurable _ (hV i)) ih

private theorem inflate_sequence (a b r : ℕ → ℕ) (V : ℕ → Set X)
    (hVm : ∀ i, MeasurableSet (V i)) (hV : ∀ i, A.BoundedComponents (6*a i) (V i) (b i))
    (ha : ∀ i, r i + ((List.range i).map (fun j => 4*a j + b j)).sum ≤ a i) :
    ∃ U : ℕ → Set X,
      (∀ i, MeasurableSet (U i)) ∧ (∀ i, V i ⊆ U i) ∧
      (∀ i, A.BoundedComponents (r i) (U i) (a i+b i+a i)) ∧
      (∀ i j, i < j → ∀ x ∈ U i,
        A.OrbitBall (r i) x ⊆ U j ∨ Disjoint (A.OrbitBall (r i) x) (U j)) := by
  let U (j : ℕ) := A.applySaturations a V (List.range j) (V j)
  have hUi (i : ℕ) : U i ⊆ A.vicinity (a i) (V i) := by
    exact (A.applySaturations_upper a b V hV (List.range i) (V i)).trans
      (A.vicinity_mono (by have h := ha i; omega) Subset.rfl)
  refine ⟨U,fun j => A.applySaturations_measurable a V hVm _ (hVm j),
    fun j => A.applySaturations_extensive a V _ _, ?_, ?_⟩
  · intro i
    exact A.boundedComponents_vicinity (hUi i)
      (A.boundedComponents_mono (hV i) Subset.rfl (by have h := ha i; omega) le_rfl)
  · intro i j hij x hx
    let rest := List.range' (i+1) (j-(i+1))
    let T := A.applySaturations a V rest (V j)
    let B := A.vicinity (2*a i) (V i)
    let W := A.saturation (2*a i) B T
    have hdecomp : U j = A.applySaturations a V (List.range i) W := by
      have h : List.range j = List.range i ++ i :: rest := by
        change List.range j = List.range i ++ i :: List.range' (i+1) (j-(i+1))
        simp only [← List.range'_succ, List.range_eq_range']
        have hj : i + (j-(i+1)+1) = j := by omega
        simpa only [Nat.zero_add, hj] using
          (List.range'_append_1 (s := 0) (m := i) (n := j-(i+1)+1)).symm
      simpa only [U, applySaturations, List.foldr_append, List.foldr_cons, W, B, T,
        scaleSaturation] using congrArg
          (fun l => l.foldr (A.scaleSaturation a V) (V j)) h
    have hBa : A.OrbitBall (a i) x ⊆ B := by
      intro y hxy
      obtain ⟨z,hz,hzx⟩ := hUi i hx
      exact ⟨z,hz,A.within_mono (by omega) (A.within_add hzx hxy)⟩
    have hcomponent {y z : X} (hy : y ∈ A.OrbitBall (a i) x)
        (hz : z ∈ A.OrbitBall (a i) x) : z ∈ A.Component (2*a i) B y :=
      A.component_of_withinOn ⟨hBa hy,hBa hz,
        A.within_mono (by omega) (A.within_add (A.within_symm hy) hz)⟩
    have hr : r i ≤ a i := by have h := ha i; omega
    by_cases hmeet : ∃ y ∈ A.OrbitBall (a i) x, y ∈ W
    · obtain ⟨y,hy,hyW⟩ := hmeet
      left
      intro z hz
      rw [hdecomp]
      exact A.applySaturations_extensive a V _ _ (A.component_absorbed_by_saturation hyW (hBa hy)
        (hcomponent hy (A.within_mono hr hz)))
    · right
      rw [Set.disjoint_left]
      intro z hz hzU
      rw [hdecomp] at hzU
      obtain ⟨y,hy,hz'⟩ := A.applySaturations_upper a b V hV (List.range i) W hzU
      exact hmeet ⟨y,A.within_mono (ha i) (A.within_add hz (A.within_symm hz')),hy⟩

structure ScaleCover (r q : ℕ) where
  carrier : Fin q → Set X
  bound : ℕ
  measurable : ∀ j, MeasurableSet (carrier j)
  cover : ∀ x, ∃ j, x ∈ carrier j
  bounded : ∀ j, A.BoundedComponents r (carrier j) bound

private theorem make_separated_scale_covers {q : ℕ} (C : ∀ t : ℕ, A.ScaleCover t q) (r : ℕ → ℕ) :
    ∃ U : ℕ → Fin q → Set X, ∃ b : ℕ → ℕ,
      (∀ i j, MeasurableSet (U i j)) ∧
      (∀ i x, ∃ j, x ∈ U i j) ∧
      (∀ i j, A.BoundedComponents (r i) (U i j) (b i)) ∧
      (∀ i m, i < m → ∀ j x, x ∈ U i j →
        A.OrbitBall (r i) x ⊆ U m j ∨ Disjoint (A.OrbitBall (r i) x) (U m j)) := by
  let a : ℕ → ℕ := Nat.rec (r 0) (fun j v => v + (4*v + (C (6*v)).bound) + r (j+1))
  let b (i : ℕ) := (C (6*a i)).bound
  have ha (i : ℕ) : r i + ((List.range i).map (fun j => 4*a j + b j)).sum ≤ a i := by
    induction i with
    | zero => simp [a]
    | succ i ih =>
      have he : a (i+1) = a i + (4*a i + b i) + r (i+1) := rfl
      rw [he, List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      omega
  have ex (j : Fin q) := A.inflate_sequence a b r (fun i => (C (6*a i)).carrier j)
    (fun i => (C (6*a i)).measurable j) (fun i => (C (6*a i)).bounded j) ha
  choose V hVm hVcov hVb hVsep using ex
  exact ⟨fun i j => V j i, fun i => a i+b i+a i, fun i j => hVm j i,
    (fun i x => (C (6*a i)).cover x |>.imp (fun j hj => hVcov j i hj)),
    fun i j => hVb j i, fun i m him j x hx => hVsep j i m him x hx⟩

private def frequentColor {q : ℕ} (U : ℕ → Fin q → Set X) (j : Fin q) : Set X :=
  {x | ∀ i : ℕ, ∃ m : ℕ, i ≤ m ∧ x ∈ U m j}

private theorem frequentColor_measurable {q : ℕ} {U : ℕ → Fin q → Set X}
    (hU : ∀ i j, MeasurableSet (U i j)) (j : Fin q) : MeasurableSet (frequentColor U j) := by
  have h : frequentColor U j = ⋂ i : ℕ, ⋃ m : ℕ, ⋃ _ : i ≤ m, U m j := by
    ext x
    simp [frequentColor]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun _ => hU m j

omit [MeasurableSpace X] in
private theorem frequentColor_exists {q : ℕ} {U : ℕ → Fin q → Set X}
    (hU : ∀ i x, ∃ j, x ∈ U i j) (x : X) : ∃ j, x ∈ frequentColor U j := by
  by_contra! h
  have h' (j : Fin q) : ∃ i : ℕ, ∀ m : ℕ, i ≤ m → x ∉ U m j := by
    simpa only [frequentColor, Set.mem_setOf_eq, not_forall, not_exists, not_and] using h j
  choose i hi using h'
  obtain ⟨j,hj⟩ := hU (Finset.univ.sup i) x
  exact hi j _ (Finset.le_sup (Finset.mem_univ j)) hj

private def leastFrequentColor {q : ℕ} (U : ℕ → Fin q → Set X) (j : Fin q) : Set X :=
  frequentColor U j \ ⋃ l : Fin q, ⋃ _ : l < j, frequentColor U l

private theorem leastFrequentColor_measurable {q : ℕ} {U : ℕ → Fin q → Set X}
    (hU : ∀ i j, MeasurableSet (U i j)) (j : Fin q) : MeasurableSet (leastFrequentColor U j) :=
  (frequentColor_measurable hU j).diff (MeasurableSet.iUnion fun l =>
    MeasurableSet.iUnion fun _ => frequentColor_measurable hU l)

omit [MeasurableSpace X] in
private theorem leastFrequentColor_exists {q : ℕ} {U : ℕ → Fin q → Set X}
    (hU : ∀ i x, ∃ j, x ∈ U i j) (x : X) : ∃ j, x ∈ leastFrequentColor U j := by
  let J := Finset.univ.filter fun j => x ∈ frequentColor U j
  have hJ : J.Nonempty := by
    obtain ⟨j,hj⟩ := frequentColor_exists hU x
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩⟩
  let j := J.min' hJ
  refine ⟨j,(Finset.mem_filter.mp (Finset.min'_mem J hJ)).2,?_⟩
  simp only [mem_iUnion, not_exists]
  intro l hlt hl
  exact (not_lt_of_ge (Finset.min'_le J l (Finset.mem_filter.mpr
    ⟨Finset.mem_univ l,hl⟩))) hlt

omit [MeasurableSpace X] in
private theorem leastFrequentColor_unique {q : ℕ} {U : ℕ → Fin q → Set X} {x : X}
    {j l : Fin q} (hj : x ∈ leastFrequentColor U j) (hl : x ∈ leastFrequentColor U l) : j = l := by
  rcases lt_trichotomy j l with h | he | h
  · exact (hl.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨h,hj.1⟩⟩)).elim
  · exact he
  · exact (hj.2 (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨h,hl.1⟩⟩)).elim

variable [StandardBorelSpace X]

theorem two_borel_parts_of_scaleCovers {q : ℕ} (C : ∀ t : ℕ, A.ScaleCover t q) (r : ℕ) :
    ∃ S : Set X, MeasurableSet S ∧
      (∀ x ∈ S, (A.Component r S x).Finite) ∧
      ∀ x ∈ Sᶜ, (A.Component r Sᶜ x).Finite := by
  let radius (i : ℕ) := 4*r+i
  obtain ⟨U,b,hUm,hUc,hUb,hUsep⟩ := A.make_separated_scale_covers C radius
  have frequentBalls {j : Fin q} {x : X} (hx : x ∈ frequentColor U j) (s p : ℕ) :
      ∃ m ≥ p, A.OrbitBall s x ⊆ U m j := by
    obtain ⟨i,his,hi⟩ := hx s
    obtain ⟨m,hm,hx'⟩ := hx (max p (i+1))
    rcases hUsep i m (by omega) j x hi with h | h
    · exact ⟨m,by omega,fun _ hy => h (A.within_mono (by dsimp [radius]; omega) hy)⟩
    · exact (Set.disjoint_left.mp h (A.within_refl _ _) hx').elim
  have freq_invariant {s : ℕ} {x y : X} (hxy : A.Within s x y) (j : Fin q) :
      x ∈ frequentColor U j ↔ y ∈ frequentColor U j := by
    have himp {x y : X} (hxy : A.Within s x y) (hx : x ∈ frequentColor U j) :
        y ∈ frequentColor U j := by
      intro p
      obtain ⟨m,hm,h⟩ := frequentBalls hx s p
      exact ⟨m,hm,h hxy⟩
    exact ⟨himp hxy, himp (A.within_symm hxy)⟩
  have least_invariant {s : ℕ} {x y : X} (hxy : A.Within s x y) (j : Fin q) :
      x ∈ leastFrequentColor U j ↔ y ∈ leastFrequentColor U j := by
    have himp {x y : X} (hxy : A.Within s x y) (hx : x ∈ leastFrequentColor U j) :
        y ∈ leastFrequentColor U j := by
      refine ⟨(freq_invariant hxy j).mp hx.1,?_⟩
      rintro hy
      obtain ⟨l,hl⟩ := mem_iUnion.mp hy
      obtain ⟨hlt,hy⟩ := mem_iUnion.mp hl
      exact hx.2 (mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨hlt,(freq_invariant hxy l).mpr hy⟩⟩)
    exact ⟨himp hxy,himp (A.within_symm hxy)⟩
  let V (i : ℕ) := ⋃ j : Fin q, leastFrequentColor U j ∩ U i j
  apply A.two_borel_parts_of_separated_covers r V
  · intro i
    exact MeasurableSet.iUnion fun j => (leastFrequentColor_measurable hUm j).inter (hUm i j)
  · intro i
    refine ⟨b i, ?_⟩
    intro x hx y hy
    obtain ⟨j,hj,hx'⟩ := mem_iUnion.mp hx
    have hf : y ∈ leastFrequentColor U j ∧ y ∈ A.Component (3*r) (U i j) x := by
      induction hy with
      | refl => exact ⟨hj,ReflTransGen.refl⟩
      | tail _ h ih =>
        have h'y := (least_invariant h.2.2 j).mp ih.1
        obtain ⟨k,hk,hk'⟩ := mem_iUnion.mp h.2.1
        have he := leastFrequentColor_unique h'y hk
        subst k
        exact ⟨h'y,ih.2.tail ⟨A.component_target_mem hx' ih.2,hk',h.2.2⟩⟩
    exact A.within_mono le_rfl
      (hUb i j x hx' (A.component_mono (by dsimp [radius]; omega) Subset.rfl x hf.2))
  · intro x
    obtain ⟨j,hj⟩ := leastFrequentColor_exists hUc x
    obtain ⟨m,_,hm⟩ := frequentBalls hj.1 r 0
    exact ⟨m,fun y hy => mem_iUnion.mpr ⟨j,(least_invariant hy j).mp hj,hm hy⟩⟩
  · intro i m him x hx
    obtain ⟨j,hj,hx'⟩ := mem_iUnion.mp hx
    rcases hUsep i m him j x hx' with h | h
    · exact .inl (fun y hy => mem_iUnion.mpr ⟨j,(least_invariant hy j).mp hj,
        h (A.within_mono (by dsimp [radius]; omega) hy)⟩)
    · right
      rw [Set.disjoint_left]
      intro y hy hyV
      obtain ⟨k,hk,hk'⟩ := mem_iUnion.mp hyV
      have he := leastFrequentColor_unique ((least_invariant hy j).mp hj) hk
      subst k
      exact Set.disjoint_left.mp h (A.within_mono (by dsimp [radius]; omega) hy) hk'

end BorelGraphMission.FreeBorelIntegerAction
