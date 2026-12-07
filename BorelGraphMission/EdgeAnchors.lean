import BorelGraphMission.EdgeScaleCover
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! Coherent Borel choices of representatives for finite components. -/

namespace BorelGraphMission

open Function Set Relation MeasureTheory
open scoped Classical

universe u

section Minimize

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

def IsSectionMinimum (R : X → X → Prop) (x y : X) : Prop :=
  R x y ∧ ∀ z : X, R x z → embeddingReal X y ≤ embeddingReal X z

private theorem isSectionMinimum_unique {R : X → X → Prop} {x y z : X}
    (hy : IsSectionMinimum R x y) (hz : IsSectionMinimum R x z) : y = z :=
  (measurableEmbedding_embeddingReal X).injective (le_antisymm (hy.2 z hz.1) (hz.2 y hy.1))

private theorem isSectionMinimum_exists {R : X → X → Prop} {x : X}
    (hfin : {y | R x y}.Finite) (hne : ∃ y, R x y) : ∃ y, IsSectionMinimum R x y :=
  Set.exists_min_image _ (embeddingReal X) hfin hne

theorem isSectionMinimum_measurable {R : X → X → Prop}
    (hR : MeasurableSet {p : X × X | R p.1 p.2}) (hfin : ∀ x, {y | R x y}.Finite) :
    MeasurableSet {p : X × X | IsSectionMinimum R p.1 p.2} := by
  let Bad (p : X × X) (z : X) := R p.1 z ∧ embeddingReal X z < embeddingReal X p.2
  have hbad : MeasurableSet {p : X × X | ∃ z, Bad p z} :=
    measurableSet_exists_rel Bad
      (((measurable_fst.fst).prodMk measurable_snd) hR |>.inter
        (measurableSet_lt ((measurable_embeddingReal X).comp measurable_snd)
          ((measurable_embeddingReal X).comp measurable_fst.snd)))
      (fun p => (hfin p.1).subset (fun _ h => h.1) |>.countable)
  have he : {p : X × X | IsSectionMinimum R p.1 p.2} =
      {p : X × X | R p.1 p.2} \ {p : X × X | ∃ z, Bad p z} := by
    ext ⟨x,y⟩
    simp only [IsSectionMinimum, Bad, mem_setOf_eq, Set.mem_diff, not_exists, not_and, not_lt]
  rw [he]
  exact hR.diff hbad

noncomputable def sectionMinimum (R : X → X → Prop) (hfin : ∀ x, {y | R x y}.Finite)
    (x : X) : X :=
  if h : ∃ y, R x y then (isSectionMinimum_exists (hfin x) h).choose else x

theorem sectionMinimum_is_minimum {R : X → X → Prop} {hfin : ∀ x, {y | R x y}.Finite}
    {x : X} (h : ∃ y, R x y) : IsSectionMinimum R x (sectionMinimum R hfin x) := by
  unfold sectionMinimum
  rw [dif_pos h]
  exact (isSectionMinimum_exists (hfin x) h).choose_spec

theorem sectionMinimum_eq_default {R : X → X → Prop} {hfin : ∀ x, {y | R x y}.Finite}
    {x : X} (h : ¬∃ y, R x y) : sectionMinimum R hfin x = x := dif_neg h

theorem sectionMinimum_congr {R : X → X → Prop} {hfin : ∀ x, {y | R x y}.Finite}
    {x y : X} (hx : ∃ z, R x z) (he : ∀ z, R x z ↔ R y z) :
    sectionMinimum R hfin x = sectionMinimum R hfin y := by
  have hy : ∃ z, R y z := hx.imp (fun z hz => (he z).mp hz)
  have h := sectionMinimum_is_minimum (hfin := hfin) hy
  apply isSectionMinimum_unique (sectionMinimum_is_minimum hx)
  exact ⟨(he _).mpr h.1, fun z hz => h.2 z ((he z).mp hz)⟩

theorem sectionMinimum_measurable {R : X → X → Prop}
    (hR : MeasurableSet {p : X × X | R p.1 p.2}) (hfin : ∀ x, {y | R x y}.Finite) :
    Measurable (sectionMinimum R hfin) := by
  have hm := isSectionMinimum_measurable hR hfin
  intro T hT
  let P (x y : X) := IsSectionMinimum R x y ∧ y ∈ T
  have hP : MeasurableSet {x | ∃ y, P x y} :=
    measurableSet_exists_rel P (hm.inter (measurable_snd hT))
      (fun x => (hfin x).countable.mono (fun _ h => h.1.1))
  have hne : MeasurableSet {x | ∃ y, R x y} :=
    measurableSet_exists_rel R hR (fun x => (hfin x).countable)
  have he : sectionMinimum R hfin ⁻¹' T = {x | ∃ y, P x y} ∪ (T \ {x | ∃ y, R x y}) := by
    ext x
    by_cases hx : ∃ y, R x y
    · have hmin := sectionMinimum_is_minimum (hfin := hfin) hx
      constructor
      · intro ht
        exact .inl ⟨_,hmin,ht⟩
      · rintro (⟨y,hmy,hy⟩ | ⟨_,hn⟩)
        · change sectionMinimum R hfin x ∈ T
          exact (isSectionMinimum_unique hmy hmin) ▸ hy
        · exact (hn hx).elim
    · change sectionMinimum R hfin x ∈ T ↔ _
      rw [sectionMinimum_eq_default hx]
      constructor
      · exact fun ht => .inr ⟨ht,hx⟩
      · rintro (⟨_,hy,_⟩ | h)
        · exact (hx ⟨_,hy.1⟩).elim
        · exact h.1
  rw [he]
  exact hP.union (hT.diff hne)

end Minimize

namespace FreeBorelIntegerAction

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
variable {n : ℕ} (A : FreeBorelIntegerAction n X)

private def chains (A : FreeBorelIntegerAction n X) (r : ℕ) (S : Set X) : ℕ → X → X → Prop
  | 0 => Eq
  | k+1 => fun x y => ∃ z, chains A r S k x z ∧ A.WithinOn r S z y

omit [StandardBorelSpace X] in
private theorem chains_component {r : ℕ} {S : Set X} {x y : X} {k : ℕ} :
    A.chains r S k x y → y ∈ A.Component r S x := by
  induction k generalizing y with
  | zero =>
    intro h
    have he : x = y := h
    subst y
    exact ReflTransGen.refl
  | succ k ih =>
    rintro ⟨z,hxz,hzy⟩
    exact (ih hxz).tail hzy

omit [StandardBorelSpace X] in
private theorem component_chains {r : ℕ} {S : Set X} {x y : X}
    (h : y ∈ A.Component r S x) : ∃ k, A.chains r S k x y := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | tail _ hzy ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,_,hk,hzy⟩

private theorem chains_measurable (r : ℕ) {S : Set X} (hS : MeasurableSet S) (k : ℕ) :
    MeasurableSet {p : X × X | A.chains r S k p.1 p.2} := by
  induction k with
  | zero => exact measurableSet_eq_fun measurable_fst measurable_snd
  | succ k ih =>
    let R (p : X × X) (z : X) := A.chains r S k p.1 z ∧ A.WithinOn r S z p.2
    have hW : MeasurableSet {p : X × X | A.WithinOn r S p.1 p.2} :=
      (measurable_fst hS).inter ((measurable_snd hS).inter (A.within_measurable r))
    apply measurableSet_exists_rel R
      ((((measurable_fst.fst).prodMk measurable_snd) ih).inter
        (((measurable_snd).prodMk measurable_fst.snd) hW))
    exact fun p => (A.component_orbit_countable r S p.1).mono fun _ h => A.chains_component h.1

theorem component_measurable (r : ℕ) {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet {p : X × X | p.2 ∈ A.Component r S p.1} := by
  have h : {p : X × X | p.2 ∈ A.Component r S p.1} =
      ⋃ k, {p : X × X | A.chains r S k p.1 p.2} := by
    ext p
    exact ⟨fun h => mem_iUnion.mpr (A.component_chains h),
      fun h => (mem_iUnion.mp h).elim (fun _ h => A.chains_component h)⟩
  rw [h]
  exact MeasurableSet.iUnion (A.chains_measurable r hS)

def anchoredCandidates (R N : ℕ) (S : Set X) (x z : X) : Prop :=
  ∃ y ∈ S, A.Within N y x ∧ z ∈ A.Component R S y

theorem anchoredCandidates_measurable (R N : ℕ) {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet {p : X × X | A.anchoredCandidates R N S p.1 p.2} := by
  let P (p : X × X) (y : X) := y ∈ S ∧ A.Within N y p.1 ∧ p.2 ∈ A.Component R S y
  apply measurableSet_exists_rel P
    ((measurable_snd hS).inter ((((measurable_snd).prodMk measurable_fst.fst)
      (A.within_measurable N)).inter (((measurable_snd).prodMk measurable_fst.snd)
      (A.component_measurable R hS))))
  intro p
  exact (A.orbitBall_finite N p.1).countable.mono fun _ h => A.within_symm h.2.1

omit [StandardBorelSpace X] in
theorem anchoredCandidates_finite {R N : ℕ} (hRN : 2*N ≤ R) {S : Set X}
    (hfin : ∀ y ∈ S, (A.Component R S y).Finite) (x : X) :
    {z | A.anchoredCandidates R N S x z}.Finite := by
  by_cases hx : x ∈ A.vicinity N S
  · obtain ⟨y,hy,hyx⟩ := hx
    refine (hfin y hy).subset ?_
    intro z hz
    obtain ⟨w,hw,hwx,hz⟩ := hz
    have hyw := A.within_mono (by omega : N+N ≤ R) (A.within_add hyx (A.within_symm hwx))
    exact (A.component_of_withinOn ⟨hy,hw,hyw⟩).trans hz
  · refine Set.finite_empty.subset ?_
    rintro _ ⟨y,hy,hyx,_⟩
    exact (hx ⟨y,hy,hyx⟩).elim

noncomputable def anchor {R N : ℕ} (hRN : 2*N ≤ R) {S : Set X}
    (hfin : ∀ y ∈ S, (A.Component R S y).Finite) (x : X) : X :=
  sectionMinimum (A.anchoredCandidates R N S) (A.anchoredCandidates_finite hRN hfin) x

theorem anchor_measurable {R N : ℕ} (hRN : 2*N ≤ R) {S : Set X}
    (hSm : MeasurableSet S) (hfin : ∀ y ∈ S, (A.Component R S y).Finite) :
    Measurable (A.anchor hRN hfin) :=
  sectionMinimum_measurable (A.anchoredCandidates_measurable R N hSm)
    (A.anchoredCandidates_finite hRN hfin)

theorem anchor_orbit {R N : ℕ} (hRN : 2*N ≤ R) {S : Set X}
    (hfin : ∀ y ∈ S, (A.Component R S y).Finite) (x : X) :
    ∃ a : Fin n → ℤ, A.act a (A.anchor hRN hfin x) = x := by
  by_cases hx : ∃ y, A.anchoredCandidates R N S x y
  · obtain ⟨y,hy,hyx,ha⟩ := (sectionMinimum_is_minimum
      (hfin := A.anchoredCandidates_finite hRN hfin) hx).1
    obtain ⟨b,hb⟩ := A.component_subset_orbit R S y ha
    obtain ⟨c,_,hc⟩ := hyx
    refine ⟨c + -b,?_⟩
    change A.act (c + -b) (sectionMinimum (A.anchoredCandidates R N S)
      (A.anchoredCandidates_finite hRN hfin) x) = x
    rw [A.add_act, ← hb, A.act_neg_left, hc]
  · exact ⟨0, by rw [anchor, sectionMinimum_eq_default hx, A.zero_act]⟩

theorem anchor_congr_near {R N : ℕ} (hRN : 2*N ≤ R) (hRN' : 2*N+1 ≤ R) {S : Set X}
    (hfin : ∀ y ∈ S, (A.Component R S y).Finite)
    {x y : X} (hx : x ∈ A.vicinity N S) (hy : y ∈ A.vicinity N S) (hxy : A.Within 1 x y) :
    A.anchor hRN hfin x = A.anchor hRN hfin y := by
  have advance {x y : X} (hy : y ∈ A.vicinity N S) (hxy : A.Within 1 x y) {z : X}
      (h : A.anchoredCandidates R N S x z) : A.anchoredCandidates R N S y z := by
    obtain ⟨p,hp,hpx,hz⟩ := h
    obtain ⟨q,hq,hqy⟩ := hy
    have hqp := A.within_mono (by omega : N+1+N ≤ R)
      (A.within_add (A.within_add hqy (A.within_symm hxy)) (A.within_symm hpx))
    exact ⟨q,hq,hqy,(A.component_of_withinOn ⟨hq,hp,hqp⟩).trans hz⟩
  obtain ⟨p,hp,hpx⟩ := hx
  exact sectionMinimum_congr ⟨p,p,hp,hpx,ReflTransGen.refl⟩
    (fun _ => ⟨advance hy hxy, advance ⟨p,hp,hpx⟩ (A.within_symm hxy)⟩)

end FreeBorelIntegerAction

end BorelGraphMission
