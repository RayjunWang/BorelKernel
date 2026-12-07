import BorelGraphMission.EdgeCore
import BorelGraphMission.CountableProjection
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! Finite Borel sections can be counted and ranked by a Borel linear order. -/

namespace BorelGraphMission

open Function Set MeasureTheory

universe u v

theorem measurable_sectionNcard {X : Type u} {Y : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (R : X → Y → Prop) (hR : MeasurableSet {p : X × Y | R p.1 p.2})
    (hfin : ∀ x, {y | R x y}.Finite) :
    Measurable (fun x => ({y | R x y} : Set Y).ncard) := by
  classical
  have hthreshold (m : ℕ) : MeasurableSet {x | m ≤ ({y | R x y} : Set Y).ncard} := by
    let W (x : X) (s : Fin m → Y) := (∀ i, R x (s i)) ∧ Injective s
    have hW : MeasurableSet {p : X × (Fin m → Y) | W p.1 p.2} := by
      have hcoords : MeasurableSet {p : X × (Fin m → Y) | ∀ i, R p.1 (p.2 i)} := by
        simpa only [Set.setOf_forall] using
          MeasurableSet.iInter (fun i : Fin m =>
            (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)) hR)
      have hinj : MeasurableSet {p : X × (Fin m → Y) | Injective p.2} := by
        change MeasurableSet {p : X × (Fin m → Y) |
          ∀ i j : Fin m, p.2 i = p.2 j → i = j}
        simp only [Set.setOf_forall]
        refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
        by_cases h : i = j
        · simp [h]
        · simpa only [h, imp_false] using (measurableSet_eq_fun
            ((measurable_pi_apply i).comp measurable_snd)
            ((measurable_pi_apply j).comp measurable_snd)).compl
      exact hcoords.inter hinj
    have hsections (x : X) : {s | W x s}.Countable := by
      haveI : Finite {y | R x y} := (hfin x).to_subtype
      let p (s : {s | W x s}) (i : Fin m) : {y | R x y} :=
        ⟨s.val i, s.property.1 i⟩
      have hp : Injective p := by
        intro s t h
        exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
      haveI : Finite {s | W x s} := Finite.of_injective p hp
      exact Set.countable_coe_iff.mp inferInstance
    have hproj := measurableSet_exists_rel W hW hsections
    convert hproj using 1
    ext x
    change m ≤ ({y | R x y} : Set Y).ncard ↔ ∃ s, W x s
    haveI : Finite {y | R x y} := (hfin x).to_subtype
    let e : {y | R x y} ≃ Fin (Nat.card {y | R x y}) := Finite.equivFin _
    constructor
    · intro hx
      let q : Fin m → Fin (Nat.card {y | R x y}) := Fin.castLE hx
      let t := e.symm ∘ q
      have ht : Injective t := e.symm.injective.comp (Fin.castLE_injective hx)
      exact ⟨Subtype.val ∘ t, fun i => (t i).property, Subtype.val_injective.comp ht⟩
    · rintro ⟨s, hs, hi⟩
      let t (i : Fin m) : {y | R x y} := ⟨s i, hs i⟩
      have ht : Injective t := fun _ _ h => hi (congrArg Subtype.val h)
      letI : Fintype ({y | R x y} : Set Y) := Fintype.ofFinite _
      have hc := Fintype.card_le_of_injective t ht
      rw [Fintype.card_fin] at hc
      exact hc.trans_eq (Set.fintypeCard_eq_ncard (s := {y | R x y}))
  apply measurable_to_countable'
  intro m
  have h : {x | ({y | R x y} : Set Y).ncard = m} =
      {x | m ≤ ({y | R x y} : Set Y).ncard} \
        {x | m + 1 ≤ ({y | R x y} : Set Y).ncard} := by
    ext x
    change ({y | R x y} : Set Y).ncard = m ↔
      m ≤ ({y | R x y} : Set Y).ncard ∧ ¬m + 1 ≤ ({y | R x y} : Set Y).ncard
    omega
  change MeasurableSet {x | ({y | R x y} : Set Y).ncard = m}
  rw [h]
  exact (hthreshold m).diff (hthreshold (m + 1))

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

noncomputable def earlierInFiber (f : X → X) (x : X) : Set X :=
  {z | f z = f x ∧ embeddingReal X z < embeddingReal X x}

noncomputable def childRank (f : X → X) (x : X) : ℕ :=
  (earlierInFiber f x).ncard

theorem childRank_measurable (f : X → X) (hf : Measurable f) {k : ℕ}
    (hk : FiberBound f k) : Measurable (childRank f) := by
  apply measurable_sectionNcard
  · exact
      (measurableSet_eq_fun (hf.comp measurable_snd) (hf.comp measurable_fst)).inter
        (measurableSet_lt ((measurable_embeddingReal X).comp measurable_snd)
          ((measurable_embeddingReal X).comp measurable_fst))
  · intro x
    exact (Set.finite_of_encard_le_coe (hk (f x))).subset fun _ h => h.1

theorem childRank_lt (f : X → X) {k : ℕ} (hk : FiberBound f k) (x : X) :
    childRank f x < k := by
  have hfin := Set.finite_of_encard_le_coe (hk (f x))
  have hsub : earlierInFiber f x ⊂ {z | f z = f x} :=
    (Set.ssubset_iff_of_subset (fun _ h => h.1)).mpr ⟨x, rfl, fun h => lt_irrefl _ h.2⟩
  exact (Set.ncard_lt_ncard hsub hfin).trans_le
    (Set.encard_le_coe_iff_finite_ncard_le.mp (hk (f x))).2

theorem childRank_injOn (f : X → X) {k : ℕ} (hk : FiberBound f k) (v : X) :
    InjOn (childRank f) {x | f x = v} := by
  have hlt (x y : X) (hxy : f x = f y) (he : embeddingReal X x < embeddingReal X y) :
      childRank f x < childRank f y := by
    have hmono : earlierInFiber f x ⊆ earlierInFiber f y := by
      intro z hz
      exact ⟨hz.1.trans hxy, hz.2.trans he⟩
    have hsub : earlierInFiber f x ⊂ earlierInFiber f y :=
      (Set.ssubset_iff_of_subset hmono).mpr ⟨x, ⟨hxy, he⟩, fun hz => lt_irrefl _ hz.2⟩
    have hfin := (Set.finite_of_encard_le_coe (hk (f y))).subset
      (fun z (hz : z ∈ earlierInFiber f y) => hz.1)
    exact Set.ncard_lt_ncard hsub hfin
  intro x hx y hy h
  have hxy : f x = f y := Eq.trans hx hy.symm
  rcases lt_trichotomy (embeddingReal X x) (embeddingReal X y) with hltxy | heq | hltyx
  · exact ((hlt x y hxy hltxy).ne h).elim
  · exact (measurableEmbedding_embeddingReal X).injective heq
  · exact ((hlt y x hxy.symm hltyx).ne h.symm).elim

end BorelGraphMission
