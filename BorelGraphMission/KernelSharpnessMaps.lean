import BorelGraphMission.KernelSharpness
import BorelGraphMission.KernelSingleFunction
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! The sharpness witness from a Borel action by a family of three-cycles. -/
set_option autoImplicit false

namespace BorelGraphMission

open Set

private theorem triangle_map_borel {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {n : ℕ} (f : Fin n → X → X) (hf : ∀ i, Measurable (f i)) :
    (mapDigraph f).IsBorel := by
  have h : {z : X × X | (mapDigraph f).Arc z.1 z.2} =
      {z : X × X | z.1 ≠ z.2} ∩ ⋃ i : Fin n, {z : X × X | f i z.1 = z.2} := by
    ext z
    simp [mapDigraph]
  rw [Digraph.IsBorel, h]
  exact (measurableSet_eq_fun measurable_fst measurable_snd).compl.inter
    (MeasurableSet.iUnion fun i => measurableSet_eq_fun ((hf i).comp measurable_fst) measurable_snd)

private theorem triangle_map_arc_finite {X : Type} {n : ℕ} (f : Fin n → X → X)
    (hcycle : ∀ i x, f i (f i (f i x)) = x) :
    (mapDigraph f).IsLocallyCountable := by
  intro x
  have h : {y | (mapDigraph f).Adj x y} ⊆
      Set.range (fun i => f i x) ∪ Set.range (fun i => f i (f i x)) := by
    intro y hy
    rcases hy with ⟨_, i, rfl⟩ | ⟨_, i, hi⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, hi ▸ hcycle i y⟩
  exact ((Set.finite_range _).union (Set.finite_range _)).countable.mono h

private theorem triangle_map_outdegree {X : Type} {n : ℕ} (f : Fin n → X → X)
    (hfixed : ∀ i x, f i x ≠ x) (hdistinct : ∀ x, Function.Injective (fun i => f i x)) (x : X) :
    {y : X | (mapDigraph f).Arc x y}.encard = n ∧
      Nat.card {y : X // (mapDigraph f).Arc x y} = n := by
  let map : Fin n → {y : X // (mapDigraph f).Arc x y} := fun i =>
    ⟨f i x, (hfixed i x).symm, i, rfl⟩
  have hm : Function.Bijective map := by
    refine ⟨fun i j he => hdistinct x (congrArg Subtype.val he), ?_⟩
    rintro ⟨y, _, i, rfl⟩
    exact ⟨i, rfl⟩
  constructor
  · change ENat.card {y : X // (mapDigraph f).Arc x y} = _
    rw [← ENat.card_congr (Equiv.ofBijective map hm), ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
  · rw [← Nat.card_congr (Equiv.ofBijective map hm), Nat.card_fin]

private theorem has_three_colors_of_period_three {X : Type} [MeasurableSpace X]
    [StandardBorelSpace X] (f : X → X) (hf : Measurable f) (hfixed : ∀ x, f x ≠ x)
    (hcycle : ∀ x, f (f (f x)) = x) : (singleMapDigraph f).HasColoring 3 := by
  obtain ⟨e, he⟩ := MeasureTheory.exists_measurableEmbedding_real X
  let M : Set X := {x | e x < e (f x) ∧ e x < e (f (f x))}
  have hM : MeasurableSet M :=
    (measurableSet_lt he.measurable (he.measurable.comp hf)).inter
      (measurableSet_lt he.measurable (he.measurable.comp (hf.comp hf)))
  have hneq (x : X) : f (f x) ≠ x := fun hx =>
    hfixed x ((congrArg f hx).symm.trans (hcycle x))
  have hInd : (singleMapDigraph f).IsIndependent M := by
    intro x y hx hy hxy
    obtain ⟨_, rfl⟩ := (singleMapDigraph_arc_iff f x y).mp hxy
    have hlt : e (f x) < e (f (f (f x))) := hy.2
    rw [hcycle] at hlt
    exact (not_lt_of_ge hx.1.le) hlt
  apply singleMapDigraph_hasColoring_three_of_recurrent f hf M hM hInd
  intro x
  have hhit : x ∈ M ∨ f x ∈ M ∨ f (f x) ∈ M := by
    have h₁ : e x ≠ e (f x) := fun h => (hfixed x).symm (he.injective h)
    have h₂ : e (f x) ≠ e (f (f x)) := fun h => (hfixed (f x)).symm (he.injective h)
    have h₃ : e x ≠ e (f (f x)) := fun h => (hneq x).symm (he.injective h)
    change _ ∨ _ ∨ _
    simp only [M, mem_setOf_eq, hcycle]
    rcases lt_or_gt_of_ne h₁ with a | a <;>
      rcases lt_or_gt_of_ne h₂ with b | b <;>
      rcases lt_or_gt_of_ne h₃ with c | c <;>
      first
      | exact Or.inl ⟨a, c⟩
      | exact Or.inr (Or.inl ⟨b, a⟩)
      | exact Or.inr (Or.inr ⟨c, b⟩)
      | linarith only [a, b, c]
  have h₁ : (singleMapDigraph f).Arc x (f x) :=
    (singleMapDigraph_arc_iff f _ _).mpr ⟨(hfixed x).symm, rfl⟩
  have h₂ : (singleMapDigraph f).Arc (f x) (f (f x)) :=
    (singleMapDigraph_arc_iff f _ _).mpr ⟨(hfixed (f x)).symm, rfl⟩
  rcases hhit with h | h | h
  · exact ⟨0, (singleMapDigraph f).reachesWithin_self h 0⟩
  · exact ⟨1, (singleMapDigraph f).reachesWithin_next h₁ h⟩
  · exact ⟨2, (singleMapDigraph f).reachesWithin_next_next h₁ h₂ h⟩

private theorem triangle_map_finitelyColorable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {n : ℕ} (f : Fin n → X → X) (hf : ∀ i, Measurable (f i)) (hfixed : ∀ i x, f i x ≠ x)
    (hcycle : ∀ i x, f i (f i (f i x)) = x) : (mapDigraph f).FinitelyColorable := by
  classical
  choose c hcm hcp using fun i => has_three_colors_of_period_three (f i) (hf i) (hfixed i) (hcycle i)
  let e := Fintype.equivFin (Fin n → Fin 3)
  refine ⟨_, fun x => e (fun i => c i x), ?_, ?_⟩
  · intro a
    have h : (fun x => e (fun i => c i x)) ⁻¹' {a} =
        ⋂ i : Fin n, (c i) ⁻¹' {(e.symm a) i} := by
      ext x
      simp [← e.eq_symm_apply, funext_iff]
    rw [h]
    exact MeasurableSet.iInter fun i => hcm i _
  · rintro x y ⟨hxy, i, hfi⟩ he
    exact hcp i x y ((singleMapDigraph_arc_iff (f i) x y).mpr ⟨hxy, hfi⟩)
      (congrFun (e.injective he) i)

/-- A Borel triangle partition property supplies the exact out-degree sharpness witness. -/
theorem borelPartiteDominatingSetSharp_of_triangle_partition {X : Type} [MeasurableSpace X]
    [StandardBorelSpace X] {n : ℕ} (f : Fin n → X → X) (hf : ∀ i, Measurable (f i))
    (hfixed : ∀ i x, f i x ≠ x) (hcycle : ∀ i x, f i (f i (f i x)) = x)
    (hdistinct : ∀ x, Function.Injective (fun i => f i x))
    (hpartition : ∀ c : X → Fin n, (∀ i, MeasurableSet (c ⁻¹' {i})) →
      ∃ x i, c x = i ∧ c (f i x) = i ∧ c (f i (f i x)) = i) :
    ∃ (Y : Type) (m : MeasurableSpace Y),
      letI : MeasurableSpace Y := m
      StandardBorelSpace Y ∧
      ∃ D : Digraph Y, D.IsBorel ∧ D.IsLocallyCountable ∧ D.OutdegreeLE n ∧
        (∀ x : Y, Nat.card {y : Y // D.Arc x y} = n) ∧ D.FinitelyColorable ∧
        ¬ D.HasBorelPartiteDominatingSet n := by
  refine ⟨X, ‹MeasurableSpace X›, ‹StandardBorelSpace X›, mapDigraph f,
    triangle_map_borel f hf, triangle_map_arc_finite f hcycle, ?_, ?_,
    triangle_map_finitelyColorable f hf hfixed hcycle,
    no_partiteDominatingSet_of_triangle_partition f hf hfixed hcycle hpartition⟩
  · exact fun x => (triangle_map_outdegree f hfixed hdistinct x).1.le
  · exact fun x => (triangle_map_outdegree f hfixed hdistinct x).2

end BorelGraphMission
