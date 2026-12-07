import BorelGraphMission.EdgeAction
import BorelGraphMission.EdgeOneMap
import BorelGraphMission.EdgeSharpExample

/-! Assemble the bounds from the single-map coloring and the integer-action coloring. -/

namespace BorelGraphMission

open Function Set

universe u v

theorem HasBorelEdgeColoring.pullback {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] {D : Digraph X} {E : Digraph Y} {q : ℕ}
    (hc : HasBorelEdgeColoring E q) (e : X → Y) (hem : Measurable e) (hei : Injective e)
    (he : ∀ {x y : X}, D.Adj x y → E.Adj (e x) (e y)) :
    HasBorelEdgeColoring D q := by
  obtain ⟨c, hcm, hcs, hcp⟩ := hc
  let p (t : OrderedEdge D) : OrderedEdge E :=
    ⟨(e t.val.1,e t.val.2), he t.property⟩
  have hpm : Measurable p := by
    change Measurable (fun t : {r : X × X | D.Adj r.1 r.2} =>
      (⟨(e t.val.1,e t.val.2), he t.property⟩ : {r : Y × Y | E.Adj r.1 r.2}))
    have ht : Measurable (Subtype.val : OrderedEdge D → X × X) := measurable_subtype_coe
    exact ((hem.comp ht.fst).prodMk (hem.comp ht.snd)).subtype_mk
  exact ⟨c ∘ p, hcm.comp hpm, fun t => hcs (p t),
    fun x y z hxy hxz hne => hcp (e x) (e y) (e z) (he hxy) (he hxz)
      (fun h => hne (hei h))⟩

theorem fiberBound_one_injective {X : Type u} {f : X → X} (hf : FiberBound f 1) :
    Injective f := by
  intro x y he
  exact (Set.encard_le_one_iff.mp (hf (f y))) x y he rfl

def FiniteDegreeBorelColoring : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (D : Digraph X), D.IsBorel → (d : ℕ) →
      (∀ x : X, ({y : X | D.Adj x y} : Set X).encard ≤ d) → D.HasColoring (d + 1)

def IntegerActionEdgeColoring : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y] (n : ℕ), 2 ≤ n →
    ∀ A : FreeBorelIntegerAction n Y,
    HasBorelEdgeColoring (mapDigraph (fun i : Fin n => A.act (integerBasisVector i))) (2 * n)

theorem uniformEdgeBound_of_integerActionEdgeColoring (hW : IntegerActionEdgeColoring.{u})
    (n : ℕ) (hn : 2 ≤ n) : UniformEdgeBound.{u} n 1 (2 * n) := by
  intro X mX sX f hf hcomm hbound
  obtain ⟨Y,mY,sY,A,e,closed,hem,hei,he⟩ :=
    commuting_injections_extend f hf (fun i => fiberBound_one_injective (hbound i)) hcomm
  letI : MeasurableSpace Y := mY
  letI : StandardBorelSpace Y := sY
  have hc := hW n hn A
  apply hc.pullback e hem hei
  intro x y hxy
  have hArc {x y : forwardFree f} (h : ((mapDigraph f).induce (forwardFree f)).Arc x y) :
      (mapDigraph (fun i : Fin n => A.act (integerBasisVector i))).Arc (e x) (e y) := by
    obtain ⟨hne,i,hi⟩ := h
    have h' : (⟨f i x.val, closed i x⟩ : forwardFree f) = y := Subtype.ext hi
    exact ⟨fun h => hne (congrArg Subtype.val (hei h)), i, (he i x).symm.trans (congrArg e h')⟩
  exact hxy.imp hArc hArc

theorem uniformEdgeBound_one_one (hKST : FiniteDegreeBorelColoring.{u}) :
    UniformEdgeBound.{u} 1 1 3 := by
  intro X mX sX f hf _ hbound
  have h : f = (fun _ : Fin 1 => f 0) := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
  have hc := edge_coloring_three_of_degreeTwo hKST (singleMapDigraph (f 0))
    (singleMapDigraph_borel _ (hf 0))
    (singleMapDigraph_degree_le_two _ (fiberBound_one_injective (hbound 0)))
  have h' : mapDigraph f = singleMapDigraph (f 0) := congrArg mapDigraph h
  rw [h']
  exact hc.induce _

theorem borel_edge_color_sum_of_kst (hKST : FiniteDegreeBorelColoring.{u})
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {n : ℕ} (f : Fin n → X → X) (hf : ∀ i, Measurable (f i))
    (k : Fin n → ℕ) (hk : ∀ i, 2 ≤ k i) (hbound : ∀ i, FiberBound (f i) (k i)) :
    HasBorelEdgeColoring (mapDigraph f) (∑ i, (k i + 1)) :=
  edge_coloring_of_single_colorings f hf (fun i => k i + 1)
    (fun i => borel_edge_color_one_of_kst hKST (f i) (hf i) (k i) (hk i) (hbound i))

theorem borel_edge_color_uniform_full_of_kst (hKST : FiniteDegreeBorelColoring.{u})
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {n k : ℕ} (hk : 2 ≤ k)
    (f : Fin n → X → X) (hf : ∀ i, Measurable (f i)) (hbound : ∀ i, FiberBound (f i) k) :
    HasBorelEdgeColoring (mapDigraph f) (n * (k + 1)) := by
  simpa using borel_edge_color_sum_of_kst hKST f hf (fun _ => k) (fun _ => hk) hbound

theorem uniformEdgeBound_upper_of_integerActionEdgeColoring
    (hKST : FiniteDegreeBorelColoring.{u}) (hW : IntegerActionEdgeColoring.{u})
    (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    UniformEdgeBound.{u} n k (max 3 (n * (k + 1))) := by
  by_cases h : 2 ≤ k
  · intro X mX sX f hf _ hbound
    exact ((borel_edge_color_uniform_full_of_kst hKST h f hf hbound).induce _).mono (le_max_right _ _)
  · have h1 : k = 1 := by omega
    subst k
    by_cases h2 : 2 ≤ n
    · have hc := uniformEdgeBound_of_integerActionEdgeColoring hW n h2
      intro X mX sX f hf hcomm hbound
      exact (hc X f hf hcomm hbound).mono (by simp [mul_comm])
    · have hn1 : n = 1 := by omega
      subst n
      simpa using uniformEdgeBound_one_one hKST

private theorem three_le_degree {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hne : (n,k) ≠ (1,1)) : 3 ≤ n * (k + 1) := by
  by_cases hn1 : n = 1
  · subst n
    have hk1 : k ≠ 1 := fun h => hne (by rw [h])
    simp
    omega
  · have h2 : 2 ≤ n := by omega
    have hk2 : 2 ≤ k+1 := by omega
    have h4 := Nat.mul_le_mul h2 hk2
    omega

theorem sharp_borel_edge_bound_of_integerActionEdgeColoring
    (hKST : FiniteDegreeBorelColoring.{u}) (hW : IntegerActionEdgeColoring.{u})
    (hOne : ¬ UniformEdgeBound.{u} 1 1 2)
    (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (∀ q : ℕ, UniformEdgeBound.{u} n k q ↔ max 3 (n * (k + 1)) ≤ q) ∧
    (2 ≤ k → ∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X]
      (f : Fin n → X → X), (∀ i, Measurable (f i)) → (∀ i, FiberBound (f i) k) →
      HasBorelEdgeColoring (mapDigraph f) (n * (k + 1))) := by
  refine ⟨fun q => ?_, fun hk X _ _ f hf hbound =>
    borel_edge_color_uniform_full_of_kst hKST hk f hf hbound⟩
  constructor
  · intro h
    have hh := uniformEdgeBound_degree_lower n k q hk h
    refine max_le ?_ hh
    by_cases hkn : (n, k) = (1, 1)
    · have hn1 := congrArg Prod.fst hkn
      have hk1 := congrArg Prod.snd hkn
      change n = 1 at hn1
      change k = 1 at hk1
      subst n k
      by_contra! hq
      apply hOne
      intro X mX sX f hf hcomm hbound
      exact (h X f hf hcomm hbound).mono (by omega)
    · exact (three_le_degree hn hk hkn).trans hh
  · intro h X mX sX f hf hcomm hbound
    exact ((uniformEdgeBound_upper_of_integerActionEdgeColoring hKST hW n k hn hk)
      X f hf hcomm hbound).mono h

theorem exact_fibers_regular_free_part_of_integerActionEdgeColoring
    (hKST : FiniteDegreeBorelColoring.{u}) (hW : IntegerActionEdgeColoring.{u})
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (f : Fin n → X → X) (hf : ∀ i, Measurable (f i))
    (hcomm : ∀ i j, Function.Commute (f i) (f j))
    (hexact : ∀ i, HasExactFibers (f i) k) (hfree : (forwardFree f).Nonempty) :
    (∀ x : forwardFree f,
      ({y | ((mapDigraph f).induce (forwardFree f)).Adj x y} : Set (forwardFree f)).encard =
        n * (k + 1)) ∧
    ((n, k) ≠ (1, 1) → ∀ q : ℕ,
      HasBorelEdgeColoring ((mapDigraph f).induce (forwardFree f)) q ↔ n * (k + 1) ≤ q) := by
  have hdeg := freeNeighbor_encard_exact f hcomm hexact
  refine ⟨hdeg, fun hne q => ⟨?_,?_⟩⟩
  · intro hc
    obtain ⟨x,hx⟩ := hfree
    have hh := neighbor_encard_le_edge_palette hc ⟨x,hx⟩
    rw [hdeg] at hh
    exact_mod_cast hh
  · intro hq
    have hb (i : Fin n) : FiberBound (f i) k := fun y => (hexact i y).le
    have hc := uniformEdgeBound_upper_of_integerActionEdgeColoring hKST hW n k hn hk
      X f hf hcomm hb
    apply hc.mono
    exact max_le ((three_le_degree hn hk hne).trans hq) hq

end BorelGraphMission
