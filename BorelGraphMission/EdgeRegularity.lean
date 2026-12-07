import BorelGraphMission.EdgeIterates
import Mathlib.SetTheory.Cardinal.Finite

/-! Exact degree and the palette lower bound on the forward-free graph. -/

namespace BorelGraphMission

open Function

universe u

variable {X : Type u} {n : ℕ}

def Predecessor (f : Fin n → X → X) (x : X) :=
  Σ i : Fin n, {y : X // f i y = x}

def FreeNeighbor (f : Fin n → X → X) (x : forwardFree f) :=
  {y : forwardFree f // ((mapDigraph f).induce (forwardFree f)).Adj x y}

private def freeSuccessor (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))
    (x : forwardFree f) (i : Fin n) : FreeNeighbor f x :=
  ⟨⟨f i x, forwardFree_map f h x.property i⟩,
    Or.inl ⟨(forwardFree_not_fixed f x.property i).symm, i, rfl⟩⟩

private def freePredecessor (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))
    (x : forwardFree f) (p : Predecessor f x.val) : FreeNeighbor f x := by
  have hp : f p.1 p.2.val ∈ forwardFree f := p.2.property.symm ▸ x.property
  let hp' := forwardFree_of_map f h p.1 hp
  refine ⟨⟨p.2.val, hp'⟩, Or.inr ⟨?_, p.1, p.2.property⟩⟩
  exact fun he => (forwardFree_not_fixed f hp' p.1) (p.2.property.trans he.symm)

private theorem freeNeighborSum_bijective (f : Fin n → X → X)
    (h : ∀ i j, Function.Commute (f i) (f j)) (x : forwardFree f) :
    Bijective (Sum.elim (freeSuccessor f h x) (freePredecessor f h x)) := by
  constructor
  · intro e₁ e₂ he
    have hy := congrArg (fun y : FreeNeighbor f x => y.val.val) he
    cases e₁ with
    | inl i =>
      cases e₂ with
      | inl j =>
        exact congrArg Sum.inl (forwardFree_successors_injective f x.property hy)
      | inr p =>
        change f i x.val = p.2.val at hy
        exact (forwardFree_not_twoCycle f h x.property i p.1
          ((congrArg (f p.1) hy).trans p.2.property)).elim
    | inr p =>
      cases e₂ with
      | inl i =>
        change p.2.val = f i x.val at hy
        exact (forwardFree_not_twoCycle f h x.property i p.1
          ((congrArg (f p.1) hy.symm).trans p.2.property)).elim
      | inr q =>
        cases p with
        | mk i y =>
          cases q with
          | mk j z =>
            change y.val = z.val at hy
            have hyfree : y.val ∈ forwardFree f :=
              forwardFree_of_map f h i (y.property.symm ▸ x.property)
            have hij : i = j := forwardFree_successors_injective f hyfree
              (y.property.trans (z.property.symm.trans (congrArg (f j) hy.symm)))
            subst j
            have hyz : y = z := Subtype.ext hy
            subst z
            rfl
  · intro y
    rcases y.property with hxy | hyx
    · rcases hxy.2 with ⟨i, hi⟩
      exact ⟨Sum.inl i, Subtype.ext (Subtype.ext hi)⟩
    · rcases hyx.2 with ⟨i, hi⟩
      exact ⟨Sum.inr ⟨i, y.val.val, hi⟩, Subtype.ext (Subtype.ext rfl)⟩

noncomputable def freeNeighborEquiv (f : Fin n → X → X)
    (h : ∀ i j, Function.Commute (f i) (f j)) (x : forwardFree f) :
    (Fin n ⊕ Predecessor f x.val) ≃ FreeNeighbor f x :=
  Equiv.ofBijective _ (freeNeighborSum_bijective f h x)

theorem freeNeighbor_encard_exact {k : ℕ} (f : Fin n → X → X)
    (hcomm : ∀ i j, Function.Commute (f i) (f j)) (hexact : ∀ i, HasExactFibers (f i) k)
    (x : forwardFree f) :
    ({y | ((mapDigraph f).induce (forwardFree f)).Adj x y} : Set (forwardFree f)).encard =
      n * (k + 1) := by
  classical
  let F (i : Fin n) := {y : X // f i y = x.val}
  letI (i : Fin n) : Fintype (F i) :=
    (Set.finite_of_encard_eq_coe (hexact i x.val)).fintype
  have hcard (i : Fin n) : Fintype.card (F i) = k := by
    have he : ENat.card (F i) = k := hexact i x.val
    rw [ENat.card_eq_coe_fintype_card] at he
    exact_mod_cast he
  change ENat.card (FreeNeighbor f x) = _
  rw [← ENat.card_congr (freeNeighborEquiv f hcomm x), ENat.card_sum]
  change ENat.card (Fin n) + ENat.card (Sigma F) = _
  rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
    Fintype.card_sigma]
  simp [hcard, add_comm, mul_add]

theorem neighbor_encard_le_edge_palette [MeasurableSpace X] {D : Digraph X} {q : ℕ}
    (hc : HasBorelEdgeColoring D q) (x : X) :
    ({y | D.Adj x y} : Set X).encard ≤ q := by
  obtain ⟨c, _, _, hproper⟩ := hc
  let color : {y : X // D.Adj x y} → Fin q := fun y => c ⟨(x, y.val), y.property⟩
  have hinj : Injective color := by
    intro y z he
    apply Subtype.ext
    by_contra hne
    exact hproper x y.val z.val y.property z.property hne he
  simpa using ENat.card_le_card_of_injective hinj

theorem HasBorelEdgeColoring.mono [MeasurableSpace X] {D : Digraph X} {p q : ℕ}
    (hc : HasBorelEdgeColoring D p) (hpq : p ≤ q) :
    HasBorelEdgeColoring D q := by
  obtain ⟨c, hm, hs, hp⟩ := hc
  let e : Fin p → Fin q := Fin.castLE hpq
  have he : Injective e := Fin.castLE_injective _
  exact ⟨e ∘ c, (measurable_of_countable e).comp hm,
    fun f => congrArg e (hs f), fun x y z hxy hxz hne hz =>
      hp x y z hxy hxz hne (he hz)⟩

theorem HasBorelEdgeColoring.induce [MeasurableSpace X] {D : Digraph X} {q : ℕ}
    (hc : HasBorelEdgeColoring D q) (S : Set X) :
    HasBorelEdgeColoring (D.induce S) q := by
  obtain ⟨c, hm, hs, hp⟩ := hc
  let e : OrderedEdge (D.induce S) → OrderedEdge D := fun t =>
    ⟨(t.val.1.val, t.val.2.val), t.property⟩
  have hem : Measurable e := by
    change Measurable (fun t : {p : S × S // (D.induce S).Adj p.1 p.2} =>
      (⟨(t.val.1.val, t.val.2.val), t.property⟩ : {p : X × X // D.Adj p.1 p.2}))
    exact ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd) |>.comp measurable_subtype_coe).subtype_mk
  exact ⟨c ∘ e, hm.comp hem, fun t => hs (e t),
    fun x y z hxy hxz hne => hp x.val y.val z.val hxy hxz (fun h => hne (Subtype.ext h))⟩

end BorelGraphMission
