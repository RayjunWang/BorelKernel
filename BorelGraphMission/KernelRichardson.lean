import BorelGraphMission.KernelGeometry
import Mathlib.Data.Fintype.Lattice

/-! Kernels of finite digraphs without odd directed closed walks. -/

set_option autoImplicit false

namespace BorelGraphMission.Digraph

open Set

universe u

variable {X : Type u} (D : Digraph X)

/-- A directed walk with the exact specified length. Repeated vertices are allowed. -/
inductive KernelWalk : ℕ → X → X → Prop
  | nil (x : X) : KernelWalk 0 x x
  | cons {n : ℕ} {x y z : X} : D.Arc x y → KernelWalk n y z → KernelWalk (n + 1) x z

theorem KernelWalk.append {a b : ℕ} {x y z : X}
    (p : D.KernelWalk a x y) (q : D.KernelWalk b y z) :
    D.KernelWalk (a + b) x z := by
  induction p with
  | nil => simpa using q
  | @cons a x y _ h p ih =>
    rw [Nat.add_right_comm]
    exact KernelWalk.cons h (ih q)

theorem KernelWalk.induce_image {S : Set X} {n : ℕ} {x y : S}
    (p : (D.induce S).KernelWalk n x y) : D.KernelWalk n x.val y.val := by
  induction p with
  | nil => exact KernelWalk.nil _
  | cons h _ ih => exact KernelWalk.cons h ih

/-- Every directed closed walk has even length. -/
def EvenClosedWalks : Prop :=
  ∀ (n : ℕ) (x : X), D.KernelWalk n x x → Even n

theorem EvenClosedWalks.induce (h : D.EvenClosedWalks) (S : Set X) :
    (D.induce S).EvenClosedWalks := fun n x p => h n x.val (KernelWalk.induce_image D p)

private def walkAccess (x : X) : Set X := {y | ∃ n, D.KernelWalk n x y}

private theorem mem_walkAccess_self (x : X) : x ∈ D.walkAccess x :=
  ⟨0, KernelWalk.nil _⟩

private theorem walkAccess_subset {x y : X} (hxy : y ∈ D.walkAccess x) :
    D.walkAccess y ⊆ D.walkAccess x := by
  rintro z ⟨b, q⟩
  obtain ⟨a, p⟩ := hxy
  exact ⟨a + b, p.append D q⟩

private theorem walkAccess_mem_of_arc {x y z : X} (hxy : y ∈ D.walkAccess x)
    (hyz : D.Arc y z) : z ∈ D.walkAccess x :=
  D.walkAccess_subset hxy ⟨1, KernelWalk.cons hyz (KernelWalk.nil _)⟩

private theorem exists_sink_walkAccess [Finite X] [Nonempty X] :
    ∃ x : X, ∀ y ∈ D.walkAccess x, x ∈ D.walkAccess y := by
  classical
  letI := Fintype.ofFinite X
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ (fun x => (D.walkAccess x).ncard)
    Finset.univ_nonempty
  refine ⟨x, fun y hy => ?_⟩
  have hs := D.walkAccess_subset hy
  by_contra h
  have hss : D.walkAccess y ⊂ D.walkAccess x :=
    ssubset_of_subset_not_subset hs fun h' => h (h' (D.mem_walkAccess_self x))
  exact (not_lt_of_ge (hx y (Finset.mem_univ y))) (ncard_lt_ncard hss)

private theorem walk_even_iff_of_return (hEven : D.EvenClosedWalks)
    {x y : X} {a b : ℕ} (p : D.KernelWalk a x y) (q : D.KernelWalk b x y)
    (hret : x ∈ D.walkAccess y) : Even a ↔ Even b := by
  obtain ⟨c, r⟩ := hret
  have hp := hEven _ x (p.append D r)
  have hq := hEven _ x (q.append D r)
  simp only [Nat.even_iff] at hp hq ⊢
  omega

private theorem exists_sink_independent_dominating [Finite X] [Nonempty X]
    (hEven : D.EvenClosedWalks) :
    ∃ K : Set X, K.Nonempty ∧ D.IsIndependent K ∧
      ∀ x ∈ K, ∀ y, D.Arc x y → y ∈ D.kernelPred K := by
  obtain ⟨r, hr⟩ := D.exists_sink_walkAccess
  let K : Set X := {x | ∃ n, Even n ∧ D.KernelWalk n r x}
  have hrK : r ∈ K := ⟨0, by simp, KernelWalk.nil _⟩
  have hKsubset : K ⊆ D.walkAccess r := by
    rintro x ⟨n, _, p⟩
    exact ⟨n, p⟩
  have independent : D.IsIndependent K := by
    rintro x y hx ⟨b, hb, q⟩ hxy
    obtain ⟨a, ha, p⟩ := hx
    have p' : D.KernelWalk (a + 1) r y :=
      p.append D (KernelWalk.cons hxy (KernelWalk.nil _))
    have hb' := (D.walk_even_iff_of_return hEven p' q (hr y ⟨b, q⟩)).2 hb
    simp only [Nat.even_iff] at ha hb'
    omega
  refine ⟨K, ⟨r, hrK⟩, independent, fun x hx y hxy => ?_⟩
  have hy : y ∈ D.walkAccess r := D.walkAccess_mem_of_arc (hKsubset hx) hxy
  have hyr : y ≠ r := fun h => independent hx (h.symm ▸ hrK) hxy
  obtain ⟨cy, rc⟩ := hr y hy
  have heir : ∃ z, D.Arc y z := by
    cases rc with
    | nil => exact (hyr rfl).elim
    | cons hyz _ => exact ⟨_, hyz⟩
  obtain ⟨z, hyz⟩ := heir
  obtain ⟨a, ha, p⟩ := hx
  have p' : D.KernelWalk (a + 1 + 1) r z :=
    (p.append D (KernelWalk.cons hxy (KernelWalk.nil _))).append D
      (KernelWalk.cons hyz (KernelWalk.nil _))
  have hEven' : Even (a + 1 + 1) := by
    simp only [Nat.even_iff] at ha ⊢
    omega
  exact ⟨z, ⟨a + 1 + 1, hEven', p'⟩, hyz⟩

/-- Richardson's kernel theorem in its equivalent closed-walk formulation. -/
theorem exists_kernel_of_evenClosedWalks [Finite X] (hEven : D.EvenClosedWalks) :
    ∃ K : Set X, D.IsKernel K := by
  classical
  suffices aux : ∀ m : ℕ, ∀ {Y : Type u} [Finite Y] (G : Digraph Y),
      Nat.card Y = m → G.EvenClosedWalks → ∃ K : Set Y, G.IsKernel K by
    exact aux _ D rfl hEven
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro Y hfin G hm hG
    cases isEmpty_or_nonempty Y with
    | inl hEmpty =>
      exact ⟨∅, (fun ⦃x⦄ _ _ _ => isEmptyElim x), fun x => isEmptyElim x⟩
    | inr hNonempty =>
      obtain ⟨K, ⟨r, hr⟩, hKind, hKout⟩ := G.exists_sink_independent_dominating hG
      let R : Set Y := (K ∪ G.kernelPred K)ᶜ
      have hrR : r ∉ R := fun h => h (Or.inl hr)
      have hR : Nat.card R < m := by
        rw [← hm, Nat.card_coe_set_eq]
        exact ncard_lt_card fun h => hrR (h.symm ▸ mem_univ r)
      obtain ⟨L, hLind, hLdom⟩ := ih _ hR (G.induce R) rfl (hG.induce G R)
      let L' : Set Y := Subtype.val '' L
      have hL'R : L' ⊆ R := by
        rintro _ ⟨y, _, rfl⟩
        exact y.property
      have hL'ind : G.IsIndependent L' := G.independent_induce_image hLind
      refine ⟨K ∪ L', ?_, ?_⟩
      · rintro x y (hx | hx) (hy | hy) hxy
        · exact hKind hx hy hxy
        · exact hL'R hy (Or.inr (hKout x hx y hxy))
        · exact hL'R hx (Or.inr ⟨y, hy, hxy⟩)
        · exact hL'ind hx hy hxy
      · intro y
        by_cases hy : y ∈ K ∪ G.kernelPred K
        · exact G.reachesWithin_mono (Set.subset_union_left) le_rfl
            (G.reachesWithin_one_iff.mpr hy)
        · have hp := G.reachesWithin_induce_image (hLdom ⟨y, hy⟩)
          exact G.reachesWithin_mono Set.subset_union_right le_rfl hp

end BorelGraphMission.Digraph
