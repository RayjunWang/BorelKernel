import BorelGraphMission.EdgeGrid

/-! Separation of orbit balls via bounded components at increasingly large scales. -/

namespace BorelGraphMission.FreeBorelIntegerAction

open Function Set Relation
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] {n : ℕ} (A : FreeBorelIntegerAction n X)

def BoundedComponents (r : ℕ) (S : Set X) (b : ℕ) : Prop :=
  ∀ x ∈ S, A.Component r S x ⊆ A.OrbitBall b x

theorem boundedComponents_finite {r b : ℕ} {S : Set X} (h : A.BoundedComponents r S b)
    (x : X) (hx : x ∈ S) : (A.Component r S x).Finite :=
  (A.orbitBall_finite b x).subset (h x hx)

theorem boundedComponents_mono {r s b c : ℕ} {S T : Set X}
    (h : A.BoundedComponents s T c) (hS : S ⊆ T) (hrs : r ≤ s) (hcb : c ≤ b) :
    A.BoundedComponents r S b := by
  intro x hx y hy
  exact A.within_mono hcb (h x (hS hx) (A.component_mono hrs hS x hy))

private theorem component_vicinity {r a : ℕ} {S T : Set X} (hT : T ⊆ A.vicinity a S)
    {x y : X} (hy : y ∈ S) (hyx : A.Within a y x) :
    A.Component r T x ⊆ A.vicinity a (A.Component (a+r+a) S y) := by
  intro z hz
  induction hz with
  | refl => exact ⟨y, ReflTransGen.refl, hyx⟩
  | tail _ hzz' ih =>
    obtain ⟨w,hw,hwz⟩ := ih
    obtain ⟨w',hw',hwz'⟩ := hT hzz'.2.1
    have hww' := A.within_add (A.within_add hwz hzz'.2.2) (A.within_symm hwz')
    exact ⟨w', hw.tail ⟨A.component_target_mem hy hw, hw', hww'⟩, hwz'⟩

theorem boundedComponents_vicinity {r a b : ℕ} {S T : Set X}
    (hT : T ⊆ A.vicinity a S) (hS : A.BoundedComponents (a+r+a) S b) :
    A.BoundedComponents r T (a+b+a) := by
  intro x hx z hz
  obtain ⟨y,hy,hyx⟩ := hT hx
  obtain ⟨w,hw,hwz⟩ := A.component_vicinity hT hy hyx hz
  exact A.within_add (A.within_add (A.within_symm hyx) (hS y hy hw)) hwz

theorem saturation_extensive (r : ℕ) (S T : Set X) : T ⊆ A.saturation r S T :=
  Set.subset_union_left

theorem saturation_subset_vicinity {r b : ℕ} {S : Set X}
    (hS : A.BoundedComponents r S b) (T : Set X) :
    A.saturation r S T ⊆ A.vicinity b T := by
  intro x hx
  rcases hx with hx | ⟨y,hy,h⟩
  · exact A.subset_vicinity b T hx
  · exact ⟨y,hy.1,hS y hy.2 h⟩

theorem component_absorbed_by_saturation {r : ℕ} {S T : Set X}
    {x y : X} (hy : y ∈ A.saturation r S T) (hyS : y ∈ S) (h : x ∈ A.Component r S y) :
    x ∈ A.saturation r S T := by
  rcases hy with hy | ⟨z,hz,hzy⟩
  · exact .inr ⟨y,⟨hy,hyS⟩,h⟩
  · exact .inr ⟨z,hz,hzy.trans h⟩

variable [StandardBorelSpace X]

def dividedBy (r : ℕ) (S : Set X) : Set X :=
  A.vicinity r S ∩ A.vicinity r Sᶜ

omit [StandardBorelSpace X] in
theorem dividedBy_measurable (r : ℕ) {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet (A.dividedBy r S) :=
  (A.vicinity_measurable r hS).inter (A.vicinity_measurable r hS.compl)

omit [StandardBorelSpace X] in
private theorem atomOn_ball {r s : ℕ} {S : Set X} {x y : X}
    (hxy : A.Within s x y)
    (h : A.OrbitBall (s+r) x ⊆ S ∨ Disjoint (A.OrbitBall (s+r) x) S) :
    y ∉ A.dividedBy r S := by
  rintro ⟨⟨z,hz,hzy⟩,w,hw,hwy⟩
  rcases h with h | h
  · exact hw (h (A.within_add hxy (A.within_symm hwy)))
  · exact Set.disjoint_left.mp h (A.within_add hxy (A.within_symm hzy)) hz

omit [StandardBorelSpace X] in
theorem two_borel_parts_of_separated_covers (r : ℕ) (V : ℕ → Set X)
    (hV : ∀ j, MeasurableSet (V j))
    (hbound : ∀ j, ∃ b, A.BoundedComponents (3*r) (V j) b)
    (hcover : ∀ x, ∃ j, A.OrbitBall r x ⊆ V j)
    (hsep : ∀ j m, j < m → ∀ x ∈ V j,
      A.OrbitBall (4*r) x ⊆ V m ∨ Disjoint (A.OrbitBall (4*r) x) (V m)) :
    ∃ S : Set X, MeasurableSet S ∧
      (∀ x ∈ S, (A.Component r S x).Finite) ∧
      ∀ x ∈ Sᶜ, (A.Component r Sᶜ x).Finite := by
  let S := ⋃ j, A.dividedBy r (V j)
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun j => A.dividedBy_measurable r (hV j)
  let P (x : X) (j : ℕ) := x ∈ A.dividedBy r (V j)
  have hP {x : X} : x ∈ S ↔ ∃ j, P x j := Set.mem_iUnion
  have hnear {x y : X} (hxy : A.Within r x y) {j m : ℕ}
      (hj : P x j) (hm : P y m) : j = m := by
    have hlt {x y : X} (hxy : A.Within r x y) {j m : ℕ}
        (hj : P x j) (hm : P y m) (hjm : j < m) : False := by
      obtain ⟨z,hz,hzx⟩ := hj.1
      have hzy : A.Within (r+r) z y := A.within_add hzx hxy
      have hsub : A.OrbitBall (r+r+r) z ⊆ A.OrbitBall (4*r) z :=
        fun _ h => A.within_mono (by omega) h
      have hf : A.OrbitBall (r+r+r) z ⊆ V m ∨
          Disjoint (A.OrbitBall (r+r+r) z) (V m) :=
        (hsep j m hjm z hz).imp (fun h => hsub.trans h) (fun h => h.mono_left hsub)
      exact A.atomOn_ball hzy hf hm
    rcases lt_trichotomy j m with hlt' | he | hgt'
    · exact (hlt hxy hj hm hlt').elim
    · exact he
    · exact (hlt (A.within_symm hxy) hm hj hgt').elim
  have hinside {x y : X} (hy : y ∈ Sᶜ) (hxy : A.Within r x y) {j : ℕ}
      (hj : A.OrbitBall r x ⊆ V j) : A.OrbitBall r y ⊆ V j := by
    intro z hzz
    by_contra hzn
    apply hy
    apply hP.mpr
    exact ⟨j, ⟨y,hj hxy,A.within_refl r y⟩, ⟨z,hzn,A.within_symm hzz⟩⟩
  refine ⟨S,hSm,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := hP.mp hx
    obtain ⟨b,hb⟩ := hbound j
    have hlarge : A.BoundedComponents r (A.vicinity r (V j)) (r+b+r) :=
      A.boundedComponents_vicinity Subset.rfl (by
        simpa only [show r+r+r = 3*r by omega] using hb)
    have hx' : x ∈ A.vicinity r (V j) := hj.1
    refine (A.boundedComponents_finite hlarge x hx').subset ?_
    intro y hxy
    have h : P y j ∧ y ∈ A.Component r (A.vicinity r (V j)) x := by
      induction hxy with
      | refl => exact ⟨hj,ReflTransGen.refl⟩
      | tail _ hed ih =>
        obtain ⟨m,hm⟩ := hP.mp hed.2.1
        have he := hnear hed.2.2 ih.1 hm
        subst m
        exact ⟨hm,ih.2.tail ⟨ih.1.1,hm.1,hed.2.2⟩⟩
    exact h.2
  · intro x hx
    obtain ⟨j,hj⟩ := hcover x
    obtain ⟨b,hb⟩ := hbound j
    have hsmall : A.BoundedComponents r (V j) b :=
      A.boundedComponents_mono hb Subset.rfl (by omega) le_rfl
    have hx' : x ∈ V j := hj (A.within_refl _ _)
    refine (A.boundedComponents_finite hsmall x hx').subset ?_
    intro y hxy
    have h : A.OrbitBall r y ⊆ V j ∧ y ∈ A.Component r (V j) x := by
      induction hxy with
      | refl => exact ⟨hj,ReflTransGen.refl⟩
      | tail _ hed ih =>
        have hh := hinside hed.2.1 hed.2.2 ih.1
        exact ⟨hh,ih.2.tail ⟨ih.1 (A.within_refl _ _),hh (A.within_refl _ _),hed.2.2⟩⟩
    exact h.2

end BorelGraphMission.FreeBorelIntegerAction
