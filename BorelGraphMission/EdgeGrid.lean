import BorelGraphMission.EdgeCore
import Mathlib.Order.Interval.Finset.Defs

/-! Finite orbit balls and their Borel component relations. -/

namespace BorelGraphMission

open Function Set Relation

universe u

namespace FreeBorelIntegerAction

variable {X : Type u} [MeasurableSpace X] {n : ℕ} (A : FreeBorelIntegerAction n X)

theorem act_neg_left (a : Fin n → ℤ) (x : X) : A.act (-a) (A.act a x) = x := by
  rw [← A.add_act, neg_add_cancel, A.zero_act]

theorem act_neg_right (a : Fin n → ℤ) (x : X) : A.act a (A.act (-a) x) = x := by
  rw [← A.add_act, add_neg_cancel, A.zero_act]

theorem act_injective (a : Fin n → ℤ) : Injective (A.act a) := by
  intro x y h
  simpa only [A.act_neg_left] using congrArg (A.act (-a)) h

theorem act_free_injective (x : X) : Injective (fun a : Fin n → ℤ => A.act a x) := by
  intro a b h
  change A.act a x = A.act b x at h
  have he : A.act (-b + a) x = x := by
    rw [A.add_act, h, A.act_neg_left]
  exact (neg_add_eq_zero.mp (A.free _ _ he)).symm

def integerBox (r : ℕ) : Set (Fin n → ℤ) :=
  {a | ∀ i, (a i).natAbs ≤ r}

theorem integerBox_finite (n r : ℕ) : (integerBox (n := n) r).Finite := by
  let I := Set.Icc (-(r : ℤ)) (r : ℤ)
  haveI : Finite I := (Set.finite_Icc _ _).to_subtype
  let f (a : integerBox (n := n) r) (j : Fin n) : I :=
    ⟨a.val j, by
      have hh := a.property j
      change -(r : ℤ) ≤ a.val j ∧ a.val j ≤ (r : ℤ)
      omega⟩
  haveI : Finite (integerBox (n := n) r) := Finite.of_injective f
    (fun _ _ h => Subtype.ext (funext fun j => congrArg Subtype.val (congrFun h j)))
  exact Set.toFinite _

def Within (r : ℕ) (x y : X) : Prop :=
  ∃ a ∈ integerBox r, A.act a x = y

theorem within_refl (r : ℕ) (x : X) : A.Within r x x :=
  ⟨0, fun _ => Nat.zero_le _, A.zero_act x⟩

theorem within_mono {r s : ℕ} (h : r ≤ s) {x y : X} :
    A.Within r x y → A.Within s x y :=
  fun ⟨a,ha,he⟩ => ⟨a, fun i => (ha i).trans h, he⟩

theorem within_symm {r : ℕ} {x y : X} (h : A.Within r x y) : A.Within r y x := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨-a, fun i => by simpa using ha i, A.act_neg_left a x⟩

theorem within_add {r s : ℕ} {x y z : X} (hxy : A.Within r x y) (hyz : A.Within s y z) :
    A.Within (r+s) x z := by
  obtain ⟨a,ha,rfl⟩ := hxy
  obtain ⟨b,hb,rfl⟩ := hyz
  refine ⟨b+a, fun i => ?_, A.add_act b a x⟩
  change (b i + a i).natAbs ≤ r+s
  exact (Int.natAbs_add_le _ _).trans (by have h := ha i; have hh := hb i; omega)

theorem within_zero_iff {x y : X} : A.Within 0 x y ↔ x = y := by
  constructor
  · rintro ⟨a,ha,he⟩
    have hzero : a = 0 := by
      funext i
      have h := ha i
      change a i = 0
      omega
    simpa [hzero, A.zero_act] using he
  · rintro rfl
    exact A.within_refl _ _

def OrbitBall (r : ℕ) (x : X) : Set X := {y | A.Within r x y}

theorem orbitBall_finite (r : ℕ) (x : X) : (A.OrbitBall r x).Finite :=
  (integerBox_finite n r).image (fun a => A.act a x)

def vicinity (r : ℕ) (S : Set X) : Set X := {x | ∃ y ∈ S, A.Within r y x}

theorem vicinity_mono {r s : ℕ} {S T : Set X} (hr : r ≤ s) (hS : S ⊆ T) :
    A.vicinity r S ⊆ A.vicinity s T :=
  fun _ ⟨y,hy,he⟩ => ⟨y, hS hy, A.within_mono hr he⟩

theorem subset_vicinity (r : ℕ) (S : Set X) : S ⊆ A.vicinity r S :=
  fun x hx => ⟨x,hx,A.within_refl r x⟩

theorem vicinity_vicinity_subset (r s : ℕ) (S : Set X) :
    A.vicinity s (A.vicinity r S) ⊆ A.vicinity (r+s) S :=
  fun _ ⟨_, ⟨z,hz,hzy⟩, hyx⟩ => ⟨z,hz,A.within_add hzy hyx⟩

variable [StandardBorelSpace X]

theorem within_measurable (r : ℕ) :
    MeasurableSet {p : X × X | A.Within r p.1 p.2} := by
  have h : {p : X × X | A.Within r p.1 p.2} =
      ⋃ a : integerBox (n := n) r, {p : X × X | A.act a.val p.1 = p.2} := by
    ext p
    simp only [mem_setOf_eq, mem_iUnion]
    exact ⟨fun ⟨a,ha,he⟩ => ⟨⟨a,ha⟩,he⟩, fun ⟨a,he⟩ => ⟨a.val,a.property,he⟩⟩
  rw [h]
  exact MeasurableSet.iUnion fun a =>
    measurableSet_eq_fun ((A.measurable_act a.val).comp measurable_fst) measurable_snd

omit [StandardBorelSpace X] in
theorem vicinity_measurable (r : ℕ) {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet (A.vicinity r S) := by
  have h : A.vicinity r S = ⋃ a : integerBox (n := n) r, (A.act (-a.val)) ⁻¹' S := by
    ext x
    simp only [vicinity, mem_setOf_eq, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨y,hy,a,ha,rfl⟩
      exact ⟨⟨a,ha⟩, by simpa only [A.act_neg_left] using hy⟩
    · rintro ⟨a,ha⟩
      exact ⟨_,ha,a.val,a.property,A.act_neg_right a.val x⟩
  rw [h]
  exact MeasurableSet.iUnion fun a => A.measurable_act _ hS

def WithinOn (r : ℕ) (S : Set X) (x y : X) : Prop :=
  x ∈ S ∧ y ∈ S ∧ A.Within r x y

def Component (r : ℕ) (S : Set X) (x : X) : Set X :=
  {y | ReflTransGen (A.WithinOn r S) x y}

omit [StandardBorelSpace X] in
theorem component_of_withinOn {r : ℕ} {S : Set X} {x y : X}
    (h : A.WithinOn r S x y) : y ∈ A.Component r S x := ReflTransGen.single h

omit [StandardBorelSpace X] in
theorem component_symm {r : ℕ} {S : Set X} {x y : X}
    (h : y ∈ A.Component r S x) : x ∈ A.Component r S y :=
  ReflTransGen.symmetric (fun _ _ hxy => ⟨hxy.2.1, hxy.1, A.within_symm hxy.2.2⟩) h

omit [StandardBorelSpace X] in
theorem component_target_mem {r : ℕ} {S : Set X} {x y : X}
    (hx : x ∈ S) (h : y ∈ A.Component r S x) : y ∈ S := by
  cases h with
  | refl => exact hx
  | tail _ hlast => exact hlast.2.1

omit [StandardBorelSpace X] in
theorem component_mono {r s : ℕ} {S T : Set X} (hr : r ≤ s) (hST : S ⊆ T) (x : X) :
    A.Component r S x ⊆ A.Component s T x :=
  fun _ h => h.mono fun _ _ hxy =>
    ⟨hST hxy.1, hST hxy.2.1, A.within_mono hr hxy.2.2⟩

omit [StandardBorelSpace X] in
theorem component_subset_orbit (r : ℕ) (S : Set X) (x : X) :
    A.Component r S x ⊆ Set.range (fun a => A.act a x) := by
  intro y hy
  induction hy with
  | refl => exact ⟨0,A.zero_act x⟩
  | tail _ h yz =>
    obtain ⟨a,ha⟩ := yz
    obtain ⟨b,_,hb⟩ := h.2.2
    rw [← ha] at hb
    exact ⟨b+a,(A.add_act b a x).trans hb⟩

omit [StandardBorelSpace X] in
theorem component_orbit_countable (r : ℕ) (S : Set X) (x : X) :
    (A.Component r S x).Countable :=
  (Set.countable_range (fun a => A.act a x)).mono (A.component_subset_orbit r S x)

def saturation (r : ℕ) (S T : Set X) : Set X :=
  T ∪ {x | ∃ y ∈ T ∩ S, x ∈ A.Component r S y}

omit [StandardBorelSpace X] in
theorem saturation_measurable (r : ℕ) {S T : Set X}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    MeasurableSet (A.saturation r S T) := by
  let F (U : Set X) : Set X := U ∪ (A.vicinity r (U ∩ S) ∩ S)
  have hFm (U : Set X) (hU : MeasurableSet U) : MeasurableSet (F U) :=
    hU.union ((A.vicinity_measurable r (hU.inter hS)).inter hS)
  have hStep : ∀ m, MeasurableSet (F^[m] T) := by
    intro m
    induction m with
    | zero => exact hT
    | succ m hm => rw [Function.iterate_succ_apply']; exact hFm _ hm
  have hr {x y : X} {m : ℕ} (hx : x ∈ F^[m] T) (hy : A.WithinOn r S x y) :
      y ∈ F^[m+1] T := by
    rw [Function.iterate_succ_apply']
    exact .inr ⟨⟨x,⟨hx,hy.1⟩,hy.2.2⟩, hy.2.1⟩
  have h : A.saturation r S T = ⋃ m, F^[m] T := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro (hx | ⟨y,hy,h⟩)
      · exact ⟨0,hx⟩
      · induction h with
        | refl => exact ⟨0,hy.1⟩
        | tail _ hl ih =>
          obtain ⟨m,hm⟩ := ih
          exact ⟨m+1,hr hm hl⟩
    · rintro ⟨m,hm⟩
      induction m generalizing x with
      | zero => exact .inl hm
      | succ m ih =>
        rw [Function.iterate_succ_apply'] at hm
        rcases hm with hx | ⟨⟨y,⟨hy,hys⟩,hyx⟩,hxs⟩
        · exact ih _ hx
        · rcases ih _ hy with h | ⟨z,hz,hh⟩
          · exact .inr ⟨y,⟨h,hys⟩,ReflTransGen.single ⟨hys,hxs,hyx⟩⟩
          · exact .inr ⟨z,hz,hh.tail ⟨hys,hxs,hyx⟩⟩
  rw [h]
  exact MeasurableSet.iUnion hStep

end FreeBorelIntegerAction

end BorelGraphMission
