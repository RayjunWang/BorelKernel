import BorelGraphMission.Words
import BorelGraphMission.CountableProjection
import Mathlib.Data.Finset.Max

set_option autoImplicit false

namespace BorelGraphMission.WordRecoloring

open Set

universe u v

section

variable {X : Type u} {A : Type v} {k N : ℕ}
variable (D : Digraph X) (c : X → Fin k) (W : Fin k → Word A N)

def display (p : X → Fin N) (x : X) : A :=
  W (c x) (p x)

def clash (p : X → Fin N) (x : X) : Prop :=
  ∃ y : X, D.Arc x y ∧ display c W p x = display c W p y

def advance (j : Fin N) : Fin N :=
  if h : j.val + 1 < N then ⟨j.val + 1, h⟩ else j

noncomputable def next (p : X → Fin N) (x : X) : Fin N := by
  classical
  exact if clash D c W p x then advance (p x) else p x

noncomputable def round (hN : 0 < N) : ℕ → X → Fin N
  | 0 => fun _ => ⟨0,hN⟩
  | t+1 => next D c W (round hN t)

theorem round_zero (hN : 0 < N) (x : X) :
    (round D c W hN 0 x).val = 0 := rfl

theorem round_monotone (hN : 0 < N) (x : X) :
    Monotone (fun t => round D c W hN t x) := by
  apply monotone_nat_of_le_succ
  intro t
  change round D c W hN t x ≤ next D c W (round D c W hN t) x
  unfold next advance
  split_ifs
  · exact Nat.le_succ _
  · rfl
  · rfl

theorem round_succ_le (hN : 0 < N) (t : ℕ) (x : X) :
    (round D c W hN (t+1) x).val ≤ (round D c W hN t x).val + 1 := by
  change (next D c W (round D c W hN t) x).val ≤ _
  unfold next advance
  split_ifs <;> simp

theorem round_of_no_clash (hN : 0 < N) (t : ℕ) (x : X)
    (h : ¬ clash D c W (round D c W hN t) x) :
    round D c W hN (t+1) x = round D c W hN t x := by
  change next D c W (round D c W hN t) x = _
  simp [next,h]

theorem round_of_clash (hN : 0 < N) (t : ℕ) (x : X)
    (h : clash D c W (round D c W hN t) x)
    (hnext : (round D c W hN t x).val+1 < N) :
    (round D c W hN (t+1) x).val = (round D c W hN t x).val+1 := by
  change (next D c W (round D c W hN t) x).val = _
  simp [next,advance,h,hnext]

variable [MeasurableSpace X] [StandardBorelSpace X] [Fintype A]

theorem display_fibers (hc : ∀ i : Fin k, MeasurableSet (c ⁻¹' {i}))
    {p : X → Fin N} (hp : Measurable p) (a : A) :
    MeasurableSet (display c W p ⁻¹' {a}) := by
  have h : display c W p ⁻¹' {a} =
      ⋃ i : Fin k, ⋃ j : {j : Fin N // W i j = a}, (c ⁻¹' {i}) ∩ (p ⁻¹' {j.val}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff]
    constructor
    · intro hm
      exact ⟨c x,⟨p x,hm⟩,rfl,rfl⟩
    · rintro ⟨i,j,hi,hj⟩
      rw [display,hi,hj]
      exact j.property
  rw [h]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    (hc i).inter (hp (measurableSet_singleton j.val))

theorem measurable_clash (hBorel : D.IsBorel) {n : ℕ} (hOut : D.OutdegreeLE n)
    (hc : ∀ i : Fin k, MeasurableSet (c ⁻¹' {i})) {p : X → Fin N} (hp : Measurable p) :
    MeasurableSet {x : X | clash D c W p x} := by
  apply measurableSet_exists_rel
  · have he : {xy : X × X | display c W p xy.1 = display c W p xy.2} =
        ⋃ a : A, (display c W p ⁻¹' {a}) ×ˢ (display c W p ⁻¹' {a}) := by
      ext xy
      simp only [mem_setOf_eq, mem_iUnion, mem_prod, mem_preimage, mem_singleton_iff]
      exact ⟨fun h => ⟨_,rfl,h.symm⟩, fun ⟨_,h₁,h₂⟩ => h₁.trans h₂.symm⟩
    change MeasurableSet ({xy : X × X | D.Arc xy.1 xy.2} ∩
      {xy : X × X | display c W p xy.1 = display c W p xy.2})
    rw [he]
    exact hBorel.inter (MeasurableSet.iUnion fun a =>
      (display_fibers c W hc hp a).prod (display_fibers c W hc hp a))
  · intro x
    exact (finite_of_encard_le_coe (hOut x)).countable.mono fun _ hy => hy.1

theorem measurable_round (hBorel : D.IsBorel) {n : ℕ} (hOut : D.OutdegreeLE n)
    (hc : ∀ i : Fin k, MeasurableSet (c ⁻¹' {i})) (hN : 0 < N) :
    ∀ t, Measurable (round D c W hN t) := by
  intro t
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    change Measurable (next D c W (round D c W hN t))
    unfold next
    exact Measurable.ite (measurable_clash D c W hBorel hOut hc ih)
      ((measurable_of_finite advance).comp ih) ih

end

end BorelGraphMission.WordRecoloring
