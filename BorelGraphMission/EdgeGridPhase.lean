import BorelGraphMission.EdgePhaseMeasurable

/-! Coordinate parity relative to a chosen point in a free integer orbit. -/

namespace BorelGraphMission.FreeBorelIntegerAction

open Function Set
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] {n : ℕ} (A : FreeBorelIntegerAction n X)

def orbitRelation (x y : X) : Prop :=
  ∃ a : Fin n → ℤ, A.act a x = y

theorem orbitRelation_refl (x : X) : A.orbitRelation x x := ⟨0,A.zero_act x⟩

theorem orbitRelation_symm {x y : X} (h : A.orbitRelation x y) : A.orbitRelation y x := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨-a,A.act_neg_left a x⟩

theorem orbitRelation_trans {x y z : X} (hx : A.orbitRelation x y) (hy : A.orbitRelation y z) :
    A.orbitRelation x z := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨b+a,A.add_act b a x⟩

def orbitSetoid : Setoid X where
  r := A.orbitRelation
  iseqv := ⟨A.orbitRelation_refl, A.orbitRelation_symm,A.orbitRelation_trans⟩

noncomputable def position (base x : X) : Fin n → ℤ :=
  if h : A.orbitRelation base x then h.choose else 0

theorem act_position {base x : X} (h : A.orbitRelation base x) :
    A.act (A.position base x) base = x := by
  unfold position
  rw [dif_pos h]
  exact h.choose_spec

theorem position_eq {base x : X} {a : Fin n → ℤ} (h : A.act a base = x) :
    A.position base x = a :=
  A.act_free_injective base ((A.act_position ⟨a,h⟩).trans h.symm)

theorem position_step {base x : X} (h : A.orbitRelation base x) (i : Fin n) (s : Bool) :
    A.position base (A.step i s x) = signedBasis i s + A.position base x := by
  apply A.position_eq
  rw [A.add_act, A.act_position h]
  rfl

theorem orbitClosed {base x : X} (hx : A.orbitRelation base x) (i : Fin n) (s : Bool) :
    A.orbitRelation base (A.step i s x) :=
  A.orbitRelation_trans hx ⟨_,rfl⟩

noncomputable def localPhase (base x : X) (j : Fin n) : Bool :=
  decide (((A.position base x) j) % 2 = 1)

private theorem parity_increment (a : ℤ) (h : Int.natAbs a = 1) (b : ℤ) :
    decide ((a+b) % 2 = 1) = !(decide (b % 2 = 1)) := by
  by_cases hb : b % 2 = 1
  · have hm : (a+b) % 2 ≠ 1 := by omega
    simp [hb,hm]
  · have hm : (a+b) % 2 = 1 := by omega
    simp [hb,hm]

theorem localPhase_step {base x : X} (hx : A.orbitRelation base x) (i : Fin n) (s : Bool)
    (k : Fin n) : A.localPhase base (A.step i s x) k =
      if k = i then !A.localPhase base x k else A.localPhase base x k := by
  unfold localPhase
  rw [A.position_step hx]
  change decide ((signedBasis i s k + A.position base x k) % 2 = 1) = _
  by_cases h : k = i
  · rw [if_pos h]
    apply parity_increment
    subst k
    cases s <;> simp [signedBasis,integerBasisVector]
  · rw [if_neg h]
    have hz : signedBasis i s k = 0 := by cases s <;> simp [signedBasis,integerBasisVector,h]
    rw [hz,zero_add]

private noncomputable def reference (base x : X) : X :=
  if A.orbitRelation base x then base else (Quotient.mk A.orbitSetoid x).out

private theorem reference_orbit (base x : X) : A.orbitRelation (A.reference base x) x := by
  unfold reference
  split_ifs with h
  · exact h
  · exact Quotient.exact (Quotient.out_eq (Quotient.mk A.orbitSetoid x))

private theorem reference_step (base x : X) (i : Fin n) (s : Bool) :
    A.reference base (A.step i s x) = A.reference base x := by
  have he : A.orbitRelation base (A.step i s x) ↔ A.orbitRelation base x :=
    ⟨fun h => A.orbitRelation_trans h (A.orbitRelation_symm ⟨_,rfl⟩),
      fun h => A.orbitClosed h _ _⟩
  have hm : Quotient.mk A.orbitSetoid (A.step i s x) = Quotient.mk A.orbitSetoid x :=
    Quotient.sound (A.orbitRelation_symm ⟨_,rfl⟩)
  simp [reference,he,hm]

noncomputable def globalPhase (base : X) (x : X) : Fin n → Bool :=
  A.localPhase (A.reference base x) x

theorem globalPhase_alternating (base : X) : A.IsAlternatingPhase (A.globalPhase base) := by
  intro x i s k
  unfold globalPhase
  rw [A.reference_step]
  exact A.localPhase_step (A.reference_orbit base x) i s k

theorem globalPhase_eq_local {base x : X} (hx : A.orbitRelation base x) :
    A.globalPhase base x = A.localPhase base x := by
  rw [globalPhase,reference,if_pos hx]

variable [StandardBorelSpace X]

theorem orbitRelation_measurable :
    MeasurableSet {p : X × X | A.orbitRelation p.1 p.2} := by
  change MeasurableSet {p : X × X | ∃ a : Fin n → ℤ, A.act a p.1 = p.2}
  simpa only [Set.setOf_exists] using MeasurableSet.iUnion fun a =>
    measurableSet_eq_fun ((A.measurable_act a).comp measurable_fst) measurable_snd

theorem position_measurable : Measurable (fun p : X × X => A.position p.1 p.2) := by
  apply measurable_to_countable'
  intro z
  have he :
      (fun p : X × X => A.position p.1 p.2) ⁻¹' {z} =
      {p : X × X | A.act z p.1 = p.2} ∪
        ({p : X × X | A.orbitRelation p.1 p.2}ᶜ ∩ {p : X × X | (0 : Fin n → ℤ) = z}) := by
    ext p
    constructor
    · intro h
      change A.position p.1 p.2 = z at h
      by_cases hp : A.orbitRelation p.1 p.2
      · exact .inl (h ▸ A.act_position hp)
      · exact .inr ⟨hp,(dif_neg hp).symm.trans h⟩
    · rintro (h | ⟨hn,hz⟩)
      · exact A.position_eq h
      · exact (dif_neg hn).trans hz
  rw [he]
  exact (measurableSet_eq_fun ((A.measurable_act z).comp measurable_fst) measurable_snd).union
    (A.orbitRelation_measurable.compl.inter (MeasurableSet.const _))

theorem localPhase_measurable : Measurable (fun p : X × X => A.localPhase p.1 p.2) :=
  (measurable_of_countable (fun a : Fin n → ℤ => fun j => decide (a j % 2 = 1))).comp
    A.position_measurable

end BorelGraphMission.FreeBorelIntegerAction
