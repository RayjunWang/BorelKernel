import Mathlib.GroupTheory.FreeGroup.Reduce

namespace BorelGraphMission.BernoulliGeometry

abbrev Group (n : ℕ) := FreeGroup (Fin n)

open FreeGroup

def step {n : ℕ} (i : Fin n) (positive : Bool) : Group n :=
  if positive then of i else (of i)⁻¹

theorem step_true {n : ℕ} (i : Fin n) : step i true = of i := rfl
theorem step_false {n : ℕ} (i : Fin n) : step i false = (of i)⁻¹ := rfl

theorem step_word {n : ℕ} (i : Fin n) (b : Bool) : (step i b).toWord = [(i, b)] := by
  cases b <;> simp [step, toWord_inv, toWord_of, invRev]

theorem step_mul_word_of_cancel {n : ℕ} (i : Fin n) (b : Bool) {x : Group n}
    {w : List (Fin n × Bool)} (hx : x.toWord = (i, !b) :: w) : (step i b * x).toWord = w := by
  rw [toWord_mul, step_word, List.singleton_append, reduce.cons, reduce_toWord, hx]
  cases b <;> simp

theorem step_mul_word_of_noCancel {n : ℕ} (i : Fin n) (b : Bool) {x : Group n}
    (hx : x.toWord.head? ≠ some (i, !b)) : (step i b * x).toWord = (i, b) :: x.toWord := by
  rw [toWord_mul, step_word, List.singleton_append, reduce.cons, reduce_toWord]
  cases hw : x.toWord with
  | nil => rfl
  | cons head tail =>
    obtain ⟨j, c⟩ := head
    have hNe : ¬ (i = j ∧ b = !c) := by
      rintro ⟨rfl, rfl⟩
      simp [hw] at hx
    simp [hNe]

theorem norm_step_mul_cancel {n : ℕ} (i : Fin n) (b : Bool) {x : Group n}
    (hx : x.toWord.head? = some (i, !b)) : norm (step i b * x) + 1 = norm x := by
  cases hw : x.toWord with
  | nil => simp [hw] at hx
  | cons head tail =>
    have hHead : head = (i, !b) := Option.some.inj (by simpa [hw] using hx)
    simp only [FreeGroup.norm, step_mul_word_of_cancel i b (hHead ▸ hw), hw, List.length_cons]

theorem norm_step_mul_noCancel {n : ℕ} (i : Fin n) (b : Bool) {x : Group n}
    (hx : x.toWord.head? ≠ some (i, !b)) : norm (step i b * x) = norm x + 1 := by
  simp only [FreeGroup.norm, step_mul_word_of_noCancel i b hx, List.length_cons]

def adjacent {n : ℕ} (e v : Group n) : Prop :=
  v = e ∨ ∃ i : Fin n, v = of i * e

def negativeHead {n : ℕ} (g : Group n) : Prop :=
  ∃ i : Fin n, g.toWord.head? = some (i, false)

instance {n : ℕ} : DecidablePred (negativeHead (n := n)) :=
  fun g => inferInstanceAs (Decidable (∃ i : Fin n, g.toWord.head? = some (i, false)))

/-- Distance from the identity variable in the incidence tree. -/
def variableRank {n : ℕ} (v : Group n) : ℕ := 2 * norm v

/-- Distance from the identity variable to the equation at an index. -/
def equationRank {n : ℕ} (e : Group n) : ℕ :=
  if negativeHead e then 2 * norm e - 1 else 2 * norm e + 1

theorem equationRank_ne_variableRank {n : ℕ} (e v : Group n) :
    equationRank e ≠ variableRank v := by
  unfold equationRank variableRank
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    have hm := norm_step_mul_cancel i true hi
    omega
  · omega

theorem equation_own_before {n : ℕ} (e : Group n) :
    equationRank e < variableRank e ↔ negativeHead e := by
  unfold equationRank variableRank
  by_cases h : negativeHead e
  · rw [if_pos h]
    refine iff_of_true ?_ h
    obtain ⟨i, hi⟩ := h
    have hm := norm_step_mul_cancel i true hi
    omega
  · rw [if_neg h]
    exact iff_of_false (by omega) h

theorem equation_input_before {n : ℕ} (e : Group n) (i : Fin n) :
    variableRank (of i * e) < equationRank e ↔ e.toWord.head? = some (i, false) := by
  unfold equationRank variableRank
  by_cases hi : e.toWord.head? = some (i, false)
  · have hm := norm_step_mul_cancel i true hi
    rw [step_true] at hm
    rw [if_pos (show negativeHead e from ⟨i, hi⟩)]
    refine iff_of_true ?_ hi
    omega
  · have hm := norm_step_mul_noCancel i true hi
    rw [step_true] at hm
    refine iff_of_false ?_ hi
    split <;> omega

theorem equation_unique_parent {n : ℕ} (e : Group n) :
    ∃! v, adjacent e v ∧ variableRank v < equationRank e := by
  by_cases he : negativeHead e
  · obtain ⟨i, hi⟩ := he
    refine ⟨of i * e, ⟨Or.inr ⟨i, rfl⟩, (equation_input_before e i).mpr hi⟩, ?_⟩
    rintro v ⟨hvEq | ⟨j, rfl⟩, hv⟩
    · subst v
      have heLt := (equation_own_before e).mpr ⟨i, hi⟩
      omega
    · have hh := (equation_input_before e j).mp hv
      rw [hi] at hh
      cases hh
      rfl
  · refine ⟨e, ⟨Or.inl rfl, ?_⟩, ?_⟩
    · exact lt_of_le_of_ne (not_lt.mp (mt (equation_own_before e).mp he))
        (equationRank_ne_variableRank _ _).symm
    · rintro v ⟨rfl | ⟨i, rfl⟩, hv⟩
      · rfl
      · exact (he ⟨i, (equation_input_before e i).mp hv⟩).elim

theorem equation_incoming_before {n : ℕ} (v : Group n) (i : Fin n) :
    equationRank ((of i)⁻¹ * v) < variableRank v ↔ v.toWord.head? = some (i, true) := by
  by_cases hi : v.toWord.head? = some (i, true)
  · have hm := norm_step_mul_cancel i false hi
    rw [step_false] at hm
    have hle : equationRank ((of i)⁻¹ * v) ≤ 2 * norm ((of i)⁻¹ * v) + 1 := by
      unfold equationRank
      split <;> omega
    refine iff_of_true ?_ hi
    unfold variableRank
    omega
  · have hw := step_mul_word_of_noCancel i false hi
    rw [step_false] at hw
    have hh : negativeHead ((of i)⁻¹ * v) := ⟨i, by rw [hw]; rfl⟩
    have hm := norm_step_mul_noCancel i false hi
    rw [step_false] at hm
    unfold equationRank variableRank
    rw [if_pos hh]
    simp only [hi, iff_false, not_lt]
    omega

theorem variable_unique_parent {n : ℕ} {v : Group n} (hv : v ≠ 1) :
    ∃! e, adjacent e v ∧ equationRank e < variableRank v := by
  cases hw : v.toWord with
  | nil => exact (hv (toWord_eq_nil_iff.mp hw)).elim
  | cons head tail =>
    obtain ⟨i, b⟩ := head
    have hi : v.toWord.head? = some (i, b) := by rw [hw]; rfl
    cases b
    · refine ⟨v, ⟨Or.inl rfl, (equation_own_before v).mpr ⟨i, hi⟩⟩, ?_⟩
      rintro e ⟨h | ⟨j, h⟩, he⟩
      · exact h.symm
      · have heq : e = (of j)⁻¹ * v := by rw [h, inv_mul_cancel_left]
        subst e
        have hh := (equation_incoming_before v j).mp he
        simp [hi] at hh
    · refine ⟨(of i)⁻¹ * v, ⟨Or.inr ⟨i, by rw [mul_inv_cancel_left]⟩,
        (equation_incoming_before v i).mpr hi⟩, ?_⟩
      rintro e ⟨rfl | ⟨j, h⟩, he⟩
      · obtain ⟨j, hj⟩ := (equation_own_before v).mp he
        simp [hi] at hj
      · have heq : e = (of j)⁻¹ * v := by rw [h, inv_mul_cancel_left]
        subst e
        have hh := (equation_incoming_before v j).mp he
        rw [hi] at hh
        cases hh
        rfl

end BorelGraphMission.BernoulliGeometry
