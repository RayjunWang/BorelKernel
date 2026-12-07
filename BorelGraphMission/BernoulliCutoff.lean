import BorelGraphMission.BernoulliLocal
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic

/-! A finite admissible set can be extended to a finite admissible neighborhood. -/

namespace BorelGraphMission.BernoulliGeometry

open Set

private def wordsUpTo {α : Type*} [Fintype α] [DecidableEq α] : ℕ → Finset (List α)
  | 0 => {[]}
  | m + 1 => insert [] ((Finset.univ ×ˢ wordsUpTo m).image (fun p => p.1 :: p.2))

private theorem mem_wordsUpTo {α : Type*} [Fintype α] [DecidableEq α]
    {w : List α} {m : ℕ} (h : w.length ≤ m) : w ∈ wordsUpTo m := by
  induction m generalizing w with
  | zero =>
    have hz : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [hz, wordsUpTo]
  | succ m ih =>
    cases w with
    | nil => simp [wordsUpTo]
    | cons a w =>
      exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨(a, w), Finset.mem_product.mpr
          ⟨Finset.mem_univ a, ih (by simpa using h)⟩, rfl⟩)

private theorem finite_height_le {n : ℕ} (L : ℕ) :
    {v : Group n | height v ≤ L}.Finite := by
  have hf := (wordsUpTo (α := Fin n × Bool) (2 * L)).finite_toSet.image FreeGroup.mk
  refine hf.subset ?_
  intro v hv
  have hv₁ := (norm_le_height v).trans (Nat.mul_le_mul_left 2 (show height v ≤ L from hv))
  exact ⟨v.toWord, mem_wordsUpTo hv₁, FreeGroup.mk_toWord⟩

theorem equation_of_singleTrue {n : ℕ} {e a : Group n} (ha : adjacent e a) :
    equation e (fun v => decide (v = a)) := by
  rcases ha with h | ⟨i, hi⟩
  · subst a
    simp only [equation, decide_true, true_iff, decide_eq_false_iff_not]
    intro i heq
    exact FreeGroup.of_ne_one i (mul_right_cancel (heq.trans (one_mul e).symm))
  · have hae : e ≠ a := by
      rintro rfl
      exact FreeGroup.of_ne_one i (mul_right_cancel ((one_mul e).trans hi).symm)
    simp only [equation, decide_eq_true_eq, decide_eq_false_iff_not, hae, false_iff]
    exact fun h => h i hi.symm

private theorem nontrivialInput {n : ℕ} (hn : 2 ≤ n) (e c : Group n) :
    ∃ i : Fin n, FreeGroup.of i * e ≠ c := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  by_cases hi : FreeGroup.of i * e = c
  · refine ⟨j, fun hj => ?_⟩
    have h := FreeGroup.of_injective (mul_right_cancel (hi.trans hj.symm))
    have hh := congrArg Fin.val h
    change 0 = 1 at hh
    omega
  · exact ⟨i, hi⟩

private theorem output_ne_input {n : ℕ} (e : Group n) (i : Fin n) :
    FreeGroup.of i * e ≠ e := fun h => FreeGroup.of_ne_one i
  (mul_right_cancel (h.trans (one_mul e).symm))

theorem localTuple_of_singleZero {n : ℕ} (hn : 2 ≤ n) (q : Group n → Option Bool)
    {e v c : Group n} (hv : adjacent e v)
    (hc : ∀ z, adjacent e z → ∀ a, q z = some a → z = c ∧ a = false)
    (b : Bool) (hb : accepts (q v) b) :
    ∃ w : Group n → Bool, equation e w ∧ w v = b ∧
      ∀ u, adjacent e u → accepts (q u) (w u) := by
  have hChoose (a : Group n) (ha : adjacent e a) (hval : decide (v = a) = b)
      (hzero : ∀ z, adjacent e z → ∀ a₀, q z = some a₀ → z ≠ a) :
      ∃ w : Group n → Bool, equation e w ∧ w v = b ∧
        ∀ u, adjacent e u → accepts (q u) (w u) := by
    refine ⟨fun z => decide (z = a), equation_of_singleTrue ha, hval, ?_⟩
    intro u hu a₀ hq
    rw [(hc u hu a₀ hq).2]
    exact decide_eq_false (hzero u hu a₀ hq)
  cases b
  · by_cases h : e = v ∨ e = c
    · obtain h | h := h
      · obtain ⟨i, hi⟩ := nontrivialInput hn e c
        refine hChoose (FreeGroup.of i * e) (Or.inr ⟨i, rfl⟩) ?_ ?_
        · exact decide_eq_false (h.symm.trans_ne (output_ne_input e i).symm)
        · intro u hu a₀ hq
          rw [(hc u hu a₀ hq).1]
          exact hi.symm
      · obtain ⟨i, hi⟩ := nontrivialInput hn e v
        refine hChoose (FreeGroup.of i * e) (Or.inr ⟨i, rfl⟩) (decide_eq_false hi.symm) ?_
        intro u hu a₀ hq
        rw [(hc u hu a₀ hq).1, ← h]
        exact (output_ne_input e i).symm
    · refine hChoose e (Or.inl rfl) (decide_eq_false (fun heq => h (Or.inl heq.symm))) ?_
      intro u hu a₀ hq
      rw [(hc u hu a₀ hq).1]
      exact fun heq => h (Or.inr heq.symm)
  · refine hChoose v hv (decide_eq_true rfl) ?_
    intro z hz a₀ hq heq
    subst z
    have hfalse := (hc v hz a₀ hq).2
    have htrue := hb a₀ hq
    cases htrue
    cases hfalse

private theorem localTuple_of_fullyAssigned {n : ℕ} (q : Group n → Option Bool)
    {e v : Group n} {w : Group n → Bool} (hw : equation e w)
    (hv : adjacent e v) (hq : ∀ z, adjacent e z → q z = some (w z))
    (b : Bool) (hb : accepts (q v) b) :
    ∃ w' : Group n → Bool, equation e w' ∧ w' v = b ∧
      ∀ u, adjacent e u → accepts (q u) (w' u) := by
  refine ⟨w, hw, (hb _ (hq v hv)).symm, ?_⟩
  intro u hu c hc
  exact Option.some.inj ((hq u hu).symm.trans hc)

private noncomputable def cutoff {n : ℕ} (w : Group n → Bool) (L : ℕ) (v : Group n) : Option Bool :=
  open Classical in
  if height v ≤ L then some (w v)
  else if ∃ e, adjacent e v ∧ v ≠ parentVariable e ∧
      height (parentVariable e) = L ∧ w (parentVariable e) = true then some false
  else none

private theorem cutoff_child {n : ℕ} {w : Group n → Bool} {L : ℕ} {e v : Group n}
    (hv : adjacent e v) (hne : v ≠ parentVariable e) (hL : ¬ height v ≤ L) :
    cutoff w L v = (if height (parentVariable e) = L ∧ w (parentVariable e) = true
      then some false else none) := by
  classical
  unfold cutoff
  rw [if_neg hL]
  congr 1
  refine propext ⟨?_, fun h => ⟨e, hv, hne, h⟩⟩
  rintro ⟨e', ha, hn, hh, hw⟩
  obtain ⟨h₁, hp₁⟩ := childVariable_parent hv hne
  obtain ⟨h₂, hp₂⟩ := childVariable_parent ha hn
  have he : e' = e := hp₂.symm.trans hp₁
  simpa [he] using And.intro hh hw

private theorem cutoff_local {n : ℕ} (hn : 2 ≤ n) {w : Group n → Bool}
    (hw : ∀ e, equation e w) (L : ℕ) : admissible (cutoff w L) := by
  classical
  intro e v hv b hb
  let c := parentVariable e
  have hc : adjacent e c := parentVariable_adjacent e
  have hstep (z : Group n) (hz : adjacent e z) (hne : z ≠ c) :
      height z = height c + 1 := height_child hz hne
  by_cases hL₁ : height c < L
  · refine localTuple_of_fullyAssigned _ (hw e) hv ?_ b hb
    intro z hz
    have : height z ≤ L := by
      by_cases he : z = c
      · simpa [he] using hL₁.le
      · rw [hstep z hz he]
        omega
    simp [cutoff, this]
  by_cases hL₂ : height c = L
  · by_cases hval : w c = true
    · refine localTuple_of_fullyAssigned _ (equation_of_singleTrue hc) hv ?_ b hb
      intro z hz
      by_cases he : z = c
      · subst z
        simp [cutoff, hL₂, hval]
      · rw [cutoff_child hz he (by rw [hstep z hz he, hL₂]; omega)]
        rw [if_pos (show height (parentVariable e) = L ∧ w (parentVariable e) = true from
          ⟨hL₂, hval⟩)]
        simp [he]
    · refine localTuple_of_singleZero hn _ (c := c) hv ?_ b hb
      intro z hz a hq
      by_cases he : z = c
      · subst z
        simp [cutoff, hL₂, Bool.eq_false_of_not_eq_true hval] at hq
        exact ⟨rfl, hq⟩
      · rw [cutoff_child hz he (by rw [hstep z hz he, hL₂]; omega)] at hq
        rw [if_neg (fun h : height (parentVariable e) = L ∧ w (parentVariable e) = true =>
          hval h.2)] at hq
        cases hq
  · refine localTuple_of_singleZero hn _ (c := c) hv ?_ b hb
    intro z hz a hq
    by_cases he : z = c
    · subst z
      have hnL : ¬height c ≤ L := by omega
      simp only [cutoff, if_neg hnL] at hq
      split at hq
      · exact ⟨rfl, (Option.some.inj hq).symm⟩
      · cases hq
    · rw [cutoff_child hz he (by rw [hstep z hz he]; omega)] at hq
      rw [if_neg (fun h : height (parentVariable e) = L ∧ w (parentVariable e) = true =>
        hL₂ h.1)] at hq
      cases hq

theorem finitePatch_extension {n : ℕ} (hn : 2 ≤ n) {q : Group n → Option Bool}
    (hq : admissible q) (hFinite : {v | q v ≠ none}.Finite) :
    ∃ Q : Group n → Option Bool, admissible Q ∧ {v | Q v ≠ none}.Finite ∧
      (∀ v b, q v = some b → Q v = some b) ∧ Q 1 ≠ none := by
  classical
  let L := hFinite.toFinset.sup height
  let w (v : Group n) := (solvePatch hq v).val
  refine ⟨cutoff w L, cutoff_local hn (solvePatch_equation hq) _, ?_, ?_, ?_⟩
  · apply (finite_height_le (L + 1)).subset
    intro v hv
    by_cases hLv : height v ≤ L
    · exact hLv.trans (Nat.le_succ L)
    change cutoff w L v ≠ none at hv
    unfold cutoff at hv
    rw [if_neg hLv] at hv
    split at hv
    · rename_i h
      obtain ⟨e, hAdj, hNe, hh, _⟩ := h
      change height v ≤ L + 1
      rw [height_child hAdj hNe, hh]
    · exact (hv rfl).elim
  · intro v b hv
    have hmem : v ∈ hFinite.toFinset := hFinite.mem_toFinset.mpr (show q v ≠ none by simp [hv])
    have hL : height v ≤ L := Finset.le_sup hmem
    have h := (solvePatch hq v).property b hv
    simp [cutoff, hL, w, h]
  · have h : height (1 : Group n) ≤ L := by rw [height]; simp
    simp [cutoff, h]

end BorelGraphMission.BernoulliGeometry
