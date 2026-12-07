import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum

/-! The prime and palette bound used for the subquadratic coloring theorem. -/

namespace BorelGraphMission

noncomputable def subquadraticPaletteConstant : ℝ := Real.rpow 28 (3 / 2 : ℝ)

theorem subquadraticPaletteConstant_pos : 0 < subquadraticPaletteConstant :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem exists_prime_palette_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ 7 * n ≤ p ^ 2 ∧
      ((p ^ 3 : ℕ) : ℝ) ≤ subquadraticPaletteConstant * Real.rpow (n : ℝ) (3 / 2 : ℝ) := by
  let m := Nat.sqrt (7 * n)
  have hm : 2 ≤ m := Nat.le_sqrt'.2 (by omega)
  obtain ⟨p, hp, hmp, hpm⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  refine ⟨p, hp, by omega, ?_, ?_⟩
  · exact (Nat.lt_succ_sqrt' (7 * n)).le.trans
      (Nat.pow_le_pow_left (show m.succ ≤ p from hmp) 2)
  have hpSq : p ^ 2 ≤ 28 * n := calc
    p ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hpm 2
    _ = 4 * m ^ 2 := by ring
    _ ≤ 28 * n := by
      have h := Nat.mul_le_mul_left 4 (Nat.sqrt_le' (7 * n))
      rw [← Nat.mul_assoc] at h
      exact h
  have hpSqReal : (p : ℝ) ^ (2 : ℕ) ≤ 28 * (n : ℝ) := by exact_mod_cast hpSq
  have hp₀ : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  calc
    ((p ^ 3 : ℕ) : ℝ) = (p : ℝ) ^ ((2 : ℝ) * (3 / 2 : ℝ)) := by
      rw [show (2 : ℝ) * (3 / 2 : ℝ) = (3 : ℕ) from by norm_num, Real.rpow_natCast, Nat.cast_pow]
    _ = Real.rpow ((p : ℝ) ^ (2 : ℕ)) (3 / 2 : ℝ) := by
      rw [Real.rpow_mul hp₀, show (2 : ℝ) = (2 : ℕ) from by norm_num, Real.rpow_natCast]
      rfl
    _ ≤ Real.rpow (28 * (n : ℝ)) (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg hp₀ _) hpSqReal (by norm_num)
    _ = subquadraticPaletteConstant * Real.rpow (n : ℝ) (3 / 2 : ℝ) :=
      Real.mul_rpow (by norm_num) hn₀

end BorelGraphMission
