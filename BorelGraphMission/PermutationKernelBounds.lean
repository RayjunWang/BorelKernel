import BorelGraphMission.PermutationKernels
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring

/-! Subexponential growth of small Hamming balls. -/

namespace BorelGraphMission.PermutationKernels

open scoped BigOperators

theorem card_errorSets_mul_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    (Fintype.card (ErrorSets V r) : ℝ) * t ^ r ≤ (1 + t) ^ Fintype.card V := by
  let P := (Finset.univ : Finset V).powerset
  let B := P.filter (fun A : Finset V => A.card ≤ r)
  have hMem (A : Finset V) : A ∈ B ↔ A.card ≤ r := by simp [B, P]
  have hCard : B.card = Fintype.card (ErrorSets V r) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight hMem)
  calc
    (Fintype.card (ErrorSets V r) : ℝ) * t ^ r = ∑ _ ∈ B, t ^ r := by
      simp only [Finset.sum_const, nsmul_eq_mul, hCard]
    _ ≤ ∑ E ∈ B, t ^ E.card := Finset.sum_le_sum fun E hE =>
      pow_le_pow_of_le_one ht ht₁ ((hMem E).mp hE)
    _ ≤ ∑ E ∈ P, t ^ E.card := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ => pow_nonneg ht _
    _ = (1 + t) ^ Fintype.card V := by
      simpa [P, add_comm] using (Finset.prod_add (fun _ : V => t) (fun _ => (1 : ℝ)) Finset.univ).symm

/-- For every positive exponential rate, sufficiently small relative error
sets have cardinality below that rate. The relative threshold works for all
finite vertex sets. -/
theorem exists_errorRate_for_exp_bound {α : ℝ} (hα : 0 < α) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ), (r : ℝ) ≤ ε * Fintype.card V →
        (Fintype.card (ErrorSets V r) : ℝ) ≤ Real.exp (α * Fintype.card V) := by
  let t := min (α / 2) (1 / 2 : ℝ)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht₁ : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have htα : t ≤ α / 2 := min_le_left _ _
  let ε := (α / 2) / (|Real.log t| + 1)
  have εpos : 0 < ε := div_pos (by positivity) (by positivity)
  have hεEq : ε * (|Real.log t| + 1) = α / 2 :=
    div_mul_cancel₀ _ (by positivity)
  have hεAbs : ε * |Real.log t| ≤ α / 2 := by nlinarith [εpos.le]
  refine ⟨ε, εpos, ?_⟩
  intro V _ _ r hr
  let N := Fintype.card V
  have hLog : Real.log (1 + t) ≤ α / 2 := by
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + t by positivity)
    linarith
  have hPenalty : -(r : ℝ) * Real.log t ≤ α / 2 * N := by
    calc
      -(r : ℝ) * Real.log t = (r : ℝ) * (-Real.log t) := by ring
      _ ≤ (r : ℝ) * |Real.log t| := mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
      _ ≤ (ε * N) * |Real.log t| := mul_le_mul_of_nonneg_right hr (abs_nonneg _)
      _ = (ε * |Real.log t|) * N := by ring
      _ ≤ α / 2 * N := mul_le_mul_of_nonneg_right hεAbs (by positivity)
  change (Fintype.card (ErrorSets V r) : ℝ) ≤ Real.exp (α * N)
  calc
    (Fintype.card (ErrorSets V r) : ℝ) ≤ (1 + t) ^ N / t ^ r :=
      (le_div_iff₀ (pow_pos ht _)).mpr (card_errorSets_mul_pow_le r ht.le ht₁)
    _ = Real.exp (N * Real.log (1 + t) - r * Real.log t) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by positivity), Real.exp_log ht]
    _ ≤ Real.exp (α * N) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hLog (show 0 ≤ (N : ℝ) by positivity)
      linarith

open Filter
open scoped Topology

/-- The count of near-kernel labels times the probability of passing a
positive-density family of independent probes goes to zero. The floor error
budget still captures a fixed positive fraction of the vertices. -/
theorem eventually_nearKernel_probe_bound {δ C : ℝ} (hδ : 0 < δ) (hC : 1 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let r := ⌊ε * (N : ℝ)⌋₊
      0 < ε * (N : ℝ) / 2 ∧ ε * (N : ℝ) / 2 ≤ (r : ℝ) ∧
        (3 * ((N : ℝ) + 1) * (Fintype.card (ErrorSets (Fin N) r) : ℝ)) *
          Real.exp (-(δ ^ 2 * ((N : ℝ) / (2 * C)) / 2)) < 1 / 4 := by
  let α := δ ^ 2 / (8 * C)
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨ε, hε, hBound⟩ := exists_errorRate_for_exp_bound hα
  have hNat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hOne : Tendsto (fun N : ℕ => (N : ℝ) * Real.exp (-α * (N : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 α hα).comp hNat
  have hZero : Tendsto (fun N : ℕ => Real.exp (-α * (N : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 α hα).comp hNat
  have hLimit : Tendsto (fun N : ℕ => 3 * ((N : ℝ) + 1) * Real.exp (-α * (N : ℝ)))
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (3 : ℝ))).mul (hOne.add hZero)
    simp only [add_zero, mul_zero] at h
    refine h.congr fun N => ?_
    ring
  have hEvent : ∀ᶠ N : ℕ in atTop,
      3 * ((N : ℝ) + 1) * Real.exp (-α * (N : ℝ)) < 1 / 4 :=
    hLimit.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨A, hA⟩ := eventually_atTop.mp hEvent
  refine ⟨ε, hε, max A ⌈2 / ε⌉₊, ?_⟩
  intro N hN
  let r := ⌊ε * (N : ℝ)⌋₊
  have hNceil : ⌈2 / ε⌉₊ ≤ N := (le_max_right _ _).trans hN
  have hLarge : 2 ≤ ε * (N : ℝ) := by
    have hCeil : 2 / ε ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNceil)
    simpa [mul_comm] using (div_le_iff₀ hε).mp hCeil
  have hrfloor : ε * (N : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hrupper : (r : ℝ) ≤ ε * (N : ℝ) := Nat.floor_le (by positivity)
  have hrbound : (Fintype.card (ErrorSets (Fin N) r) : ℝ) ≤ Real.exp (α * (N : ℝ)) := by
    simpa only [Fintype.card_fin] using hBound (Fin N) r (by simpa only [Fintype.card_fin] using hrupper)
  refine ⟨by linarith, by linarith, ?_⟩
  have hExpEq :
      α * (N : ℝ) + -(δ ^ 2 * ((N : ℝ) / (2 * C)) / 2) = -α * (N : ℝ) := by
    dsimp [α]
    field_simp
    ring
  calc
    _ ≤ (3 * ((N : ℝ) + 1) * Real.exp (α * (N : ℝ))) *
        Real.exp (-(δ ^ 2 * ((N : ℝ) / (2 * C)) / 2)) := by
      gcongr
    _ = 3 * ((N : ℝ) + 1) * Real.exp (-α * (N : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add, hExpEq]
    _ < 1 / 4 := hA N ((le_max_left _ _).trans hN)
end BorelGraphMission.PermutationKernels

