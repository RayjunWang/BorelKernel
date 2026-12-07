import BorelGraphMission.Color
import BorelGraphMission.WordsPrimeBound

/-! The subquadratic palette follows from the word bounds and Borel recoloring. -/

namespace BorelGraphMission

universe u

/-- The finite Borel chromatic number of an outdegree-`n` digraph is `O(n^(3/2))`. -/
theorem boundedOutdegreeSubquadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X] (D : Digraph X),
        D.IsBorel → D.OutdegreeLE n → D.FinitelyColorable →
        ∃ k : ℕ, D.HasColoring k ∧ (k : ℝ) ≤ C * Real.rpow (n : ℝ) (3 / 2 : ℝ) := by
  refine ⟨subquadraticPaletteConstant, subquadraticPaletteConstant_pos, ?_⟩
  intro n hn X _ _ D hD hOut hFin
  obtain ⟨k, hColor⟩ := hFin
  obtain ⟨p, hp, hpOdd, hpSq, hpBound⟩ := exists_prime_palette_bound n hn
  letI : NeZero p := ⟨hp.ne_zero⟩
  let A := ZMod p × ZMod p × ZMod p
  let B := p ^ 2
  let M := runWordLength B k
  have hB : 0 < B := pow_pos hp.pos _
  have hM : 0 < M := Nat.mul_pos hB (pow_pos (show 0 < 4 * B by omega) _)
  have hMatch (i j : Fin k) (hij : i ≠ j) (r : ℕ)
      (h : WeakTargetMatch (expandedWord p k hp.pos i) (expandedWord p k hp.pos j) r) :
      n * r < M * B := by
    have hr : r < 7 * M := expandedWord_weakTargetMatch p k hp hpOdd i j hij r h
    calc
      n * r < n * (7 * M) := Nat.mul_lt_mul_of_pos_left hr hn
      _ = M * (7 * n) := by ring
      _ ≤ M * B := Nat.mul_le_mul_left M hpSq
  obtain ⟨c, hcMeas, hcProper⟩ :=
    outgoingWordRecoloring D hD n k (M * B) (Nat.mul_pos hM hB) hOut hColor
      A (expandedWord p k hp.pos) hMatch
  have hCard : Fintype.card A = p ^ 3 := by
    simp [A, Fintype.card_prod, ZMod.card, pow_succ, mul_assoc]
  let e : A ≃ Fin (p ^ 3) := Fintype.equivFinOfCardEq hCard
  refine ⟨p ^ 3, ⟨e ∘ c, ?_, ?_⟩, hpBound⟩
  · intro j
    have hFiber : (e ∘ c) ⁻¹' {j} = c ⁻¹' {e.symm j} := by
      ext x
      simp [Equiv.eq_symm_apply]
    rw [hFiber]
    exact hcMeas _
  · intro x y hArc heq
    exact hcProper x y hArc (e.injective heq)

end BorelGraphMission
