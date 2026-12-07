import BorelGraphMission.PermutationLocalModel

/-! A finite permutation model can have both few collisions and few approximate kernels. -/

namespace BorelGraphMission
namespace PermutationKernels

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Matched distinct words are the possible obstructions to injective local evaluation. -/
abbrev WordPairs (J : Finset (FreeGroup (Fin n))) :=
  {p : J × J // (p.1 : FreeGroup (Fin n)) ≠ p.2}

def difference {J : Finset (FreeGroup (Fin n))} (p : WordPairs J) : FreeGroup (Fin n) :=
  (p.val.1 : FreeGroup (Fin n))⁻¹ * p.val.2

theorem difference_ne_one {J : Finset (FreeGroup (Fin n))} (p : WordPairs J) :
    difference p ≠ 1 := by
  intro he
  exact p.property (inv_mul_eq_one.mp he)

def wordBound (J : Finset (FreeGroup (Fin n))) : ℕ :=
  Finset.univ.sup (fun p : WordPairs J => (difference p).toWord.length)

theorem word_length_le {J : Finset (FreeGroup (Fin n))} (p : WordPairs J) :
    (difference p).toWord.length ≤ wordBound J :=
  Finset.le_sup (f := fun p : WordPairs J => (difference p).toWord.length) (Finset.mem_univ p)

abbrev BadAt (J : Finset (FreeGroup (Fin n))) (σ : PermutationGraph n V) :=
  {x : V // ¬ Set.InjOn (fun g => eval σ g x) (J : Set (FreeGroup (Fin n)))}

private theorem collision_witness (J : Finset (FreeGroup (Fin n))) (σ : PermutationGraph n V)
    (x : BadAt J σ) :
    ∃ p : WordPairs J, eval σ (difference p) x.val = x.val := by
  classical
  have h := x.property
  unfold Set.InjOn at h
  push Not at h
  obtain ⟨g,hg,h,hh,he,hn⟩ := h
  refine ⟨⟨(⟨g,hg⟩, ⟨h,hh⟩), hn⟩, ?_⟩
  change eval σ (g⁻¹ * h) x.val = x.val
  rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← he]
  exact (eval σ g).symm_apply_apply x.val

theorem bad_pair_count (J : Finset (FreeGroup (Fin n))) :
    Nat.card (Σ σ : PermutationGraph n V, BadAt J σ) * (Fintype.card V - wordBound J) ≤
      Nat.card (PermutationGraph n V) * (Fintype.card V * (J.card ^ 2 * wordBound J ^ 2)) := by
  classical
  let G := PermutationGraph n V
  let B := Σ σ : G, BadAt J σ
  let Cases := Σ x : V, Σ p : WordPairs J, {σ : G // eval σ (difference p) x = x}
  let pack (z : B) : Cases :=
    ⟨z.2.val, (collision_witness J z.1 z.2).choose, z.1, (collision_witness J z.1 z.2).choose_spec⟩
  have hInj : Function.Injective pack := by
    rintro ⟨σ,x,hx⟩ ⟨τ,y,hy⟩ he
    have hxy : x = y := congrArg (fun p : Cases => p.1) he
    have hστ : σ = τ := congrArg (fun p : Cases => p.2.2.val) he
    subst τ
    subst y
    rfl
  letI : Fintype B := Fintype.ofFinite _
  have hPairs : Fintype.card (WordPairs J) ≤ J.card ^ 2 := by
    simpa only [Fintype.card_prod, Fintype.card_coe, pow_two] using
      (Fintype.card_le_of_injective (fun p : WordPairs J => p.val) Subtype.val_injective)
  let L := wordBound J
  let fresh := Fintype.card V - L
  have hCase (x : V) (p : WordPairs J) :
      Fintype.card {σ : G // eval σ (difference p) x = x} * fresh ≤
        Fintype.card G * L ^ 2 := by
    have hc := fixed_word_count (difference p) (difference_ne_one p) x
    simp only [Nat.card_eq_fintype_card] at hc
    have hL := word_length_le p
    have hSub : fresh ≤ Fintype.card V - (difference p).toWord.length :=
      Nat.sub_le_sub_left hL _
    exact ((Nat.mul_le_mul_left _ hSub).trans hc).trans
      (Nat.mul_le_mul_left _ (by simpa only [pow_two] using Nat.mul_le_mul hL hL))
  have hs : Fintype.card Cases * fresh ≤
      Fintype.card V * (Fintype.card (WordPairs J) * (Fintype.card G * L ^ 2)) := by
    simp only [Cases, Fintype.card_sigma, Finset.sum_mul]
    calc
      _ ≤ ∑ _ : V, ∑ _ : WordPairs J, Fintype.card G * L ^ 2 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun p _ => hCase x p
      _ = _ := by simp [Nat.mul_comm]
  have hCrude := (Nat.mul_le_mul_right fresh (Fintype.card_le_of_injective pack hInj)).trans hs
  have hc : Fintype.card B * fresh ≤
      Fintype.card V * (J.card ^ 2 * (Fintype.card G * L ^ 2)) :=
    hCrude.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hPairs))
  simpa only [Nat.card_eq_fintype_card, L, fresh, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    using hc

/-- Three times the average bounds on collision count and near-kernel count
leave some graph satisfying both bounds at once. -/
theorem exists_model (J : Finset (FreeGroup (Fin n))) (r : ℕ) {η : ℝ}
    (hη : 0 < η) (hV : 0 < Fintype.card V)
    (hSize : (3 * (J.card : ℝ)^2 * (wordBound J : ℝ)^2) <
      η * ((Fintype.card V : ℝ) - (wordBound J : ℝ)))
    (hWord : wordBound J ≤ Fintype.card V) :
    ∃ σ : PermutationGraph n V,
      (Nat.card (BadAt J σ) : ℝ) ≤ η * Fintype.card V ∧
      Nat.card (NearKernels σ r) ≤ 3 * (Fintype.card V + 1) * Fintype.card (ErrorSets V r) := by
  classical
  let G := PermutationGraph n V
  let M := Fintype.card V
  let L := wordBound J
  let E := (M + 1) * Fintype.card (ErrorSets V r)
  letI (σ : G) : Fintype (BadAt J σ) := Fintype.ofFinite _
  have hM : (0 : ℝ) < M := by exact_mod_cast hV
  have hL : (0 : ℝ) < (M : ℝ) - L := pos_of_mul_pos_right
    (lt_of_le_of_lt (by positivity) hSize) hη.le
  have hG : (0 : ℝ) < Fintype.card G := by positivity
  have hp : (Fintype.card (Σ σ : G, BadAt J σ) : ℝ) * ((M : ℝ) - L) ≤
      Fintype.card G * (M * ((J.card : ℝ)^2 * (L : ℝ)^2)) := by
    have h := bad_pair_count (V := V) J
    simp only [Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  have hsum : ∑ σ : G, (Fintype.card (BadAt J σ) : ℝ) <
      Fintype.card G * (η * M / 3) := by
    rw [← Nat.cast_sum, ← Fintype.card_sigma]
    apply (lt_of_mul_lt_mul_right ?_ hL.le)
    calc
      _ ≤ Fintype.card G * (M * ((J.card : ℝ)^2 * (L : ℝ)^2)) := hp
      _ < _ := by
        have h := mul_lt_mul_of_pos_left hSize (mul_pos hG hM)
        linarith only [show ((Fintype.card G : ℝ) * M) *
            (3 * (J.card : ℝ)^2 * (L : ℝ)^2) <
            ((Fintype.card G : ℝ) * M) * (η * ((M : ℝ) - L)) from h]
  have hApprox : ∑ σ : G, Fintype.card (NearKernels σ r) ≤ Fintype.card G * E := by
    rw [← Fintype.card_sigma]
    simpa only [E, M, G, Nat.mul_left_comm] using nearKernel_pair_count (V := V) (n := n) r
  have hE : 0 < E := by
    letI : Nonempty (ErrorSets V r) := ⟨⟨∅, by simp⟩⟩
    dsimp [E]
    positivity
  by_contra! hNone
  let score (σ : G) : ℝ :=
    Fintype.card (BadAt J σ) / (η * M) + Fintype.card (NearKernels σ r) / (3 * E)
  have hBigger (σ : G) : 1 ≤ score σ := by
    have hb := hNone σ
    simp only [Nat.card_eq_fintype_card] at hb
    by_cases hc : (Fintype.card (BadAt J σ) : ℝ) ≤ η * M
    · have ht := hb hc
      have hReal : (3 : ℝ) * E < Fintype.card (NearKernels σ r) := by
        dsimp [E, M]
        exact_mod_cast (by simpa only [E, M, Nat.mul_assoc] using ht)
      have h : (1:ℝ) < Fintype.card (NearKernels σ r) / (3 * E) :=
        (lt_div_iff₀ (by positivity : (0:ℝ) < 3 * E)).mpr (by simpa only [one_mul] using hReal)
      exact le_trans h.le (le_add_of_nonneg_left (by positivity))
    · have h : (1:ℝ) < Fintype.card (BadAt J σ) / (η * M) :=
        (lt_div_iff₀ (mul_pos hη hM)).mpr (by simpa only [one_mul] using lt_of_not_ge hc)
      exact le_trans h.le (le_add_of_nonneg_right (by positivity))
  have hLarge : (Fintype.card G : ℝ) ≤ ∑ σ : G, score σ := by
    simpa using Finset.sum_le_sum (fun σ _ => hBigger σ)
  have hApproxReal : ∑ σ : G, (Fintype.card (NearKernels σ r) : ℝ) ≤
      Fintype.card G * E := by exact_mod_cast hApprox
  unfold score at hLarge
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at hLarge
  have hOne : (∑ σ : G, (Fintype.card (BadAt J σ) : ℝ)) / (η * M) <
      Fintype.card G / 3 := (div_lt_iff₀ (mul_pos hη hM)).mpr (by
    convert hsum using 1
    ring)
  have hTwo : (∑ σ : G, (Fintype.card (NearKernels σ r) : ℝ)) / (3 * E) ≤
      Fintype.card G / 3 := (div_le_iff₀ (by positivity)).mpr (by
    convert hApproxReal using 1
    ring)
  linarith only [hLarge, hOne, hTwo, hG]

end PermutationKernels
end BorelGraphMission
