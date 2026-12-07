import BorelGraphMission.ColorRounds
import Mathlib.Data.Finset.Sort

set_option autoImplicit false

namespace BorelGraphMission.WordRecoloring

open Set

universe u v

variable {X : Type u} {A : Type v} {k N : ℕ}
variable (D : Digraph X) (c : X → Fin k) (W : Fin k → Word A N)

theorem clash_at_every_position (hN : 0 < N) (x : X) (t : ℕ)
    (hLast : (round D c W hN t x).val + 1 = N)
    (hClash : clash D c W (round D c W hN t) x) (j : Fin N) :
    ∃ s : ℕ, s ≤ t ∧ round D c W hN s x = j ∧ clash D c W (round D c W hN s) x := by
  classical
  by_cases hj : j.val + 1 = N
  · exact ⟨t,le_rfl,Fin.ext (by omega),hClash⟩
  have hjt : j.val < (round D c W hN t x).val := by have := j.isLt; omega
  let hit : ∃ q : ℕ, j.val < (round D c W hN q x).val := ⟨t,hjt⟩
  let m := Nat.find hit
  have hm : j.val < (round D c W hN m x).val := Nat.find_spec hit
  have hmt : m ≤ t := Nat.find_min' hit hjt
  have hm0 : 0 < m := by
    by_contra! hn
    rw [show m = 0 by omega, round_zero] at hm
    omega
  let s := m-1
  have hsm : s < Nat.find hit := by change m-1 < m; omega
  have hs : ¬ j.val < (round D c W hN s x).val := Nat.find_min hit hsm
  have he : s+1 = m := by dsimp [s]; omega
  have hstep := round_succ_le D c W hN s x
  rw [he] at hstep
  have hjs : (round D c W hN s x).val = j.val := by omega
  refine ⟨s,by dsimp [s]; omega,Fin.ext hjs,?_⟩
  by_contra hn
  have hStay := round_of_no_clash D c W hN s x hn
  rw [he] at hStay
  exact hs (hStay ▸ hm)

theorem no_clash_at_last (hN : 0 < N) {n : ℕ}
    (hOut : D.OutdegreeLE n) (hc : ∀ x y, D.Arc x y → c x ≠ c y)
    (hMatch : ∀ i j : Fin k, i ≠ j → ∀ r : ℕ, WeakTargetMatch (W i) (W j) r → n*r < N)
    (x : X) (t : ℕ) (hLast : (round D c W hN t x).val + 1 = N) :
    ¬ clash D c W (round D c W hN t) x := by
  classical
  intro hClash
  choose s _ hsPos hsClash using clash_at_every_position D c W hN x t hLast hClash
  choose w hwArc hwDisplay using hsClash
  have hStrict : StrictMono s := by
    intro i j hij
    by_contra! h
    have hh := round_monotone D c W hN x h
    exact (not_le_of_gt hij) (by simpa only [hsPos] using hh)
  let neighbors := (finite_of_encard_le_coe (hOut x)).toFinset
  have hNb : ∀ i : Fin N, w i ∈ neighbors := by
    intro i
    exact (Set.Finite.mem_toFinset _).mpr (hwArc i)
  have hNbCard : neighbors.card ≤ n := by
    have hh := hOut x
    rw [(finite_of_encard_le_coe (hOut x)).encard_eq_coe_toFinset_card] at hh
    exact_mod_cast hh
  have hn : 0 < n := by
    have hne : neighbors.Nonempty := ⟨w ⟨0,hN⟩,hNb ⟨0,hN⟩⟩
    exact (Finset.card_pos.mpr hne).trans_le hNbCard
  let occurrences (y : X) := (Finset.univ : Finset (Fin N)).filter (fun i => w i = y)
  have hFiber (y : X) (hy : y ∈ neighbors) :
      n * (occurrences y).card ≤ N-1 := by
    let I := (occurrences y).orderEmbOfFin (k := (occurrences y).card) rfl
    have hW (j : Fin (occurrences y).card) : w (I j) = y :=
      (Finset.mem_filter.mp ((occurrences y).orderEmbOfFin_mem rfl j)).2
    have hArc : D.Arc x y := (Set.Finite.mem_toFinset _).mp hy
    have hM : WeakTargetMatch (W (c x)) (W (c y)) (occurrences y).card := by
      refine ⟨I,fun i => round D c W hN (s (I i)) y,I.strictMono,?_ ,?_⟩
      · exact (round_monotone D c W hN y).comp (hStrict.comp I.strictMono).monotone
      · intro i
        have he := hwDisplay (I i)
        change W (c x) (round D c W hN (s (I i)) x) =
          W (c (w (I i))) (round D c W hN (s (I i)) (w (I i))) at he
        rw [hsPos,hW] at he
        exact he
    have hr := hMatch (c x) (c y) (hc x y hArc) _ hM
    omega
  have hCount : N = ∑ y ∈ neighbors, (occurrences y).card := by
    simpa [occurrences] using
      (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N)))
        (t := neighbors) (f := w) (fun i _ => hNb i))
  have hle : n*N ≤ n*(N-1) := calc
    n*N = ∑ y ∈ neighbors, n * (occurrences y).card := by rw [← Finset.mul_sum, ← hCount]
    _ ≤ ∑ _y ∈ neighbors, (N-1) := Finset.sum_le_sum hFiber
    _ = neighbors.card * (N-1) := by simp
    _ ≤ n*(N-1) := Nat.mul_le_mul_right _ hNbCard
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (by omega : N-1 < N) hn)) hle

end BorelGraphMission.WordRecoloring
