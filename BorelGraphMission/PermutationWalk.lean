import BorelGraphMission.PermutationKernels
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-! Finite permutation digraphs in which most finite word neighborhoods are injective. -/

namespace BorelGraphMission
namespace PermutationKernels

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

abbrev SignedGenerator (n : ℕ) := Fin n × Bool

def signedPerm (σ : PermutationGraph n V) (a : SignedGenerator n) : Equiv.Perm V :=
  if a.2 then σ a.1 else (σ a.1).symm

def walk (σ : PermutationGraph n V) (w : List (SignedGenerator n)) (x : V) : ℕ → V
  | 0 => x
  | k + 1 => match w[k]? with
    | .none => walk σ w x k
    | .some a => signedPerm σ a (walk σ w x k)

@[simp] theorem walk_zero (σ : PermutationGraph n V) (w : List (SignedGenerator n)) (x : V) :
    walk σ w x 0 = x := rfl

theorem walk_succ (σ : PermutationGraph n V) (w : List (SignedGenerator n)) (x : V)
    {k : ℕ} (hk : k < w.length) :
    walk σ w x (k + 1) = signedPerm σ w[k] (walk σ w x k) := by
  simp only [walk, List.getElem?_eq_getElem hk]

def reduced (w : List (SignedGenerator n)) : Prop :=
  ∀ k (hk : k + 1 < w.length), w[k].1 = w[k+1].1 → w[k].2 = w[k+1].2

def rewire (σ : PermutationGraph n V) (a : SignedGenerator n) (v b : V) :
    PermutationGraph n V :=
  Function.update σ a.1
    (if a.2 then (σ a.1).trans (Equiv.swap v b) else (Equiv.swap v b).trans (σ a.1))

theorem signedPerm_rewire_self (σ : PermutationGraph n V) (a : SignedGenerator n) (v b x : V) :
    signedPerm (rewire σ a v b) a x = Equiv.swap v b (signedPerm σ a x) := by
  rcases a with ⟨i, pos⟩
  cases pos <;> simp [rewire, signedPerm, Equiv.symm_trans_apply]

theorem signedPerm_rewire_opposite (σ : PermutationGraph n V) (a c : SignedGenerator n)
    (h : a.1 = c.1) (h' : a.2 ≠ c.2) (v b x : V) :
    signedPerm (rewire σ a v b) c x = signedPerm σ c (Equiv.swap v b x) := by
  rcases a with ⟨i, pos⟩
  rcases c with ⟨j, sign⟩
  change i = j at h
  subst j
  cases pos <;> cases sign <;> simp_all [rewire, signedPerm, Equiv.symm_trans_apply]

theorem signedPerm_rewire_other (σ : PermutationGraph n V) (a c : SignedGenerator n)
    (h : a.1 ≠ c.1) (v b x : V) :
    signedPerm (rewire σ a v b) c x = signedPerm σ c x := by
  simp [rewire, signedPerm, Function.update_of_ne h.symm]

theorem signedPerm_opposite (σ : PermutationGraph n V) (a c : SignedGenerator n)
    (h : a.1 = c.1) (h' : a.2 ≠ c.2) (x : V) :
    signedPerm σ a (signedPerm σ c x) = x := by
  rcases a with ⟨i, pos⟩
  rcases c with ⟨j, sign⟩
  change i = j at h
  subst j
  cases pos <;> cases sign <;> simp_all [signedPerm]

theorem rewire_involutive (a : SignedGenerator n) (v b : V) :
    Function.Involutive (fun σ : PermutationGraph n V => rewire σ a v b) := by
  intro σ
  funext i
  by_cases hi : i = a.1
  · subst i
    cases h : a.2 <;> ext x <;> simp [rewire, h, Equiv.swap_apply_self]
  · simp [rewire, Function.update_of_ne hi]

theorem first_repeat_rewire (σ : PermutationGraph n V) (w : List (SignedGenerator n)) (x : V)
    {k j : ℕ} (hk : k < w.length) (hj : j ≤ k)
    (hReduced : reduced w)
    (hDistinct : ∀ p q : ℕ, p ≤ k → q ≤ k → walk σ w x p = walk σ w x q → p = q)
    (hRepeat : walk σ w x (k + 1) = walk σ w x j)
    (b : V) (hfresh : ∀ p ≤ k, walk σ w x p ≠ b) :
    let τ := rewire σ w[k] (walk σ w x j) b
    (∀ p ≤ k, walk τ w x p = walk σ w x p) ∧ walk τ w x (k + 1) = b := by
  let a := w[k]
  let z := walk σ w x j
  let τ := rewire σ a z b
  change (∀ p ≤ k, walk τ w x p = walk σ w x p) ∧ _
  have hStep : z = signedPerm σ a (walk σ w x k) := hRepeat.symm.trans (walk_succ σ w x hk)
  have hPrefix (p : ℕ) (hp : p ≤ k) : walk τ w x p = walk σ w x p := by
    induction p with
    | zero => rfl
    | succ p ih =>
      have hp' : p < w.length := by omega
      rw [walk_succ τ w x hp', walk_succ σ w x hp', ih (by omega)]
      let c := w[p]
      change signedPerm τ c (walk σ w x p) = signedPerm σ c (walk σ w x p)
      by_cases hLetter : a.1 = c.1
      · by_cases hSign : a.2 = c.2
        · have he : a = c := Prod.ext hLetter hSign
          rw [← he, signedPerm_rewire_self]
          apply Equiv.swap_apply_of_ne_of_ne
          · intro heq
            have hpEq : walk σ w x p = walk σ w x k :=
              (signedPerm σ a).injective (heq.trans hStep)
            have := hDistinct p k (by omega) le_rfl hpEq
            omega
          · have h := hfresh (p + 1) hp
            rw [walk_succ σ w x hp'] at h
            change signedPerm σ c (walk σ w x p) ≠ b at h
            simpa only [← he] using h
        · rw [signedPerm_rewire_opposite σ a c hLetter hSign]
          congr 1
          apply Equiv.swap_apply_of_ne_of_ne
          · intro heq
            have hAp : signedPerm σ a (walk σ w x (p + 1)) = walk σ w x p := by
              rw [walk_succ σ w x hp']
              exact signedPerm_opposite σ a c hLetter hSign _
            have hpEq : walk σ w x (p + 1) = walk σ w x k :=
              (signedPerm σ a).injective (hAp.trans (heq.trans hStep))
            have hSame := hDistinct (p + 1) k hp le_rfl hpEq
            apply hSign
            have heWord : w[p + 1]'(by omega) = a := by
              dsimp [a]
              congr
            have hs := hReduced p (by omega) (hLetter.symm.trans (congrArg Prod.fst heWord).symm)
            exact ((congrArg Prod.snd heWord).symm.trans hs.symm)
          · exact hfresh p (by omega)
      · exact signedPerm_rewire_other σ a c hLetter z b _
  refine ⟨hPrefix, ?_⟩
  change walk τ w x (k + 1) = b
  rw [walk_succ τ w x hk, hPrefix k le_rfl, signedPerm_rewire_self, ← hStep, Equiv.swap_apply_left]

end PermutationKernels
end BorelGraphMission
