import BorelGraphMission.PermutationWalk

namespace BorelGraphMission
namespace PermutationKernels

open Function

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

private theorem first_repeat (σ : PermutationGraph n V) (w : List (SignedGenerator n)) (x : V)
    (hw : 0 < w.length) (hFix : walk σ w x w.length = x) :
    ∃ (k j : ℕ), k < w.length ∧ j ≤ k ∧
      (∀ p q : ℕ, p ≤ k → q ≤ k → walk σ w x p = walk σ w x q → p = q) ∧
      walk σ w x (k + 1) = walk σ w x j := by
  classical
  have hExists : ∃ s : ℕ, ∃ j < s, walk σ w x s = walk σ w x j := ⟨_, 0, hw, hFix⟩
  let s := Nat.find hExists
  obtain ⟨j, hj, hEq⟩ := Nat.find_spec hExists
  have hLen : s ≤ w.length := Nat.find_min' hExists ⟨0, hw, hFix⟩
  have hPos : 0 < s := Nat.zero_lt_of_lt hj
  refine ⟨s-1, j, by omega, by omega, ?_, ?_⟩
  · intro p q hp hq hpq
    rcases lt_trichotomy p q with hlt | he | hgt
    · have hs : s ≤ q := Nat.find_min' hExists ⟨p, hlt, hpq.symm⟩
      omega
    · exact he
    · have hs : s ≤ p := Nat.find_min' hExists ⟨q, hgt, hpq⟩
      omega
  · rw [show s - 1 + 1 = s by omega]
    exact hEq

/-- The number of assignments of the generators for which traversing a
nonempty reduced word returns to a prescribed vertex is at most a constant
times the total number of assignments divided by the number of vertices
outside the word-length bound. -/
theorem fixed_walk_count (w : List (SignedGenerator n)) (x : V)
    (hw : 0 < w.length) (hred : reduced w) :
    Nat.card {σ : PermutationGraph n V // walk σ w x w.length = x} *
        (Fintype.card V - w.length) ≤
      Nat.card (PermutationGraph n V) * (w.length * w.length) := by
  classical
  let G := PermutationGraph n V
  let Bad := {σ : G // walk σ w x w.length = x}
  choose k j hk hj hD hR using fun σ : Bad => first_repeat σ.val w x hw σ.property
  have hFresh (σ : Bad) : ∃ e : Fin (Fintype.card V - w.length) ↪ V,
      ∀ b p, p ≤ k σ → walk σ.val w x p ≠ e b := by
    let U : Finset V := Finset.univ.image (fun p : Fin (k σ + 1) => walk σ.val w x p.val)
    have hUi : Injective (fun p : Fin (k σ + 1) => walk σ.val w x p.val) := by
      intro p q he
      exact Fin.ext (hD σ p.val q.val (by omega) (by omega) he)
    have hU : U.card = k σ + 1 := by
      rw [Finset.card_image_of_injective _ hUi, Finset.card_univ, Fintype.card_fin]
    obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin (Fintype.card V - w.length)) (s := Uᶜ) (by
        rw [Fintype.card_fin, Finset.card_compl, hU]
        have := hk σ
        omega)
    refine ⟨e, fun b p hp hf => ?_⟩
    have hOut : e b ∈ Uᶜ := he (Set.mem_range_self b)
    exact (Finset.mem_compl.mp hOut)
      (Finset.mem_image.mpr ⟨⟨p, by omega⟩, Finset.mem_univ _, hf⟩)
  choose e hE using hFresh
  let head (σ : Bad) := w.get ⟨k σ, hk σ⟩
  let out (σ : Bad) (b : Fin (Fintype.card V - w.length)) :=
    rewire σ.val (head σ) (walk σ.val w x (j σ)) (e σ b)
  have hOut (σ : Bad) (b : Fin (Fintype.card V - w.length)) :
      (∀ p ≤ k σ, walk (out σ b) w x p = walk σ.val w x p) ∧
      walk (out σ b) w x (k σ + 1) = e σ b :=
    first_repeat_rewire σ.val w x (hk σ) (hj σ) hred (hD σ) (hR σ) (e σ b) (hE σ b)
  let encode (p : Bad × Fin (Fintype.card V - w.length)) :
      G × (Fin w.length × Fin w.length) :=
    (out p.1 p.2, ⟨k p.1, hk p.1⟩, ⟨j p.1, by have := hk p.1; have := hj p.1; omega⟩)
  have hInject : Injective encode := by
    rintro ⟨σ,b⟩ ⟨τ,c⟩ he
    have ho : out σ b = out τ c := congrArg Prod.fst he
    have hK : k σ = k τ := congrArg (fun p => p.2.1.val) he
    have hJ : j σ = j τ := congrArg (fun p => p.2.2.val) he
    have hHead : head σ = head τ := congrArg w.get (Fin.ext hK)
    have hTarget : walk σ.val w x (j σ) = walk τ.val w x (j τ) := by
      rw [← (hOut σ b).1 _ (hj σ), ← (hOut τ c).1 _ (hj τ), ho, hJ]
    have hNew : e σ b = e τ c := by
      rw [← (hOut σ b).2, ← (hOut τ c).2, ho, hK]
    have hPerm : σ.val = τ.val := by
      have he' : rewire σ.val (head σ) (walk σ.val w x (j σ)) (e σ b) =
          rewire τ.val (head τ) (walk τ.val w x (j τ)) (e τ c) := ho
      rw [hHead, hTarget, hNew] at he'
      exact (rewire_involutive _ _ _).injective he'
    have hστ : σ = τ := Subtype.ext hPerm
    subst τ
    exact Prod.ext rfl ((e σ).injective hNew)
  letI : Fintype Bad := Fintype.ofFinite _
  have hcount := Fintype.card_le_of_injective encode hInject
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] using hcount

/-- The permutation action of the free group determined by the generator maps. -/
def eval (σ : PermutationGraph n V) : FreeGroup (Fin n) →* Equiv.Perm V :=
  FreeGroup.lift σ

@[simp] theorem eval_gen (σ : PermutationGraph n V) (i : Fin n) :
    eval σ (FreeGroup.of i) = σ i := FreeGroup.lift_apply_of

private theorem walk_eq_fold (σ : PermutationGraph n V) (w : List (SignedGenerator n)) (x : V)
    (k : ℕ) (hk : k ≤ w.length) :
    walk σ w x k = (w.take k).foldl (fun v a => signedPerm σ a v) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk_succ σ w x (by omega), ih (by omega), List.take_succ_eq_append_getElem (by omega)]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem prod_signed_eq_fold (σ : PermutationGraph n V) (w : List (SignedGenerator n))
    (x : V) : (w.map (signedPerm σ)).prod x =
      w.foldr (fun a v => signedPerm σ a v) x := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

theorem eval_eq_walk (σ : PermutationGraph n V) (g : FreeGroup (Fin n)) (x : V) :
    eval σ g x = walk σ g.toWord.reverse x g.toWord.length := by
  rw [walk_eq_fold σ g.toWord.reverse x _ (by simp),
    show g.toWord.reverse.take g.toWord.length = g.toWord.reverse by simp, List.foldl_reverse,
    ← prod_signed_eq_fold]
  have h := FreeGroup.lift_mk (f := σ) (L := g.toWord)
  rw [FreeGroup.mk_toWord] at h
  change eval σ g = _ at h
  rw [h]
  congr 2
  apply List.map_congr_left
  intro a _
  rcases a with ⟨i, b⟩
  cases b <;> rfl

theorem fixed_word_count (g : FreeGroup (Fin n)) (hg : g ≠ 1) (x : V) :
    Nat.card {σ : PermutationGraph n V // eval σ g x = x} *
        (Fintype.card V - g.toWord.length) ≤
      Nat.card (PermutationGraph n V) * (g.toWord.length * g.toWord.length) := by
  let w := g.toWord.reverse
  have hw : 0 < w.length := by
    have h : g.toWord ≠ [] := fun e => hg (FreeGroup.toWord_eq_nil_iff.mp e)
    simpa [w, List.length_pos_iff] using h
  have hReduced : reduced w := by
    have h := FreeGroup.isReduced_toWord (x := g)
    unfold FreeGroup.IsReduced at h
    have h' : w.IsChain (fun a b => a.1 = b.1 → a.2 = b.2) := by
      apply List.isChain_reverse.mpr
      exact h.imp fun _ _ hab e => (hab e.symm).symm
    exact List.isChain_iff_getElem.mp h'
  have hcount := fixed_walk_count w x hw hReduced
  simpa only [w, eval_eq_walk, List.length_reverse] using hcount

end PermutationKernels
end BorelGraphMission
