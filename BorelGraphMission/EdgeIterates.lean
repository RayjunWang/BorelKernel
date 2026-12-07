import BorelGraphMission.EdgeCore

/-! Algebra of the nonnegative multi-iterates used in the forward-free part. -/

namespace BorelGraphMission

open Function

universe u

variable {X : Type u} {n : ℕ}

def naturalBasisVector (i : Fin n) : Fin n → ℕ :=
  fun j => if j = i then 1 else 0

private abbrev iterateList (f : Fin n → X → X) (a : Fin n → ℕ) (s : List (Fin n)) :
    X → X :=
  s.foldr (fun i tail => (f i)^[a i] ∘ tail) id

private theorem commute_iterateList (f : Fin n → X → X) (a : Fin n → ℕ)
    (s : List (Fin n)) (g : X → X) (h : ∀ i, Function.Commute g (f i)) :
    Function.Commute g (iterateList f a s) := by
  induction s with
  | nil => intro x; rfl
  | cons i s ih => exact ((h i).iterate_right (a i)).comp_right ih

private theorem iterateList_add (f : Fin n → X → X)
    (h : ∀ i j, Function.Commute (f i) (f j)) (a b : Fin n → ℕ) (s : List (Fin n)) :
    iterateList f (a + b) s = iterateList f a s ∘ iterateList f b s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    funext x
    change (f i)^[a i + b i] (iterateList f (a + b) s x) =
      (f i)^[a i] (iterateList f a s ((f i)^[b i] (iterateList f b s x)))
    rw [Function.iterate_add_apply, ih]
    exact congrArg ((f i)^[a i]) (((commute_iterateList f a s (f i) (h i)).iterate_left (b i))
      (iterateList f b s x))

theorem iterateTuple_add (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))
    (a b : Fin n → ℕ) :
    iterateTuple f (a + b) = iterateTuple f a ∘ iterateTuple f b :=
  iterateList_add f h a b _

private theorem iterateList_eq_id (f : Fin n → X → X) (a : Fin n → ℕ)
    (s : List (Fin n)) (h : ∀ i ∈ s, a i = 0) : iterateList f a s = id := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change (f i)^[a i] ∘ iterateList f a s = id
    rw [h i (by simp), ih (fun j hj => h j (by simp [hj]))]
    rfl

theorem iterateTuple_zero (f : Fin n → X → X) :
    iterateTuple f 0 = id :=
  iterateList_eq_id f 0 _ fun _ _ => rfl

theorem iterateTuple_injective (f : Fin n → X → X) (hf : ∀ i, Injective (f i))
    (a : Fin n → ℕ) : Injective (iterateTuple f a) := by
  unfold iterateTuple
  induction List.finRange n with
  | nil => exact injective_id
  | cons i is ih => exact ((hf i).iterate (a i)).comp ih

theorem iterateTuple_commute (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))
    (a b : Fin n → ℕ) : Function.Commute (iterateTuple f a) (iterateTuple f b) := by
  intro x
  change (iterateTuple f a ∘ iterateTuple f b) x = (iterateTuple f b ∘ iterateTuple f a) x
  rw [← iterateTuple_add f h, ← iterateTuple_add f h, add_comm]

theorem iterateTuple_diagonal (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))
    (t : ℕ) : (iterateTuple f (fun _ => 1))^[t] = iterateTuple f (fun _ => t) := by
  induction t with
  | zero => exact (iterateTuple_zero f).symm
  | succ t ih =>
    rw [Function.iterate_succ', ih, ← iterateTuple_add f h]
    congr 1
    ext i
    change 1 + t = t + 1
    exact Nat.add_comm 1 t

theorem iterateTuple_semiconj {Y : Type*} {p : X → Y} {g : Fin n → Y → Y}
    {f : Fin n → X → X} (h : ∀ i, Function.Semiconj p (f i) (g i)) (a : Fin n → ℕ) :
    Function.Semiconj p (iterateTuple f a) (iterateTuple g a) := by
  unfold iterateTuple
  induction List.finRange n with
  | nil => intro x; rfl
  | cons i is ih =>
    intro x
    exact ((h i).iterate_right (a i) (_ : X)).trans (congrArg ((g i)^[a i]) (ih x))

private theorem iterateList_basis (f : Fin n → X → X) (i : Fin n) (s : List (Fin n))
    (hs : i ∈ s) (hnd : s.Nodup) :
    iterateList f (naturalBasisVector i) s = f i := by
  induction s with
  | nil => simp at hs
  | cons j s ih =>
    have htail := List.nodup_cons.mp hnd
    change (f j)^[(naturalBasisVector i) j] ∘ iterateList f (naturalBasisVector i) s = f i
    by_cases hj : j = i
    · subst j
      have hzero (a : Fin n) (ha : a ∈ s) : naturalBasisVector i a = 0 := by
        have hne : a ≠ i := fun he => htail.1 (he ▸ ha)
        simp [naturalBasisVector, hne]
      rw [iterateList_eq_id f (naturalBasisVector i) s hzero]
      simp [naturalBasisVector]
    · rw [ih (by simpa [Ne.symm hj] using hs) htail.2]
      simp [naturalBasisVector, hj]

theorem iterateTuple_basis (f : Fin n → X → X) (i : Fin n) :
    iterateTuple f (naturalBasisVector i) = f i :=
  iterateList_basis f i _ (List.mem_finRange i) (List.nodup_finRange _)

theorem naturalBasisVector_injective :
    Injective (@naturalBasisVector n) := by
  intro i j h
  by_contra hij
  have hi := congrFun h i
  simp [naturalBasisVector, hij] at hi

theorem naturalBasisVector_ne_zero (i : Fin n) : naturalBasisVector i ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp [naturalBasisVector] at hi

theorem add_naturalBasisVector_ne_zero (i j : Fin n) :
    naturalBasisVector i + naturalBasisVector j ≠ 0 := by
  intro h
  have hi := congrFun h i
  change naturalBasisVector i i + naturalBasisVector j i = 0 at hi
  simp [naturalBasisVector] at hi

variable (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))

include h in
theorem forwardFree_map {x : X} (hx : x ∈ forwardFree f) (i : Fin n) :
    f i x ∈ forwardFree f := by
  intro a b hab
  apply add_right_cancel (b := naturalBasisVector i)
  apply hx
  change iterateTuple f (a + naturalBasisVector i) x =
    iterateTuple f (b + naturalBasisVector i) x
  rw [iterateTuple_add f h, iterateTuple_add f h, Function.comp_apply, Function.comp_apply,
    iterateTuple_basis]
  exact hab

include h in
theorem forwardFree_of_map {x : X} (i : Fin n) (hx : f i x ∈ forwardFree f) :
    x ∈ forwardFree f := by
  intro a b hab
  apply hx
  have hcomm (c : Fin n → ℕ) : f i (iterateTuple f c x) = iterateTuple f c (f i x) :=
    commute_iterateList f c _ (f i) (h i) x
  change iterateTuple f a (f i x) = iterateTuple f b (f i x)
  exact (hcomm a).symm.trans ((congrArg (f i) hab).trans (hcomm b))

theorem forwardFree_successors_injective {x : X} (hx : x ∈ forwardFree f) :
    Injective (fun i : Fin n => f i x) := by
  intro i j hij
  apply naturalBasisVector_injective
  apply hx
  simpa [iterateTuple_basis] using hij

theorem forwardFree_not_fixed {x : X} (hx : x ∈ forwardFree f) (i : Fin n) :
    f i x ≠ x := by
  intro hi
  apply naturalBasisVector_ne_zero i
  apply hx
  simpa [iterateTuple_basis, iterateTuple_zero] using hi

include h in
theorem forwardFree_not_twoCycle {x : X} (hx : x ∈ forwardFree f) (i j : Fin n) :
    f j (f i x) ≠ x := by
  intro hi
  apply add_naturalBasisVector_ne_zero j i
  apply hx
  simpa [iterateTuple_add f h, iterateTuple_basis, iterateTuple_zero] using hi

end BorelGraphMission
