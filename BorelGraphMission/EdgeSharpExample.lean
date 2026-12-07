import BorelGraphMission.EdgeRegularity

/-! A countable example realizing the degree lower bound. -/

namespace BorelGraphMission

open Function Set

universe u

private abbrev HeightSpace (n : ℕ) := ULift.{u} ((Fin n → ℤ) × ℕ)

private def heightMap {n : ℕ} (k : ℕ) (i : Fin n) (x : HeightSpace.{u} n) :
    HeightSpace.{u} n :=
  ⟨(x.down.1 + integerBasisVector i, x.down.2 / k)⟩

private theorem heightMap_commute {n : ℕ} (k : ℕ) (i j : Fin n) :
    Function.Commute (heightMap.{u} k i) (heightMap k j) := by
  intro x
  apply ULift.ext
  apply Prod.ext
  · change x.down.1 + integerBasisVector j + integerBasisVector i =
      x.down.1 + integerBasisVector i + integerBasisVector j
    ac_rfl
  · rfl

private def heightFiberEquiv {n k : ℕ} (hk : 0 < k) (i : Fin n) (x : HeightSpace.{u} n) :
    Fin k ≃ {y : HeightSpace.{u} n // heightMap k i y = x} where
  toFun r := ⟨⟨(x.down.1 - integerBasisVector i, k * x.down.2 + r.val)⟩, by
    apply ULift.ext
    apply Prod.ext
    · exact sub_add_cancel _ _
    · change (k * x.down.2 + r.val) / k = x.down.2
      rw [Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, Nat.add_zero]⟩
  invFun y := ⟨y.val.down.2 % k, Nat.mod_lt _ hk⟩
  left_inv r := by
    apply Fin.ext
    exact (Nat.mul_add_mod k x.down.2 r.val).trans (Nat.mod_eq_of_lt r.isLt)
  right_inv y := by
    have he := congrArg ULift.down y.property
    have hh : y.val.down.1 + integerBasisVector i = x.down.1 := congrArg Prod.fst he
    have hm : y.val.down.2 / k = x.down.2 := congrArg Prod.snd he
    apply Subtype.ext
    apply ULift.ext
    apply Prod.ext
    · exact (eq_sub_of_add_eq hh).symm
    · change k * x.down.2 + y.val.down.2 % k = y.val.down.2
      rw [← hm, add_comm, Nat.mod_add_div]

private theorem heightMap_exact {n k : ℕ} (hk : 0 < k) (i : Fin n) :
    HasExactFibers (heightMap.{u} k i) k := by
  intro x
  change ENat.card {y : HeightSpace.{u} n // heightMap k i y = x} = k
  rw [← ENat.card_congr (heightFiberEquiv hk i x), ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]

private theorem heightMap_iterate {n : ℕ} (k m : ℕ) (i j : Fin n) (x : HeightSpace.{u} n) :
    ((heightMap k i)^[m] x).down.1 j = x.down.1 j + if j = i then (m : ℤ) else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change ((heightMap k i)^[m] x).down.1 j + integerBasisVector i j =
      x.down.1 j + if j = i then ((m + 1 : ℕ) : ℤ) else 0
    rw [ih]
    by_cases he : j = i <;> simp [integerBasisVector, he, add_assoc]

private theorem heightMap_fold {n : ℕ} (k : ℕ) (a : Fin n → ℕ) (l : List (Fin n))
    (hl : l.Nodup) (j : Fin n) (x : HeightSpace.{u} n) :
    (l.foldr (fun i t => (heightMap k i)^[a i] ∘ t) id x).down.1 j =
      x.down.1 j + if j ∈ l then (a j : ℤ) else 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hs := List.nodup_cons.mp hl
    rw [List.foldr_cons, Function.comp_apply, heightMap_iterate, ih hs.2]
    by_cases hj : j = i
    · subst j
      simp [hs.1]
    · simp [hj]

private theorem heightMap_free {n : ℕ} (k : ℕ) (x : HeightSpace.{u} n) :
    x ∈ forwardFree (heightMap k) := by
  intro a b hab
  funext j
  have h (c : Fin n → ℕ) :
      (iterateTuple (heightMap k) c x).down.1 j = x.down.1 j + (c j : ℤ) := by
    unfold iterateTuple
    simpa using heightMap_fold k c (List.finRange n) (List.nodup_finRange n) j x
  have hh : (iterateTuple (heightMap k) a x).down.1 j =
      (iterateTuple (heightMap k) b x).down.1 j := congrArg (fun y => y.down.1 j) hab
  rw [h, h] at hh
  omega

theorem uniformEdgeBound_degree_lower (n k q : ℕ) (hk : 0 < k)
    (h : UniformEdgeBound.{u} n k q) : n * (k + 1) ≤ q := by
  have hb (i : Fin n) : FiberBound (heightMap.{u} k i) k :=
    fun y => (heightMap_exact hk i y).le
  have hc := h (HeightSpace.{u} n) (heightMap.{u} k) (fun i => measurable_of_countable _)
    (heightMap_commute k) hb
  let x : HeightSpace.{u} n := ⟨(0, 0)⟩
  let y : forwardFree (heightMap k) := ⟨x, heightMap_free k x⟩
  have hdeg := freeNeighbor_encard_exact (heightMap.{u} k) (heightMap_commute k) (heightMap_exact hk) y
  have hl := neighbor_encard_le_edge_palette hc y
  rw [hdeg] at hl
  exact_mod_cast hl

end BorelGraphMission
