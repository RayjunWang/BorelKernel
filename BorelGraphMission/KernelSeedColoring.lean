import BorelGraphMission.KernelSharpnessMaps
import Mathlib.Logic.Encodable.Pi

/-! Countable proper labels for a finite family of measurable moves. -/

set_option autoImplicit false

namespace BorelGraphMission

open Set Function

universe u v

/-- Comparing a sufficiently long finite prefix of a Borel separating code
distinguishes a point from every distinct one of its finitely many neighbors. -/
theorem exists_measurable_separating_color {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] {J : Type v} [Finite J] [Nonempty J]
    (q : J → X → X) (hq : ∀ j, Measurable (q j)) :
    ∃ c : X → ℕ, Measurable c ∧ ∀ (x : X) (j : J), q j x ≠ x → c (q j x) ≠ c x := by
  classical
  letI := Fintype.ofFinite J
  obtain ⟨code, hcode, hcode_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (α := X)
  let Good (k : ℕ) (x : X) : Prop :=
    ∀ j : J, q j x = x ∨ ∃ i : Fin k, code (q j x) i.val ≠ code x i.val
  have good_meas (k : ℕ) : MeasurableSet {x : X | Good k x} := by
    have he :
        {x : X | Good k x} =
        ⋂ j : J, {x : X | q j x = x} ∪
          (⋃ i : Fin k, {x : X | code (q j x) i.val ≠ code x i.val}) := by
      ext x
      simp [Good]
    rw [he]
    exact MeasurableSet.iInter fun j =>
      (measurableSet_eq_fun (hq j) measurable_id).union
        (MeasurableSet.iUnion fun i =>
          (measurableSet_eq_fun
            ((measurable_pi_apply i.val).comp (hcode.comp (hq j)))
            ((measurable_pi_apply i.val).comp hcode)).compl)
  have hex (x : X) : ∃ k, Good k x := by
    have hex' (j : J) : ∃ k, q j x = x ∨ ∃ i : Fin k, code (q j x) i.val ≠ code x i.val := by
      by_cases h : q j x = x
      · exact ⟨0, Or.inl h⟩
      · have hne : code (q j x) ≠ code x := fun he => h (hcode_inj he)
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
        exact ⟨i + 1, Or.inr ⟨⟨i, Nat.lt_succ_self i⟩, hi⟩⟩
    choose ks hks using hex'
    let K := (Finset.univ.image ks).max' (Finset.univ_nonempty.image ks)
    refine ⟨K, fun j => ?_⟩
    have hj : ks j ≤ K := Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rcases hks j with h | ⟨i, hi⟩
    · exact Or.inl h
    · exact Or.inr ⟨i.castLE hj, hi⟩
  let n (x : X) := Nat.find (hex x)
  have hn : Measurable n := measurable_find hex good_meas
  let F := Σ k : ℕ, Fin k → Bool
  let v (x : X) : F := ⟨n x, fun i => code x i.val⟩
  obtain ⟨encode, hencode⟩ := exists_injective_nat F
  refine ⟨encode ∘ v, Digraph.measurable_map_of_fibers ?_, ?_⟩
  · intro q
    by_cases hr : q ∈ Set.range encode
    · obtain ⟨⟨k, a⟩, rfl⟩ := hr
      have hset : (encode ∘ v) ⁻¹' {encode ⟨k, a⟩} =
          (n ⁻¹' {k}) ∩ ⋂ i : Fin k, {x : X | code x i.val = a i} := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, comp_apply, hencode.eq_iff, mem_inter_iff,
          mem_iInter, mem_setOf_eq]
        constructor
        · intro he
          have hx : n x = k := congrArg Sigma.fst he
          refine ⟨hx, fun i => ?_⟩
          cases hx
          exact congrFun (eq_of_heq (Sigma.ext_iff.mp he).2) i
        · rintro ⟨hx, ha⟩
          cases hx
          exact Sigma.ext rfl (heq_of_eq (funext ha))
      rw [hset]
      exact (hn (measurableSet_singleton k)).inter (MeasurableSet.iInter fun i =>
        measurableSet_eq_fun ((measurable_pi_apply i.val).comp hcode) measurable_const)
    · have he : (encode ∘ v) ⁻¹' ({q} : Set ℕ) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => hr ⟨v x, hx⟩
      rw [he]
      exact MeasurableSet.empty
  · intro x j hne he
    have hv : v (q j x) = v x := hencode he
    have hp : Good (n x) x := Nat.find_spec (hex x)
    obtain ⟨i, hi⟩ := (hp j).resolve_left hne
    have hnx : n (q j x) = n x := congrArg Sigma.fst hv
    have hi' : code (q j x) i.val = code x i.val := by
      have hlt : i.val < n (q j x) := hnx.symm ▸ i.isLt
      have hre := congrArg (fun a : F => if h : i.val < a.1 then a.2 ⟨i.val, h⟩ else false) hv
      simpa only [v, dif_pos i.isLt, dif_pos hlt] using hre
    exact hi hi'

end BorelGraphMission
