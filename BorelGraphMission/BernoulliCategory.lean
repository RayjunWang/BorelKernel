import BorelGraphMission.BernoulliShift
import BorelGraphMission.BernoulliCutoff
import BorelGraphMission.KernelGeometry
import Mathlib.Algebra.Group.Torsion
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Logic.Equiv.List
import Mathlib.Topology.Baire.BaireMeasurable

/-! Generic kernels obtained by placing finite incidence-tree extensions on clopen sets. -/

namespace BorelGraphMission
namespace BernoulliCategory

open BernoulliGeometry Set Filter TopologicalSpace
open scoped Topology

local instance : TopologicalSpace (Option Bool) := ⊥
local instance : DiscreteTopology (Option Bool) := ⟨rfl⟩

local instance {n : ℕ} : Countable (Group n) :=
  FreeGroup.toWord_injective.countable

private theorem freeShift_index_injective {n : ℕ} (x : binaryFreePart n) :
    Function.Injective (fun g : Group n => freeShift g x) := by
  intro g h heq
  have hfixed := congrArg (freeShift h⁻¹) heq
  rw [freeShift_mul, freeShift_mul, inv_mul_cancel, freeShift_one] at hfixed
  have hOne : h⁻¹ * g = 1 := by
    by_contra hne
    exact x.property _ hne (congrArg Subtype.val hfixed)
  exact inv_mul_eq_one.mp hOne |>.symm

private theorem infinite_group {n : ℕ} (hn : 1 ≤ n) : Infinite (Group n) := by
  let i : Fin n := ⟨0, by omega⟩
  refine Infinite.of_injective (fun k : ℕ => FreeGroup.of i ^ k) ?_
  intro k l h
  simpa only [FreeGroup.norm_of_pow] using congrArg FreeGroup.norm h

private def support {n : ℕ} (x : BinaryShift n) : Set (Group n) := {g | x g = true}

private theorem finiteSupport_mem_freePart {n : ℕ} {x : BinaryShift n}
    (hF : (support x).Finite) (hN : (support x).Nonempty) : x ∈ binaryFreePart n := by
  intro g hgne hfix
  obtain ⟨a, ha⟩ := hN
  have hPow (k : ℕ) : a * g ^ k ∈ support x := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      have h := congrFun hfix (a * g ^ k)
      change x ((a * g ^ k) * g) = x (a * g ^ k) at h
      change x (a * g ^ (k + 1)) = true
      rw [pow_succ, ← mul_assoc, h]
      exact ih
  have hInjective : Function.Injective (fun k : ℕ => a * g ^ k) := by
    intro k l heq
    have hPowEq := mul_left_cancel heq
    wlog hkl : k ≤ l generalizing k l
    · exact (this heq.symm hPowEq.symm (by omega)).symm
    have hPowOne : g ^ (l - k) = 1 := by
      apply mul_left_cancel (a := g ^ k)
      rw [← pow_add, Nat.add_sub_of_le hkl, mul_one, hPowEq]
    by_contra hne
    exact hgne ((pow_left_inj (a := g) (b := 1) (n := l - k) (by omega)).mp (by simpa using hPowOne))
  exact (infinite_range_of_injective hInjective).not_finite
    (hF.subset (by simpa only [range_subset_iff] using hPow))

private theorem finiteSupport_dense {n : ℕ} (hn : 1 ≤ n) :
    Dense {x : binaryFreePart n | (support x.val).Finite ∧ (support x.val).Nonempty} := by
  classical
  haveI := infinite_group hn
  rw [dense_iff_inter_open]
  intro U ho hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨x, hx⟩ := hU
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.mp hV x.val hx
  obtain ⟨a, ha⟩ := I.exists_notMem
  let y : BinaryShift n := fun g => if g = a then true else if g ∈ I then x.val g else false
  have hyF : (support y).Finite := by
    apply ((insert a I : Finset (Group n)).finite_toSet).subset
    intro g hg
    change y g = true at hg
    by_contra! h
    have hga : g ≠ a := fun he => h (Finset.mem_insert.mpr (Or.inl he))
    have hgI : g ∉ I := fun he => h (Finset.mem_insert.mpr (Or.inr he))
    simp [y, hga, hgI] at hg
  have hyN : (support y).Nonempty := ⟨a, by simp [support, y]⟩
  refine ⟨⟨y, finiteSupport_mem_freePart hyF hyN⟩, ?_, hyF, hyN⟩
  exact hI fun i hi => by
    change i ∈ I at hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    simpa [y, hi, hia] using (hu i hi).2

private theorem exists_clopen_sub {n : ℕ} {x : binaryFreePart n} {U : Set (binaryFreePart n)}
    (hx : x ∈ U) (ho : IsOpen U) :
    ∃ W : Set (binaryFreePart n), IsClopen W ∧ x ∈ W ∧ W ⊆ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.mp hV x.val hx
  let W : Set (BinaryShift n) := (I : Set (Group n)).pi fun i => {x.val i}
  have hW : IsClopen W := ⟨isClosed_set_pi fun _ _ => isClosed_singleton,
    isOpen_set_pi I.finite_toSet fun _ _ => isOpen_discrete _⟩
  refine ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, ?_, ?_⟩
  · exact fun i _ => mem_singleton _
  · intro y hy
    exact hI (fun i hi => (mem_singleton_iff.mp (hy i hi)).symm ▸ (hu i hi).2)

private theorem exists_patch_neighborhood {n : ℕ} {x : binaryFreePart n}
    {U : Set (binaryFreePart n)} (hx : x ∈ U) (ho : IsOpen U) {V : Set (Group n)} (hV : V.Finite) :
    ∃ W : Set (binaryFreePart n), IsClopen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ a ∈ V, ∀ b ∈ V, a ≠ b → Disjoint (freeShift a '' W) (freeShift b '' W) := by
  classical
  let J := {p : V × V // (p.1 : Group n) ≠ p.2}
  haveI : Finite V := hV
  haveI : Finite J := inferInstance
  have hex (j : J) : ∃ O : Set (binaryFreePart n), IsOpen O ∧ x ∈ O ∧
      Disjoint (freeShift j.val.1.val '' O) (freeShift j.val.2.val '' O) := by
    let a := j.val.1.val
    let b := j.val.2.val
    have hne : freeShift a x ≠ freeShift b x := fun h => j.property (freeShift_index_injective x h)
    obtain ⟨A, B, hA, hB, ha, hb, hd⟩ := t2_separation hne
    let O := freeShift a ⁻¹' A ∩ freeShift b ⁻¹' B
    refine ⟨O, (hA.preimage (freeShiftHomeomorph a).continuous).inter
      (hB.preimage (freeShiftHomeomorph b).continuous), ⟨ha, hb⟩, ?_⟩
    refine hd.mono ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact hy.1
    · rintro _ ⟨y, hy, rfl⟩
      exact hy.2
  choose O hO hxO hdO using hex
  have hOpen : IsOpen (U ∩ ⋂ j, O j) := ho.inter (isOpen_iInter_of_finite hO)
  obtain ⟨W, hW, hxW, hsub⟩ := exists_clopen_sub
    (show x ∈ U ∩ ⋂ j, O j from ⟨hx, mem_iInter.mpr hxO⟩) hOpen
  refine ⟨W, hW, hxW, hsub.trans inter_subset_left, ?_⟩
  intro a ha b hb hab
  let j : J := ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  have hSub : W ⊆ O j := hsub.trans (inter_subset_right.trans (iInter_subset _ _))
  exact (hdO j).mono (image_mono hSub) (image_mono hSub)

/-- All variable indices in an equation meeting a prescribed finite set. -/
private def guard {n : ℕ} (S : Set (Group n)) : Set (Group n) :=
  {z | ∃ e, adjacent e z ∧ ∃ g ∈ S, adjacent e g}

private theorem guard_self {n : ℕ} {S : Set (Group n)} : S ⊆ guard S :=
  fun z hz => ⟨z, Or.inl rfl, z, hz, Or.inl rfl⟩

private theorem guard_finite {n : ℕ} {S : Set (Group n)} (hS : S.Finite) :
    (guard S).Finite := by
  let E := S ∪ ⋃ i : Fin n, (fun g => (FreeGroup.of i)⁻¹ * g) '' S
  have hE : E.Finite := hS.union (finite_iUnion fun _ => hS.image _)
  let V := E ∪ ⋃ i : Fin n, (fun e => FreeGroup.of i * e) '' E
  have hV : V.Finite := hE.union (finite_iUnion fun _ => hE.image _)
  refine hV.subset ?_
  rintro z ⟨e, hz, g, hg, hge⟩
  have he : e ∈ E := by
    rcases hge with rfl | ⟨i, hi⟩
    · exact Or.inl hg
    · exact Or.inr (mem_iUnion.mpr ⟨i, g, hg, by simp [hi]⟩)
  rcases hz with rfl | ⟨i, hi⟩
  · exact Or.inl he
  · exact Or.inr (mem_iUnion.mpr ⟨i, e, he, hi.symm⟩)

private structure Patch (n : ℕ) where
  bit : binaryFreePart n → Option Bool
  cont : Continuous bit
  valid : ∀ x : binaryFreePart n, admissible (fun g => bit (freeShift g x))
  finiteOn : ∀ x : binaryFreePart n, (support x.val).Finite →
    {g : Group n | bit (freeShift g x) ≠ none}.Finite

private theorem emptyAssignment_admissible {n : ℕ} (hn : 2 ≤ n) :
    admissible (fun _ : Group n => none) := by
  intro e v hv b hb
  exact localTuple_of_singleZero hn (fun _ => none) (c := e) hv
    (fun _ _ _ he => nomatch he) b hb

private def emptyPatch (n : ℕ) (hn : 2 ≤ n) : Patch n where
  bit := fun _ => none
  cont := continuous_const
  valid := fun _ => emptyAssignment_admissible hn
  finiteOn := by simp

private noncomputable def splice {n : ℕ} (P : Patch n)
    (Q : Group n → Option Bool) (W : Set (binaryFreePart n)) (y : binaryFreePart n) : Option Bool :=
  open Classical in
  if h : ∃ g, Q g ≠ none ∧ y ∈ freeShift g '' W then Q h.choose else P.bit y

private theorem splice_on_image {n : ℕ} {P : Patch n}
    {Q : Group n → Option Bool} {W : Set (binaryFreePart n)}
    (hD : ∀ a, Q a ≠ none → ∀ b, Q b ≠ none → a ≠ b →
      Disjoint (freeShift a '' W) (freeShift b '' W))
    {g : Group n} (hg : Q g ≠ none) {y : binaryFreePart n} (hy : y ∈ freeShift g '' W) :
    splice P Q W y = Q g := by
  classical
  have h : ∃ g, Q g ≠ none ∧ y ∈ freeShift g '' W := ⟨g, hg, hy⟩
  have hEq : h.choose = g := by
    by_contra hne
    exact Set.disjoint_left.mp (hD _ h.choose_spec.1 _ hg hne) h.choose_spec.2 hy
  rw [splice, dif_pos h, hEq]

private theorem splice_continuous {n : ℕ} (P : Patch n)
    (Q : Group n → Option Bool) (W : Set (binaryFreePart n)) (hW : IsClopen W)
    (hF : {g | Q g ≠ none}.Finite)
    (hD : ∀ a, Q a ≠ none → ∀ b, Q b ≠ none → a ≠ b →
      Disjoint (freeShift a '' W) (freeShift b '' W)) :
    Continuous (splice P Q W) := by
  classical
  rw [continuous_iff_continuousAt]
  intro y
  by_cases h : ∃ g, Q g ≠ none ∧ y ∈ freeShift g '' W
  · obtain ⟨g, hg, hy⟩ := h
    apply continuousAt_const.congr_of_eventuallyEq (f := fun _ => Q g)
    have hOpen := (freeShiftHomeomorph g).isOpenMap W hW.isOpen
    exact mem_of_superset (hOpen.mem_nhds hy) fun z hz => splice_on_image hD hg hz
  · let U := ⋃ g ∈ {g | Q g ≠ none}, freeShift g '' W
    have hU : IsClosed U := hF.isClosed_biUnion fun g _ =>
      (freeShiftHomeomorph g).isClosedMap W hW.isClosed
    have hy : y ∈ Uᶜ := by
      intro hy
      obtain ⟨g, hz⟩ := mem_iUnion.mp hy
      obtain ⟨hg, hy⟩ := mem_iUnion.mp hz
      exact h ⟨g, hg, hy⟩
    apply P.cont.continuousAt.congr_of_eventuallyEq
    refine mem_of_superset (hU.isOpen_compl.mem_nhds hy) ?_
    intro z hz
    apply dif_neg
    rintro ⟨g, hg, hz'⟩
    exact hz (mem_iUnion.mpr ⟨g, mem_iUnion.mpr ⟨hg, hz'⟩⟩)

private theorem splice_finiteOn {n : ℕ} (P : Patch n)
    (Q : Group n → Option Bool) (W : Set (binaryFreePart n))
    (hF : {g | Q g ≠ none}.Finite)
    {a : Group n} (hAnchor : ∀ y ∈ W, y.val a = true)
    (x : binaryFreePart n) (hSupport : (support x.val).Finite) :
    {g : Group n | splice P Q W (freeShift g x) ≠ none}.Finite := by
  classical
  let S := {g | Q g ≠ none}
  let T := ⋃ m ∈ S, (fun z => m * a⁻¹ * z) '' support x.val
  have hT : T.Finite := hF.biUnion fun _ _ => hSupport.image _
  refine ((P.finiteOn x hSupport).union hT).subset ?_
  intro g hg
  change splice P Q W (freeShift g x) ≠ none at hg
  by_cases h : ∃ m, Q m ≠ none ∧ freeShift g x ∈ freeShift m '' W
  · obtain ⟨m, hm, y, hy, hyeq⟩ := h
    have hxy : y = freeShift (m⁻¹ * g) x := by
      have h := congrArg (freeShift m⁻¹) hyeq
      simpa only [freeShift_mul, inv_mul_cancel, freeShift_one] using h
    refine Or.inr (mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm, a * (m⁻¹ * g), ?_, ?_⟩⟩)
    · have hh := hAnchor y hy
      rw [hxy] at hh
      exact hh
    · simp [mul_assoc]
  · rw [splice, dif_neg h] at hg
    exact Or.inl hg

private theorem splice_on_guard {n : ℕ} (P : Patch n)
    (Q : Group n → Option Bool) (W : Set (binaryFreePart n))
    (hD : ∀ a ∈ guard {g | Q g ≠ none}, ∀ b ∈ guard {g | Q g ≠ none}, a ≠ b →
      Disjoint (freeShift a '' W) (freeShift b '' W))
    (hCopy : ∀ y ∈ W, ∀ z ∈ guard {g | Q g ≠ none}, ∀ b,
      P.bit (freeShift z y) = some b → Q z = some b)
    {y : binaryFreePart n} (hy : y ∈ W) {g : Group n} (hg : g ∈ guard {g | Q g ≠ none}) :
    splice P Q W (freeShift g y) = Q g := by
  classical
  by_cases hf : Q g ≠ none
  · exact splice_on_image (fun a ha b hb => hD a (guard_self ha) b (guard_self hb))
      hf ⟨y, hy, rfl⟩
  · have he : Q g = none := not_not.mp hf
    have hh : ¬ ∃ m, Q m ≠ none ∧ freeShift g y ∈ freeShift m '' W := by
      rintro ⟨m, hm, hy'⟩
      have hne : g ≠ m := fun h => hm (h ▸ he)
      exact Set.disjoint_left.mp (hD g hg m (guard_self hm) hne) ⟨y, hy, rfl⟩ hy'
    rw [splice, dif_neg hh, he]
    cases ho : P.bit (freeShift g y) with
    | none => rfl
    | some a =>
      have h := hCopy y hy g hg a ho
      rw [he] at h
      cases h

private theorem splice_preserves {n : ℕ} (P : Patch n)
    (Q : Group n → Option Bool) (W : Set (binaryFreePart n))
    (hD : ∀ a ∈ guard {g | Q g ≠ none}, ∀ b ∈ guard {g | Q g ≠ none}, a ≠ b →
      Disjoint (freeShift a '' W) (freeShift b '' W))
    (hCopy : ∀ y ∈ W, ∀ z ∈ guard {g | Q g ≠ none}, ∀ b,
      P.bit (freeShift z y) = some b → Q z = some b) :
    ∀ y b, P.bit y = some b → splice P Q W y = some b := by
  classical
  intro y b hb
  by_cases h : ∃ g, Q g ≠ none ∧ y ∈ freeShift g '' W
  · obtain ⟨g, hg, y', hy', rfl⟩ := h
    rw [splice_on_guard P Q W hD hCopy hy' (guard_self hg)]
    exact hCopy y' hy' g (guard_self hg) b hb
  · rw [splice, dif_neg h, hb]

private theorem adjacent_mul_iff {n : ℕ} {e v : Group n} (g : Group n) :
    adjacent (e * g) (v * g) ↔ adjacent e v := by
  simp only [adjacent, ← mul_assoc, mul_left_inj]

private theorem splice_valid {n : ℕ} (P : Patch n)
    (Q : Group n → Option Bool) (W : Set (binaryFreePart n))
    (hD : ∀ a ∈ guard {g | Q g ≠ none}, ∀ b ∈ guard {g | Q g ≠ none}, a ≠ b →
      Disjoint (freeShift a '' W) (freeShift b '' W))
    (hCopy : ∀ y ∈ W, ∀ z ∈ guard {g | Q g ≠ none}, ∀ b,
      P.bit (freeShift z y) = some b → Q z = some b)
    (hQ : admissible Q) (x : binaryFreePart n) :
    admissible (fun g => splice P Q W (freeShift g x)) := by
  classical
  intro e v hv b hb
  change accepts (splice P Q W (freeShift v x)) b at hb
  by_cases hCase : ∃ z, adjacent e z ∧
      ∃ m, Q m ≠ none ∧ freeShift z x ∈ freeShift m '' W
  · obtain ⟨z, hz, m, hm, y, hy, hxy⟩ := hCase
    let a := z⁻¹ * m
    have hx : x = freeShift a y := by
      have h := congrArg (freeShift z⁻¹) hxy.symm
      simpa only [freeShift_mul, inv_mul_cancel, freeShift_one, a] using h
    have hza : z * a = m := by simp [a]
    have hMatch (t : Group n) (ht : adjacent e t) :
        splice P Q W (freeShift t x) = Q (t * a) := by
      rw [hx, freeShift_mul]
      apply splice_on_guard P Q W hD hCopy hy
      have hM : adjacent (e * a) m := hza ▸ (adjacent_mul_iff a).mpr hz
      exact ⟨e * a, (adjacent_mul_iff a).mpr ht, m, hm, hM⟩
    rw [hMatch v hv] at hb
    obtain ⟨w, hw, hvw, hAgree⟩ := hQ (e * a) (v * a) ((adjacent_mul_iff a).mpr hv) b hb
    refine ⟨fun t => w (t * a), ?_, hvw, ?_⟩
    · simpa only [equation, mul_assoc] using hw
    · intro t ht
      change accepts (splice P Q W (freeShift t x)) (w (t * a))
      rw [hMatch t ht]
      exact hAgree _ ((adjacent_mul_iff a).mpr ht)
  · have hMatch (t : Group n) (ht : adjacent e t) :
        splice P Q W (freeShift t x) = P.bit (freeShift t x) := by
      apply dif_neg
      exact fun h => hCase ⟨t, ht, h⟩
    rw [hMatch v hv] at hb
    obtain ⟨w, hw, hvw, hAgree⟩ := P.valid x e v hv b hb
    refine ⟨w, hw, hvw, fun t ht => ?_⟩
    change accepts (splice P Q W (freeShift t x)) (w t)
    rw [hMatch t ht]
    exact hAgree _ ht
private def Extends {n : ℕ} (P P' : Patch n) : Prop :=
  ∀ x b, P.bit x = some b → P'.bit x = some b

private theorem fill_open_set {n : ℕ} (hn : 2 ≤ n) (P : Patch n)
    (U : Set (binaryFreePart n)) (hU : IsOpen U) :
    ∃ P' : Patch n, Extends P P' ∧ (U.Nonempty → ∃ x ∈ U, P'.bit x ≠ none) := by
  classical
  by_cases hNe : U.Nonempty
  · obtain ⟨x, hx, hF, hS⟩ :=
      (finiteSupport_dense (n := n) (by omega)).inter_open_nonempty U hU hNe
    obtain ⟨a, ha⟩ := hS
    let q (g : Group n) := P.bit (freeShift g x)
    obtain ⟨Q, hQ, hFin, hEx, hOne⟩ := finitePatch_extension hn (P.valid x) (P.finiteOn x hF)
    let R := guard {g | Q g ≠ none}
    have hR : R.Finite := guard_finite hFin
    haveI : Finite R := hR
    let A (g : R) : Set (binaryFreePart n) := {y | P.bit (freeShift g.val y) = q g.val}
    have hOpenA : IsOpen (⋂ g, A g) := isOpen_iInter_of_finite fun g =>
      (isOpen_discrete ({q g.val} : Set (Option Bool))).preimage
        (P.cont.comp (freeShiftHomeomorph g.val).continuous)
    let E : Set (binaryFreePart n) := {y | y.val a = true}
    have hApply : Continuous (fun y : BinaryShift n => y a) := continuous_apply a
    have hOpenE : IsOpen E := (isOpen_discrete ({true} : Set Bool)).preimage
      (hApply.comp continuous_subtype_val)
    have hOpen : IsOpen ((U ∩ E) ∩ ⋂ g, A g) := (hU.inter hOpenE).inter hOpenA
    have hx' : x ∈ (U ∩ E) ∩ ⋂ g, A g :=
      ⟨⟨hx, ha⟩, mem_iInter.mpr fun _ => rfl⟩
    obtain ⟨W, hW, hxW, hWsub, hDisj⟩ := exists_patch_neighborhood hx' hOpen hR
    have hAnchor (y : binaryFreePart n) (hy : y ∈ W) : y.val a = true := (hWsub hy).1.2
    have hCopy (y : binaryFreePart n) (hy : y ∈ W) (g : Group n) (hg : g ∈ R) (b : Bool)
        (hb : P.bit (freeShift g y) = some b) : Q g = some b := by
      have hEq := (mem_iInter.mp (hWsub hy).2) (⟨g, hg⟩ : R)
      change P.bit (freeShift g y) = q g at hEq
      apply hEx g b
      exact hEq.symm.trans hb
    let P' : Patch n := ⟨splice P Q W,
      splice_continuous P Q W hW hFin (fun a ha b hb => hDisj a (guard_self ha) b (guard_self hb)),
      splice_valid P Q W hDisj hCopy hQ, splice_finiteOn P Q W hFin hAnchor⟩
    refine ⟨P', splice_preserves P Q W hDisj hCopy, fun _ => ⟨x, hx, ?_⟩⟩
    change splice P Q W x ≠ none
    have hh := splice_on_guard P Q W hDisj hCopy hxW (guard_self hOne)
    rw [freeShift_one] at hh
    rwa [hh]
  · exact ⟨P, fun _ _ => id, fun h => (hNe h).elim⟩

private noncomputable def patchSequence {n : ℕ} (hn : 2 ≤ n)
    (U : ℕ → Set (binaryFreePart n)) (hU : ∀ i, IsOpen (U i)) : ℕ → Patch n
  | 0 => emptyPatch n hn
  | i + 1 => (fill_open_set hn (patchSequence hn U hU i) (U i) (hU i)).choose

private theorem patchSequence_extends {n : ℕ} (hn : 2 ≤ n)
    {U : ℕ → Set (binaryFreePart n)} (hU : ∀ i, IsOpen (U i)) {i j : ℕ} (h : i ≤ j) :
    Extends (patchSequence hn U hU i) (patchSequence hn U hU j) := by
  induction h with
  | refl => exact fun _ _ => id
  | @step j hij ih =>
    intro x b hb
    exact (fill_open_set hn (patchSequence hn U hU j) (U j) (hU j)).choose_spec.1 x b (ih x b hb)

private def painted {n : ℕ} (P : ℕ → Patch n) : Set (binaryFreePart n) :=
  ⋃ i, {x | (P i).bit x ≠ none}

private theorem painted_open {n : ℕ} (P : ℕ → Patch n) : IsOpen (painted P) :=
  isOpen_iUnion fun i => (isOpen_discrete {b : Option Bool | b ≠ none}).preimage (P i).cont

private theorem painted_dense {n : ℕ} (hn : 2 ≤ n)
    {U : ℕ → Set (binaryFreePart n)} (hBasis : IsTopologicalBasis (range U))
    (hU : ∀ i, IsOpen (U i)) : Dense (painted (patchSequence hn U hU)) := by
  rw [dense_iff_inter_open]
  intro V hV hNe
  obtain ⟨x, hx⟩ := hNe
  obtain ⟨_, ⟨i, rfl⟩, hxU, hSub⟩ := hBasis.exists_subset_of_mem_open hx hV
  have h := (fill_open_set hn (patchSequence hn U hU i) (U i) (hU i)).choose_spec.2 ⟨x, hxU⟩
  obtain ⟨y, hy, hyP⟩ := h
  exact ⟨y, hSub hy, mem_iUnion.mpr ⟨i + 1, hyP⟩⟩

private def paintedTrue {n : ℕ} (P : ℕ → Patch n) : Set (binaryFreePart n) :=
  ⋃ i, {x | (P i).bit x = some true}

private theorem paintedTrue_open {n : ℕ} (P : ℕ → Patch n) : IsOpen (paintedTrue P) :=
  isOpen_iUnion fun i => (isOpen_discrete ({some true} : Set (Option Bool))).preimage (P i).cont

private def paintedOrbit {n : ℕ} (P : ℕ → Patch n) : Set (binaryFreePart n) :=
  ⋂ g : Group n, freeShift g ⁻¹' painted P

private theorem paintedOrbit_residual {n : ℕ} (P : ℕ → Patch n) (hd : Dense (painted P)) :
    paintedOrbit P ∈ residual (binaryFreePart n) := by
  apply countable_iInter_mem.mpr
  intro g
  let h := freeShiftHomeomorph g
  exact tendsto_residual_of_isOpenMap h.continuous h.isOpenMap
    (residual_of_dense_open (painted_open P) hd)

private theorem paintedOrbit_shift {n : ℕ} (P : ℕ → Patch n) (g : Group n) (x : binaryFreePart n) :
    freeShift g x ∈ paintedOrbit P ↔ x ∈ paintedOrbit P := by
  simp only [paintedOrbit, mem_iInter, mem_preimage]
  constructor
  · intro hx h
    have hh := hx (h * g⁻¹)
    simpa only [freeShift_mul, inv_mul_cancel_right] using hh
  · intro hx h
    rw [freeShift_mul]
    exact hx (h * g)
private theorem paintedTrue_iff_of_bit {n : ℕ} {P : ℕ → Patch n}
    (hMono : ∀ i j, i ≤ j → Extends (P i) (P j)) {i : ℕ}
    {x : binaryFreePart n} {b : Bool} (hb : (P i).bit x = some b) :
    x ∈ paintedTrue P ↔ b = true := by
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    change (P j).bit x = some true at hj
    obtain h | h := le_total i j
    · exact Option.some.inj ((hMono i j h x b hb).symm.trans hj)
    · exact Option.some.inj (hb.symm.trans (hMono j i h x true hj))
  · rintro rfl
    exact mem_iUnion.mpr ⟨i, hb⟩

private theorem exists_painted_bit {n : ℕ} {P : ℕ → Patch n} {x : binaryFreePart n}
    (hx : x ∈ painted P) : ∃ i b, (P i).bit x = some b := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  cases hb : (P i).bit x with
  | none => exact (hi hb).elim
  | some b => exact ⟨i, b, hb⟩

private theorem painted_kernel_equation {n : ℕ} {P : ℕ → Patch n}
    (hMono : ∀ i j, i ≤ j → Extends (P i) (P j)) {x : binaryFreePart n}
    (hx : x ∈ paintedOrbit P) :
    x ∈ paintedTrue P ↔ ∀ i : Fin n, freeShift (FreeGroup.of i) x ∉ paintedTrue P := by
  classical
  have hOn (g : Group n) : freeShift g x ∈ painted P := mem_iInter.mp hx g
  obtain ⟨i, b, hi⟩ := exists_painted_bit (by simpa [freeShift_one] using hOn 1)
  choose j c hj using fun g : Fin n => exists_painted_bit (hOn (FreeGroup.of g))
  let L := max i (Finset.univ.sup j)
  have hiL : (P L).bit x = some b := hMono i L (le_max_left _ _) x b hi
  have hjL (g : Fin n) : (P L).bit (freeShift (FreeGroup.of g) x) = some (c g) :=
    hMono (j g) L ((Finset.le_sup (Finset.mem_univ g)).trans (le_max_right _ _)) _ _ (hj g)
  have hi₁ : (P L).bit (freeShift 1 x) = some b := by rwa [freeShift_one]
  obtain ⟨w, hw, hwOne, hwFit⟩ := (P L).valid x 1 1 (Or.inl rfl) b (fun a h => by
    change (P L).bit (freeShift 1 x) = some a at h
    exact Option.some.inj (hi₁.symm.trans h))
  have hc (g : Fin n) : w (FreeGroup.of g * 1) = c g := by
    specialize hwFit (FreeGroup.of g * 1) (Or.inr ⟨g, rfl⟩)
    exact hwFit _ (by simpa only [mul_one] using hjL g)
  have heq : b = true ↔ ∀ g : Fin n, c g = false := by
    simpa only [equation, hwOne, hc] using hw
  rw [paintedTrue_iff_of_bit hMono hiL, heq]
  refine forall_congr' fun g => ?_
  rw [paintedTrue_iff_of_bit hMono (hjL g)]
  cases c g <;> simp

private def shiftSetoid (n : ℕ) : Setoid (binaryFreePart n) where
  r x y := ∃ g : Group n, freeShift g x = y
  iseqv := by
    constructor
    · exact fun x => ⟨1, freeShift_one x⟩
    · rintro x y ⟨g, rfl⟩
      exact ⟨g⁻¹, by rw [freeShift_mul, inv_mul_cancel, freeShift_one]⟩
    · rintro x y z ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, (freeShift_mul h g x).symm⟩

private noncomputable def orbitRoot {n : ℕ} (x : binaryFreePart n) : binaryFreePart n :=
  Quotient.out (Quotient.mk (shiftSetoid n) x)

private theorem orbitRoot_shift {n : ℕ} (g : Group n) (x : binaryFreePart n) :
    orbitRoot (freeShift g x) = orbitRoot x := by
  unfold orbitRoot
  exact congrArg Quotient.out (Quotient.sound
    (show (shiftSetoid n).r x (freeShift g x) from ⟨g, rfl⟩)).symm

private theorem orbitRoot_spec {n : ℕ} (x : binaryFreePart n) :
    ∃ g : Group n, freeShift g (orbitRoot x) = x :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (shiftSetoid n) x))

private noncomputable def orbitIndex {n : ℕ} (x : binaryFreePart n) : Group n :=
  (orbitRoot_spec x).choose

private theorem orbitIndex_shift {n : ℕ} (g : Group n) (x : binaryFreePart n) :
    orbitIndex (freeShift g x) = g * orbitIndex x := by
  apply freeShift_index_injective (orbitRoot x)
  have h := (orbitRoot_spec (freeShift g x)).choose_spec
  change freeShift (orbitIndex (freeShift g x)) (orbitRoot (freeShift g x)) = freeShift g x at h
  rw [orbitRoot_shift] at h
  have hRoot : freeShift (orbitIndex x) (orbitRoot x) = x := (orbitRoot_spec x).choose_spec
  change freeShift (orbitIndex (freeShift g x)) (orbitRoot x) = freeShift (g * orbitIndex x) (orbitRoot x)
  rw [h, ← freeShift_mul, hRoot]

private noncomputable def orbitBit {n : ℕ} (hn : 2 ≤ n) (x : binaryFreePart n) : Bool :=
  (solvePatch (emptyAssignment_admissible hn) (orbitIndex x)).val

private theorem orbitBit_equation {n : ℕ} (hn : 2 ≤ n) (x : binaryFreePart n) :
    orbitBit hn x = true ↔ ∀ i : Fin n, orbitBit hn (freeShift (FreeGroup.of i) x) = false := by
  have he := solvePatch_equation (emptyAssignment_admissible hn) (orbitIndex x)
  unfold equation at he
  refine he.trans (forall_congr' fun i => ?_)
  have hIndex := orbitIndex_shift (FreeGroup.of i) x
  have h := congrArg (fun g => (solvePatch (emptyAssignment_admissible hn) g).val) hIndex
  exact iff_of_eq (congrArg (fun b : Bool => b = false) h.symm)

private theorem kernel_of_bit {n : ℕ} (f : binaryFreePart n → Bool)
    (hf : ∀ x, f x = true ↔ ∀ i : Fin n, f (freeShift (FreeGroup.of i) x) = false) :
    (binaryFreeShiftDigraph n).IsKernel {x | f x = true} := by
  classical
  let D := binaryFreeShiftDigraph n
  constructor
  · intro x y hx hy hArc
    obtain ⟨i, hi⟩ := hArc
    have he : freeShift (FreeGroup.of i) x = y := Subtype.ext hi
    exact Bool.noConfusion (hy.symm.trans (he ▸ (hf x).mp hx i))
  · intro x
    by_cases hx : f x = true
    · exact D.reachesWithin_self hx 1
    · have hExists : ∃ i : Fin n, f (freeShift (FreeGroup.of i) x) = true := by
        by_contra! h
        exact hx ((hf x).mpr (fun i => Bool.eq_false_of_not_eq_true (h i)))
      obtain ⟨i, hi⟩ := hExists
      exact D.reachesWithin_next ⟨i, rfl⟩ hi

theorem exists_baire_kernel (n : ℕ) (hn : 2 ≤ n) :
    ∃ A : Set (binaryFreePart n), HasBaireProperty A ∧ (binaryFreeShiftDigraph n).IsKernel A := by
  classical
  obtain ⟨U, hBasis⟩ := exists_seq_basis (α := binaryFreePart n)
  have hU (i : ℕ) : IsOpen (U i) := hBasis.isOpen (mem_range_self i)
  let P := patchSequence hn U hU
  have hMono (i j : ℕ) (h : i ≤ j) : Extends (P i) (P j) := patchSequence_extends hn hU h
  have hDense : Dense (painted P) := painted_dense hn hBasis hU
  let f (x : binaryFreePart n) : Bool :=
    if x ∈ paintedOrbit P then decide (x ∈ paintedTrue P) else orbitBit hn x
  have hEq (x : binaryFreePart n) :
      f x = true ↔ ∀ i : Fin n, f (freeShift (FreeGroup.of i) x) = false := by
    by_cases hx : x ∈ paintedOrbit P
    · have hxi (i : Fin n) : freeShift (FreeGroup.of i) x ∈ paintedOrbit P :=
        (paintedOrbit_shift P _ _).mpr hx
      simp only [f, if_pos hx, if_pos (hxi _), decide_eq_true_eq, decide_eq_false_iff_not]
      exact painted_kernel_equation hMono hx
    · have hxi (i : Fin n) : freeShift (FreeGroup.of i) x ∉ paintedOrbit P :=
        fun h => hx ((paintedOrbit_shift P _ _).mp h)
      simp only [f, if_neg hx, if_neg (hxi _)]
      exact orbitBit_equation hn x
  refine ⟨{x | f x = true}, ?_, kernel_of_bit f hEq⟩
  refine ⟨paintedTrue P, paintedTrue_open P, ?_⟩
  have hMeagre : IsMeagre (paintedOrbit P)ᶜ := by
    rw [IsMeagre, compl_compl]
    exact paintedOrbit_residual P hDense
  apply hMeagre.mono
  intro x hx hg
  have hSame : f x = true ↔ x ∈ paintedTrue P := by simp [f, hg]
  rcases hx with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩
  · exact hx₂ (hSame.mp hx₁)
  · exact hx₂ (hSame.mpr hx₁)
end BernoulliCategory
end BorelGraphMission
