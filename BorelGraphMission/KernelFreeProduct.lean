import BorelGraphMission.KernelSharpnessMaps
import Mathlib.GroupTheory.CoprodI
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.List

/-! The cyclic free-product shifts and their finite palettes. -/
set_option autoImplicit false

namespace BorelGraphMission.KernelShift

open Function Set
open Monoid.CoprodI

abbrev Factor := Multiplicative (ZMod 3)
abbrev Factors (n : ℕ) : Fin n → Type := fun _ => Factor
abbrev Group (n : ℕ) := Monoid.CoprodI (Factors n)
abbrev Coord (n : ℕ) := Group n × Fin n
abbrev Config (n : ℕ) := Coord n → Fin 3

def factorGen : Factor := Multiplicative.ofAdd 1

def letter {n : ℕ} (i : Fin n) : Factor →* Group n := Monoid.CoprodI.of (M := Factors n) (i := i)

def generator {n : ℕ} (i : Fin n) : Group n := letter i factorGen

instance countableGroup (n : ℕ) : Countable (Group n) := by
  letI : ∀ i : Fin n, Countable (Factors n i) := fun _ =>
    inferInstanceAs (Countable (ZMod 3))
  have h : Injective (fun g : Group n => (Word.equiv (M := Factors n) g).toList) :=
    fun _ _ he => Word.equiv.injective (Word.ext he)
  exact h.countable

theorem factorGen_ne : factorGen ≠ 1 := by decide

theorem generator_ne_one {n : ℕ} (i : Fin n) : generator i ≠ 1 := by
  intro h
  have he : letter i factorGen = letter i 1 := h.trans (map_one _).symm
  exact factorGen_ne (Monoid.CoprodI.of_injective (M := Factors n) i he)

theorem generator_cube {n : ℕ} (i : Fin n) : generator i ^ 3 = 1 := by
  rw [generator, ← map_pow]
  have h : factorGen ^ 3 = 1 := by decide
  rw [h, map_one]

theorem generator_inj {n : ℕ} : Injective (generator (n := n)) := by
  intro i j h
  let F (i : Fin n) : Word (Factors n) :=
    Word.cons (i := i) factorGen Word.empty (by simp [Word.fstIdx]) factorGen_ne
  have hg (i : Fin n) : (F i).prod = generator i := by simp [F, generator, letter]
  have hw : (Word.equiv (M := Factors n)).symm (F i) = Word.equiv.symm (F j) :=
    (hg i).trans (h.trans (hg j).symm)
  have hh := (Word.equiv (M := Factors n)).symm.injective hw
  have he := congrArg Word.fstIdx hh
  simpa [F] using he

/-- A shift acts by reindexing configurations. -/
def shift {n : ℕ} (g : Group n) (x : Config n) : Config n :=
  fun i => x (g⁻¹ * i.1, i.2)

@[simp] theorem shift_one {n : ℕ} (x : Config n) : shift 1 x = x := by
  funext i
  rcases i with ⟨g, j⟩
  simp [shift]

@[simp] theorem shift_mul {n : ℕ} (g h : Group n) (x : Config n) :
    shift (g * h) x = shift g (shift h x) := by
  funext i
  simp [shift, mul_assoc]

theorem measurable_shift {n : ℕ} (g : Group n) : Measurable (shift g) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (g⁻¹ * i.1, i.2))

def free {n : ℕ} : Set (Config n) :=
  {x | ∀ g : Group n, g ≠ 1 → shift g x ≠ x}

theorem free_measurable (n : ℕ) : MeasurableSet (free (n := n)) := by
  have h : free (n := n) = ⋂ g : {g : Group n // g ≠ 1}, {x | shift g.val x ≠ x} := by
    ext x
    rw [mem_iInter]
    exact ⟨fun hx g => hx g.val g.property, fun hx g hg => hx ⟨g, hg⟩⟩
  rw [h]
  exact MeasurableSet.iInter fun g =>
    (measurableSet_eq_fun (measurable_shift g.val) measurable_id).compl

abbrev FreeConfig (n : ℕ) := (free (n := n) : Set (Config n))

instance standardBorelFree (n : ℕ) : StandardBorelSpace (FreeConfig n) :=
  (free_measurable n).standardBorel

theorem shift_mem_free {n : ℕ} {x : Config n} (hx : x ∈ free) (g : Group n) :
    shift g x ∈ free := by
  intro h hne he
  have hn : g⁻¹ * h * g ≠ 1 := by
    intro hn
    apply hne
    have h' := congrArg (fun a => g * a * g⁻¹) hn
    simpa [mul_assoc] using h'
  apply hx _ hn
  calc
    shift (g⁻¹ * h * g) x = shift g⁻¹ (shift h (shift g x)) := by
      rw [mul_assoc, shift_mul, shift_mul]
    _ = shift g⁻¹ (shift g x) := congrArg (shift g⁻¹) he
    _ = x := by rw [← shift_mul, inv_mul_cancel, shift_one]

def freeShift {n : ℕ} (g : Group n) (x : FreeConfig n) : FreeConfig n :=
  ⟨shift g x.val, shift_mem_free x.property g⟩

@[simp] theorem freeShift_one {n : ℕ} (x : FreeConfig n) : freeShift 1 x = x :=
  Subtype.ext (shift_one x.val)

@[simp] theorem freeShift_mul {n : ℕ} (g h : Group n) (x : FreeConfig n) :
    freeShift (g * h) x = freeShift g (freeShift h x) :=
  Subtype.ext (shift_mul g h x.val)

theorem measurable_freeShift {n : ℕ} (g : Group n) : Measurable (freeShift g) :=
  ((measurable_shift g).comp measurable_subtype_coe).subtype_mk

theorem freeShift_variation_injective {n : ℕ} (x : FreeConfig n) :
    Injective (fun g : Group n => freeShift g x) := by
  intro g h he
  by_contra hne
  have hh : h⁻¹ * g ≠ 1 := fun h' => hne ((inv_mul_eq_one.mp h').symm)
  apply x.property _ hh
  have hh' := congrArg (shift h⁻¹) (congrArg Subtype.val he)
  change shift h⁻¹ (shift g x.val) = shift h⁻¹ (shift h x.val) at hh'
  simpa only [← shift_mul, inv_mul_cancel, shift_one] using hh'

theorem generator_shift_fixed_free {n : ℕ} (i : Fin n) (x : FreeConfig n) :
    freeShift (generator i) x ≠ x := by
  intro he
  exact generator_ne_one i (freeShift_variation_injective x (he.trans (freeShift_one x).symm))

theorem generator_shift_cycle {n : ℕ} (i : Fin n) (x : FreeConfig n) :
    freeShift (generator i) (freeShift (generator i) (freeShift (generator i) x)) = x := by
  rw [← freeShift_mul, ← freeShift_mul, ← pow_two, ← pow_succ,
    generator_cube, freeShift_one]

/-- The graph construction and cardinality conclusions from the cyclic partition lemma. -/
theorem sharpness_of_free_triangle_partition {n : ℕ}
    (hpartition : ∀ c : FreeConfig n → Fin n, (∀ i, MeasurableSet (c ⁻¹' {i})) →
      ∃ x i, c x = i ∧ c (freeShift (generator i) x) = i ∧
        c (freeShift (generator i) (freeShift (generator i) x)) = i) :
    ∃ (X : Type) (m : MeasurableSpace X),
      letI : MeasurableSpace X := m
      StandardBorelSpace X ∧
      ∃ D : Digraph X, D.IsBorel ∧ D.IsLocallyCountable ∧ D.OutdegreeLE n ∧
        (∀ x : X, Nat.card {y : X // D.Arc x y} = n) ∧ D.FinitelyColorable ∧
        ¬ D.HasBorelPartiteDominatingSet n :=
  borelPartiteDominatingSetSharp_of_triangle_partition
    (fun i => freeShift (generator i)) (fun i => measurable_freeShift (generator i))
    generator_shift_fixed_free generator_shift_cycle
    (fun x => (freeShift_variation_injective x).comp generator_inj) hpartition


open Monoid.CoprodI

/-- The reduced word normal form. -/
def word {n : ℕ} (g : Group n) : Word (Factors n) := Word.equiv g

@[simp] theorem word_prod {n : ℕ} (w : Word (Factors n)) : word w.prod = w :=
  Word.equiv.apply_symm_apply w

@[simp] theorem prod_word {n : ℕ} (g : Group n) : (word g).prod = g :=
  Word.equiv.symm_apply_apply g

theorem word_lmul {n : ℕ} (g h : Group n) : word (g * h) = g • word h := by
  apply (Word.equiv (M := Factors n)).symm.injective
  change (word (g * h)).prod = (g • word h).prod
  rw [Word.prod_smul, prod_word, prod_word]

/-- A coordinate owned by the factor of its first letter, with the second coordinate
selecting the owner for the empty word. -/
def owner {n : ℕ} (c : Coord n) : Fin n :=
  (word c.1).fstIdx.getD c.2

/-- The length of the reduced word controlling when a coordinate is played. -/
def level {n : ℕ} (c : Coord n) : ℕ := (word c.1).toList.length

def splitWord {n : ℕ} (i : Fin n) (g : Group n) : Word.Pair (Factors n) i :=
  Word.equivPair i (word g)

theorem splitWord_lmul {n : ℕ} (i : Fin n) (a : Factor) (g : Group n) :
    splitWord i (letter i a * g) =
      { splitWord i g with head := a * (splitWord i g).head } := by
  rw [splitWord, word_lmul]
  exact Word.equivPair_smul_same (M := Factors n) (i := i) a (word g)

theorem splitWord_rcons {n : ℕ} (i : Fin n) (g : Group n) :
    Word.rcons (splitWord i g) = word g :=
  (Word.equivPair i).symm_apply_apply _

def tailCoord {n : ℕ} (i : Fin n) (c : Coord n) : Coord n :=
  ((splitWord i c.1).tail.prod, c.2)

def rootCoord {n : ℕ} (i : Fin n) (c : Coord n) : Prop :=
  (splitWord i c.1).tail = Word.empty ∧ c.2 = i

instance rootCoordDecidable {n : ℕ} (i : Fin n) (c : Coord n) : Decidable (rootCoord i c) :=
  inferInstanceAs (Decidable ((splitWord i c.1).tail = Word.empty ∧ c.2 = i))

@[simp] theorem tailCoord_lmul {n : ℕ} (i : Fin n) (a : Factor) (c : Coord n) :
    tailCoord i (letter i a * c.1, c.2) = tailCoord i c := by
  simp only [tailCoord, splitWord_lmul]

@[simp] theorem rootCoord_lmul {n : ℕ} (i : Fin n) (a : Factor) (c : Coord n) :
    rootCoord i (letter i a * c.1, c.2) ↔ rootCoord i c := by
  simp only [rootCoord, splitWord_lmul]

theorem splitWord_of_owner_ne {n : ℕ} {i : Fin n} {c : Coord n} (h : owner c ≠ i) :
    splitWord i c.1 = ⟨1, word c.1, fun hc => h (by simp [owner, hc])⟩ :=
  Word.equivPair_eq_of_fstIdx_ne _

theorem rootCoord_owner {n : ℕ} {i : Fin n} {c : Coord n} (h : rootCoord i c) :
    owner c = i := by
  have hw := splitWord_rcons i c.1
  by_cases he : (splitWord i c.1).head = 1
  · rw [Word.rcons, dif_pos he, h.1] at hw
    simp [owner, ← hw, Word.fstIdx, h.2]
  · rw [Word.rcons, dif_neg he] at hw
    simp [owner, ← hw]

theorem tailCoord_eq_of_owner_ne {n : ℕ} {i : Fin n} {c : Coord n} (h : owner c ≠ i) :
    tailCoord i c = c := by
  rcases c with ⟨g, j⟩
  rw [tailCoord, splitWord_of_owner_ne h, prod_word]

theorem level_tailCoord_lt {n : ℕ} {i : Fin n} {c : Coord n}
    (hown : owner c = i) (hnroot : ¬ rootCoord i c) : level (tailCoord i c) < level c := by
  have hhead : (splitWord i c.1).head ≠ 1 := by
    intro he
    have hw := splitWord_rcons i c.1
    rw [Word.rcons, dif_pos he] at hw
    have hFst : (word c.1).fstIdx ≠ some i := hw ▸ (splitWord i c.1).fstIdx_ne
    have hf : (word c.1).fstIdx = none := by
      cases h : (word c.1).fstIdx with
      | none => rfl
      | some j =>
        have hij : j = i := by simpa [owner, h] using hown
        exact (hFst (h.trans (congrArg some hij))).elim
    have hempty : word c.1 = Word.empty := by
      apply Word.ext
      simpa [Word.fstIdx, Word.empty] using hf
    exact hnroot ⟨hw.trans hempty, by simpa [owner, hf] using hown⟩
  have hw := splitWord_rcons i c.1
  rw [Word.rcons, dif_neg hhead] at hw
  simp only [level, tailCoord, word_prod]
  rw [← hw, Word.cons_toList, List.length_cons]
  exact Nat.lt_succ_self _

theorem splitWord_letter {n : ℕ} (i : Fin n) (a : Factor) :
    splitWord i (letter i a) = ⟨a, Word.empty, by simp [Word.fstIdx]⟩ := by
  rw [← mul_one (letter i a), splitWord_lmul]
  have h₁ : word (1 : Group n) = Word.empty := by
    rw [← Word.prod_empty (M := Factors n), word_prod]
  have h₂ : splitWord i (1 : Group n) = ⟨1, Word.empty, by simp [Word.fstIdx]⟩ := by
    unfold splitWord
    rw [h₁]
    exact Word.equivPair_eq_of_fstIdx_ne _
  rw [h₂]
  simp

end BorelGraphMission.KernelShift
