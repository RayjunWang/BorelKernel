import BorelGraphMission.PermutationLocalModel
import Mathlib.Probability.Independence.InfinitePi

/-! Packing disjoint finite probes and evaluating independent product seeds on them. -/
set_option autoImplicit false

namespace BorelGraphMission.PermutationKernels

open Function Set
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

universe u

variable {V : Type u} [DecidableEq V] {n : ℕ}
variable (σ : PermutationGraph n V) (I : Finset (FreeGroup (Fin n)))

/-- The vertices read by the translations from a finite word support. -/
def probeSupport (x : V) : Finset V := I.image (fun g => eval σ g x)

private def conflicts (x : V) : Finset V :=
  (I ×ˢ I).image (fun p => (eval σ p.2).symm (eval σ p.1 x))

private theorem mem_conflicts_of_not_disjoint {x y : V}
    (h : ¬ Disjoint (probeSupport σ I x) (probeSupport σ I y)) :
    y ∈ conflicts σ I x := by
  obtain ⟨z, hz₁, hz₂⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨a, ha, he₁⟩ := Finset.mem_image.mp hz₁
  obtain ⟨b, hb, he₂⟩ := Finset.mem_image.mp hz₂
  refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
  simp [he₁, ← he₂]

private theorem card_closed_conflicts_le (x : V) :
    (insert x (conflicts σ I x)).card ≤ max 1 (I.card * I.card) := by
  by_cases hI : I.Nonempty
  · obtain ⟨g, hg⟩ := hI
    have hx : x ∈ conflicts σ I x :=
      Finset.mem_image.mpr ⟨(g, g), Finset.mem_product.mpr ⟨hg, hg⟩, by simp⟩
    rw [Finset.insert_eq_of_mem hx]
    exact (Finset.card_image_le.trans_eq (Finset.card_product I I)).trans (le_max_right _ _)
  · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    simp [conflicts, he]

/-- A greedy packing loses at most the square of the support size per selected
center, or one vertex per center when the support is empty. -/
theorem exists_disjoint_probe_packing (U : Finset V) :
    ∃ P : Finset V, P ⊆ U ∧
      (P : Set V).Pairwise (fun x y => Disjoint (probeSupport σ I x) (probeSupport σ I y)) ∧
      U.card ≤ max 1 (I.card * I.card) * P.card := by
  classical
  let K := max 1 (I.card * I.card)
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hu : U.Nonempty
    · obtain ⟨x, hx⟩ := hu
      let C := insert x (conflicts σ I x)
      let R := U \ C
      have hRC : R ⊂ U :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h =>
          (Finset.mem_sdiff.mp (h.symm ▸ hx)).2 (Finset.mem_insert_self _ _)⟩
      obtain ⟨P, hP, hpair, hcount⟩ := ih R hRC
      have hxP : x ∉ P := fun h => (Finset.mem_sdiff.mp (hP h)).2 (Finset.mem_insert_self _ _)
      have hcD (y : V) (hy : y ∈ P) :
          Disjoint (probeSupport σ I x) (probeSupport σ I y) := by
        by_contra h
        exact (Finset.mem_sdiff.mp (hP hy)).2
          (Finset.mem_insert_of_mem (mem_conflicts_of_not_disjoint σ I h))
      refine ⟨insert x P, Finset.insert_subset_iff.mpr ⟨hx, hP.trans Finset.sdiff_subset⟩,
        ?_, ?_⟩
      · intro y hy z hz hne
        change y ∈ insert x P at hy
        change z ∈ insert x P at hz
        rcases Finset.mem_insert.mp hy with rfl | hyP <;>
          rcases Finset.mem_insert.mp hz with rfl | hzP
        · exact (hne rfl).elim
        · exact hcD z hzP
        · exact (hcD y hyP).symm
        · exact hpair hyP hzP hne
      · calc
          U.card ≤ R.card + C.card := Finset.card_le_card_sdiff_add_card
          _ ≤ K * P.card + K := Nat.add_le_add hcount (card_closed_conflicts_le σ I x)
          _ = K * (insert x P).card := by rw [Finset.card_insert_of_notMem hxP, Nat.mul_succ]
    · have he : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
      subst U
      exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩

/-- Restrict a seed assignment on the vertex set to the translates of one center. -/
def probe (x : V) (s : V → Bool) (g : I) : Bool :=
  s (eval σ g.val x)

omit [DecidableEq V] in
theorem measurable_probe (x : V) : Measurable (probe σ I x) :=
  measurable_pi_lambda _ fun g => measurable_pi_apply (eval σ g.val x)

omit [DecidableEq V] in
/-- If all words in the probe reach distinct vertices, its law is the product
seed law on the word support. -/
theorem probe_map_infinitePi (base : Measure Bool) [IsProbabilityMeasure base] (x : V)
    (hinj : Injective (fun g : I => eval σ g.val x)) :
    (Measure.infinitePi (fun _ : V => base)).map (probe σ I x) =
      Measure.infinitePi (fun _ : I => base) :=
  Measure.map_infinitePi_infinitePi_of_inj hinj

/-- Disjoint probes with distinct coordinates have the joint law of independent
samples from the product seed law on the word support. -/
theorem probes_joint_map (P : Finset V) (base : Measure Bool) [IsProbabilityMeasure base]
    (hpair : (P : Set V).Pairwise
      (fun x y => Disjoint (probeSupport σ I x) (probeSupport σ I y)))
    (hinj : ∀ x ∈ P, Injective (fun g : I => eval σ g.val x)) :
    (Measure.infinitePi (fun _ : V => base)).map
        (fun s (x : P) => probe σ I x.val s) =
      Measure.infinitePi (fun _ : P => Measure.infinitePi (fun _ : I => base)) := by
  let loc (p : Sigma (fun _ : P => I)) : V := eval σ p.2.val p.1.val
  have hloc : Injective loc := by
    rintro ⟨x, g⟩ ⟨y, h⟩ he
    by_cases hxy : x = y
    · subst y
      exact congrArg (Sigma.mk x) (hinj x.val x.property he)
    · have hxy' : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
      have hd := hpair x.property y.property hxy'
      have hg' : eval σ g.val x.val ∈ probeSupport σ I x.val :=
        Finset.mem_image_of_mem _ g.property
      have hh' : eval σ g.val x.val ∈ probeSupport σ I y.val :=
        Finset.mem_image.mpr ⟨h.val, h.property, he.symm⟩
      exact (Finset.disjoint_left.mp hd hg' hh').elim
  let flat (s : V → Bool) : (Sigma (fun _ : P => I)) → Bool := fun p => s (loc p)
  have hflat : (Measure.infinitePi (fun _ : V => base)).map flat =
      Measure.infinitePi (fun _ : Sigma (fun _ : P => I) => base) :=
    Measure.map_infinitePi_infinitePi_of_inj hloc
  have hfm : Measurable flat := measurable_pi_lambda _ fun p => measurable_pi_apply (loc p)
  change (Measure.infinitePi (fun _ : V => base)).map
      (MeasurableEquiv.piCurry (fun (_ : P) (_ : I) => Bool) ∘ flat) = _
  rw [← Measure.map_map (MeasurableEquiv.piCurry (fun (_ : P) (_ : I) => Bool)).measurable hfm,
    hflat]
  exact Measure.infinitePi_map_piCurry (fun (_ : P) (_ : I) => base)

/-- Membership in any finite-probe event gives independent bits over a disjoint packing. -/
theorem probes_event_independent (P : Finset V) (base : Measure Bool) [IsProbabilityMeasure base]
    (hpair : (P : Set V).Pairwise
      (fun x y => Disjoint (probeSupport σ I x) (probeSupport σ I y)))
    (hinj : ∀ x ∈ P, Injective (fun g : I => eval σ g.val x))
    (S : Set (I → Bool)) :
    iIndepFun (fun (x : P) s => @decide _ (Classical.propDecidable (probe σ I x.val s ∈ S)))
      (Measure.infinitePi (fun _ : V => base)) := by
  classical
  have hprobe : iIndepFun (fun (x : P) s => probe σ I x.val s)
      (Measure.infinitePi (fun _ : V => base)) := by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map (fun x : P => measurable_probe σ I x.val)).mpr ?_
    rw [probes_joint_map σ I P base hpair hinj]
    simp_rw [fun x : P => probe_map_infinitePi σ I base x.val (hinj x.val x.property)]
  exact hprobe.comp (fun _ v => decide (v ∈ S)) (fun _ => measurable_of_countable _)

end BorelGraphMission.PermutationKernels
