import BorelGraphMission.EdgeIterates
import BorelGraphMission.EdgeStages

/-! Extend commuting Borel injections by inverting the product of all generators. -/

namespace BorelGraphMission

open Function

universe u

section Fractions

variable {Y : Type u} [MeasurableSpace Y] {n : ℕ}

private abbrev diagonal (g : Fin n → Y → Y) : Y → Y := iterateTuple g (fun _ => 1)

private noncomputable def fraction (g : Fin n → Y → Y) (hd : MeasurableEmbedding (diagonal g))
    (a : Fin n → ℕ) (s : ℕ) (y : StageRepresentatives (diagonal g)) :
    StageRepresentatives (diagonal g) :=
  leastStage hd (y.val.2 + s) (iterateTuple g a y.val.1)

private theorem fraction_comp (g : Fin n → Y → Y)
    (hg : ∀ i j, Function.Commute (g i) (g j)) (hd : MeasurableEmbedding (diagonal g))
    (a b : Fin n → ℕ) (s t : ℕ) (y : StageRepresentatives (diagonal g)) :
    fraction g hd a s (fraction g hd b t y) = fraction g hd (a + b) (s + t) y := by
  unfold fraction
  rw [leastStage_commute hd (iterateTuple g a) (iterateTuple_commute g hg _ _),
    iterateTuple_add g hg, Function.comp_apply,
    show y.val.2 + t + s = y.val.2 + (s + t) by omega]

private theorem fraction_eq (g : Fin n → Y → Y)
    (hg : ∀ i j, Function.Commute (g i) (g j)) (hd : MeasurableEmbedding (diagonal g))
    (a b : Fin n → ℕ) (s t : ℕ) (h : ∀ i, (a i : ℤ) - (s : ℤ) = (b i : ℤ) - (t : ℤ))
    (y : StageRepresentatives (diagonal g)) :
    fraction g hd a s y = fraction g hd b t y := by
  have hv : (fun _ : Fin n => t) + a = (fun _ : Fin n => s) + b := by
    funext i
    have hi := h i
    change t + a i = s + b i
    omega
  have hm : y.val.2 + s + t = y.val.2 + t + s := by omega
  unfold fraction
  calc
    leastStage hd (y.val.2 + s) (iterateTuple g a y.val.1) =
        leastStage hd (y.val.2 + s + t) ((diagonal g)^[t] (iterateTuple g a y.val.1)) :=
      (leastStage_advance hd _ _ _).symm
    _ = leastStage hd (y.val.2 + t + s) ((diagonal g)^[s] (iterateTuple g b y.val.1)) := by
      rw [hm, iterateTuple_diagonal g hg, iterateTuple_diagonal g hg]
      congr 1
      change (iterateTuple g (fun _ => t) ∘ iterateTuple g a) y.val.1 =
        (iterateTuple g (fun _ => s) ∘ iterateTuple g b) y.val.1
      rw [← iterateTuple_add g hg, ← iterateTuple_add g hg, hv]
    _ = _ := leastStage_advance hd _ _ _

private theorem fraction_zero (g : Fin n → Y → Y) (hd : MeasurableEmbedding (diagonal g))
    (y : StageRepresentatives (diagonal g)) : fraction g hd 0 0 y = y := by
  rw [fraction, iterateTuple_zero, id_eq, Nat.add_zero, leastStage_retract]

private theorem fraction_fixed (g : Fin n → Y → Y)
    (hg : ∀ i j, Function.Commute (g i) (g j)) (hd : MeasurableEmbedding (diagonal g))
    (hfree : ∀ y, Injective (fun a => iterateTuple g a y))
    (a : Fin n → ℕ) (s : ℕ) (y : StageRepresentatives (diagonal g))
    (hy : fraction g hd a s y = y) : a = fun _ => s := by
  apply hfree y.val.1
  apply leastStage_injective hd (y.val.2 + s)
  change fraction g hd a s y =
    leastStage hd (y.val.2 + s) (iterateTuple g (fun _ => s) y.val.1)
  rw [← iterateTuple_diagonal g hg, leastStage_advance, leastStage_retract]
  exact hy

private theorem fraction_measurable (g : Fin n → Y → Y) (hg : ∀ i, Measurable (g i))
    (hd : MeasurableEmbedding (diagonal g)) (a : Fin n → ℕ) (s : ℕ) :
    Measurable (fraction g hd a s) :=
  (leastStage_uncurry_measurable hd).comp
    (((iterateTuple_measurable g hg a).comp measurable_subtype_coe.fst).prodMk
      ((measurable_of_countable (fun m : ℕ => m + s)).comp measurable_subtype_coe.snd))

private def denominator (z : Fin n → ℤ) : ℕ := ∑ i, (-z i).toNat

private def numerator (z : Fin n → ℤ) (i : Fin n) : ℕ :=
  (z i + (denominator z : ℤ)).toNat

private theorem numerator_sub_denominator (z : Fin n → ℤ) (i : Fin n) :
    (numerator z i : ℤ) - (denominator z : ℤ) = z i := by
  have hi : (-z i).toNat ≤ denominator z :=
    Finset.single_le_sum (f := fun j => (-z j).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hz : 0 ≤ z i + (denominator z : ℤ) := by omega
  rw [numerator, Int.toNat_of_nonneg hz]
  omega

private noncomputable def fractionAction (g : Fin n → Y → Y)
    (hm : ∀ i, Measurable (g i)) (hc : ∀ i j, Function.Commute (g i) (g j))
    (hf : ∀ y, Injective (fun a => iterateTuple g a y))
    (hd : MeasurableEmbedding (diagonal g)) :
    FreeBorelIntegerAction n (StageRepresentatives (diagonal g)) where
  act z := fraction g hd (numerator z) (denominator z)
  zero_act y := by
    calc
      fraction g hd (numerator 0) (denominator 0) y = fraction g hd 0 0 y := by
        apply fraction_eq g hc
        intro i
        simpa using numerator_sub_denominator 0 i
      _ = y := fraction_zero g hd y
  add_act a b y := by
    rw [fraction_comp g hc]
    apply fraction_eq g hc
    intro i
    have hab := numerator_sub_denominator (a + b) i
    have ha := numerator_sub_denominator a i
    have hb := numerator_sub_denominator b i
    change (numerator (a + b) i : ℤ) - (denominator (a + b) : ℤ) =
      ((numerator a i + numerator b i : ℕ) : ℤ) -
        ((denominator a + denominator b : ℕ) : ℤ)
    change (numerator (a + b) i : ℤ) - (denominator (a + b) : ℤ) = a i + b i at hab
    omega
  measurable_act a := fraction_measurable g hm hd _ _
  free a y hy := by
    have h := fraction_fixed g hc hd hf _ _ y hy
    funext i
    have hi := congrFun h i
    have hh := numerator_sub_denominator a i
    change numerator a i = denominator a at hi
    change a i = 0
    omega

end Fractions

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

/-- Kernel.tex, Lemma 6.4. The free part of commuting injections embeds
equivariantly into a free Borel action of the full integer group. -/
theorem commuting_injections_extend {n : ℕ} (f : Fin n → X → X)
    (hf : ∀ i, Measurable (f i)) (hinj : ∀ i, Function.Injective (f i))
    (hcomm : ∀ i j, Function.Commute (f i) (f j)) :
    ∃ (Y : Type u) (mY : MeasurableSpace Y),
      letI : MeasurableSpace Y := mY
      StandardBorelSpace Y ∧
      ∃ (A : FreeBorelIntegerAction n Y) (embed : forwardFree f → Y)
        (closed : ∀ (i : Fin n) (x : forwardFree f), f i x.val ∈ forwardFree f),
        Measurable embed ∧ Function.Injective embed ∧
        ∀ (i : Fin n) (x : forwardFree f),
          embed ⟨f i x.val, closed i x⟩ = A.act (integerBasisVector i) (embed x) := by
  letI : StandardBorelSpace (forwardFree f) := (forwardFree_measurable f hf).standardBorel
  let closed (i : Fin n) (x : forwardFree f) := forwardFree_map f hcomm x.property i
  let g (i : Fin n) (x : forwardFree f) : forwardFree f := ⟨f i x.val, closed i x⟩
  have gm (i : Fin n) : Measurable (g i) :=
    ((hf i).comp measurable_subtype_coe).subtype_mk
  have gi (i : Fin n) : Injective (g i) := by
    intro x y h
    exact Subtype.ext (hinj i (congrArg Subtype.val h))
  have gc (i j : Fin n) : Function.Commute (g i) (g j) := by
    intro x
    exact Subtype.ext (hcomm i j x.val)
  have gf (x : forwardFree f) : Injective (fun a => iterateTuple g a x) := by
    intro a b h
    have gs (i : Fin n) : Function.Semiconj Subtype.val (g i) (f i) := fun _ => rfl
    apply x.property
    change iterateTuple f a x.val = iterateTuple f b x.val
    rw [← iterateTuple_semiconj gs a x, ← iterateTuple_semiconj gs b x]
    exact congrArg Subtype.val h
  have hd : MeasurableEmbedding (diagonal g) :=
    (iterateTuple_measurable g gm _).measurableEmbedding (iterateTuple_injective g gi _)
  let A := fractionAction g gm gc gf hd
  refine ⟨StageRepresentatives (diagonal g), inferInstance,
    (stageRepresentatives_measurable hd).standardBorel, A, leastStage hd 0, closed,
    leastStage_measurable hd 0, leastStage_injective hd 0, ?_⟩
  intro i x
  have hvec (j : Fin n) : (numerator (integerBasisVector i) j : ℤ) -
      (denominator (integerBasisVector i) : ℤ) = (naturalBasisVector i j : ℤ) - (0 : ℕ) := by
    rw [numerator_sub_denominator]
    by_cases h : j = i <;> simp [integerBasisVector, naturalBasisVector, h]
  have hact : A.act (integerBasisVector i) (leastStage hd 0 x) =
      fraction g hd (naturalBasisVector i) 0 (leastStage hd 0 x) :=
    fraction_eq g gc hd _ _ _ _ hvec _
  rw [hact]
  change leastStage hd 0 (g i x) = leastStage hd (0 + 0) (iterateTuple g (naturalBasisVector i) x)
  rw [iterateTuple_basis]

end BorelGraphMission
