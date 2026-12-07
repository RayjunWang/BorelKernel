import BorelGraphMission.BernoulliRankOneMeasure
import BorelGraphMission.PermutationBernoulliEstimate
import BorelGraphMission.PermutationCoarseLabels
import BorelGraphMission.PermutationKernelBounds
import BorelGraphMission.PermutationModel

/-! The almost-everywhere kernel equation cannot be satisfied on a nondegenerate
binary Bernoulli shift of a positive-rank free group. -/

namespace BorelGraphMission

open Function MeasureTheory ProbabilityTheory Set PermutationKernels BernoulliMeasure
open scoped BigOperators symmDiff

private theorem cylinder_depends {n : ℕ} (I : Finset (FreeGroup (Fin n)))
    (S : Set (I → Bool)) : DependsOn I (cylinder I S) := by
  intro x y hxy
  have he : I.restrict x = I.restrict y := funext fun g => hxy g g.property
  simp only [mem_cylinder, he]

private theorem no_kernel_via_permutation_models {n : ℕ} (hn : 0 < n)
    (base : Measure Bool) [IsProbabilityMeasure base] (hPos : 0 < base {true})
    (hLtOne : base {true} < 1) : ¬ HasBernoulliKernelAE n base := by
  classical
  intro h
  let μ := binaryBernoulli n base
  obtain ⟨K, hK, hLaw⟩ := law_of_ae_kernel base hn hPos hLtOne h
  obtain ⟨hp, hq⟩ := kernel_density base hn hK hLaw
  change 0 < μ.real K at hp
  change μ.real K < 1 at hq
  let δ := min (μ.real K) (1 - μ.real K) / 2
  have hδ : 0 < δ := div_pos (lt_min hp (sub_pos.mpr hq)) (by norm_num)
  have hδp : 2 * δ ≤ μ.real K := by
    dsimp [δ]
    linarith only [min_le_left (μ.real K) (1 - μ.real K)]
  have hδq : 2 * δ ≤ 1 - μ.real K := by
    dsimp [δ]
    linarith only [min_le_right (μ.real K) (1 - μ.real K)]
  obtain ⟨I₀,S₀,hS₀,hCoarse⟩ := cylinder_approximation_real base hK
    (show 0 < δ / 32 from div_pos hδ (by norm_num))
  let A₀ : Set (BinaryShift n) := cylinder I₀ S₀
  have hA₀ : MeasurableSet A₀ := hS₀.cylinder I₀
  have hDep₀ : DependsOn I₀ A₀ := cylinder_depends I₀ S₀
  have hCoarse' : μ.real (A₀ ∆ K) < δ / 32 := hCoarse
  have hDensity₁ : δ ≤ μ.real A₀ := by
    linarith only [hδ, hδp, hCoarse', real_le_add_symmDiff μ K A₀]
  have hDensity₀ : δ ≤ μ.real A₀ᶜ := by
    have hOne := measureReal_add_measureReal_compl hA₀ (μ := μ)
    rw [probReal_univ] at hOne
    have hBound := real_le_add_symmDiff μ A₀ K
    rw [symmDiff_comm K A₀] at hBound
    linarith only [hδ, hδq, hCoarse', hOne, hBound]
  let C : ℕ := max 1 (I₀.card * I₀.card)
  have hC : (1:ℝ) ≤ C := by
    exact_mod_cast (le_max_left 1 (I₀.card * I₀.card))
  obtain ⟨ε,hε,N₀,hN₀⟩ := eventually_nearKernel_probe_bound hδ hC
  let e := min (δ / 32) (ε / (32 * (n + 1)))
  have he : 0 < e := lt_min (by positivity) (by positivity)
  obtain ⟨I₁,S₁,hS₁,hFine⟩ := cylinder_approximation_real base hK he
  let A₁ : Set (BinaryShift n) := cylinder I₁ S₁
  have hA₁ : MeasurableSet A₁ := hS₁.cylinder I₁
  have hDep₁ : DependsOn I₁ A₁ := cylinder_depends I₁ S₁
  have hFine' : μ.real (A₁ ∆ K) < e := hFine
  have hLawBound : μ.real (violation A₁) ≤ ε / 32 := by
    have hSmall : μ.real (A₁ ∆ K) < ε / (32 * (n+1)) :=
      hFine'.trans_le (min_le_right _ _)
    have hSimple : (n + 1 : ℝ) * μ.real (A₁ ∆ K) ≤ ε / 32 := by
      apply le_of_lt
      have hs := (lt_div_iff₀ (by positivity : 0 < (32 * (n+1) : ℝ))).mp hSmall
      linarith only [show 32 * ((n+1 : ℝ) * μ.real (A₁ ∆ K)) < ε by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hs]
    exact (approximate_law base hK hA₁ hLaw).trans hSimple
  have hDifference : μ.real (A₀ ∆ A₁) ≤ δ / 16 := by
    have hBound : μ.real (A₀ ∆ A₁) ≤ μ.real (A₀ ∆ K) + μ.real (K ∆ A₁) :=
      measureReal_symmDiff_le A₁
    rw [symmDiff_comm K A₁] at hBound
    linarith only [hBound,hCoarse',hFine'.trans_le (min_le_left _ _)]
  let J := I₀ ∪ norSupport I₁
  have h₀J : I₀ ⊆ J := Finset.subset_union_left
  have h₁J : I₁ ⊆ J := (subset_norSupport I₁).trans Finset.subset_union_right
  have hVJ : DependsOn J (violation A₁) :=
    (dependsOn_nor_violation hDep₁).mono Finset.subset_union_right
  let η := min (1/2 : ℝ) (ε / 32)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηhalf : η ≤ 1/2 := min_le_left _ _
  have hηsmall : η ≤ ε / 32 := min_le_right _ _
  let L := wordBound J
  let B : ℝ := 3 * (J.card : ℝ)^2 * (L : ℝ)^2
  obtain ⟨N,hN⟩ := exists_nat_gt (max (N₀ : ℝ) (B / η + L + 1))
  have hNb : B / η + (L : ℝ) + 1 < N := (le_max_right _ _).trans_lt hN
  have hNB : N₀ ≤ N := by
    have he : (N₀ : ℝ) < N := (le_max_left _ _).trans_lt hN
    exact_mod_cast he.le
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hNL : (L : ℝ) < N := by linarith only [hNb, div_nonneg hB0 hη.le]
  have hNpos : 0 < N := by
    exact_mod_cast (lt_of_le_of_lt (Nat.cast_nonneg L) hNL)
  have hNsize : B < η * ((N : ℝ) - L) := by
    have h : B / η < (N : ℝ) - L := by linarith only [hNb]
    simpa only [mul_comm] using (div_lt_iff₀ hη).mp h
  let r := ⌊ε * (N : ℝ)⌋₊
  obtain ⟨hrε, hrLower, hrFew⟩ := hN₀ N hNB
  have hr : 0 < r := by
    exact_mod_cast (hrε.trans_le hrLower)
  let V := Fin N
  obtain ⟨σ,hBad,hNear⟩ := exists_model (V := V) J r hη
    (by simpa only [V,Fintype.card_fin] using hNpos)
    (by simpa only [V,Fintype.card_fin,B,L] using hNsize)
    (by simpa only [V,Fintype.card_fin,L] using (show L ≤ N by exact_mod_cast hNL.le))
  let ν : Measure (V → Bool) := Measure.infinitePi (fun _ : V => base)
  let U : Finset V := Finset.univ.filter fun x => Set.InjOn (fun g => eval σ g x) ↑J
  have hUGood (x : V) (hx : x ∈ U) : Set.InjOn (fun g => eval σ g x) ↑J :=
    (Finset.mem_filter.mp hx).2
  have hUbad : Nat.card (BadAt J σ) = Uᶜ.card := by
    letI : Fintype (BadAt J σ) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype (p := fun x : V => ¬ Set.InjOn (fun g => eval σ g x) ↑J)
      Uᶜ (fun x => by simp [U])
  rw [hUbad, show Fintype.card V = N by simp [V]] at hBad
  have hGoodCard : (N : ℝ) / 2 ≤ U.card := by
    have h : (U.card : ℝ) + Uᶜ.card = N := by
      exact_mod_cast (by simpa only [V, Fintype.card_fin] using U.card_add_card_compl)
    have hηN : η * (N : ℝ) ≤ (N : ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_right hηhalf (Nat.cast_nonneg N)
      linarith only [this]
    linarith only [h, hBad, hηN]
  obtain ⟨P,hPU,hPair,hPack⟩ := exists_disjoint_probe_packing σ I₀ U
  have hPSize : (N : ℝ) / (2 * C) ≤ Fintype.card P := by
    have hPackReal : (U.card : ℝ) ≤ (C : ℝ) * P.card := by exact_mod_cast hPack
    rw [Fintype.card_coe]
    apply (div_le_iff₀ (show 0 < (2 * C : ℝ) by positivity)).mpr
    linarith only [hGoodCard,hPackReal,show (P.card : ℝ) * (2 * C) = 2 * ((C : ℝ)*P.card) by ring]
  have hPPos : 0 < Fintype.card P := by
    exact_mod_cast ((show 0 < ((N : ℝ) / (2 * C)) by positivity).trans_le hPSize)
  have hPInj (x : V) (hx : x ∈ P) : Injective (fun g : I₀ => eval σ g.val x) := by
    intro g h he
    apply Subtype.ext
    exact hUGood x (hPU hx) (h₀J g.property) (h₀J h.property) he
  let fine := eventLabeling σ A₁
  let coarse (i : P) := bit σ A₀ i.val
  have hFineMeas (x : V) : MeasurableSet {s | x ∈ fine s} :=
    measurable_eventLabeling_mem σ A₁ x hA₁
  have hError (x : V) (hx : x ∈ U) :
      ν.real {s | x ∈ fine s ∆ nor σ (fine s)} ≤ ε / 32 := by
    have hInj : Injective (fun g : J => eval σ g.val x) := by
      intro g h he
      exact Subtype.ext (hUGood x hx g.property h.property he)
    have he : {s | x ∈ fine s ∆ nor σ (fine s)} = {s | pullback σ s x ∈ violation A₁} := by
      ext s
      exact mem_eventLabeling_error σ A₁ s x
    rw [he, measureReal_def, probability_event_pullback σ base x hVJ hInj]
    exact hLawBound
  have hErrSum : ∑ x : V, ν.real {s | x ∈ fine s ∆ nor σ (fine s)} ≤ (r : ℝ) / 8 := by
    have hAux : (∑ x : V, (if x ∈ Uᶜ then (1:ℝ) else 0)) = (Uᶜ.card : ℝ) := by
      have hf : Finset.univ.filter (fun x : V => x ∈ Uᶜ) = Uᶜ := by
        ext x
        simp
      rw [← Finset.sum_filter, hf]
      simp
    calc
      _ ≤ ∑ x : V, (ε / 32 + if x ∈ Uᶜ then (1:ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : x ∈ U
        · simpa [hx] using hError x hx
        · simp only [Finset.mem_compl, hx, not_false_eq_true, if_true]
          exact measureReal_le_one.trans (by linarith only [hε])
      _ = (N : ℝ) * (ε / 32) + Uᶜ.card := by
        rw [Finset.sum_add_distrib,hAux]
        simp [V,nsmul_eq_mul]
      _ ≤ r / 8 := by
        have hηN := mul_le_mul_of_nonneg_right hηsmall (Nat.cast_nonneg N)
        linarith only [hBad, hηN, hrLower, show (N : ℝ) * (ε/32) = (ε * N) / 32 by ring,
          show ε / 32 * (N : ℝ) = (ε * N) / 32 by ring]
  have hFew : (Fintype.card (NearKernels σ r) : ℝ) *
      Real.exp (-(δ ^ 2 * Fintype.card P / 2)) < 1 / 4 := by
    have hNearReal : (Fintype.card (NearKernels σ r) : ℝ) ≤
        3 * ((N : ℝ) + 1) * Fintype.card (ErrorSets V r) := by
      simp only [Nat.card_eq_fintype_card, V, Fintype.card_fin] at hNear
      exact_mod_cast hNear
    have hExp : Real.exp (-(δ ^ 2 * Fintype.card P / 2)) ≤
        Real.exp (-(δ ^ 2 * ((N : ℝ)/(2*C)) / 2)) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPSize (sq_nonneg δ)) (by norm_num))
    exact (mul_le_mul hNearReal hExp (Real.exp_pos _).le (by positivity)).trans_lt hrFew
  apply false_of_reliable_local_labels (ν := ν) σ Subtype.val coarse fine
    hFineMeas (fun i => measurable_bit σ A₀ i.val hA₀)
    (bits_independent σ base P A₀ hDep₀ hPair hPInj) hr hδ hPPos hErrSum ?_ ?_ hFew
  · intro i
    have hInj : Injective (fun g : J => eval σ g.val i.val) := by
      intro g h he
      exact Subtype.ext (hUGood i.val (hPU i.property) g.property h.property he)
    have hDiff := probability_bits_disagree σ base i.val (hDep₀.mono h₀J) (hDep₁.mono h₁J) hInj
    have he : {s | coarse i s ≠ decide (i.val ∈ fine s)} =
        {s | bit σ A₀ i.val s ≠ bit σ A₁ i.val s} := by
      ext s
      change (coarse i s ≠ decide (i.val ∈ fine s)) ↔ _
      rw [← bit_eq_decide_eventLabeling σ A₁ i.val s]
      rfl
    rw [he,hDiff]
    exact hDifference
  · intro i b
    exact bit_marginal_lower_bound σ base i.val hDep₀ (hPInj i.val i.property)
      hDensity₁ hDensity₀ b

/-- Wang, Theorem 5.1, measure assertion. No completion-measurable kernel
exists even with the kernel conditions weakened to almost-everywhere conditions. -/
theorem freeShiftNoBernoulliKernel (n : ℕ) (hn : 1 ≤ n)
    (base : Measure Bool) [IsProbabilityMeasure base]
    (hPos : 0 < base {true}) (hLtOne : base {true} < 1) :
    ¬ HasBernoulliKernelAE n base := by
  rcases eq_or_ne n 1 with rfl | _
  · exact rankOne_no_bernoulli_kernel base hPos hLtOne
  · exact no_kernel_via_permutation_models hn base hPos hLtOne

end BorelGraphMission
