import BorelGraphMission.EdgeSeparatedCovers
import BorelGraphMission.DegreeColoring

/-! Separated nets in integer orbits give bounded covers with a fixed finite palette. -/

namespace BorelGraphMission.FreeBorelIntegerAction

open Function Set Relation
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] {n : ℕ} (A : FreeBorelIntegerAction n X)

private def radiusGraph (r : ℕ) : Digraph X where
  Arc x y := x ≠ y ∧ A.Within r x y
  loopless _ h := h.1 rfl

private theorem radiusGraph_adj (r : ℕ) {x y : X} :
    (A.radiusGraph r).Adj x y ↔ x ≠ y ∧ A.Within r x y :=
  ⟨fun h => h.elim id (fun h => ⟨h.1.symm,A.within_symm h.2⟩), Or.inl⟩

private def netStage (A : FreeBorelIntegerAction n X) {q : ℕ} (r : ℕ) (c : X → Fin q) : ℕ → Set X
  | 0 => ∅
  | j+1 => netStage A r c j ∪ {x | (c x).val = j} \ A.vicinity r (netStage A r c j)

private theorem netStage_measurable {q : ℕ} (r : ℕ) (c : X → Fin q) (hc : Measurable c)
    (j : ℕ) : MeasurableSet (A.netStage r c j) := by
  induction j with
  | zero => exact MeasurableSet.empty
  | succ j ih =>
    exact ih.union (((measurable_of_countable Fin.val).comp hc (measurableSet_singleton j)).diff
      (A.vicinity_measurable r ih))

private theorem netStage_mono {q : ℕ} (r : ℕ) (c : X → Fin q) :
    Monotone (A.netStage r c) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

private theorem netStage_separated {q : ℕ} (r : ℕ) (c : X → Fin q)
    (hc : ∀ x y, (A.radiusGraph r).Arc x y → c x ≠ c y) (j : ℕ) :
    ∀ x ∈ A.netStage r c j, ∀ y ∈ A.netStage r c j, A.Within r x y → x = y := by
  induction j with
  | zero => simp [netStage]
  | succ j ih =>
    intro x hx y hy hnear
    rcases hx with hx | ⟨hx,hxn⟩ <;> rcases hy with hy | ⟨hy,hyn⟩
    · exact ih x hx y hy hnear
    · exact (hyn ⟨x,hx,hnear⟩).elim
    · exact (hxn ⟨y,hy,A.within_symm hnear⟩).elim
    · by_contra hne
      exact hc x y ⟨hne,hnear⟩ (Fin.ext (hx.trans hy.symm))

private theorem netStage_cover {q : ℕ} (r : ℕ) (c : X → Fin q) (x : X) :
    x ∈ A.vicinity r (A.netStage r c q) := by
  let j := (c x).val
  have hj : j + 1 ≤ q := (c x).isLt
  by_cases hx : x ∈ A.vicinity r (A.netStage r c j)
  · have hjq : j ≤ q := by omega
    exact A.vicinity_mono le_rfl (A.netStage_mono r c hjq) hx
  · have hx' : x ∈ A.netStage r c (j+1) := .inr ⟨rfl,hx⟩
    exact A.subset_vicinity _ _ (A.netStage_mono r c hj hx')

variable [StandardBorelSpace X]

private theorem radiusGraph_borel (r : ℕ) : (A.radiusGraph r).IsBorel :=
  (measurableSet_eq_fun measurable_fst measurable_snd).compl.inter (A.within_measurable r)

theorem exists_separated_net (r : ℕ) :
    ∃ S : Set X, MeasurableSet S ∧ A.vicinity r S = univ ∧
      ∀ x ∈ S, ∀ y ∈ S, A.Within r x y → x = y := by
  let d := (integerBox_finite n r).toFinset.card
  have hdeg (x : X) : ({y | (A.radiusGraph r).Adj x y} : Set X).encard ≤ d := by
    have hsub : {y | (A.radiusGraph r).Adj x y} ⊆ A.OrbitBall r x :=
      fun _ hy => ((A.radiusGraph_adj r).mp hy).2
    refine (Set.encard_le_encard hsub).trans ?_
    change ((fun a => A.act a x) '' integerBox r).encard ≤ d
    exact (Set.encard_image_le _ _).trans_eq ((integerBox_finite n r).encard_eq_coe_toFinset_card)
  obtain ⟨c,hm,hc⟩ := kst_borelColoring_of_degreeBound
    (A.radiusGraph r) (A.radiusGraph_borel r) d hdeg
  refine ⟨A.netStage r c (d+1), A.netStage_measurable r c (measurable_to_countable' hm) _, ?_,
    A.netStage_separated r c hc _⟩
  exact Set.eq_univ_of_forall (A.netStage_cover r c)

private def centerBucket (r : ℕ) (a : integerBox (n := n) (3*r)) (i : Fin n) : Fin 7 := by
  let p : ℤ := a.val i+3*(r : ℤ)
  have ha := a.property i
  have hp : p.toNat < 7*(r+1) := by dsimp [p]; omega
  exact ⟨p.toNat / (r+1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos r)).mpr hp⟩

omit [StandardBorelSpace X] in
private theorem centerBucket_within {r : ℕ}
    {a b : integerBox (n := n) (3*r)} (he : centerBucket r a = centerBucket r b)
    (x : X) : A.Within r (A.act a.val x) (A.act b.val x) := by
  refine ⟨b.val-a.val, ?_, ?_⟩
  · intro i
    have ha := a.property i
    have hb := b.property i
    let p : ℤ := a.val i + 3*(r : ℤ)
    let q : ℤ := b.val i + 3*(r : ℤ)
    have hp : 0 ≤ p := by dsimp [p]; omega
    have hq : 0 ≤ q := by dsimp [q]; omega
    have h := congrArg Fin.val (congrFun he i)
    change p.toNat / (r+1) = q.toNat / (r+1) at h
    have h₁ := Nat.mod_add_div p.toNat (r+1)
    have h₂ := Nat.mod_add_div q.toNat (r+1)
    rw [h] at h₁
    have hmod : p.toNat + q.toNat % (r+1) = q.toNat + p.toNat % (r+1) := by
      calc
        p.toNat + q.toNat % (r+1) =
            p.toNat % (r+1) + (r+1)*(q.toNat/(r+1)) + q.toNat % (r+1) :=
          congrArg (fun v => v + q.toNat % (r+1)) h₁.symm
        _ = (q.toNat % (r+1) + (r+1)*(q.toNat/(r+1))) + p.toNat % (r+1) := by ac_rfl
        _ = _ := congrArg (fun v => v + p.toNat % (r+1)) h₂
    have h₃ := Nat.mod_lt p.toNat (Nat.succ_pos r)
    have h₄ := Nat.mod_lt q.toNat (Nat.succ_pos r)
    change p.toNat % (r+1) < r+1 at h₃
    change q.toNat % (r+1) < r+1 at h₄
    have h₅ : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp
    have h₆ : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
    have hbnd : p.toNat ≤ q.toNat + r ∧ q.toNat ≤ p.toNat + r := by omega
    have hpq : p ≤ q + (r : ℤ) := by
      rw [← h₅, ← h₆]
      exact_mod_cast hbnd.1
    have hqp : q ≤ p + (r : ℤ) := by
      rw [← h₅, ← h₆]
      exact_mod_cast hbnd.2
    change (b.val i-a.val i).natAbs ≤ r
    dsimp [p,q] at hpq hqp
    omega
  · rw [← A.add_act, sub_add_cancel]

private theorem center_degree_bound {r : ℕ} {S : Set X}
    (hsep : ∀ x ∈ S, ∀ y ∈ S, A.Within r x y → x = y) (x : S) :
    ({y | ((A.radiusGraph (3*r)).induce S).Adj x y} : Set S).encard ≤ 7^n := by
  let N := {y : S | ((A.radiusGraph (3*r)).induce S).Adj x y}
  have hwithin (y : N) : A.Within (3*r) x.val y.val.val :=
    ((A.radiusGraph_adj (3*r)).mp y.property).2
  choose a ha he using hwithin
  let color (y : N) : Fin n → Fin 7 := centerBucket r ⟨a y,ha y⟩
  have hi : Injective color := by
    intro y z h
    have hh := A.centerBucket_within h x.val
    rw [he y, he z] at hh
    exact Subtype.ext (Subtype.ext (hsep _ y.val.property _ z.val.property hh))
  have h := ENat.card_le_card_of_injective hi
  have hc : ENat.card (Fin n → Fin 7) = (7^n : ℕ∞) := by
    rw [ENat.card_eq_coe_fintype_card (α := Fin n → Fin 7)]
    simp
  exact h.trans_eq hc

private theorem induced_radius_borel (r : ℕ) (S : Set X) :
    ((A.radiusGraph r).induce S).IsBorel := by
  let p (z : S × S) : X × X := (z.1.val,z.2.val)
  have hp : Measurable p := (measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd)
  exact hp (A.radiusGraph_borel r)

noncomputable def gridScaleCover (r : ℕ) : A.ScaleCover r (7^n+1) := by
  have ex := A.exists_separated_net r
  let S := ex.choose
  obtain ⟨hSm,hSc,hSep⟩ := ex.choose_spec
  change MeasurableSet S at hSm
  change A.vicinity r S = univ at hSc
  change ∀ x ∈ S, ∀ y ∈ S, A.Within r x y → x = y at hSep
  letI : StandardBorelSpace S := hSm.standardBorel
  let D := (A.radiusGraph (3*r)).induce S
  have hex := kst_borelColoring_of_degreeBound D (A.induced_radius_borel _ _) (7^n)
    (A.center_degree_bound hSep)
  let c := hex.choose
  obtain ⟨hcm,hcp⟩ := hex.choose_spec
  change ∀ a, MeasurableSet (c ⁻¹' {a}) at hcm
  change ∀ x y, D.Arc x y → c x ≠ c y at hcp
  let M (j : Fin (7^n+1)) : Set X := Subtype.val '' (c ⁻¹' {j})
  let U (j : Fin (7^n+1)) := A.vicinity r (M j)
  refine ⟨U, 2*r, ?_, ?_, ?_⟩
  · intro j
    exact A.vicinity_measurable r
      ((MeasurableEmbedding.subtype_coe hSm).measurableSet_image.mpr (hcm j))
  · intro x
    have hx : x ∈ A.vicinity r S := hSc.symm ▸ Set.mem_univ x
    obtain ⟨y,hy,hxy⟩ := hx
    exact ⟨c ⟨y,hy⟩, y, ⟨⟨y,hy⟩,rfl,rfl⟩,hxy⟩
  · intro j x hx y hy
    obtain ⟨z,⟨w,hw,rfl⟩,hzw⟩ := hx
    have H : A.Within r w.val y := by
      induction hy with
      | refl => exact hzw
      | tail _ h ih =>
        obtain ⟨v,⟨u,hu,rfl⟩,hv⟩ := h.2.1
        have huw : u = w := by
          by_contra hne
          have hs : A.Within (3*r) u.val w.val := A.within_mono (by omega)
            (A.within_add (A.within_add hv (A.within_symm h.2.2)) (A.within_symm ih))
          exact hcp u w ⟨fun he => hne (Subtype.ext he),hs⟩ (hu.trans hw.symm)
        subst u
        exact hv
    exact A.within_mono (by omega) (A.within_add (A.within_symm hzw) H)

theorem grid_asymptotic_separation (r : ℕ) :
    ∃ S : Set X, MeasurableSet S ∧
      (∀ x ∈ S, (A.Component r S x).Finite) ∧
      ∀ x ∈ Sᶜ, (A.Component r Sᶜ x).Finite :=
  A.two_borel_parts_of_scaleCovers A.gridScaleCover r

end BorelGraphMission.FreeBorelIntegerAction
