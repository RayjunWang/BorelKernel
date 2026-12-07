import BorelGraphMission.EdgeCore
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-! The measurable direct limit of repeated applications of an injective map. -/

namespace BorelGraphMission

open Function Set

universe u

variable {Y : Type u} [MeasurableSpace Y]

def StageRepresentatives (d : Y → Y) : Set (Y × ℕ) :=
  {p | p.2 = 0 ∨ p.1 ∉ Set.range d}

theorem stageRepresentatives_measurable {d : Y → Y} (hd : MeasurableEmbedding d) :
    MeasurableSet (StageRepresentatives d) :=
  (measurable_snd (measurableSet_singleton 0)).union
    (measurable_fst hd.measurableSet_range.compl)

private noncomputable def backward {d : Y → Y} (hd : MeasurableEmbedding d)
    (y : Set.range d) : Y := hd.equivRange.symm y

private theorem backward_measurable {d : Y → Y} (hd : MeasurableEmbedding d) :
    Measurable (backward hd) := hd.equivRange.symm.measurable

private theorem backward_left {d : Y → Y} (hd : MeasurableEmbedding d)
    (y : Y) (h : d y ∈ Set.range d) :
    backward hd ⟨d y, h⟩ = y :=
  hd.equivRange_symm_apply_mk y

private theorem backward_right {d : Y → Y} (hd : MeasurableEmbedding d)
    (y : Set.range d) :
    d (backward hd y) = y.val :=
  by
    have h := hd.equivRange.apply_symm_apply y
    rw [hd.equivRange_apply] at h
    exact congrArg Subtype.val h

/-- Remove terminal applications of `d` while lowering the stage, stopping
at the least available stage. -/
noncomputable def leastStage {d : Y → Y} (hd : MeasurableEmbedding d) :
    ℕ → Y → StageRepresentatives d
  | 0, y => ⟨(y, 0), Or.inl rfl⟩
  | m + 1, y => by
    classical
    exact if h : y ∈ Set.range d then leastStage hd m (backward hd ⟨y,h⟩)
      else ⟨(y, m + 1), Or.inr h⟩

theorem leastStage_next {d : Y → Y} (hd : MeasurableEmbedding d) (m : ℕ) (y : Y) :
    leastStage hd (m + 1) (d y) = leastStage hd m y := by
  rw [leastStage, dif_pos ⟨y, rfl⟩, backward_left]

theorem leastStage_advance {d : Y → Y} (hd : MeasurableEmbedding d) (m t : ℕ) (y : Y) :
    leastStage hd (m + t) (d^[t] y) = leastStage hd m y := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Nat.add_succ, leastStage_next, ih]

theorem leastStage_retract {d : Y → Y} (hd : MeasurableEmbedding d)
    (z : StageRepresentatives d) :
    leastStage hd z.val.2 z.val.1 = z := by
  obtain ⟨⟨y,m⟩,hz⟩ := z
  cases m with
  | zero => rfl
  | succ m =>
    have h : y ∉ Set.range d := hz.resolve_left (Nat.succ_ne_zero m)
    exact (dif_neg h).trans (Subtype.ext rfl)

private theorem leastStage_height_le {d : Y → Y} (hd : MeasurableEmbedding d)
    (m : ℕ) (y : Y) : (leastStage hd m y).val.2 ≤ m := by
  induction m generalizing y with
  | zero => exact Nat.zero_le 0
  | succ m ih =>
    unfold leastStage
    split_ifs with h
    · exact (ih (backward hd ⟨y,h⟩)).trans (Nat.le_succ _)
    · exact Nat.le_refl _

private theorem leastStage_reconstruct {d : Y → Y} (hd : MeasurableEmbedding d)
    (m : ℕ) (y : Y) :
    d^[m - (leastStage hd m y).val.2] (leastStage hd m y).val.1 = y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    unfold leastStage
    split_ifs with hy
    · have hm := leastStage_height_le hd m (backward hd ⟨y,hy⟩)
      rw [Nat.succ_sub hm, Function.iterate_succ_apply', ih, backward_right hd ⟨y,hy⟩]
    · simp

theorem leastStage_injective {d : Y → Y} (hd : MeasurableEmbedding d) (m : ℕ) :
    Injective (leastStage hd m) := by
  intro x y h
  have hx := leastStage_reconstruct hd m x
  rw [h, leastStage_reconstruct] at hx
  exact hx.symm

/-- A measurable map can be applied to a stage representative by applying it
at the current stage, provided it commutes with the bonding map. -/
theorem leastStage_commute {d : Y → Y} (hd : MeasurableEmbedding d)
    (g : Y → Y) (hg : Function.Commute d g) (m s : ℕ) (x : Y) :
    leastStage hd ((leastStage hd m x).val.2 + s) (g (leastStage hd m x).val.1) =
      leastStage hd (m + s) (g x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    by_cases hx : x ∈ Set.range d
    · have he : leastStage hd (m + 1) x =
          leastStage hd m (backward hd ⟨x,hx⟩) := dif_pos hx
      rw [he, ih]
      have hxd : d (backward hd ⟨x,hx⟩) = x := backward_right hd ⟨x,hx⟩
      have hgx : g x = d (g (backward hd ⟨x,hx⟩)) := by
        rw [hg _, hxd]
      rw [hgx, show m + 1 + s = m + s + 1 by omega, leastStage_next]
    · have he : leastStage hd (m + 1) x =
          (⟨(x,m+1), Or.inr hx⟩ : StageRepresentatives d) := dif_neg hx
      rw [he]

theorem leastStage_measurable {d : Y → Y} (hd : MeasurableEmbedding d) (m : ℕ) :
    Measurable (leastStage hd m) := by
  classical
  induction m with
  | zero => exact (measurable_id.prodMk measurable_const).subtype_mk
  | succ m ih =>
    change Measurable (fun y => if h : y ∈ Set.range d then
      leastStage hd m (backward hd ⟨y,h⟩) else
        (⟨(y,m+1), Or.inr h⟩ : StageRepresentatives d))
    have hout : Measurable (fun y : ((Set.range d)ᶜ : Set Y) =>
        (⟨(y.val,m+1), Or.inr y.property⟩ : StageRepresentatives d)) :=
      (measurable_subtype_coe.prodMk measurable_const).subtype_mk
    exact (ih.comp (backward_measurable hd)).dite hout hd.measurableSet_range

theorem leastStage_uncurry_measurable {d : Y → Y} (hd : MeasurableEmbedding d) :
    Measurable (fun p : Y × ℕ => leastStage hd p.2 p.1) := by
  apply measurable_from_prod_countable_left
  exact leastStage_measurable hd

end BorelGraphMission
