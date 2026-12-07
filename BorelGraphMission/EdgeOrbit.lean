import BorelGraphMission.EdgeChildRanks
import Mathlib.Dynamics.PeriodicPts.Defs

/-! The two ways to color forward orbits of a finitely-to-one map. -/

namespace BorelGraphMission

open Function Set
open scoped Classical

universe u

section LeastWitness

variable {X : Type u} [MeasurableSpace X]

theorem measurable_nat_find (P : ℕ → X → Prop) [∀ x, DecidablePred (fun j => P j x)]
    (hP : ∀ j, MeasurableSet {x | P j x})
    (he : ∀ x, ∃ j, P j x) : Measurable (fun x => Nat.find (he x)) := by
  apply measurable_to_countable'
  intro n
  have hf : {x | Nat.find (he x) = n} =
      {x | P n x} ∩ ⋂ j : ℕ, {x | j < n → ¬P j x} := by
    ext x
    change Nat.find (he x) = n ↔ _
    rw [Nat.find_eq_iff]
    simp
  change MeasurableSet {x | Nat.find (he x) = n}
  rw [hf]
  refine (hP n).inter (MeasurableSet.iInter fun j => ?_)
  by_cases hj : j < n
  · simpa only [hj, true_implies] using (hP j).compl
  · simp [hj]

end LeastWitness

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

def orbitHits (f : X → X) (S : Set X) : Set X := {x | ∃ j, f^[j] x ∈ S}

omit [StandardBorelSpace X] in
theorem orbitHits_measurable (f : X → X) (hf : Measurable f) {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet (orbitHits f S) := by
  change MeasurableSet {x | ∃ j, f^[j] x ∈ S}
  simpa only [Set.setOf_exists] using MeasurableSet.iUnion (fun j => hf.iterate j hS)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem orbitHits_map_iff (f : X → X) (S : Set X) (hS : MapsTo f S S) (x : X) :
    f x ∈ orbitHits f S ↔ x ∈ orbitHits f S := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j + 1, by simpa only [Function.iterate_succ_apply] using hj⟩
  · rintro ⟨j, hj⟩
    cases j with
    | zero => exact ⟨0, hS hj⟩
    | succ j => exact ⟨j, by simpa only [Function.iterate_succ_apply] using hj⟩

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem orbitHits_of_mem {f : X → X} {S : Set X} {x : X} (hx : x ∈ S) :
    x ∈ orbitHits f S := ⟨0, hx⟩

def stationaryRanks (f : X → X) (b : X → ℕ) : Set X :=
  {x | ∀ j : ℕ, b (f^[j + 1] x) = b (f^[j] x)}

def edgeOrbitCore (f : X → X) (b : X → ℕ) : Set X :=
  periodicPts f ∪ (stationaryRanks f b \ orbitHits f (periodicPts f))

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem periodicPts_map (f : X → X) : MapsTo f (periodicPts f) (periodicPts f) :=
  (Function.Commute.refl f).mapsTo_periodicPts

theorem periodicPts_measurable (f : X → X) (hf : Measurable f) :
    MeasurableSet (periodicPts f) := by
  rw [← iUnion_pnat_ptsOfPeriod]
  exact MeasurableSet.iUnion fun j => measurableSet_eq_fun (hf.iterate j) measurable_id

theorem edgeOrbitCore_measurable (f : X → X) (hf : Measurable f) (b : X → ℕ) (hb : Measurable b) :
    MeasurableSet (edgeOrbitCore f b) := by
  have hperiodic := periodicPts_measurable f hf
  have hstationary : MeasurableSet (stationaryRanks f b) := by
    change MeasurableSet {x | ∀ j : ℕ, b (f^[j + 1] x) = b (f^[j] x)}
    simpa only [Set.setOf_forall] using
      MeasurableSet.iInter (fun j => measurableSet_eq_fun (hb.comp (hf.iterate (j+1)))
        (hb.comp (hf.iterate j)))
  exact hperiodic.union (hstationary.diff (orbitHits_measurable f hf hperiodic))

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem edgeOrbitCore_map (f : X → X) (b : X → ℕ) : MapsTo f (edgeOrbitCore f b) (edgeOrbitCore f b) := by
  intro x hx
  rcases hx with h | ⟨hb, hnon⟩
  · exact .inl (periodicPts_map f h)
  · refine .inr ⟨?_, fun h => hnon ((orbitHits_map_iff f _ (periodicPts_map f) x).mp h)⟩
    intro j
    simpa only [Function.iterate_succ_apply] using hb (j+1)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem edgeOrbitCore_injOn (f : X → X) (b : X → ℕ)
    (hb : ∀ v : X, InjOn b {x | f x = v}) : InjOn f (edgeOrbitCore f b) := by
  intro x hx y hy hxy
  have hperiodic := periodicPts_map f
  rcases hx with ⟨p, hp, hxp⟩ | ⟨hxs, hxn⟩ <;> rcases hy with ⟨q, hq, hyq⟩ | ⟨hys, hyn⟩
  · exact hxp.eq_of_apply_eq hyq hp hq hxy
  · exact (hyn ⟨1, by simpa only [Function.iterate_one, ← hxy] using hperiodic ⟨p,hp,hxp⟩⟩).elim
  · exact (hxn ⟨1, by simpa only [Function.iterate_one, hxy] using hperiodic ⟨q,hq,hyq⟩⟩).elim
  · have hx0 : b (f x) = b x := hxs 0
    have hy0 : b (f y) = b y := hys 0
    exact hb (f x) rfl hxy.symm (hx0.symm.trans ((congrArg b hxy).trans hy0))

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem rankChange_of_noCoreHit (f : X → X) {k : ℕ} (b : X → Fin k) {x : X}
    (hx : x ∉ orbitHits f (edgeOrbitCore f (fun y => (b y).val))) :
    ∃ j : ℕ, b (f^[j] x) ≠ b (f^[j + 1] x) := by
  by_contra! h
  apply hx
  have hn : x ∉ orbitHits f (periodicPts f) := by
    rintro ⟨j, hj⟩
    exact hx ⟨j, .inl hj⟩
  exact orbitHits_of_mem (.inr ⟨fun j => congrArg Fin.val (h j).symm, hn⟩)

section Transition

variable {k : ℕ}

theorem succAbove_succAbove_constant {i j : Fin k} (hij : i ≠ j) (a b : Fin (k+1)) :
    (a.succAbove j).succAbove i = (b.succAbove j).succAbove i := by
  have casesFor (x : Fin (k+1)) : x.succAbove j = j.castSucc ∨ x.succAbove j = j.succ := by
    unfold Fin.succAbove
    split_ifs <;> simp
  rcases lt_or_gt_of_ne hij with hi | hj
  · have h (x : Fin (k+1)) : i.castSucc < x.succAbove j := by
      rcases casesFor x with h | h <;> rw [h]
      · exact Fin.castSucc_lt_castSucc_iff.mpr hi
      · exact Fin.castSucc_lt_iff_succ_le.mpr (Fin.succ_le_succ_iff.mpr hi.le)
    rw [Fin.succAbove_of_castSucc_lt _ _ (h a), Fin.succAbove_of_castSucc_lt _ _ (h b)]
  · have h (x : Fin (k+1)) : x.succAbove j ≤ i.castSucc := by
      rcases casesFor x with h | h <;> rw [h]
      · exact Fin.castSucc_le_castSucc_iff.mpr hj.le
      · change j.val + 1 ≤ i.val
        omega
    rw [Fin.succAbove_of_le_castSucc _ _ (h a), Fin.succAbove_of_le_castSucc _ _ (h b)]

def orbitTransitions (f : X → X) (b : X → Fin k) : ℕ → X → Fin (k+1) → Fin (k+1)
  | 0, _, a => a
  | m+1, x, a => (orbitTransitions f b m (f x) a).succAbove (b x)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem orbitTransitions_add (f : X → X) (b : X → Fin k)
    (m n : ℕ) (x : X) (a : Fin (k+1)) :
    orbitTransitions f b (m + n) x a =
      orbitTransitions f b m x (orbitTransitions f b n (f^[m] x) a) := by
  induction m generalizing x with
  | zero => simp [orbitTransitions]
  | succ m ih =>
    rw [Nat.succ_add, orbitTransitions, orbitTransitions, ih, Function.iterate_succ_apply]

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem orbitTransitions_constant (f : X → X) (b : X → Fin k) {x : X} {j : ℕ}
    (hj : b (f^[j] x) ≠ b (f^[j + 1] x)) (a z : Fin (k+1)) :
    orbitTransitions f b (j + 2) x a = orbitTransitions f b (j + 2) x z := by
  rw [orbitTransitions_add, orbitTransitions_add]
  apply congrArg (orbitTransitions f b j x)
  simpa only [orbitTransitions, Function.iterate_succ_apply'] using
    succAbove_succAbove_constant hj a z

omit [StandardBorelSpace X] in
theorem orbitTransitions_measurable (f : X → X) (hf : Measurable f)
    (b : X → Fin k) (hb : Measurable b) (m : ℕ) (a : Fin (k+1)) :
    Measurable (fun x => orbitTransitions f b m x a) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    exact (measurable_of_countable fun p : Fin (k+1) × Fin k => p.1.succAbove p.2).comp
      ((ih.comp hf).prodMk hb)

omit [MeasurableSpace X] [StandardBorelSpace X] in
noncomputable def firstChangeColor (f : X → X) (b : X → Fin k)
    (x : ((orbitHits f (edgeOrbitCore f (fun y => (b y).val)))ᶜ : Set X)) : Fin (k+1) :=
  orbitTransitions f b (Nat.find (rankChange_of_noCoreHit f b x.property) + 2) x.val 0

omit [StandardBorelSpace X] in
theorem firstChangeColor_measurable (f : X → X) (hf : Measurable f) (b : X → Fin k)
    (hb : Measurable b) : Measurable (firstChangeColor f b) := by
  let S : Set X := (orbitHits f (edgeOrbitCore f (fun y => (b y).val)))ᶜ
  have hm : Measurable (fun x : S => Nat.find (rankChange_of_noCoreHit f b x.property)) := by
    apply measurable_nat_find
    intro j
    exact (measurableSet_eq_fun
      ((hb.comp (hf.iterate j)).comp measurable_subtype_coe)
      ((hb.comp (hf.iterate (j+1))).comp measurable_subtype_coe)).compl
  have ht : Measurable (fun p : X × ℕ => orbitTransitions f b (p.2+2) p.1 0) :=
    measurable_from_prod_countable_left fun m => orbitTransitions_measurable f hf b hb (m+2) 0
  exact ht.comp (measurable_subtype_coe.prodMk hm)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem firstChangeColor_transition (f : X → X) (b : X → Fin k)
    (x : ((orbitHits f (edgeOrbitCore f (fun y => (b y).val)))ᶜ : Set X)) :
    firstChangeColor f b x =
      (firstChangeColor f b
        ⟨f x.val, fun h => x.property ((orbitHits_map_iff f _ (edgeOrbitCore_map f _) x.val).mp h)⟩
      ).succAbove (b x.val) := by
  let XOutside : Set X := (orbitHits f (edgeOrbitCore f (fun y => (b y).val)))ᶜ
  let y : XOutside :=
    ⟨f x.val, fun h => x.property ((orbitHits_map_iff f _ (edgeOrbitCore_map f _) x.val).mp h)⟩
  let m := Nat.find (rankChange_of_noCoreHit f b x.property)
  let n := Nat.find (rankChange_of_noCoreHit f b y.property)
  let t := max (m+2) (n+3)
  have hprefix {z : XOutside} (d : ℕ)
      (hd : Nat.find (rankChange_of_noCoreHit f b z.property) + 2 ≤ d) :
      orbitTransitions f b d z.val 0 = firstChangeColor f b z := by
    let j := Nat.find (rankChange_of_noCoreHit f b z.property)
    let r := d - (j+2)
    have he : d = j+2+r := by dsimp [r, j] at *; omega
    rw [he, orbitTransitions_add]
    exact orbitTransitions_constant f b (Nat.find_spec (rankChange_of_noCoreHit f b z.property)) _ _
  have ht : orbitTransitions f b t x.val 0 = firstChangeColor f b x :=
    hprefix t (le_max_left _ _)
  have hty : orbitTransitions f b (t-1) y.val 0 = firstChangeColor f b y :=
    hprefix (t-1) (by have hl : n+3 ≤ t := le_max_right _ _; change n+2 ≤ t-1; omega)
  have he : t = (t-1)+1 := by have hl : n+3 ≤ t := le_max_right _ _; omega
  change firstChangeColor f b x = (firstChangeColor f b y).succAbove (b x.val)
  rw [← ht, ← hty]
  nth_rw 1 [he]
  rfl

end Transition

end BorelGraphMission
