import BorelGraphMission.EdgePhaseInterpolation

/-! Measurability and orbit locality of the phase interpolation formula. -/

namespace BorelGraphMission.FreeBorelIntegerAction

open Function Set
open scoped Classical

universe u v

variable {X : Type u} [MeasurableSpace X] {n : ℕ} (A : FreeBorelIntegerAction n X)

section Measurability

variable {P : Type v} [MeasurableSpace P]

private theorem step_measurable (i : Fin n) (s : Bool) : Measurable (A.step i s) :=
  A.measurable_act _

private theorem phaseMate_measurable_param {p : P → X → Fin n → Bool}
    (hp : Measurable (fun z : P × X => p z.1 z.2)) (i : Fin n) (b : Bool) :
    Measurable (fun z : P × X => A.phaseMate (p z.1) i b z.2) := by
  have hbit := (measurable_pi_apply i).comp hp
  let Q : Set (P × X) := {z | p z.1 z.2 i = b}
  have hQ := hbit (measurableSet_singleton b)
  have he : (fun z : P × X => A.phaseMate (p z.1) i b z.2) =
      (fun z : P × X => if z ∈ Q then A.step i true z.2 else A.step i false z.2) := by
    funext z
    by_cases hb : p z.1 z.2 i = b
    · have hmem : z ∈ Q := hb
      simp [phaseMate, hb, hmem]
    · have hmem : z ∉ Q := hb
      have hbeq : (p z.1 z.2 i == b) = false := by simpa using hb
      simp [phaseMate, hbeq, hmem]
  rw [he]
  exact ((A.step_measurable i true).comp measurable_snd).ite hQ
    ((A.step_measurable i false).comp measurable_snd)

private theorem pairedBlocks_measurable_param {p : P → X → Fin n → Bool}
    (hp : Measurable (fun z : P × X => p z.1 z.2)) (i j : Fin n)
    {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet {z : P × X | z.2 ∈ A.pairedBlocks (p z.1) i j S} := by
  have hi := A.phaseMate_measurable_param hp i true
  have hj := A.phaseMate_measurable_param hp j false
  have hij := hi.comp (measurable_fst.prodMk hj)
  exact (measurable_snd hS).union ((hi hS).union ((hj hS).union (hij hS)))

private theorem shellToggle_measurable_param {p q : P → X → Fin n → Bool}
    (hp : Measurable (fun z : P × X => p z.1 z.2))
    (hq : Measurable (fun z : P × X => q z.1 z.2)) (i j : Fin n)
    {S : Set X} (hS : MeasurableSet S) :
    Measurable (fun z : P × X => A.shellToggle (p z.1) (q z.1) i j S z.2) := by
  have hB := A.pairedBlocks_measurable_param hp i j (A.vicinity_measurable 1 hS)
  have hxor : Measurable (fun z : P × X => p z.1 z.2 i ^^ q z.1 z.2 i) :=
    (measurable_of_countable (fun b : Bool × Bool => b.1 ^^ b.2)).comp
      (((measurable_pi_apply i).comp hp).prodMk ((measurable_pi_apply i).comp hq))
  exact measurable_const.ite hB hxor

private theorem switchedColor_measurable_param {p : P → X → Fin n → Bool}
    (hp : Measurable (fun z : P × X => p z.1 z.2)) (i j : Fin n)
    {τ : P → X → Bool} (hτ : Measurable (fun z : P × X => τ z.1 z.2)) :
    Measurable (fun z : P × X => A.switchedColor (p z.1) i j (τ z.1) z.2) := by
  let pack (z : P × X) :=
    (p z.1 z.2, τ z.1 z.2, τ z.1 (A.phaseMate (p z.1) i false z.2))
  have hpack : Measurable pack := hp.prodMk
    (hτ.prodMk (hτ.comp (measurable_fst.prodMk (A.phaseMate_measurable_param hp i false))))
  let F (u : (Fin n → Bool) × Bool × Bool) : Port n → Port n :=
    fun e =>
      (if u.2.1 != u.2.2 then Equiv.swap (i,u.2.1) (j,false) else Equiv.refl _)
        (phaseColor (toggledPhase (fun _ : Unit => u.1) i (fun _ => u.2.1)) () e)
  exact (measurable_of_countable F).comp hpack

private theorem switchShell_measurable_param {p q : P → X → Fin n → Bool}
    (hp : Measurable (fun z : P × X => p z.1 z.2))
    (hq : Measurable (fun z : P × X => q z.1 z.2)) (i j : Fin n)
    {S : Set X} (hS : MeasurableSet S) :
    Measurable (fun z : P × X => A.switchShell (p z.1) (q z.1) i j S z.2) :=
  A.switchedColor_measurable_param hp i j
    (τ := fun a => A.shellToggle (p a) (q a) i j S)
    (A.shellToggle_measurable_param hp hq i j hS)

theorem interpolate_measurable_param (hn : 2 ≤ n) {S : Set X} (hS : MeasurableSet S)
    {p q : P → X → Fin n → Bool}
    (hp : Measurable (fun z : P × X => p z.1 z.2))
    (hq : Measurable (fun z : P × X => q z.1 z.2)) (m : ℕ) :
    Measurable (fun z : P × X => A.interpolate hn S (p z.1) (q z.1) m z.2) := by
  induction m with
  | zero =>
    exact (measurable_of_countable (fun b : Fin n → Bool => phaseColor (fun _ : Unit => b) ())).comp hp
  | succ m ih =>
    by_cases hm : m < n
    · let i : Fin n := ⟨m,hm⟩
      let j := spareDirection hn i
      let T := A.vicinity (5*m+1) S
      let B := A.vicinity (5*m) S
      have he : (fun z : P × X => A.interpolate hn S (p z.1) (q z.1) (m+1) z.2) =
          (fun z : P × X => if z.2 ∈ B then A.interpolate hn S (p z.1) (q z.1) m z.2
            else A.switchShell (prefixPhase (p z.1) (q z.1) m) (q z.1) i j T z.2) := by
        funext z
        simp only [interpolate,dif_pos hm]
        rfl
      have hprefix : Measurable (fun z : P × X => prefixPhase (p z.1) (q z.1) m z.2) :=
        (measurable_of_countable (fun b : (Fin n → Bool) × (Fin n → Bool) =>
          prefixPhase (fun _ : Unit => b.1) (fun _ => b.2) m ())).comp (hp.prodMk hq)
      have hW : Measurable (fun z : P × X =>
          A.switchShell (prefixPhase (p z.1) (q z.1) m) (q z.1) i j T z.2) :=
        A.switchShell_measurable_param (p := fun a => prefixPhase (p a) (q a) m)
          hprefix hq i j (A.vicinity_measurable (5*m+1) hS)
      rw [he]
      exact ih.ite (measurable_snd (A.vicinity_measurable (5*m) hS)) hW
    · simpa only [interpolate,dif_neg hm] using ih

end Measurability

section Locality

variable {O : Set X} (hO : ∀ x ∈ O, ∀ i s, A.step i s x ∈ O)

include hO in
private theorem mate_mem_of_mem {p : X → Fin n → Bool} {x : X} (hx : x ∈ O)
    (i : Fin n) (b : Bool) : A.phaseMate p i b x ∈ O := hO x hx _ _

private theorem phaseMate_congr {p p' : X → Fin n → Bool}
    (hp : EqOn p p' O) {x : X} (hx : x ∈ O) (i : Fin n) (b : Bool) :
    A.phaseMate p i b x = A.phaseMate p' i b x := by
  rw [phaseMate, phaseMate, hp hx]

include hO in
private theorem pairedBlocks_congr {p p' : X → Fin n → Bool}
    (hp : EqOn p p' O) {x : X} (hx : x ∈ O) (i j : Fin n) (S : Set X) :
    x ∈ A.pairedBlocks p i j S ↔ x ∈ A.pairedBlocks p' i j S := by
  unfold pairedBlocks
  have hi := A.phaseMate_congr hp hx i true
  have hj := A.phaseMate_congr hp hx j false
  have hij := A.phaseMate_congr hp (A.mate_mem_of_mem (p := p) hO hx j false) i true
  simp only [mem_setOf_eq]
  rw [hij, hi, hj]

include hO in
private theorem shellToggle_congr {p p' q q' : X → Fin n → Bool}
    (hp : EqOn p p' O) (hq : EqOn q q' O) (i j : Fin n) (S : Set X) :
    EqOn (A.shellToggle p q i j S) (A.shellToggle p' q' i j S) O := by
  intro x hx
  unfold shellToggle
  rw [A.pairedBlocks_congr hO hp hx i j, hp hx, hq hx]

include hO in
private theorem switchedColor_congr {p p' : X → Fin n → Bool} (hp : EqOn p p' O)
    {τ τ' : X → Bool} (hτ : EqOn τ τ' O) (i j : Fin n) :
    EqOn (A.switchedColor p i j τ) (A.switchedColor p' i j τ') O := by
  intro x hx
  have hmate := A.phaseMate_congr hp hx i false
  have hτmate := (hτ (A.mate_mem_of_mem (p := p) hO hx i false)).trans (congrArg τ' hmate)
  funext e
  simp only [switchedColor, phaseColor, toggledPhase, portBit, flipAt, hτmate, hp hx, hτ hx]
  rfl

include hO in
theorem interpolate_congr (hn : 2 ≤ n) (S : Set X) {p p' q q' : X → Fin n → Bool}
    (hp : EqOn p p' O) (hq : EqOn q q' O) (m : ℕ) :
    EqOn (A.interpolate hn S p q m) (A.interpolate hn S p' q' m) O := by
  induction m with
  | zero =>
    intro x hx
    funext e
    exact congrArg (fun z : Fin n → Bool => phaseColor (fun _ : Unit => z) () e) (hp hx)
  | succ m ih =>
    intro x hx
    by_cases hm : m < n
    · by_cases hmem : x ∈ A.vicinity (5*m) S
      · simpa only [interpolate,dif_pos hm,if_pos hmem] using ih hx
      · have hprefix : EqOn (prefixPhase p q m) (prefixPhase p' q' m) O := by
          intro y hy
          funext k
          simp only [prefixPhase, hp hy, hq hy]
        simp only [interpolate,dif_pos hm,if_neg hmem, switchShell]
        apply A.switchedColor_congr hO hprefix
          (A.shellToggle_congr hO hprefix hq _ _ _) _ _ hx
    · simpa only [interpolate,dif_neg hm] using ih hx

end Locality

end BorelGraphMission.FreeBorelIntegerAction
