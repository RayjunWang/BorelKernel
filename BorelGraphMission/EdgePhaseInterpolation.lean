import BorelGraphMission.EdgePhaseSwitch

/-! Interpolate between two standard grid colorings across a bounded neighborhood. -/

namespace BorelGraphMission.FreeBorelIntegerAction

open Function Set
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] {n : ℕ} (A : FreeBorelIntegerAction n X)

abbrev Port (n : ℕ) := Fin n × Bool

def ValidPortColoring (c : X → Port n → Port n) : Prop :=
  (∀ x, Injective (c x)) ∧
    ∀ x i s, c x (i,s) = c (A.step i s x) (i,!s)

theorem phaseColor_valid {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p) :
    A.ValidPortColoring (phaseColor p) :=
  ⟨phaseColor_injective p, fun x i s => congrArg (fun b => (i,b)) (A.portBit_step hp x i s).symm⟩

def pairedBlocks (p : X → Fin n → Bool) (i j : Fin n) (S : Set X) : Set X :=
  {x | x ∈ S ∨ A.phaseMate p i true x ∈ S ∨ A.phaseMate p j false x ∈ S ∨
    A.phaseMate p i true (A.phaseMate p j false x) ∈ S}

private theorem pairedBlocks_i {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    {i j : Fin n} (hij : i ≠ j) (S : Set X) (x : X) :
    A.phaseMate p i true x ∈ A.pairedBlocks p i j S ↔ x ∈ A.pairedBlocks p i j S := by
  let F := A.phaseMate p i true
  let G := A.phaseMate p j false
  have hf : F (F x) = x := A.phaseMate_involutive hp i true x
  have hfg : F (G x) = G (F x) := A.phaseMate_comm hp hij true false x
  have hf' : F (G (F x)) = G x := by rw [← hfg]; exact A.phaseMate_involutive hp i true (G x)
  change (F x ∈ S ∨ F (F x) ∈ S ∨ G (F x) ∈ S ∨ F (G (F x)) ∈ S) ↔
    (x ∈ S ∨ F x ∈ S ∨ G x ∈ S ∨ F (G x) ∈ S)
  rw [hf,hf',← hfg]
  tauto

private theorem pairedBlocks_j {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    {i j : Fin n} (S : Set X) (x : X) :
    A.phaseMate p j false x ∈ A.pairedBlocks p i j S ↔ x ∈ A.pairedBlocks p i j S := by
  let F := A.phaseMate p i true
  let G := A.phaseMate p j false
  have hg : G (G x) = x := A.phaseMate_involutive hp j false x
  change (G x ∈ S ∨ F (G x) ∈ S ∨ G (G x) ∈ S ∨ F (G (G x)) ∈ S) ↔
    (x ∈ S ∨ F x ∈ S ∨ G x ∈ S ∨ F (G x) ∈ S)
  rw [hg]
  tauto

theorem pairedBlocks_subset_vicinity (p : X → Fin n → Bool) (i j : Fin n) (S : Set X) :
    A.pairedBlocks p i j S ⊆ A.vicinity 2 S := by
  intro x hx
  rcases hx with h | h | h | h
  · exact A.subset_vicinity _ _ h
  · exact ⟨_,h,A.within_mono (by decide : 1 ≤ 2) (A.within_symm (A.step_within _ _ _))⟩
  · exact ⟨_,h,A.within_mono (by decide : 1 ≤ 2) (A.within_symm (A.step_within _ _ _))⟩
  · exact ⟨_,h,A.within_symm (A.within_add (A.step_within _ _ _) (A.step_within _ _ _))⟩

noncomputable def shellToggle (p q : X → Fin n → Bool) (i j : Fin n) (S : Set X) (x : X) : Bool :=
  if x ∈ A.pairedBlocks p i j (A.vicinity 1 S) then false else p x i ^^ q x i

private theorem phaseDelta_step {p q : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    (hq : A.IsAlternatingPhase q) (x : X) (i j : Fin n) (s : Bool) :
    (p (A.step j s x) i ^^ q (A.step j s x) i) = (p x i ^^ q x i) := by
  rw [hp x j s i, hq x j s i]
  by_cases he : i = j
  · simp only [he, if_true]
    cases hl : p x j <;> cases hr : q x j <;> rfl
  · simp [he]

noncomputable def switchShell (p q : X → Fin n → Bool) (i j : Fin n) (S : Set X)
    (x : X) : Port n → Port n := A.switchedColor p i j (A.shellToggle p q i j S) x

theorem switchShell_valid {p q : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    (hq : A.IsAlternatingPhase q) {i j : Fin n} (hij : i ≠ j) (S : Set X) :
    A.ValidPortColoring (A.switchShell p q i j S) := by
  refine ⟨A.switchedColor_injective p i j _,
    A.switchedColor_consistent hp hij ?_ ?_⟩
  · intro x
    unfold shellToggle
    rw [A.pairedBlocks_i hp hij, phaseMate, A.phaseDelta_step hp hq]
  · intro x
    unfold shellToggle
    rw [A.pairedBlocks_j hp, phaseMate, A.phaseDelta_step hp hq]

theorem switchShell_inner {p q : X → Fin n → Bool} (i j : Fin n) {S : Set X} {x : X}
    (hx : x ∈ S) : A.switchShell p q i j S x = phaseColor p x := by
  have ht : A.shellToggle p q i j S x = false :=
    if_pos (.inl (A.subset_vicinity 1 S hx))
  have ht' : A.shellToggle p q i j S (A.phaseMate p i false x) = false :=
    if_pos (.inl ⟨x,hx,A.step_within _ _ _⟩)
  unfold switchShell
  rw [A.switchedColor_eq_phase (ht'.trans ht.symm)]
  funext e
  rcases e with ⟨k,s⟩
  simp [phaseColor, toggledPhase_portBit, ht]

def phaseCoordinate (p q : X → Fin n → Bool) (i : Fin n) (x : X) (k : Fin n) : Bool :=
  if k = i then q x k else p x k

theorem switchShell_outer {p q : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    (hq : A.IsAlternatingPhase q) (i j : Fin n) {S : Set X} {x : X}
    (hx : x ∉ A.vicinity 4 S) :
    A.switchShell p q i j S x = phaseColor (phaseCoordinate p q i) x := by
  let B := A.pairedBlocks p i j (A.vicinity 1 S)
  have hB : B ⊆ A.vicinity 3 S :=
    (A.pairedBlocks_subset_vicinity p i j _).trans (A.vicinity_vicinity_subset 1 2 S)
  have hX : x ∉ B := fun h => hx (A.vicinity_mono (by decide : 3 ≤ 4) Subset.rfl (hB h))
  have hY : A.phaseMate p i false x ∉ B := by
    intro h
    obtain ⟨y,hy,hym⟩ := hB h
    exact hx ⟨y,hy,A.within_add hym (A.within_symm (A.step_within _ _ _))⟩
  have ht : A.shellToggle p q i j S x = (p x i ^^ q x i) := if_neg hX
  have ht' : A.shellToggle p q i j S (A.phaseMate p i false x) = (p x i ^^ q x i) := by
    rw [shellToggle, if_neg hY, phaseMate, A.phaseDelta_step hp hq]
  unfold switchShell
  rw [A.switchedColor_eq_phase (ht'.trans ht.symm)]
  have he : toggledPhase p i (A.shellToggle p q i j S) x = phaseCoordinate p q i x := by
    funext k
    by_cases hk : k = i
    · subst k
      simp only [toggledPhase,phaseCoordinate,ht]
      cases h₁ : p x i <;> cases h₂ : q x i <;> rfl
    · simp [toggledPhase,phaseCoordinate,hk]
  have hp' : ∀ (f g : X → Fin n → Bool), f x = g x → phaseColor f x = phaseColor g x := by
    intro f g h
    funext e
    unfold phaseColor portBit
    rw [h]
  exact hp' _ _ he

def prefixPhase (p q : X → Fin n → Bool) (m : ℕ) (x : X) (k : Fin n) : Bool :=
  if k.val < m then q x k else p x k

theorem prefixPhase_alternating {p q : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    (hq : A.IsAlternatingPhase q) (m : ℕ) :
    A.IsAlternatingPhase (prefixPhase p q m) := by
  intro x i s k
  unfold prefixPhase
  by_cases hk : k.val < m
  · simpa only [if_pos hk] using hq x i s k
  · simpa only [if_neg hk] using hp x i s k

omit [MeasurableSpace X] in
private theorem prefixPhase_step (p q : X → Fin n → Bool) (m : ℕ) (hm : m < n) :
    phaseCoordinate (prefixPhase p q m) q ⟨m,hm⟩ = prefixPhase p q (m+1) := by
  funext x k
  by_cases hk : k = (⟨m,hm⟩ : Fin n)
  · subst k
    simp [phaseCoordinate,prefixPhase]
  · have hne : k.val ≠ m := fun h => hk (Fin.ext h)
    have he : k.val < m ↔ k.val < m+1 := by omega
    simp [phaseCoordinate,prefixPhase,hk,he]

def spareDirection (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩

theorem spareDirection_ne (hn : 2 ≤ n) (i : Fin n) : i ≠ spareDirection hn i := by
  intro h
  have he := congrArg Fin.val h
  unfold spareDirection at he
  split_ifs at he with hzero
  · change i.val = 1 at he
    omega
  · exact hzero he

noncomputable def interpolate (hn : 2 ≤ n) (S : Set X) (p q : X → Fin n → Bool) :
    ℕ → X → Port n → Port n
  | 0 => phaseColor p
  | m+1 => fun x =>
    if hm : m < n then
      if x ∈ A.vicinity (5*m) S then interpolate hn S p q m x
      else
        A.switchShell (prefixPhase p q m) q ⟨m,hm⟩ (spareDirection hn ⟨m,hm⟩)
          (A.vicinity (5*m+1) S) x
    else interpolate hn S p q m x

theorem interpolate_properties (hn : 2 ≤ n) (S : Set X) {p q : X → Fin n → Bool}
    (hp : A.IsAlternatingPhase p) (hq : A.IsAlternatingPhase q) (m : ℕ) (hm : m ≤ n) :
    A.ValidPortColoring (A.interpolate hn S p q m) ∧
    (∀ x ∈ S, A.interpolate hn S p q m x = phaseColor p x) ∧
    (∀ x ∉ A.vicinity (5*m) S, A.interpolate hn S p q m x = phaseColor (prefixPhase p q m) x) := by
  induction m with
  | zero =>
    exact ⟨A.phaseColor_valid hp, fun _ _ => rfl, fun x _ => by
      have he : prefixPhase p q 0 = p := by funext z k; exact if_neg (Nat.not_lt_zero _)
      rw [he]
      rfl⟩
  | succ m ih =>
    have hmn : m < n := hm
    let i : Fin n := ⟨m,hm⟩
    let j := spareDirection hn i
    let C := A.interpolate hn S p q m
    let B := A.vicinity (5*m) S
    let T := A.vicinity (5*m+1) S
    let W := A.switchShell (prefixPhase p q m) q i j T
    let g (x : X) := if x ∈ B then C x else W x
    have hg : A.interpolate hn S p q (m+1) = g := by
      funext x
      simp only [interpolate,dif_pos hmn]
      rfl
    have hBT : B ⊆ T := A.vicinity_mono (by omega) Subset.rfl
    have hv : A.ValidPortColoring W :=
      A.switchShell_valid (A.prefixPhase_alternating hp hq m) hq (spareDirection_ne hn i) T
    have hC := ih (by omega)
    have hnear {x y : X} (hxy : A.Within 1 x y) (hx : x ∈ B) : y ∈ T := by
      obtain ⟨z,hz,hzx⟩ := hx
      exact ⟨z,hz,A.within_add hzx hxy⟩
    have hCompat {x : X} (hT : x ∈ T) (hB : x ∉ B) : W x = C x :=
      (A.switchShell_inner i j hT).trans (hC.2.2 x hB).symm
    rw [hg]
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro x
      by_cases hx : x ∈ B
      · simpa only [g,if_pos hx] using hC.1.1 x
      · simpa only [g,if_neg hx] using hv.1 x
    · intro x k s
      let y := A.step k s x
      have hxy : A.Within 1 x y := A.step_within _ _ _
      change g x (k,s) = g y (k,!s)
      by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
      · simpa only [g,if_pos hx,if_pos hy] using hC.1.2 x k s
      · have he := hCompat (hnear hxy hx) hy
        simp only [g,if_pos hx,if_neg hy,he]
        exact hC.1.2 x k s
      · have he := hCompat (hnear (A.within_symm hxy) hy) hx
        simp only [g,if_neg hx,if_pos hy,he]
        exact hC.1.2 x k s
      · simpa only [g,if_neg hx,if_neg hy] using hv.2 x k s
    · intro x hx
      exact (if_pos (A.subset_vicinity _ _ hx) : g x = C x).trans (hC.2.1 x hx)
    · intro x hx
      have hx' : x ∉ B := fun h =>
        hx (A.vicinity_mono (by omega) Subset.rfl h)
      have hx'' : x ∉ A.vicinity 4 T := fun h =>
        hx (A.vicinity_mono (by omega : 5*m+1+4 ≤ 5*(m+1)) Subset.rfl
          (A.vicinity_vicinity_subset (5*m+1) 4 S h))
      rw [show g x = W x from if_neg hx']
      unfold W
      rw [A.switchShell_outer (A.prefixPhase_alternating hp hq m) hq i j hx'',
        prefixPhase_step p q m (by omega)]

end BorelGraphMission.FreeBorelIntegerAction
