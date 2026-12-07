import BorelGraphMission.KernelSharpnessConstruction
import BorelGraphMission.KernelDeterminacyPool.Proof.BorelDeterminacy

/-! Applying Borel determinacy to the synchronized round games. -/

set_option autoImplicit false

namespace BorelGraphMission.KernelShift

open Set Descriptive Descriptive.Tree GaleStewartGame
open scoped Stream'.Discrete

private def flatten {M : Type} (p : Rounds M) : Stream' M :=
  fun k => if k % 2 = 0 then (p (k / 2)).1 else (p (k / 2)).2

private def roundify {M : Type} (a : Stream' M) : Rounds M :=
  fun k => (a.get (2 * k), a.get (2 * k + 1))

@[simp] private theorem flatten_even {M : Type} (p : Rounds M) (k : ℕ) :
    (flatten p).get (2 * k) = (p k).1 := by
  have h₁ : (2 * k) % 2 = 0 := by omega
  have h₂ : 2 * k / 2 = k := by omega
  simp [flatten, Stream'.get, h₁, h₂]

@[simp] private theorem flatten_odd {M : Type} (p : Rounds M) (k : ℕ) :
    (flatten p).get (2 * k + 1) = (p k).2 := by
  have h₂ : (2 * k + 1) / 2 = k := by omega
  simp [flatten, Stream'.get, h₂]

@[simp] private theorem roundify_flatten {M : Type} (p : Rounds M) :
    roundify (flatten p) = p := by
  funext k
  simp [roundify]

private def history {M : Type} {k : ℕ} (h : Fin k → M × M) : List M :=
  List.ofFn fun j : Fin (2 * k) =>
    let v := h ⟨j.val / 2, by have hj := j.isLt; omega⟩
    if j.val % 2 = 0 then v.1 else v.2

@[simp] private theorem history_length {M : Type} {k : ℕ} (h : Fin k → M × M) :
    (history h).length = 2 * k := List.length_ofFn

private theorem history_take_even {M : Type} (p : Rounds M) (k : ℕ) :
    history (fun j : Fin k => p j.val) = (flatten p).take (2 * k) := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp only [history, List.getElem_ofFn, Stream'.take_get]
    rfl

private theorem history_take_odd {M : Type} (p : Rounds M) (k : ℕ) :
    history (fun j : Fin k => p j.val) ++ [(p k).1] =
      (flatten p).take (2 * k + 1) := by
  rw [history_take_even, Stream'.take_succ', flatten_even]

private def readFirst {M : Type} (s : Strategy (⊤ : tree M) Player.zero) :
    FirstStrategy M :=
  fun _ h => (s ⟨history h, CompleteSublattice.mem_top⟩
    (by simp [IsPosition])).val

private def readSecond {M : Type} (s : Strategy (⊤ : tree M) Player.one) :
    SecondStrategy M :=
  fun _ h a => (s ⟨history h ++ [a], CompleteSublattice.mem_top⟩
    (by simp [IsPosition])).val

private theorem response_eq_of_history_eq {M : Type} {p : Player}
    (s : Strategy (⊤ : tree M) p) {x y : List M} (h : x = y)
    (hx : IsPosition x p) (hy : IsPosition y p) :
    (s ⟨x, CompleteSublattice.mem_top⟩ hx).val =
      (s ⟨y, CompleteSublattice.mem_top⟩ hy).val := by
  subst y
  rfl

private theorem body_of_responses {M : Type} {p : Player} (s : Strategy (⊤ : tree M) p)
    (a : Stream' M) (h : ∀ k : ℕ, ∀ hk : IsPosition (a.take k) p,
      a.get k = (s ⟨a.take k, CompleteSublattice.mem_top⟩ hk).val) :
    a ∈ body s.pre.subtree := by
  apply mem_body_of_take 0
  intro m _
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hsub := ih (Nat.zero_le m)
    rw [Stream'.take_succ']
    by_cases hp : IsPosition (a.take m) p
    · rw [s.pre.subtree_compatible_iff ⟨_, hsub⟩ hp]
      refine ⟨CompleteSublattice.mem_top, ?_⟩
      exact Set.mem_singleton_iff.mpr (Subtype.ext (h m hp))
    · have h' : IsPosition (a.take m) p.swap := by
        cases p <;> simp only [IsPosition, Stream'.length_take, Player.swap_zero,
          Player.swap_one, Player.zero_toNat, Player.one_toNat] at hp ⊢ <;> omega
      exact (s.pre.subtree_fair ⟨_, hsub⟩ h').mpr CompleteSublattice.mem_top

private theorem body_of_first {M : Type} (s : Strategy (⊤ : tree M) Player.zero)
    (a : Rounds M) (h : PlaysFirst (readFirst s) a) :
    flatten a ∈ body s.pre.subtree := by
  apply body_of_responses
  intro k hk
  have hk' : k % 2 = 0 := by simpa [IsPosition] using hk
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
  subst k
  rw [flatten_even, h m]
  exact response_eq_of_history_eq s (history_take_even a m) _ _

private theorem body_of_second {M : Type} (s : Strategy (⊤ : tree M) Player.one)
    (a : Rounds M) (h : PlaysSecond (readSecond s) a) :
    flatten a ∈ body s.pre.subtree := by
  apply body_of_responses
  intro k hk
  have hk' : k % 2 = 1 := by simpa [IsPosition] using hk
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  subst k
  rw [flatten_odd, h m]
  exact response_eq_of_history_eq s (history_take_odd a m) _ _

private theorem continuous_decode_stream {n : ℕ} (i : Fin n) :
    Continuous (fun a : Stream' (Config n) => decode i (roundify a)) := by
  have hcoord (c : Coord n) : @Continuous (Config n) (Fin 3) ⊥ _
      (fun x : Config n => x c) := by
    letI : TopologicalSpace (Config n) := ⊥
    letI : DiscreteTopology (Config n) := ⟨rfl⟩
    exact continuous_of_discreteTopology
  have hmove (k : ℕ) : @Continuous (Stream' (Config n)) (Config n) _ ⊥
      (fun a : Stream' (Config n) => a.get k) := by
    letI : TopologicalSpace (Config n) := ⊥
    exact continuous_apply k
  have hboth (k : ℕ) (c : Coord n) : Continuous (fun a : Stream' (Config n) => a.get k c) := by
    letI : TopologicalSpace (Config n) := ⊥
    exact (hcoord c).comp (hmove k)
  apply continuous_pi_iff.mpr
  intro c
  by_cases h : owner c = i
  · simpa only [decode, roundify, if_pos h] using
      hboth (2 * level c) c
  · simpa only [decode, roundify, if_neg h] using
      hboth (2 * level c + 1) c

/-- Borel determinacy in round format, with payoff on the decoded configuration. -/
theorem borel_round_determinacy {n : ℕ} (i : Fin n) (P : Set (Config n))
    (hP : MeasurableSet P) : FirstWins i P ∨ SecondWins i P := by
  let ofPlay (a : body (⊤ : tree (Config n))) : Config n := decode i (roundify a.val)
  let G : Game (Config n) := ⟨⊤, ofPlay ⁻¹' Pᶜ⟩
  have hB : @MeasurableSet (body G.tree) (borel (body G.tree)) G.payoff := by
    letI : MeasurableSpace (body (⊤ : tree (Config n))) := borel _
    letI : BorelSpace (body (⊤ : tree (Config n))) := ⟨rfl⟩
    have hM : Measurable ofPlay :=
      ((continuous_decode_stream i).comp continuous_subtype_val).measurable
    exact hM hP.compl
  obtain ⟨p, s, hwin⟩ := GaleStewartGame.borel_determinacy (G := G) hB top_isPruned
  cases p with
  | zero =>
    refine Or.inl ⟨readFirst s, fun a h => ?_⟩
    have hOutcome := hwin (body_of_first s a h)
    rcases hOutcome with ⟨b, hb, hba⟩
    change ofPlay b ∉ P at hb
    change b.val = flatten a at hba
    simpa only [ofPlay, hba, roundify_flatten] using hb
  | one =>
    refine Or.inr ⟨readSecond s, fun a h => ?_⟩
    have hOutcome := hwin (body_of_second s a h)
    rcases hOutcome with ⟨b, hb, hba⟩
    have hb' : ofPlay b ∈ P := by simpa [Player.payoff_one, G] using hb
    change b.val = flatten a at hba
    simpa only [ofPlay, hba, roundify_flatten] using hb'

end BorelGraphMission.KernelShift
