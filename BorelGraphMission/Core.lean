import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-! Shared definitions for Borel vertex colorings and directed kernels. -/

set_option autoImplicit false

namespace BorelGraphMission

universe u v

/-- A directed graph with no loops. Opposite arcs between two vertices are permitted. -/
structure Digraph (X : Type u) where
  Arc : X → X → Prop
  loopless : ∀ x : X, ¬ Arc x x

namespace Digraph

variable {X : Type u} (D : Digraph X)

/-- The adjacency relation of the underlying simple graph. -/
def Adj (x y : X) : Prop := D.Arc x y ∨ D.Arc y x

def IsBorel [MeasurableSpace X] : Prop :=
  MeasurableSet {z : X × X | D.Arc z.1 z.2}

def IsLocallyCountable : Prop :=
  ∀ x : X, {y : X | D.Adj x y}.Countable

/-- A cardinal bound on each outgoing section, including when a section might be infinite. -/
def OutdegreeLE (n : ℕ) : Prop :=
  ∀ x : X, {y : X | D.Arc x y}.encard ≤ (n : ℕ∞)

/-- A proper coloring whose color classes are measurable, with the palette taken discrete. -/
def HasColoringWith [MeasurableSpace X] (A : Type v) : Prop :=
  ∃ c : X → A, (∀ a : A, MeasurableSet (c ⁻¹' {a})) ∧
    ∀ x y : X, D.Arc x y → c x ≠ c y

def HasColoring [MeasurableSpace X] (k : ℕ) : Prop := D.HasColoringWith (Fin k)

def FinitelyColorable [MeasurableSpace X] : Prop := ∃ k : ℕ, D.HasColoring k

def induce (S : Set X) : Digraph S where
  Arc x y := D.Arc x.val y.val
  loopless x := D.loopless x.val

def IsIndependent (S : Set X) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ S → y ∈ S → ¬ D.Arc x y

/-- Vertices reached by a directed path of length at most the prescribed bound. -/
def ReachesWithin (x : X) (S : Set X) (n : ℕ) : Prop :=
  ∃ l : ℕ, l ≤ n ∧ ∃ w : Fin (l + 1) → X,
    Function.Injective w ∧ w 0 = x ∧ w (Fin.last l) ∈ S ∧
      ∀ i : Fin l, D.Arc (w i.castSucc) (w i.succ)

def Reaches (x : X) (S : Set X) : Prop := ∃ n : ℕ, D.ReachesWithin x S n

def IsKernel (S : Set X) : Prop :=
  D.IsIndependent S ∧ ∀ x : X, D.ReachesWithin x S 1

def IsQuasiKernel (S : Set X) : Prop :=
  D.IsIndependent S ∧ ∀ x : X, D.ReachesWithin x S 2

end Digraph

/-- Arcs are the nonfixed moves of the finitely many maps. -/
def mapDigraph {X : Type u} {n : ℕ} (f : Fin n → X → X) : Digraph X where
  Arc x y := x ≠ y ∧ ∃ i : Fin n, f i x = y
  loopless _ h := h.1 rfl

end BorelGraphMission
