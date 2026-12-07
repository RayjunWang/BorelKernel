import BorelGraphMission.Core

/-! Ordered representatives give the measurable structure for unordered simple edges. -/

namespace BorelGraphMission

universe u

variable {X : Type u}

/-- Each unordered edge has two ordered representatives. -/
def OrderedEdge (D : Digraph X) := {e : X × X // D.Adj e.1 e.2}

instance [MeasurableSpace X] (D : Digraph X) : MeasurableSpace (OrderedEdge D) :=
  inferInstanceAs (MeasurableSpace {e : X × X // D.Adj e.1 e.2})

def orderedEdgeSwap (D : Digraph X) (e : OrderedEdge D) : OrderedEdge D :=
  ⟨(e.val.2, e.val.1), e.property.symm⟩

/-- A Borel coloring of the undirected edges with a palette of size at most `q`. -/
def HasBorelEdgeColoring [MeasurableSpace X] (D : Digraph X) (q : ℕ) : Prop :=
  ∃ c : OrderedEdge D → Fin q,
    Measurable c ∧
    (∀ e, c (orderedEdgeSwap D e) = c e) ∧
    ∀ (x y z : X) (hxy : D.Adj x y) (hxz : D.Adj x z),
      y ≠ z → c ⟨(x, y), hxy⟩ ≠ c ⟨(x, z), hxz⟩

/-- This bound applies to every fiber, including empty fibers. -/
def FiberBound (f : X → X) (k : ℕ) : Prop :=
  ∀ y : X, ({x | f x = y} : Set X).encard ≤ k

def HasExactFibers (f : X → X) (k : ℕ) : Prop :=
  ∀ y : X, ({x | f x = y} : Set X).encard = k

/-- Composition in index order of the specified nonnegative iterates. Pairwise
commutativity in the theorems ensures this equals the usual multi-iterate. -/
def iterateTuple {n : ℕ} (f : Fin n → X → X) (a : Fin n → ℕ) : X → X :=
  (List.finRange n).foldr (fun i tail => (f i)^[a i] ∘ tail) id

def forwardFree {n : ℕ} (f : Fin n → X → X) : Set X :=
  {x | Function.Injective (fun a => iterateTuple f a x)}

/-- The uniform finite edge-color bound concerns only the induced graph on the free part. -/
def UniformEdgeBound (n k q : ℕ) : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X]
    (f : Fin n → X → X), (∀ i, Measurable (f i)) →
    (∀ i j, Function.Commute (f i) (f j)) → (∀ i, FiberBound (f i) k) →
    HasBorelEdgeColoring ((mapDigraph f).induce (forwardFree f)) q

/-- A pointwise Borel action of the countable additive group `ℤⁿ`, free at every point. -/
structure FreeBorelIntegerAction (n : ℕ) (Y : Type u) [MeasurableSpace Y] where
  act : (Fin n → ℤ) → Y → Y
  zero_act : ∀ y, act 0 y = y
  add_act : ∀ a b y, act (a + b) y = act a (act b y)
  measurable_act : ∀ a, Measurable (act a)
  free : ∀ a y, act a y = y → a = 0

def integerBasisVector {n : ℕ} (i : Fin n) : Fin n → ℤ :=
  fun j => if j = i then 1 else 0

theorem iterateTuple_measurable [MeasurableSpace X] {n : ℕ}
    (f : Fin n → X → X) (hf : ∀ i, Measurable (f i)) (a : Fin n → ℕ) :
    Measurable (iterateTuple f a) := by
  unfold iterateTuple
  induction List.finRange n with
  | nil => exact measurable_id
  | cons i is ih => exact ((hf i).iterate (a i)).comp ih

theorem forwardFree_measurable [MeasurableSpace X] [StandardBorelSpace X] {n : ℕ}
    (f : Fin n → X → X) (hf : ∀ i, Measurable (f i)) :
    MeasurableSet (forwardFree f) := by
  classical
  let S (a b : Fin n → ℕ) : Set X := {x | iterateTuple f a x ≠ iterateTuple f b x ∨ a = b}
  have hS : forwardFree f = ⋂ a, ⋂ b, S a b := by
    ext x
    simp only [forwardFree, Set.mem_setOf_eq, Set.mem_iInter, S]
    constructor
    · intro h a b
      by_cases hab : iterateTuple f a x = iterateTuple f b x
      · exact Or.inr (h hab)
      · exact Or.inl hab
    · intro h a b hab
      exact (h a b).resolve_left (not_not_intro hab)
  rw [hS]
  apply MeasurableSet.iInter
  intro a
  apply MeasurableSet.iInter
  intro b
  by_cases hab : a = b
  · simp [S, hab]
  · have heq : S a b = ({x | iterateTuple f a x = iterateTuple f b x} : Set X)ᶜ := by
      ext x
      simp [S, hab]
    rw [heq]
    exact (measurableSet_eq_fun (iterateTuple_measurable f hf a)
      (iterateTuple_measurable f hf b)).compl

end BorelGraphMission
