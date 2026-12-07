import BorelGraphMission.ColorWitnesses

/-! Borel recoloring of digraphs with bounded outgoing degree. -/

namespace BorelGraphMission

open WordRecoloring Set

universe u v

private theorem round_stable {X : Type u} {A : Type v} {k N : ℕ}
    (D : Digraph X) (c : X → Fin k) (W : Fin k → Word A N) (hN : 0 < N) (x : X) :
    ∃ p : Fin N, ∃ T : ℕ, ∀ t ≥ T, round D c W hN t x = p := by
  classical
  let visited := (Finset.univ : Finset (Fin N)).filter (fun p => ∃ t, round D c W hN t x = p)
  have hm (t : ℕ) : round D c W hN t x ∈ visited := by simp [visited]
  have hne : visited.Nonempty := ⟨_,hm 0⟩
  let p := visited.max' hne
  have hp : p ∈ visited := Finset.max'_mem _ _
  obtain ⟨T,hT⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨p,T,fun t ht => le_antisymm (visited.le_max' _ (hm t)) ?_⟩
  rw [← hT]
  exact round_monotone D c W hN x ht

/-- Borel coloring manuscript, Lemma 2.1. The initial `k` colors index the candidate words.
The proof starts at the first position of each word, so the common length is positive. -/
theorem outgoingWordRecoloring {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (D : Digraph X) (hBorel : D.IsBorel) (n k N : ℕ) (hN : 0 < N)
    (hOutdegree : D.OutdegreeLE n) (hColor : D.HasColoring k)
    (A : Type v) [Fintype A] (W : Fin k → Word A N)
    (hMatch : ∀ i j : Fin k, i ≠ j → ∀ r : ℕ,
      WeakTargetMatch (W i) (W j) r → n * r < N) : D.HasColoringWith A := by
  classical
  obtain ⟨c,hcm,hcp⟩ := hColor
  let final : X → Fin N := fun x => Classical.choose (round_stable D c W hN x)
  have hStable (x : X) : ∃ T : ℕ, ∀ t ≥ T, round D c W hN t x = final x :=
    Classical.choose_spec (round_stable D c W hN x)
  let C := display c W final
  have hDisplay (x : X) : ∃ T : ℕ, ∀ t ≥ T, display c W (round D c W hN t) x = C x := by
    obtain ⟨T,hT⟩ := hStable x
    exact ⟨T,fun t ht => by simp only [C,display,hT t ht]⟩
  refine ⟨C,?_,?_⟩
  · intro a
    have hf : C ⁻¹' {a} = ⋃ T : ℕ, ⋂ t : {t : ℕ // T ≤ t},
        display c W (round D c W hN t.val) ⁻¹' {a} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_iInter]
      obtain ⟨T,hT⟩ := hDisplay x
      constructor
      · intro hx
        exact ⟨T,fun t => (hT t.val t.property).trans hx⟩
      · rintro ⟨S,hS⟩
        let t := max T S
        exact (hT t (le_max_left _ _)).symm.trans (hS ⟨t,le_max_right _ _⟩)
    rw [hf]
    exact MeasurableSet.iUnion fun T => MeasurableSet.iInter fun t =>
      display_fibers c W hcm (measurable_round D c W hBorel hOutdegree hcm hN t.val) a
  · intro x y hArc hEqual
    obtain ⟨S,hS⟩ := hStable x
    obtain ⟨T,hT⟩ := hStable y
    let t := max S T
    have hx := hS t (le_max_left _ _)
    have hy := hT t (le_max_right _ _)
    have h : clash D c W (round D c W hN t) x := by
      refine ⟨y,hArc,?_⟩
      simpa only [display,hx,hy,C] using hEqual
    have hlt := (round D c W hN t x).isLt
    by_cases hLast : (round D c W hN t x).val + 1 = N
    · exact no_clash_at_last D c W hN hOutdegree hcp hMatch x t hLast h
    · have ha := round_of_clash D c W hN t x h (by omega)
      have hx' := hS (t+1) (by have := le_max_left S T; omega)
      rw [hx,hx'] at ha
      omega

end BorelGraphMission
