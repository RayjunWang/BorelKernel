import BorelGraphMission.KernelShiftGames
import BorelGraphMission.KernelRegularDomain

/-! The sharpness theorem from the determinacy of the cyclic partition games. -/
set_option autoImplicit false

namespace BorelGraphMission.KernelShift

open Set Function

/-- Determinacy of the Borel payoffs of the cyclic partition games suffices for
the exact maximal-outdegree example. -/
theorem sharp_of_borel_round_determinacy (n : ℕ) (hn : 0 < n)
    (hdet : ∀ i : Fin n, ∀ P : Set (Config n), MeasurableSet P →
      FirstWins i P ∨ SecondWins i P) :
    ∃ (X : Type) (m : MeasurableSpace X),
      letI : MeasurableSpace X := m
      StandardBorelSpace X ∧
      ∃ D : Digraph X, D.IsBorel ∧ D.IsLocallyCountable ∧ D.OutdegreeLE n ∧
        (∀ x : X, Nat.card {y : X // D.Arc x y} = n) ∧ D.FinitelyColorable ∧
        ¬ D.HasBorelPartiteDominatingSet n := by
  let f (i : Fin n) : Config n → Config n := shift (generator i)
  have hf (i : Fin n) : Measurable (f i) := measurable_shift (generator i)
  have hcy (i : Fin n) (x : Config n) : f i (f i (f i x)) = x := by
    unfold f
    rw [← shift_mul, ← shift_mul, ← pow_two, ← pow_succ, generator_cube, shift_one]
  obtain ⟨U, Um, hclosed, hfix, hinj, hext⟩ := KernelSeeds.exists_regular_domain f hn hf hcy
  letI : StandardBorelSpace U := Um.standardBorel
  let g (i : Fin n) (x : U) : U := ⟨f i x.val, hclosed i x.val x.property⟩
  refine borelPartiteDominatingSetSharp_of_triangle_partition g
    (fun i => ((hf i).comp measurable_subtype_coe).subtype_mk)
    (fun i x h => hfix i x.val x.property (congrArg Subtype.val h))
    (fun i x => Subtype.ext (hcy i x.val))
    (fun x i j h => hinj x.val x.property (congrArg Subtype.val h)) ?_
  intro c hc
  obtain ⟨d, hdm, hd, hrestricted⟩ := hext c hc
  obtain ⟨i, hi⟩ := monochromatic_factor_of_determined d (fun i => hdet i _ (hdm i))
  let z : Factor → Fin 3 := fun a => (ZMod.finEquiv 3).symm a.toAdd
  have hz : Injective z := (ZMod.finEquiv 3).symm.injective.comp (fun _ _ h => h)
  obtain ⟨x, hwin, hzproj⟩ := hi z
  have hnotfix : f i x ≠ x := by
    intro he
    have h := congrFun he (letter i 1, i)
    change x ((letter i factorGen)⁻¹ * letter i 1, i) = x (letter i 1, i) at h
    rw [← map_inv, ← map_mul, mul_one, hzproj, hzproj] at h
    exact factorGen_ne (inv_eq_one.mp (hz h))
  have h0 : d x = i := by simpa only [map_one, shift_one] using hwin 1
  have h1 : d (f i x) = i := hwin factorGen
  have h2 : d (f i (f i x)) = i := by
    simpa only [f, generator, map_mul, shift_mul] using hwin (factorGen * factorGen)
  have hx := hrestricted x i hnotfix h0 h1 h2
  refine ⟨⟨x, hx⟩, i, ?_, ?_, ?_⟩
  · exact (hd ⟨x, hx⟩).symm.trans h0
  · exact (hd (g i ⟨x, hx⟩)).symm.trans h1
  · exact (hd (g i (g i ⟨x, hx⟩))).symm.trans h2

end BorelGraphMission.KernelShift
