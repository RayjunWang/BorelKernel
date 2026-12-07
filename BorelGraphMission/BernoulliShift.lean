import BorelGraphMission.BernoulliModel

namespace BorelGraphMission

theorem binaryRightShift_mul {n : ℕ} (g h : FreeGroup (Fin n)) (x : BinaryShift n) :
    binaryRightShift g (binaryRightShift h x) = binaryRightShift (g * h) x := by
  funext a
  exact congrArg x (mul_assoc a g h)

theorem binaryRightShift_one {n : ℕ} (x : BinaryShift n) :
    binaryRightShift 1 x = x := by
  funext g
  simp [binaryRightShift]

theorem binaryRightShift_continuous {n : ℕ} (g : FreeGroup (Fin n)) :
    Continuous (binaryRightShift g) :=
  continuous_pi fun h => continuous_apply (h * g)

theorem binaryRightShift_mem_freePart {n : ℕ} (g : FreeGroup (Fin n))
    {x : BinaryShift n} (hx : x ∈ binaryFreePart n) :
    binaryRightShift g x ∈ binaryFreePart n := by
  intro h hne hfixed
  have hconj : g⁻¹ * h * g ≠ 1 := by
    intro heq
    apply hne
    have := congrArg (fun a => g * a * g⁻¹) heq
    simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one, one_mul] using this
  apply hx _ hconj
  have := congrArg (binaryRightShift g⁻¹) hfixed
  simpa only [binaryRightShift_mul, ← mul_assoc, inv_mul_cancel, binaryRightShift_one] using this

def freeShift {n : ℕ} (g : FreeGroup (Fin n)) (x : binaryFreePart n) :
    binaryFreePart n :=
  ⟨binaryRightShift g x, binaryRightShift_mem_freePart g x.property⟩

theorem freeShift_mul {n : ℕ} (g h : FreeGroup (Fin n)) (x : binaryFreePart n) :
    freeShift g (freeShift h x) = freeShift (g * h) x :=
  Subtype.ext (binaryRightShift_mul g h x)

theorem freeShift_one {n : ℕ} (x : binaryFreePart n) : freeShift 1 x = x :=
  Subtype.ext (binaryRightShift_one x.val)

def freeShiftHomeomorph {n : ℕ} (g : FreeGroup (Fin n)) :
    binaryFreePart n ≃ₜ binaryFreePart n where
  toFun := freeShift g
  invFun := freeShift g⁻¹
  left_inv x := by rw [freeShift_mul, inv_mul_cancel, freeShift_one]
  right_inv x := by rw [freeShift_mul, mul_inv_cancel, freeShift_one]
  continuous_toFun := ((binaryRightShift_continuous g).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((binaryRightShift_continuous g⁻¹).comp continuous_subtype_val).subtype_mk _

end BorelGraphMission
