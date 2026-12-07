import BorelGraphMission.BernoulliGeometry

/-! Extending compatible labelings on the rooted incidence tree. -/

namespace BorelGraphMission.BernoulliGeometry

def accepts (a : Option Bool) (b : Bool) : Prop := ∀ c, a = some c → b = c

def equation {n : ℕ} (e : Group n) (w : Group n → Bool) : Prop :=
  w e = true ↔ ∀ i : Fin n, w (FreeGroup.of i * e) = false

/-- Each allowed value of an incident variable extends to an equation tuple. -/
def admissible {n : ℕ} (q : Group n → Option Bool) : Prop :=
  ∀ e v, adjacent e v → ∀ b, accepts (q v) b →
    ∃ w : Group n → Bool, equation e w ∧ w v = b ∧
      ∀ u, adjacent e u → accepts (q u) (w u)

noncomputable def parentVariable {n : ℕ} (e : Group n) : Group n :=
  (equation_unique_parent e).exists.choose

theorem parentVariable_adjacent {n : ℕ} (e : Group n) : adjacent e (parentVariable e) :=
  (equation_unique_parent e).exists.choose_spec.1

theorem parentVariable_rank {n : ℕ} (e : Group n) :
    variableRank (parentVariable e) < equationRank e :=
  (equation_unique_parent e).exists.choose_spec.2

theorem parentVariable_eq {n : ℕ} {e v : Group n} (h : adjacent e v)
    (hl : variableRank v < equationRank e) : parentVariable e = v :=
  (equation_unique_parent e).unique ⟨parentVariable_adjacent e, parentVariable_rank e⟩ ⟨h, hl⟩

noncomputable def parentEquation {n : ℕ} (v : Group n) (h : v ≠ 1) : Group n :=
  (variable_unique_parent h).exists.choose

theorem parentEquation_adjacent {n : ℕ} (v : Group n) (h : v ≠ 1) :
    adjacent (parentEquation v h) v :=
  (variable_unique_parent h).exists.choose_spec.1

theorem parentEquation_rank {n : ℕ} (v : Group n) (h : v ≠ 1) :
    equationRank (parentEquation v h) < variableRank v :=
  (variable_unique_parent h).exists.choose_spec.2

theorem parentEquation_eq {n : ℕ} {e v : Group n}
    (h : v ≠ 1) (ha : adjacent e v) (hl : equationRank e < variableRank v) :
    parentEquation v h = e :=
  (variable_unique_parent h).unique ⟨parentEquation_adjacent v h, parentEquation_rank v h⟩ ⟨ha, hl⟩

theorem childVariable_parent {n : ℕ} {e v : Group n} (ha : adjacent e v)
    (hn : v ≠ parentVariable e) : ∃ h : v ≠ 1, parentEquation v h = e := by
  have hr : equationRank e < variableRank v := by
    by_contra! h
    have hr := lt_of_le_of_ne h (fun he => equationRank_ne_variableRank _ _ he.symm)
    exact hn (parentVariable_eq ha hr).symm
  have hroot : v ≠ 1 := by
    rintro rfl
    simp [variableRank] at hr
  exact ⟨hroot, parentEquation_eq hroot ha hr⟩

private theorem accepts_getD (a : Option Bool) : accepts a (a.getD false) := by
  rintro b rfl
  rfl

noncomputable def localTuple {n : ℕ} {q : Group n → Option Bool} (hq : admissible q)
    (e : Group n) (b : {b // accepts (q (parentVariable e)) b}) : Group n → Bool :=
  (hq e (parentVariable e) (parentVariable_adjacent e) b.val b.property).choose

theorem localTuple_spec {n : ℕ} {q : Group n → Option Bool} (hq : admissible q)
    (e : Group n) (b : {b // accepts (q (parentVariable e)) b}) :
    equation e (localTuple hq e b) ∧ localTuple hq e b (parentVariable e) = b.val ∧
      ∀ u, adjacent e u → accepts (q u) (localTuple hq e b u) :=
  (hq e (parentVariable e) (parentVariable_adjacent e) b.val b.property).choose_spec

noncomputable def solvePatch {n : ℕ} {q : Group n → Option Bool} (hq : admissible q)
    (v : Group n) : {b // accepts (q v) b} :=
  if h : v = 1 then ⟨(q v).getD false, accepts_getD _⟩ else
    let e := parentEquation v h
    let w := localTuple hq e (solvePatch hq (parentVariable e))
    ⟨w v, (localTuple_spec hq e _).2.2 v (parentEquation_adjacent v h)⟩
termination_by variableRank v
decreasing_by
  exact (parentVariable_rank _).trans (parentEquation_rank _ h)

theorem solvePatch_equation {n : ℕ} {q : Group n → Option Bool} (hq : admissible q)
    (e : Group n) : equation e (fun v => (solvePatch hq v).val) := by
  let w := localTuple hq e (solvePatch hq (parentVariable e))
  have hSpec := localTuple_spec hq e (solvePatch hq (parentVariable e))
  have hAgree (v : Group n) (hv : adjacent e v) : (solvePatch hq v).val = w v := by
    by_cases h : v = parentVariable e
    · subst v
      exact hSpec.2.1.symm
    · obtain ⟨hv₁, hParent⟩ := childVariable_parent hv h
      subst e
      rw [solvePatch]
      simp only [dif_neg hv₁, w]
  have ho := hAgree e (Or.inl rfl)
  have hi (i : Fin n) := hAgree (FreeGroup.of i * e) (Or.inr ⟨i, rfl⟩)
  simpa only [equation, ho, hi] using hSpec.1

/-- Number of equation steps from the root to a variable. -/
noncomputable def height {n : ℕ} (v : Group n) : ℕ :=
  if h : v = 1 then 0 else height (parentVariable (parentEquation v h)) + 1
termination_by variableRank v
decreasing_by exact (parentVariable_rank _).trans (parentEquation_rank _ h)

theorem height_child {n : ℕ} {e v : Group n} (h : adjacent e v) (hn : v ≠ parentVariable e) :
    height v = height (parentVariable e) + 1 := by
  obtain ⟨hv, he⟩ := childVariable_parent h hn
  rw [height]
  simp only [dif_neg hv, he]

theorem norm_le_adjacent {n : ℕ} {e v : Group n} (h : adjacent e v) :
    FreeGroup.norm e ≤ FreeGroup.norm v + 1 ∧ FreeGroup.norm v ≤ FreeGroup.norm e + 1 := by
  rcases h with hv | ⟨i, hi⟩
  · subst v
    omega
  · have hinv : e = (FreeGroup.of i)⁻¹ * v := by rw [hi, inv_mul_cancel_left]
    have ho := FreeGroup.norm_mul_le (FreeGroup.of i) e
    have hi' := FreeGroup.norm_mul_le (FreeGroup.of i)⁻¹ v
    rw [← hi, FreeGroup.norm_of] at ho
    rw [← hinv, FreeGroup.norm_inv_eq, FreeGroup.norm_of] at hi'
    omega

theorem norm_le_height {n : ℕ} (v : Group n) : FreeGroup.norm v ≤ 2 * height v := by
  by_cases h : v = 1
  · simp [h, FreeGroup.norm_one]
  let e := parentEquation v h
  let u := parentVariable e
  have hu := norm_le_height u
  have h₁ := (norm_le_adjacent (parentEquation_adjacent v h)).2
  have h₂ := (norm_le_adjacent (parentVariable_adjacent e)).1
  have hh : height v = height u + 1 := by
    rw [height]
    simp only [dif_neg h, u, e]
  change FreeGroup.norm v ≤ FreeGroup.norm e + 1 at h₁
  change FreeGroup.norm e ≤ FreeGroup.norm u + 1 at h₂
  omega
termination_by variableRank v
decreasing_by exact (parentVariable_rank _).trans (parentEquation_rank _ h)

end BorelGraphMission.BernoulliGeometry
