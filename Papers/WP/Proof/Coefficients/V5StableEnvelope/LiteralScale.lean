import Papers.WP.Proof.Coefficients.V5StableEnvelope.AllStable

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.StableEnvelope
open Set WP.TightSeparating

/-- rho and S are computed from the original physical parameter inverse. -/
def sourceRho (x : ℝ) : ℝ := r (inverseY x)
def sourceAction (x : ℝ) : ℝ :=
  a (inverseY x) * Real.rpow (sourceRho x) (3/2 : ℝ) * A (inverseY x)

lemma sourceAction_eq_Z (x : ℝ) : sourceAction x = Z (inverseY x) := by
  unfold sourceAction sourceRho Z
  simp only [Real.rpow_eq_pow]
  ring

/-- The literal displayed source envelope, retaining all endpoint factors. -/
def literalScale (g p : ℕ) (x : ℝ) : ℝ :=
  (4 : ℝ)⁻¹^g * (Real.Gamma (complexity g p : ℝ) / Real.sqrt (complexity g p : ℝ)) *
    (sourceAction x)⁻¹^(complexity g p) * Real.rpow (sourceRho x) ((p : ℝ)/2)

lemma literalScale_eq_component (g p : ℕ) (x : ℝ) :
    literalScale g p x = componentScale g p (inverseY x) := by
  rw [literalScale,sourceAction_eq_Z]
  unfold componentScale sourceRho gammaWeight
  simp only [Real.rpow_eq_pow]
  ring

lemma literalScale_pos (g p : ℕ) (hs : Stable g p) (x : ℝ)
    (hx : x ∈ Ico (0 : ℝ) xCritical) : 0 < literalScale g p x := by
  rw [literalScale_eq_component]
  exact componentScale_pos g p hs _ (inverseY_branch x hx).1

/-- The source equation itself, for every actual stable type, including p=0.
The same C works for every marking order and every subcritical x. -/
theorem literal_stable_envelope (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ g p : ℕ, Stable g p → ∀ x ∈ Ico (0 : ℝ) xCritical,
      markedF P g p x ≤ C * literalScale g p x := by
  obtain ⟨C,hC,hbound⟩ := all_stable_component_envelope P
  refine ⟨C,hC,?_⟩
  intro g p hs x hx
  have hb := hbound g p hs (inverseY x) (inverseY_branch x hx).1
  rwa [(inverseY_branch x hx).2,← literalScale_eq_component] at hb

/-- The literal p=1 parent lower bound on the identical entire x interval. -/
theorem literal_parent_lower (P : PsiTheory) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : ℕ, Stable g 1 → ∀ x ∈ Ico (0 : ℝ) xCritical,
      c * literalScale g 1 x ≤ markedF P g 1 x := by
  obtain ⟨c,hc,hbound⟩ := parent_component_lower P
  refine ⟨c,hc,?_⟩
  intro g hs x hx
  have hb := hbound g hs (inverseY x) (inverseY_branch x hx).1
  rwa [(inverseY_branch x hx).2,← literalScale_eq_component] at hb

end WP.V5.Stage1.StableEnvelope
