import Papers.WP.Proof.Coefficients.V5StableParentProfile.Scalars
import Papers.WP.Proof.Coefficients.V5StableParentProfile.GammaRatio
import Papers.WP.Proof.Coefficients.V5StableGenusGamma.ActualValue

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.StableParentProfile
open Set WP.TightSeparating WP.V5.Stage1.StableGenusGamma WP.V5.Stage1.StableEnvelope
open scoped BigOperators

/-- Exact source factors after dividing by the actual once-marked parent.
Both genus and complexity differences are signed integers. -/
def endpointFactor (g w N : ℕ) (p : Fin w → ℕ) (x : ℝ) : ℝ :=
  (4 : ℝ)^((g : ℤ)-(N : ℤ)) *
    (Z (inverseY x))^((complexity g 1 : ℤ)-(totalComplexity w N p : ℤ)) *
      Real.rpow (r (inverseY x)) ((((∑ i, p i : ℕ) : ℝ)-1)/2)

lemma endpointFactor_pos (g w N : ℕ) (p : Fin w → ℕ) (x : ℝ)
    (hx : x ∈ Ico (0 : ℝ) xCritical) : 0 < endpointFactor g w N p x := by
  unfold endpointFactor
  exact mul_pos (mul_pos (zpow_pos (by norm_num) _)
    (zpow_pos (Analysis.marked_Z_pos _ (inverseY_branch x hx).1) _))
      (Real.rpow_pos_of_pos (r_pos _ (inverseY_branch x hx).1) _)

lemma common_parent_component_ratio (g w N : ℕ) (p : Fin w → ℕ)
    (hg : 1 ≤ g) (x : ℝ) (hx : x ∈ Ico (0 : ℝ) xCritical) :
    ((4 : ℝ)⁻¹^N * (Z (inverseY x))⁻¹^(totalComplexity w N p) *
        Real.rpow (r (inverseY x)) (((∑ i, p i : ℕ) : ℝ)/2)) /
          componentScale g 1 (inverseY x) =
      endpointFactor g w N p x / gammaWeight (complexity g 1) := by
  have hY := (inverseY_branch x hx).1
  have hΓ := gammaWeight_pos (complexity g 1) (by unfold complexity;omega)
  have he : ((∑ i, p i : ℕ) : ℝ)/2 - (1 : ℝ)/2 = (((∑ i, p i : ℕ) : ℝ)-1)/2 := by ring
  have h := physical_factor_ratio 4 (Z (inverseY x)) (r (inverseY x)) (gammaWeight (complexity g 1))
    (by norm_num) (Analysis.marked_Z_pos _ hY) (r_pos _ hY) hΓ.ne'
      g N (complexity g 1) (totalComplexity w N p) (((∑ i, p i : ℕ) : ℝ)/2) (1/2)
  unfold componentScale endpointFactor
  simpa only [Nat.cast_one,he] using h

/-- An actual Phi genus-sum/parent bound with every source physical endpoint
factor explicit. No density interval, cap law, or target bound is a premise. -/
theorem actual_parent_gamma_profile (P : PsiTheory) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ (g w N : ℕ) (p : Fin w → ℕ),
      1 ≤ g → (∀ i, 1 ≤ p i) → ∀ x ∈ Ico (0 : ℝ) xCritical,
      stableGenusValue P w N p x / markedF P g 1 x ≤
        A * C^w * endpointFactor g w N p x *
          (genusGammaSum w N p / gammaWeight (complexity g 1)) := by
  obtain ⟨C,hC,hupper⟩ := actual_stable_genus_envelope P
  obtain ⟨c,hc,hlower⟩ := parent_component_lower P
  refine ⟨c⁻¹,C,inv_pos.mpr hc,hC,?_⟩
  intro g w N p hg hp x hx
  have hY := (inverseY_branch x hx).1
  have hs : Stable g 1 := by unfold Stable;omega
  have hCS := componentScale_pos g 1 hs (inverseY x) hY
  have hden := hlower g hs (inverseY x) hY
  rw [(inverseY_branch x hx).2] at hden
  let Q := (4 : ℝ)⁻¹^N * (Z (inverseY x))⁻¹^(totalComplexity w N p) *
    Real.rpow (r (inverseY x)) (((∑ i, p i : ℕ) : ℝ)/2)
  have hU := hupper w N p hp x hx
  have hU' : stableGenusValue P w N p x ≤ C^w * Q * genusGammaSum w N p := by
    simpa only [Q,mul_assoc] using hU.2
  calc
    _ ≤ stableGenusValue P w N p x / (c * componentScale g 1 (inverseY x)) :=
      div_le_div_of_nonneg_left hU.1 (mul_pos hc hCS) hden
    _ ≤ (C^w * Q * genusGammaSum w N p) / (c * componentScale g 1 (inverseY x)) :=
      div_le_div_of_nonneg_right hU' (mul_pos hc hCS).le
    _ = c⁻¹ * C^w * (Q / componentScale g 1 (inverseY x)) * genusGammaSum w N p := by
      field_simp
    _ = _ := by
      dsimp only [Q]
      rw [common_parent_component_ratio g w N p hg x hx]
      ring

end WP.V5.Stage1.StableParentProfile
