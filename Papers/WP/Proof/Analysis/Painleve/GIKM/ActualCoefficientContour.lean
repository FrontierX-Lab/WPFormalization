import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourArcAsymptotic
import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourJumpTail

/-! The complete original coefficient-contour field on the same actual
family, with one fixed pole-free radius and C_rho preceding every g. -/
noncomputable section
namespace WP.Analysis.PainleveContourActual
open Complex Set Filter MeasureTheory PainleveGIKMActual
open WP.External.PainleveAnalytic
open WP.HigherOrder
open scoped Topology

def coefficientContourFactor : ℂ := 5 / (2 * (Real.pi : ℂ) * I)

/-- The fundamental wedge has angular width 2pi/5, giving exactly the
original 5/(2pi*i) normalization. -/
theorem actual_coefficient_identity (ρ : ℝ) (hρ : actualContourRadius ≤ ρ)
    (g : ℕ) (hg : 1 ≤ g) :
    (zeroInstantonCoefficient g : ℂ) + coefficientContourFactor *
      (∫ t : ℝ in Ici ρ, coefficientJumpIntegrand g t) =
        coefficientContourFactor * coefficientArc g ρ := by
  have hlim := (coefficientArc_tendsto g hg).add (actual_jump_integral_tendsto ρ hρ g)
  have he : (fun R : ℝ => coefficientArc g R +
      (∫ t : ℝ in ρ..R, coefficientJumpIntegrand g t)) =ᶠ[atTop]
      (fun _ => coefficientArc g ρ) := by
    filter_upwards [eventually_ge_atTop ρ] with R hR
    exact actual_finite_wedge_identity (actualContourRadius_analytic.trans hρ) hR g hg
  have hi := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' he.symm)
  have hc : coefficientContourFactor * (2 * (Real.pi : ℂ) * I / 5) = 1 := by
    unfold coefficientContourFactor
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne', I_ne_zero]
  have hm := congrArg (fun z : ℂ => coefficientContourFactor * z) hi
  rw [mul_add, ← mul_assoc, hc, one_mul] at hm
  exact hm

/-- A compact bound at each fixed inner circle is chosen once, before g.
This preserves the original C_rho quantifier rather than orderwise bounds. -/
theorem coefficient_inner_bound (ρ : ℝ) (hρ : actualContourRadius ≤ ρ) :
    ∃ Cρ : ℝ, 0 < Cρ ∧ ∀ g : ℕ, 1 ≤ g →
      ‖coefficientContourFactor * coefficientArc g ρ‖ ≤ Cρ * ρ ^ (5 * g) := by
  have hρA := actualContourRadius_analytic.trans hρ
  have hρpos : 0 < ρ := (by linarith [actualContourRadius_gt_one] : 0 < actualContourRadius)
    |>.trans_le hρ
  have hc : ContinuousOn (fun θ : ℝ => family 0 ((ray θ ρ) ^ 2)) (Icc contourAngle 0) := by
    intro θ hθ
    exact ((contourAnalyticRadius_spec.2.1 ρ θ hρA hθ).continuousAt.comp
      (f := fun θ : ℝ => (ray θ ρ) ^ 2) (by unfold ray; fun_prop)).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let B : ℝ := |M| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let D : ℝ := ‖coefficientContourFactor‖ * B * (2 * Real.pi / 5) / ρ
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D + 1, by positivity, ?_⟩
  intro g hg
  have hb : ‖coefficientArc g ρ‖ ≤ (ρ ^ (5 * g - 1) * B) * (2 * Real.pi / 5) := by
    rw [coefficientArc_eq_angular g hg, norm_mul, norm_I, one_mul]
    have hi : ‖∫ θ : ℝ in contourAngle..0,
        (ray θ ρ) ^ (5 * g - 1) * family 0 ((ray θ ρ) ^ 2)‖ ≤
        (ρ ^ (5 * g - 1) * B) * |0 - contourAngle| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro θ hθ
      have hθ' := uIoc_subset_uIcc hθ
      rw [uIcc_of_le (show contourAngle ≤ 0 by unfold contourAngle; linarith [Real.pi_pos])]
        at hθ'
      have hm : ‖family 0 ((ray θ ρ) ^ 2)‖ ≤ B := by
        have hh := hM θ hθ'
        dsimp [B]
        linarith [le_abs_self M]
      have hn : ‖ray θ ρ‖ = ρ := by
        simp only [ray, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos,
          Complex.norm_exp]
        simp
      rw [norm_mul, norm_pow, hn]
      exact mul_le_mul_of_nonneg_left hm (pow_nonneg hρpos.le _)
    apply hi.trans_eq
    rw [abs_of_nonneg (show 0 ≤ 0 - contourAngle by
      unfold contourAngle; linarith [Real.pi_pos])]
    unfold contourAngle
    ring
  have hp : ρ ^ (5 * g) = ρ ^ (5 * g - 1) * ρ := by
    rw [← pow_succ]
    congr 1
    omega
  calc
    _ = ‖coefficientContourFactor‖ * ‖coefficientArc g ρ‖ := norm_mul _ _
    _ ≤ ‖coefficientContourFactor‖ * ((ρ ^ (5 * g - 1) * B) * (2 * Real.pi / 5)) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = D * ρ ^ (5 * g) := by
      rw [hp]
      dsimp [D]
      field_simp [hρpos.ne']
    _ ≤ (D + 1) * ρ ^ (5 * g) := by gcongr; linarith

theorem actual_contour_radius_pos : 0 < actualContourRadius := by
  linarith [actualContourRadius_gt_one]

/-- Complete original coefficient_contour type for the actual family and
original coefficient table. No numerical Stokes value occurs in this proof. -/
theorem actual_coefficient_contour : ∀ ρ : ℝ, actualContourRadius ≤ ρ →
    ∃ Cρ : ℝ, 0 < Cρ ∧ ∀ g : ℕ, 1 ≤ g →
      IntegrableOn (fun t : ℝ => ((t ^ (5 * g - 2) : ℝ) : ℂ) *
        (family 1 ((t ^ 2 : ℝ) : ℂ) - family 0 ((t ^ 2 : ℝ) : ℂ))) (Ici ρ) ∧
      ‖(zeroInstantonCoefficient g : ℂ) + (5 / (2 * (Real.pi : ℂ) * I)) *
        (∫ t : ℝ in Ici ρ, ((t ^ (5 * g - 2) : ℝ) : ℂ) *
          (family 1 ((t ^ 2 : ℝ) : ℂ) - family 0 ((t ^ 2 : ℝ) : ℂ)))‖ ≤ Cρ * ρ ^ (5 * g) := by
  intro ρ hρ
  obtain ⟨Cρ, hC, hb⟩ := coefficient_inner_bound ρ hρ
  refine ⟨Cρ, hC, ?_⟩
  intro g hg
  refine ⟨actual_coefficient_jump_integrable ρ hρ g, ?_⟩
  change ‖(zeroInstantonCoefficient g : ℂ) + coefficientContourFactor *
    (∫ t : ℝ in Ici ρ, coefficientJumpIntegrand g t)‖ ≤ _
  rw [actual_coefficient_identity ρ hρ g hg]
  exact hb g hg

end WP.Analysis.PainleveContourActual
