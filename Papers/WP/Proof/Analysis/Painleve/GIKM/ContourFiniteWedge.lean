import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourAnalyticRadius

/-! Exact single-wedge Cauchy deformation for the actual rotated family.
The lower edge is actual index1, so the original 5g-2 jump appears directly. -/
noncomputable section
namespace WP.Analysis.PainleveContourActual
open Complex Set Filter MeasureTheory PainleveGIKMActual
open WP.External.PainleveAnalytic
open scoped Topology

def contourPhase : ℂ := Complex.exp ((contourAngle : ℂ) * I)

lemma contourPhase_fifth : contourPhase ^ 5 = 1 := by
  unfold contourPhase contourAngle
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_int_mul_two_pi_mul_I (-1) using 1
  congr 1
  push_cast
  ring

lemma contourPhase_square : contourPhase ^ 2 = rotationFactor 1 := by
  unfold contourPhase contourAngle rotationFactor
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma contourPhase_weight (g : ℕ) (hg : 1 ≤ g) :
    contourPhase ^ (5 * g - 2 + 1) = contourPhase ^ 4 := by
  rw [show 5 * g - 2 + 1 = 5 * (g - 1) + 4 by omega, pow_add, pow_mul,
    contourPhase_fifth, one_pow, one_mul]

lemma lower_edge_integrand (g : ℕ) (hg : 1 ≤ g) (t : ℝ) :
    Complex.exp ((contourAngle : ℂ) * I) *
      coefficientIntegrand g ((t : ℂ) * Complex.exp ((contourAngle : ℂ) * I)) =
        ((t ^ (5 * g - 2) : ℝ) : ℂ) * family 1 ((t ^ 2 : ℝ) : ℂ) := by
  have hf : family 1 ((t ^ 2 : ℝ) : ℂ) =
      contourPhase ^ 4 * family 0 (contourPhase ^ 2 * (t : ℂ) ^ 2) := by
    rw [family_zero]
    unfold family
    rw [← contourPhase_square]
    push_cast
    congr 1
    ring
  change contourPhase * (((t : ℂ) * contourPhase) ^ (5 * g - 2) *
    family 0 (((t : ℂ) * contourPhase) ^ 2)) = _
  rw [show ((t : ℂ) * contourPhase) ^ 2 = contourPhase ^ 2 * (t : ℂ) ^ 2 by ring,
    mul_pow]
  calc
    _ = (t : ℂ) ^ (5 * g - 2) * contourPhase ^ (5 * g - 2 + 1) *
        family 0 (contourPhase ^ 2 * (t : ℂ) ^ 2) := by rw [pow_succ]; ring
    _ = _ := by rw [contourPhase_weight g hg, hf, Complex.ofReal_pow]; ring

lemma coefficientRadial_intervalIntegrable {ρ R : ℝ} (hρ : contourAnalyticRadius ≤ ρ)
    (hR : ρ ≤ R) (g : ℕ) (k : ℤ) (hk : k = 0 ∨ k = 1) :
    IntervalIntegrable (fun t : ℝ => ((t ^ (5 * g - 2) : ℝ) : ℂ) *
      family k ((t ^ 2 : ℝ) : ℂ)) volume ρ R := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hR]
  intro t ht
  have htR := hρ.trans ht.1
  have ha : AnalyticAt ℂ (family k) ((t ^ 2 : ℝ) : ℂ) := by
    rcases hk with rfl | rfl
    · simpa only [ray, Complex.ofReal_zero, mul_zero, exp_zero, mul_one,
        ← Complex.ofReal_pow] using
        contourAnalyticRadius_spec.2.1 t 0 htR
          ⟨by unfold contourAngle; linarith [Real.pi_pos], le_rfl⟩
    · exact contourAnalyticRadius_spec.2.2 t htR
  have hc : ContinuousAt (fun u : ℝ => family k ((u ^ 2 : ℝ) : ℂ)) t :=
    ha.continuousAt.comp (f := fun u : ℝ => ((u ^ 2 : ℝ) : ℂ)) (by fun_prop)
  exact ((by fun_prop : ContinuousAt (fun u : ℝ => ((u ^ (5 * g - 2) : ℝ) : ℂ)) t).mul
    hc).continuousWithinAt

def coefficientJumpIntegrand (g : ℕ) (t : ℝ) : ℂ :=
  ((t ^ (5 * g - 2) : ℝ) : ℂ) *
    (family 1 ((t ^ 2 : ℝ) : ℂ) - family 0 ((t ^ 2 : ℝ) : ℂ))

/-- A real finite-R Cauchy identity. Every function and both radial edges
are the original actual objects; no jump/contour field is assumed. -/
theorem actual_finite_wedge_identity {ρ R : ℝ} (hρ : contourAnalyticRadius ≤ ρ)
    (hR : ρ ≤ R) (g : ℕ) (hg : 1 ≤ g) :
    coefficientArc g R + (∫ t : ℝ in ρ..R, coefficientJumpIntegrand g t) =
      coefficientArc g ρ := by
  have hρpos : 0 < ρ := (show 0 < contourAnalyticRadius by
    linarith [contourAnalyticRadius_spec.1]).trans_le hρ
  have hRpos := hρpos.trans_le hR
  have hd := coefficientIntegrand_rectangle hρ hR g
  have he := polar_rectangle_deformation (coefficientIntegrand g) (Real.log ρ) (Real.log R)
    contourAngle 0 (by simpa only [Complex.ofReal_zero, zero_mul, add_zero] using hd)
  rw [Real.exp_log hρpos, Real.exp_log hRpos] at he
  have hlow : radialSegmentIntegral (coefficientIntegrand g) contourAngle ρ R =
      ∫ t : ℝ in ρ..R, ((t ^ (5 * g - 2) : ℝ) : ℂ) * family 1 ((t ^ 2 : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr
    intro t _ht
    exact lower_edge_integrand g hg t
  have hupp : radialSegmentIntegral (coefficientIntegrand g) 0 ρ R =
      ∫ t : ℝ in ρ..R, ((t ^ (5 * g - 2) : ℝ) : ℂ) * family 0 ((t ^ 2 : ℝ) : ℂ) := by
    simp only [radialSegmentIntegral, Complex.ofReal_zero, zero_mul, exp_zero, mul_one,
      one_mul, coefficientIntegrand, ← Complex.ofReal_pow]
  rw [hlow, hupp] at he
  have hj : (∫ t : ℝ in ρ..R, coefficientJumpIntegrand g t) =
      (∫ t : ℝ in ρ..R, ((t ^ (5 * g - 2) : ℝ) : ℂ) * family 1 ((t ^ 2 : ℝ) : ℂ)) -
      (∫ t : ℝ in ρ..R, ((t ^ (5 * g - 2) : ℝ) : ℂ) * family 0 ((t ^ 2 : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_sub
      (coefficientRadial_intervalIntegrable hρ hR g 1 (Or.inr rfl))
      (coefficientRadial_intervalIntegrable hρ hR g 0 (Or.inl rfl))]
    apply intervalIntegral.integral_congr
    intro t _ht
    unfold coefficientJumpIntegrand
    ring
  change _ + (∫ t : ℝ in ρ..R, coefficientJumpIntegrand g t) = _
  rw [hj]
  change _ - _ + coefficientArc g R - coefficientArc g ρ = 0 at he
  linear_combination he

end WP.Analysis.PainleveContourActual
