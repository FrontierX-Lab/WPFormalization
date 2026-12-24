import Papers.WP.Proof.Geometry.JointCarrierFlux.MobiusSpeed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Papers.WP.Proof.Geometry.CoherentSL.Primitive
import Papers.WP.Proof.Geometry.HyperbolicAxisUniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups ContDiff Interval
open MeasureTheory
namespace WP.V5.Stage1.JointCarrierFlux
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.External.HyperbolicPacking

/-- The original concrete imaginary axis is genuinely smooth as a complex curve. -/
theorem contDiff_axis_coe : ContDiff ℝ ∞ (fun t : ℝ => ((axis t : ℍ) : ℂ)) := by
  have he : ContDiff ℝ ∞ (fun t : ℝ => (Real.exp t : ℂ)) := by
    simpa only [Function.comp_def,Complex.ofRealCLM_apply] using!
      Complex.ofRealCLM.contDiff.comp Real.contDiff_exp
  have hf : (fun t : ℝ => ((axis t : ℍ) : ℂ)) =
      (fun t : ℝ => (Real.exp t : ℂ)*Complex.I) := by
    funext t
    apply Complex.ext
    · change (0 : ℝ) = Real.exp t*0-0*1
      ring
    · change Real.exp t = Real.exp t*1+0*0
      ring
  rw [hf]
  exact he.mul contDiff_const

/-- Its actual coordinate derivative, without a selected speed field. -/
theorem hasDerivAt_axis_coe (t : ℝ) :
    HasDerivAt (fun u : ℝ => ((axis u : ℍ) : ℂ))
      ((Real.exp t : ℂ)*Complex.I) t := by
  have he : HasDerivAt (fun u : ℝ => (Real.exp u : ℂ)) (Real.exp t : ℂ) t := by
    simpa only [Function.comp_def,Complex.ofRealCLM_apply] using!
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_exp t)
  have hf : (fun u : ℝ => ((axis u : ℍ) : ℂ)) =
      (fun u : ℝ => (Real.exp u : ℂ)*Complex.I) := by
    funext u
    apply Complex.ext
    · change (0 : ℝ) = Real.exp u*0-0*1
      ring
    · change Real.exp u = Real.exp u*1+0*0
      ring
  rw [hf]
  exact he.mul_const Complex.I

/-- True C∞ regularity of the original SL-translated imaginary-axis curve. -/
theorem contDiff_conjugateAxis_coe (M : SL(2,ℝ)) :
    ContDiff ℝ ∞ (fun t : ℝ => ((conjugateAxis M t : ℍ) : ℂ)) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ M
  have hg : 0 < g.det.val := by dsimp [g];simp
  have hn : ContDiff ℝ ∞ (fun t : ℝ => UpperHalfPlane.num g (axis t)) := by
    change ContDiff ℝ ∞ (fun t : ℝ => (g 0 0 : ℂ)*(axis t : ℂ)+(g 0 1 : ℂ))
    exact (contDiff_const.mul contDiff_axis_coe).add contDiff_const
  have hd : ContDiff ℝ ∞ (fun t : ℝ => UpperHalfPlane.denom g (axis t)) := by
    change ContDiff ℝ ∞ (fun t : ℝ => (g 1 0 : ℂ)*(axis t : ℂ)+(g 1 1 : ℂ))
    exact (contDiff_const.mul contDiff_axis_coe).add contDiff_const
  have he : (fun t : ℝ => ((conjugateAxis M t : ℍ) : ℂ)) =
      (fun t : ℝ => UpperHalfPlane.num g (axis t)/UpperHalfPlane.denom g (axis t)) := by
    funext t
    exact UpperHalfPlane.coe_smul_of_det_pos hg _
  rw [he]
  simpa only [div_eq_mul_inv] using! hn.mul (hd.inv (fun t => UpperHalfPlane.denom_ne_zero g (axis t)))

/-- Chain rule for the SAME SL-translated geodesic, using Mathlib's actual
real derivative of the original fractional-linear action. -/
theorem hasDerivAt_conjugateAxis_coe (M : SL(2,ℝ)) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ((conjugateAxis M u : ℍ) : ℂ))
      (UpperHalfPlane.smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ M) (axis t : ℂ)
        ((Real.exp t : ℂ)*Complex.I)) t := by
  have h := (UpperHalfPlane.hasStrictFDerivAt_smul
    (Matrix.SpecialLinearGroup.mapGL ℝ M) (axis t)).hasFDerivAt
  simpa only [Function.comp_def,UpperHalfPlane.ofComplex_apply,conjugateAxis] using!
    h.comp_hasDerivAt t (hasDerivAt_axis_coe t)

/-- Physical unit speed expressed by the ACTUAL complex derivative and
original height of the original concrete conjugate axis. -/
theorem conjugateAxis_poincare_speed (M : SL(2,ℝ)) (t : ℝ) :
    ‖deriv (fun u : ℝ => ((conjugateAxis M u : ℍ) : ℂ)) t‖ /
      (conjugateAxis M t).im = 1 := by
  rw [(hasDerivAt_conjugateAxis_coe M t).deriv]
  change _ / ((Matrix.SpecialLinearGroup.mapGL ℝ M) • axis t).im = 1
  rw [mobius_poincare_speed _ (by simp)]
  simp [axis_im,Real.exp_ne_zero]

/-- Every actual PrimitiveAxis in a normal quotient source has genuine
C∞ coordinate regularity and unit Poincare derivative speed. The existing
proved axis_eq_shift gives the all-parameter identity; no same-range shortcut. -/
theorem actual_primitive_axis_smooth_unit_speed
    (S : QuotientSurface) (a : PrimitiveAxis S.Γ S.domain) :
    ContDiff ℝ ∞ (fun t : ℝ => (a.axis t : ℂ)) ∧
      ∀ t : ℝ, ‖deriv (fun u : ℝ => (a.axis u : ℂ)) t‖/(a.axis t).im = 1 := by
  obtain ⟨M,hM⟩ := S.orientation_preserving a.deck
  have ht (t : ℝ) : M • a.axis t = a.axis (t+a.period) :=
    (hM _).symm.trans (a.translates t)
  have hm := Axial.AxisClassification.hyperbolic_of_positive_axis M a.axis a.isometry
    a.period a.period_pos ht
  obtain ⟨s,hs⟩ := Axial.Uniqueness.axis_eq_shift M hm a.axis a.isometry
    a.period a.period_pos ht
  let C := Axial.Classification.conjugator M hm
  have hv (t : ℝ) : a.axis t = conjugateAxis C (t+s) := hs t
  have hf : (fun t : ℝ => (a.axis t : ℂ)) =
      (fun t : ℝ => ((conjugateAxis C (t+s) : ℍ) : ℂ)) :=
    funext (fun t => congrArg (fun z : ℍ => (z : ℂ)) (hv t))
  constructor
  · rw [hf]
    exact (contDiff_conjugateAxis_coe C).comp (contDiff_id.add contDiff_const)
  · intro t
    have hd := hasDerivAt_conjugateAxis_coe C (t+s)
    have hshift : HasDerivAt (fun u : ℝ => u+s) 1 t := by
      simpa only [Function.id_def] using (hasDerivAt_id t).add_const s
    have hd' := hd.scomp t hshift
    have he : deriv (fun u : ℝ => ((conjugateAxis C (u+s) : ℍ) : ℂ)) t =
        deriv (fun u : ℝ => ((conjugateAxis C u : ℍ) : ℂ)) (t+s) := by
      change deriv ((fun u : ℝ => ((conjugateAxis C u : ℍ) : ℂ)) ∘
        (fun u : ℝ => u+s)) t = _
      rw [hd'.deriv,hd.deriv]
      simp
    rw [hf,hv t,he]
    exact conjugateAxis_poincare_speed C (t+s)

/-- Actual Busemann line flux along any original primitive geodesic interval
is bounded by its physical elapsed unit-speed parameter, with no area premise. -/
theorem actual_primitive_horizontal_flux_le_duration
    (S : QuotientSurface) (axisData : PrimitiveAxis S.Γ S.domain)
    (a b : ℝ) (hab : a ≤ b) :
    |∫ t in a..b,
      (deriv (fun u : ℝ => (axisData.axis u : ℂ)) t).re/(axisData.axis t).im| ≤ b-a := by
  obtain ⟨hs,hu⟩ := actual_primitive_axis_smooth_unit_speed S axisData
  have hc : ContDiff ℝ 1 (fun u : ℝ => (axisData.axis u : ℂ)) := hs.of_le (by norm_num)
  have h := horizontal_line_integral_abs_le_speed_integral _ hc a b hab
    (fun t _ => (axisData.axis t).im_pos)
  calc
    _ ≤ ∫ t in a..b, ‖deriv (fun u : ℝ => (axisData.axis u : ℂ)) t‖ /
        (axisData.axis t).im := h
    _ = ∫ _t in a..b, (1 : ℝ) := intervalIntegral.integral_congr (fun t _ => hu t)
    _ = b-a := by simp

end WP.V5.Stage1.JointCarrierFlux
