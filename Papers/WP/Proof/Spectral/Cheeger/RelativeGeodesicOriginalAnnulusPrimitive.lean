import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicStraighteningTraceData
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! The lifted endpoint primitive in the original annulus is the same
physical Poincaré primitive in both coordinate models. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain WP.V5.Stage1.FermiCollar
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

private theorem radial_arctan_integral_eq_zero (c : LiftedCurve) :
    (∫ t in (0 : ℝ)..1, deriv c.radial t / Real.cosh (c.radial t)) = 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s => Real.arctan (Real.sinh (c.radial s)))
      (deriv c.radial t / Real.cosh (c.radial t)) t := by
    have h := ((c.radial_smooth.differentiable one_ne_zero t).hasDerivAt.sinh).arctan
    have he : 1 + Real.sinh (c.radial t)^2 = Real.cosh (c.radial t)^2 := by
      linarith only [Real.cosh_sq_sub_sinh_sq (c.radial t)]
    convert h using 1
    rw [he]
    field_simp [(Real.cosh_pos (c.radial t)).ne']
  have hCont : Continuous (fun t => deriv c.radial t / Real.cosh (c.radial t)) :=
    c.radial_smooth.continuous_deriv_one.div (Real.continuous_cosh.comp c.radial_smooth.continuous)
      (fun t => (Real.cosh_pos (c.radial t)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hCont.intervalIntegrable _ _),
    c.radial_closed,sub_self]

private theorem fermi_endpoint_integral_eq_primitive (c : LiftedCurve) (ell : ℝ) :
    (∫ t in (0 : ℝ)..1,
      deriv (fun s => (fermiPoint (c.radial s) (ell*c.longitudinal s)).re) t /
        (fermiPoint (c.radial t) (ell*c.longitudinal t)).im) =
      c.primitiveIntegral (fermiPrimitiveCoefficient ell) := by
  have hSpeed (t : ℝ) :
      deriv (fun s => (fermiPoint (c.radial s) (ell*c.longitudinal s)).re) t /
        (fermiPoint (c.radial t) (ell*c.longitudinal t)).im =
      deriv c.radial t / Real.cosh (c.radial t) +
        fermiPrimitiveCoefficient ell (c.radial t) * deriv c.longitudinal t := by
    have hr := c.radial_smooth.differentiable one_ne_zero t
    have hl := c.longitudinal_smooth.differentiable one_ne_zero t
    have h : DifferentiableAt ℝ (fermiPlane ell ∘ fun s => (c.radial s,c.longitudinal s)) t :=
      ((differentiable_fermiPlane ell) _).comp t (hr.prodMk hl)
    have hd := h.hasDerivAt
    rw [Function.comp_def,deriv_fermiPlane_path ell hr hl] at hd
    have hRe : HasDerivAt (fun s => (fermiPoint (c.radial s) (ell*c.longitudinal s)).re)
        (fermiVelocity (c.radial t) (ell*c.longitudinal t) (deriv c.radial t) (ell*deriv c.longitudinal t)).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    rw [hRe.deriv]
    change (deriv c.radial t * (Real.exp (ell*c.longitudinal t)/Real.cosh (c.radial t)^2) +
      (ell*deriv c.longitudinal t) * (Real.exp (ell*c.longitudinal t)*Real.sinh (c.radial t)/Real.cosh (c.radial t))) /
      (Real.exp (ell*c.longitudinal t)/Real.cosh (c.radial t)) = _
    unfold fermiPrimitiveCoefficient
    field_simp [(Real.cosh_pos (c.radial t)).ne',Real.exp_ne_zero]
  simp_rw [hSpeed]
  have hFirst : Continuous (fun t => deriv c.radial t / Real.cosh (c.radial t)) :=
    c.radial_smooth.continuous_deriv_one.div (Real.continuous_cosh.comp c.radial_smooth.continuous)
      (fun t => (Real.cosh_pos _).ne')
  have hSecond : Continuous (fun t => fermiPrimitiveCoefficient ell (c.radial t) * deriv c.longitudinal t) := by
    unfold fermiPrimitiveCoefficient
    exact (continuous_const.mul (Real.continuous_sinh.comp c.radial_smooth.continuous)).mul
      c.longitudinal_smooth.continuous_deriv_one
  rw [intervalIntegral.integral_add (hFirst.intervalIntegrable _ _) (hSecond.intervalIntegrable _ _),
    radial_arctan_integral_eq_zero,zero_add]
  rfl

private theorem log_height_endpoint_integral_eq_primitive (c : LiftedCurve) :
    (∫ t in (0 : ℝ)..1,
      deriv (fun s => (logHeightPoint (c.radial s) (c.longitudinal s)).re) t /
        (logHeightPoint (c.radial t) (c.longitudinal t)).im) =
      c.primitiveIntegral (fun r => Real.exp (-r)) := by
  unfold LiftedCurve.primitiveIntegral
  apply intervalIntegral.integral_congr
  intro t _
  change deriv c.longitudinal t / Real.exp (c.radial t) = Real.exp (-(c.radial t)) * deriv c.longitudinal t
  rw [Real.exp_neg,div_eq_mul_inv,mul_comm]

/-- The literal endpoint primitive in the original upper-half-plane
coordinates equals the axial or logarithmic-height primitive used in M.2. -/
theorem poincare_endpoint_integral_eq_original_primitive (tr : StraighteningTrace) (c : LiftedCurve) :
    (∫ t in (0 : ℝ)..1, deriv (fun s => (tr.curvePoint c s).re) t / (tr.curvePoint c t).im) =
      c.primitiveIntegral tr.primitiveCoefficient := by
  cases tr with
  | axial _ ell _ _ => exact fermi_endpoint_integral_eq_primitive c ell
  | cusp _ _ _ | contractible _ _ _ _ _ => exact log_height_endpoint_integral_eq_primitive c

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
  {n : ℕ} {f : Fin n → ClosedLoop (Space Γ C)} {motion : ℕ → CompactCutIsotopy Γ C}

/-- The two exact boundary integrals of the physical Poincaré primitive
read the original endpoint sweep of the actual lifted annulus. -/
theorem StraighteningAnnulus.original_endpointSweep_eq_poincare_primitives
    (A : StraighteningAnnulus f motion) (k : ℕ) (i : Fin n) :
    A.endpointSweep k i =
      (∫ t in (0 : ℝ)..1, deriv (fun s => ((A.trace i).curvePoint (A.terminal k i) s).re) t /
        ((A.trace i).curvePoint (A.terminal k i) t).im) -
      (∫ t in (0 : ℝ)..1, deriv (fun s => ((A.trace i).initialPoint s).re) t / ((A.trace i).initialPoint t).im) := by
  change _ = (∫ t in (0 : ℝ)..1, deriv (fun s => ((A.trace i).curvePoint (A.terminal k i) s).re) t /
      ((A.trace i).curvePoint (A.terminal k i) t).im) -
    (∫ t in (0 : ℝ)..1, deriv (fun s => ((A.trace i).curvePoint (A.trace i).initialCurve s).re) t /
      ((A.trace i).curvePoint (A.trace i).initialCurve t).im)
  rw [poincare_endpoint_integral_eq_original_primitive,poincare_endpoint_integral_eq_original_primitive]
  rfl

end WP.Spectral.RelativeGeodesic
