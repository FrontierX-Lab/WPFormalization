import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicAnnulus
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicAreaPrimitive

/-! Signed trace areas for explicit deformations in the cyclic covers used
in Lemma M.1. Radial coordinates may cross the axis. The pullback
integral uses an oriented Jacobian throughout. -/

noncomputable section
set_option autoImplicit false

open Filter WP.V5.Stage1.FermiCollar
open scoped Topology UpperHalfPlane

namespace WP.Spectral.RelativeGeodesic

/-- Radial and longitudinal coordinates of a lift. The longitudinal
endpoint can differ from the initial endpoint by the deck translation. -/
structure LiftedCurve where
  radial : ℝ → ℝ
  longitudinal : ℝ → ℝ
  radial_smooth : ContDiff ℝ 1 radial
  longitudinal_smooth : ContDiff ℝ 1 longitudinal
  radial_closed : radial 0 = radial 1

namespace LiftedCurve

def displacement (c : LiftedCurve) : ℝ :=
  c.longitudinal 1 - c.longitudinal 0

def linearLongitudinal (c : LiftedCurve) (θ : ℝ) : ℝ :=
  c.longitudinal 0 + θ * c.displacement

/-- Explicit interpolation to a constant-radius parallel with the same
longitudinal displacement, before passage to the quotient. -/
def sweep (c : LiftedCurve) (R t θ : ℝ) : ℝ × ℝ :=
  ((1 - t) * c.radial θ + t * R,
    (1 - t) * c.longitudinal θ + t * c.linearLongitudinal θ)

/-- Oriented pullback of `density(r) dr ∧ dθ` by the explicit interpolation. -/
def signedSweepArea (c : LiftedCurve) (density : ℝ → ℝ) (R : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1,
    density (c.sweep R t θ).1 *
      ((R - c.radial θ) * ((1 - t) * deriv c.longitudinal θ + t * c.displacement) -
        ((1 - t) * deriv c.radial θ) * (c.linearLongitudinal θ - c.longitudinal θ))

def primitiveIntegral (c : LiftedCurve) (primitive : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, primitive (c.radial θ) * deriv c.longitudinal θ

theorem sweep_endpoints (c : LiftedCurve) (R t : ℝ) :
    c.sweep R t 1 = ((c.sweep R t 0).1, (c.sweep R t 0).2 + c.displacement) := by
  apply Prod.ext
  · simp [sweep, c.radial_closed]
  · simp only [sweep, linearLongitudinal, displacement]
    ring

/-- Stokes on the actual lifted strip. The two seam integrals cancel by
the deck-endpoint relation. -/
theorem signedSweepArea_eq (c : LiftedCurve) (primitive density : ℝ → ℝ)
    (h : ∀ r, HasDerivAt primitive (density r) r) (hDensity : Continuous density)
    (R : ℝ) :
    c.signedSweepArea density R = primitive R * c.displacement -
      c.primitiveIntegral primitive := by
  let P t θ := primitive (c.sweep R t θ).1 * (c.linearLongitudinal θ - c.longitudinal θ)
  let Q t θ := primitive (c.sweep R t θ).1 *
    ((1 - t) * deriv c.longitudinal θ + t * c.displacement)
  let dP t θ :=
    (density (c.sweep R t θ).1 * ((1 - t) * deriv c.radial θ)) *
        (c.linearLongitudinal θ - c.longitudinal θ) +
      primitive (c.sweep R t θ).1 * (c.displacement - deriv c.longitudinal θ)
  let dQ t θ :=
    (density (c.sweep R t θ).1 * (R - c.radial θ)) *
        ((1 - t) * deriv c.longitudinal θ + t * c.displacement) +
      primitive (c.sweep R t θ).1 * (c.displacement - deriv c.longitudinal θ)
  have hPrim : Continuous primitive :=
    continuous_iff_continuousAt.mpr fun r => (h r).continuousAt
  have hr : Continuous c.radial := c.radial_smooth.continuous
  have ha : Continuous c.longitudinal := c.longitudinal_smooth.continuous
  have hdr : Continuous (deriv c.radial) := c.radial_smooth.continuous_deriv (by norm_num)
  have hda : Continuous (deriv c.longitudinal) :=
    c.longitudinal_smooth.continuous_deriv (by norm_num)
  have hdP : Continuous (Function.uncurry dP) := by
    unfold dP Function.uncurry sweep linearLongitudinal
    fun_prop
  have hdQ : Continuous (Function.uncurry dQ) := by
    unfold dQ Function.uncurry sweep linearLongitudinal
    fun_prop
  have hP t θ : HasDerivAt (P t) (dP t θ) θ := by
    have hr' := (c.radial_smooth.differentiable (by norm_num) θ).hasDerivAt
    have ha' := (c.longitudinal_smooth.differentiable (by norm_num) θ).hasDerivAt
    have hrCoord : HasDerivAt (fun s => (c.sweep R t s).1)
        ((1 - t) * deriv c.radial θ) θ := by
      simpa [sweep] using (hr'.const_mul (1 - t)).add_const (t * R)
    have hparallel := ((hasDerivAt_id θ).mul_const c.displacement).const_add
      (c.longitudinal 0)
    have hlong : HasDerivAt (fun s => c.linearLongitudinal s - c.longitudinal s)
        (c.displacement - deriv c.longitudinal θ) θ := by
      convert hparallel.sub ha' using 1
      · ext s
        rfl
      · simp
    exact ((h _).comp θ hrCoord).fun_mul hlong
  have hQ t θ : HasDerivAt (fun s => Q s θ) (dQ t θ) t := by
    have ht := hasDerivAt_id t
    have hm := (hasDerivAt_const t (1 : ℝ)).sub ht
    have hrCoord : HasDerivAt (fun s => (c.sweep R s θ).1) (R - c.radial θ) t := by
      convert (hm.mul_const (c.radial θ)).add (ht.mul_const R) using 1
      · ext s
        rfl
      · ring
    have haCoord : HasDerivAt (fun s => (1 - s) * deriv c.longitudinal θ + s * c.displacement)
        (c.displacement - deriv c.longitudinal θ) t := by
      convert (hm.mul_const (deriv c.longitudinal θ)).add (ht.mul_const c.displacement)
        using 1
      · ext s
        rfl
      · ring
    exact ((h _).comp t hrCoord).fun_mul haCoord
  have hseam t : P t 0 = P t 1 := by
    unfold P
    rw [show (c.sweep R t 0).1 = (c.sweep R t 1).1 by
      rw [c.sweep_endpoints]]
    congr 1
    simp only [linearLongitudinal, displacement]
    ring
  have hcurl t θ : dQ t θ - dP t θ =
      density (c.sweep R t θ).1 *
        ((R - c.radial θ) * ((1 - t) * deriv c.longitudinal θ + t * c.displacement) -
          ((1 - t) * deriv c.radial θ) * (c.linearLongitudinal θ - c.longitudinal θ)) := by
    dsimp [dQ, dP]
    ring
  have hstokes := trace_annulus_stokes P Q dQ dP hdQ hdP hQ hP hseam
  simp_rw [hcurl] at hstokes
  rw [signedSweepArea, hstokes, primitiveIntegral]
  have hinit : Continuous (fun θ => primitive (c.radial θ) * deriv c.longitudinal θ) :=
    (hPrim.comp hr).mul hda
  simp only [Q, sweep, sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero]
  rw [intervalIntegral.integral_sub
    ((continuous_const : Continuous (fun _ : ℝ => primitive R * c.displacement)).intervalIntegrable
      0 1)
    (hinit.intervalIntegrable 0 1), intervalIntegral.integral_const]
  simp

theorem abs_primitiveIntegral_le (c : LiftedCurve) (primitive : ℝ → ℝ)
    (hPrim : Continuous primitive) {speed : ℝ → ℝ} (hSpeed : Continuous speed)
    (h : ∀ θ, |primitive (c.radial θ) * deriv c.longitudinal θ| ≤ speed θ) :
    |c.primitiveIntegral primitive| ≤ ∫ θ in (0 : ℝ)..1, speed θ := by
  exact abs_traceIntegral_le_length zero_le_one
    ((hPrim.comp c.radial_smooth.continuous).mul
      (c.longitudinal_smooth.continuous_deriv (by norm_num))) hSpeed h

/-- The actual speed in a period-one Fermi chart. -/
def fermiSpeed (c : LiftedCurve) (ell θ : ℝ) : ℝ :=
  Real.sqrt (deriv c.radial θ ^ 2 +
    (ell * Real.cosh (c.radial θ)) ^ 2 * deriv c.longitudinal θ ^ 2)

theorem abs_fermiPrimitiveIntegral_le (c : LiftedCurve) (ell : ℝ) :
    |c.primitiveIntegral (fermiPrimitiveCoefficient ell)| ≤
      ∫ θ in (0 : ℝ)..1, c.fermiSpeed ell θ := by
  have hr : Continuous c.radial := c.radial_smooth.continuous
  have hdr : Continuous (deriv c.radial) := c.radial_smooth.continuous_deriv (by norm_num)
  have hda : Continuous (deriv c.longitudinal) :=
    c.longitudinal_smooth.continuous_deriv (by norm_num)
  apply c.abs_primitiveIntegral_le _ (by unfold fermiPrimitiveCoefficient; fun_prop)
    (by unfold fermiSpeed; fun_prop)
  intro θ
  simpa only [fermiSpeed, fermiVelocity_metric_period_one] using
    fermiPrimitive_pairing_le_speed ell (c.radial θ) (c.longitudinal θ)
      (deriv c.radial θ) (deriv c.longitudinal θ)

/-- Signed area in the cyclic cover, including when the initial curve
crosses its axis. The remaining term is the exact primitive on the parallel. -/
theorem abs_fermi_signedSweepArea_le (c : LiftedCurve) (ell R : ℝ) :
    |c.signedSweepArea (fun r => ell * Real.cosh r) R| ≤
      (∫ θ in (0 : ℝ)..1, c.fermiSpeed ell θ) +
        |fermiPrimitiveCoefficient ell R * c.displacement| := by
  rw [c.signedSweepArea_eq (fermiPrimitiveCoefficient ell) _
    (fermiPrimitiveCoefficient_derivative ell) (by fun_prop) R]
  exact (abs_sub _ _).trans <| by
    simpa only [add_comm] using
      add_le_add_right (c.abs_fermiPrimitiveIntegral_le ell)
        |fermiPrimitiveCoefficient ell R * c.displacement|

/-- The limiting area bound on the axis, which includes the case where
the axis projects to an original geodesic boundary circle. -/
theorem tendsto_fermi_signedSweepArea (c : LiftedCurve) (ell : ℝ) :
    Tendsto (c.signedSweepArea (fun r => ell * Real.cosh r)) (𝓝 0)
      (𝓝 (-c.primitiveIntegral (fermiPrimitiveCoefficient ell))) := by
  have hDensity : Continuous (fun r => ell * Real.cosh r) := by fun_prop
  have h : c.signedSweepArea (fun r => ell * Real.cosh r) =
      fun R => fermiPrimitiveCoefficient ell R * c.displacement -
        c.primitiveIntegral (fermiPrimitiveCoefficient ell) :=
    funext (c.signedSweepArea_eq (fermiPrimitiveCoefficient ell) _
      (fermiPrimitiveCoefficient_derivative ell) hDensity)
  rw [h]
  simpa only [zero_sub] using
    (fermiParallelTrace_tendsto_zero ell c.displacement).sub_const
      (c.primitiveIntegral (fermiPrimitiveCoefficient ell))

end LiftedCurve

end WP.Spectral.RelativeGeodesic
