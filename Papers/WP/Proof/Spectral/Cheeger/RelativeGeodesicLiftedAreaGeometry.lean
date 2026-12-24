import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicLiftedArea
import Papers.WP.Proof.Geometry.ActualFermiCollarPullback.FermiAreaChange
import Papers.WP.Proof.Geometry.HyperbolicParabolicDeformation

/-! Geometric realizations of the signed sweep Jacobian in the two
upper-half-plane coordinate covers. Zero parabolic displacement covers
the contractible case with a direct contraction to a point. -/

noncomputable section
set_option autoImplicit false

open Filter WP.V5.Stage1.FermiCollar
open scoped Topology UpperHalfPlane MatrixGroups

namespace WP.Spectral.RelativeGeodesic

/-- The oriented Poincaré area form on a pair of Euclidean tangent vectors. -/
def poincareAreaPair (z : ℍ) (v w : ℝ × ℝ) : ℝ :=
  (v.1 * w.2 - w.1 * v.2) / z.im ^ 2

theorem poincareAreaPair_fermiVelocity (ell r θ a b c d : ℝ) :
    poincareAreaPair (fermiPoint r (ell * θ))
        (fermiVelocity r (ell * θ) a (ell * b))
        (fermiVelocity r (ell * θ) c (ell * d)) =
      ell * Real.cosh r * (a * d - c * b) := by
  have hc : Real.cosh r ≠ 0 := ne_of_gt (Real.cosh_pos r)
  have hy : Real.exp (ell * θ) ≠ 0 := Real.exp_ne_zero _
  unfold poincareAreaPair fermiVelocity
  change
    ((a * (Real.exp (ell * θ) / Real.cosh r ^ 2) +
        ell * b * (Real.exp (ell * θ) * Real.sinh r / Real.cosh r)) *
      (c * (-Real.exp (ell * θ) * Real.sinh r / Real.cosh r ^ 2) +
        ell * d * (Real.exp (ell * θ) / Real.cosh r)) -
      (c * (Real.exp (ell * θ) / Real.cosh r ^ 2) +
        ell * d * (Real.exp (ell * θ) * Real.sinh r / Real.cosh r)) *
      (a * (-Real.exp (ell * θ) * Real.sinh r / Real.cosh r ^ 2) +
        ell * b * (Real.exp (ell * θ) / Real.cosh r))) /
      (Real.exp (ell * θ) / Real.cosh r) ^ 2 =
      ell * Real.cosh r * (a * d - c * b)
  rw [show
    (a * (Real.exp (ell * θ) / Real.cosh r ^ 2) +
        ell * b * (Real.exp (ell * θ) * Real.sinh r / Real.cosh r)) *
      (c * (-Real.exp (ell * θ) * Real.sinh r / Real.cosh r ^ 2) +
        ell * d * (Real.exp (ell * θ) / Real.cosh r)) -
      (c * (Real.exp (ell * θ) / Real.cosh r ^ 2) +
        ell * d * (Real.exp (ell * θ) * Real.sinh r / Real.cosh r)) *
      (a * (-Real.exp (ell * θ) * Real.sinh r / Real.cosh r ^ 2) +
        ell * b * (Real.exp (ell * θ) / Real.cosh r)) =
      Real.exp (ell * θ) ^ 2 / Real.cosh r ^ 3 *
        (1 + Real.sinh r ^ 2) * (ell * (a * d - c * b)) by
      ring]
  rw [show 1 + Real.sinh r ^ 2 = Real.cosh r ^ 2 by
    linarith only [Real.cosh_sq_sub_sinh_sq r]]
  field_simp

/-- In a parabolic frame the coordinates of the physical point are
`(x, exp r)`. Here `r` is logarithmic height. -/
def logHeightPoint (r x : ℝ) : ℍ :=
  UpperHalfPlane.mk ⟨x, Real.exp r⟩ (Real.exp_pos r)

theorem poincareAreaPair_logHeightPoint (r x a b c d : ℝ) :
    poincareAreaPair (logHeightPoint r x) (b, Real.exp r * a) (d, Real.exp r * c) =
      -Real.exp (-r) * (a * d - c * b) := by
  change (b * (Real.exp r * c) - d * (Real.exp r * a)) / Real.exp r ^ 2 = _
  rw [Real.exp_neg]
  field_simp
  ring

namespace LiftedCurve

private def timeVelocity (c : LiftedCurve) (R θ : ℝ) : ℝ × ℝ :=
  (R - c.radial θ, c.linearLongitudinal θ - c.longitudinal θ)

private def angularVelocity (c : LiftedCurve) (t θ : ℝ) : ℝ × ℝ :=
  ((1 - t) * deriv c.radial θ, (1 - t) * deriv c.longitudinal θ + t * c.displacement)

private theorem sweepTime_hasDerivAt (c : LiftedCurve) (R t θ : ℝ) :
    HasDerivAt (fun s => c.sweep R s θ) (c.timeVelocity R θ) t := by
  have ht := hasDerivAt_id t
  have hm := (hasDerivAt_const t (1 : ℝ)).sub ht
  have h (a b : ℝ) : HasDerivAt (fun s => (1 - s) * a + s * b) (b - a) t := by
    convert (hm.mul_const a).add (ht.mul_const b) using 1
    · ext s
      rfl
    · ring
  exact (h (c.radial θ) R).prodMk (h (c.longitudinal θ) (c.linearLongitudinal θ))

private theorem sweepAngle_hasDerivAt (c : LiftedCurve) (R t θ : ℝ) :
    HasDerivAt (c.sweep R t) (c.angularVelocity t θ) θ := by
  have hr := (c.radial_smooth.differentiable (by norm_num) θ).hasDerivAt.const_mul (1 - t)
  have hx := (c.longitudinal_smooth.differentiable (by norm_num) θ).hasDerivAt.const_mul (1 - t)
  have hl : HasDerivAt c.linearLongitudinal c.displacement θ := by
    change HasDerivAt (fun s => c.longitudinal 0 + s * c.displacement) c.displacement θ
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id θ).mul_const c.displacement).const_add (c.longitudinal 0))
  exact (hr.add_const (t * R)).prodMk (hx.fun_add (hl.const_mul t))

private theorem fermiPlaneFDeriv_eq_velocity (ell : ℝ) (p v : ℝ × ℝ) :
    fermiPlaneFDeriv ell p v = fermiVelocity p.1 (ell * p.2) v.1 (ell * v.2) := by
  apply Prod.ext <;>
    simp [fermiPlaneFDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap,
      fermiRadialVector, fermiAngularVector, fermiVelocity] <;> ring

/-- The explicit coordinate formula integrates the signed Jacobian of the
actual upper-half-plane sweep, computed by differentiating its coordinate map. -/
theorem fermiSweep_signedArea_pullback_eq (c : LiftedCurve) (ell R : ℝ) :
    (∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1,
      poincareAreaPair (fermiPoint (c.sweep R t θ).1 (ell * (c.sweep R t θ).2))
        (deriv (fun s => fermiPlane ell (c.sweep R s θ)) t)
        (deriv (fun s => fermiPlane ell (c.sweep R t s)) θ)) =
      c.signedSweepArea (fun r => ell * Real.cosh r) R := by
  unfold signedSweepArea
  apply intervalIntegral.integral_congr
  intro t _
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  have ht : deriv (fun s => fermiPlane ell (c.sweep R s θ)) t =
      fermiPlaneFDeriv ell (c.sweep R t θ) (c.timeVelocity R θ) := by
    have h := (hasFDerivAt_fermiPlane ell (c.sweep R t θ)).comp_hasDerivAt t
      (c.sweepTime_hasDerivAt R t θ)
    exact h.deriv
  have hθ : deriv (fun s => fermiPlane ell (c.sweep R t s)) θ =
      fermiPlaneFDeriv ell (c.sweep R t θ) (c.angularVelocity t θ) := by
    have h := (hasFDerivAt_fermiPlane ell (c.sweep R t θ)).comp_hasDerivAt θ
      (c.sweepAngle_hasDerivAt R t θ)
    exact h.deriv
  rw [ht, hθ, fermiPlaneFDeriv_eq_velocity, fermiPlaneFDeriv_eq_velocity,
    poincareAreaPair_fermiVelocity] <;> rfl

private theorem logHeightPlane_deriv {f : ℝ → ℝ × ℝ} {a : ℝ} {v : ℝ × ℝ}
    (h : HasDerivAt f v a) :
    deriv (fun s => ((f s).2, Real.exp (f s).1)) a =
      (v.2, Real.exp (f a).1 * v.1) := by
  have hFirst : HasDerivAt (fun s => (f s).1) v.1 a := h.fst
  have hSecond : HasDerivAt (fun s => (f s).2) v.2 a := h.snd
  exact (hSecond.prodMk hFirst.exp).deriv

/-- The same identification in the parabolic frame. The negative density
comes from the ordering of the two coordinates. -/
theorem logHeightSweep_signedArea_pullback_eq (c : LiftedCurve) (R : ℝ) :
    (∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1,
      poincareAreaPair (logHeightPoint (c.sweep R t θ).1 (c.sweep R t θ).2)
        (deriv (fun s => ((c.sweep R s θ).2, Real.exp (c.sweep R s θ).1)) t)
        (deriv (fun s => ((c.sweep R t s).2, Real.exp (c.sweep R t s).1)) θ)) =
      c.signedSweepArea (fun r => -Real.exp (-r)) R := by
  unfold signedSweepArea
  apply intervalIntegral.integral_congr
  intro t _
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [logHeightPlane_deriv (c.sweepTime_hasDerivAt R t θ),
    logHeightPlane_deriv (c.sweepAngle_hasDerivAt R t θ), poincareAreaPair_logHeightPoint] <;> rfl

theorem fermiSweep_deck (c : LiftedCurve) (ell R t : ℝ)
    (h : c.displacement = 1) :
    fermiPoint (c.sweep R t 1).1 (ell * (c.sweep R t 1).2) =
      (⟨Real.exp ell, Real.exp_pos ell⟩ : {s : ℝ // 0 < s}) •
        fermiPoint (c.sweep R t 0).1 (ell * (c.sweep R t 0).2) := by
  rw [c.sweep_endpoints, h]
  exact fermiPoint_period_one _ _ _

theorem logHeightSweep_deck (c : LiftedCurve) (R t : ℝ) :
    logHeightPoint (c.sweep R t 1).1 (c.sweep R t 1).2 =
      WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent c.displacement •
        logHeightPoint (c.sweep R t 0).1 (c.sweep R t 0).2 := by
  rw [WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent_smul, c.sweep_endpoints]
  apply UpperHalfPlane.ext_re_im
  · simp [logHeightPoint, UpperHalfPlane.vadd_re, add_comm]
  · simp [logHeightPoint, UpperHalfPlane.vadd_im]

/-- The physical Poincaré speed in a parabolic frame. -/
def logHeightSpeed (c : LiftedCurve) (θ : ℝ) : ℝ :=
  Real.sqrt (poincareTangentNormSq (logHeightPoint (c.radial θ) (c.longitudinal θ))
    (deriv c.longitudinal θ, Real.exp (c.radial θ) * deriv c.radial θ))

theorem abs_logHeightPrimitiveIntegral_le (c : LiftedCurve) :
    |c.primitiveIntegral (fun r => Real.exp (-r))| ≤
      ∫ θ in (0 : ℝ)..1, c.logHeightSpeed θ := by
  have hr : Continuous c.radial := c.radial_smooth.continuous
  have ha : Continuous c.longitudinal := c.longitudinal_smooth.continuous
  have hdr : Continuous (deriv c.radial) := c.radial_smooth.continuous_deriv (by norm_num)
  have hda : Continuous (deriv c.longitudinal) :=
    c.longitudinal_smooth.continuous_deriv (by norm_num)
  apply c.abs_primitiveIntegral_le _ (by fun_prop)
  · unfold logHeightSpeed poincareTangentNormSq
    have hden (θ : ℝ) : Real.exp (c.radial θ) ^ 2 ≠ 0 := by positivity
    change Continuous (fun θ => Real.sqrt
      ( (deriv c.longitudinal θ ^ 2 +
          (Real.exp (c.radial θ) * deriv c.radial θ) ^ 2) / Real.exp (c.radial θ) ^ 2))
    fun_prop (disch := positivity)
  · intro θ
    have h := parabolicPrimitive_pairing_le_speed
      (logHeightPoint (c.radial θ) (c.longitudinal θ))
      (deriv c.longitudinal θ, Real.exp (c.radial θ) * deriv c.radial θ)
    simpa only [logHeightSpeed, parabolicPrimitiveCoefficient, logHeightPoint,
      UpperHalfPlane.mk_im, ← Real.exp_neg] using h

private theorem logHeightPrimitive_derivative (r : ℝ) :
    HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-r)) r := by
  simpa using ((hasDerivAt_id r).neg.exp)

private theorem continuous_logHeightDensity : Continuous (fun r : ℝ => -Real.exp (-r)) := by
  fun_prop

/-- The primitive boundary terms for a sweep to a fixed log height. -/
theorem logHeight_signedSweepArea_eq (c : LiftedCurve) (R : ℝ) :
    c.signedSweepArea (fun r => -Real.exp (-r)) R =
      Real.exp (-R) * c.displacement - c.primitiveIntegral (fun r => Real.exp (-r)) :=
  c.signedSweepArea_eq _ _ logHeightPrimitive_derivative continuous_logHeightDensity R

/-- The signed area of a lifted sweep to a horocycle, with the exact
endpoint contribution. The density is negative because coordinates
are ordered (logarithmic height, horizontal position). -/
theorem abs_logHeight_signedSweepArea_le (c : LiftedCurve) (R : ℝ) :
    |c.signedSweepArea (fun r => -Real.exp (-r)) R| ≤
      (∫ θ in (0 : ℝ)..1, c.logHeightSpeed θ) +
        |Real.exp (-R) * c.displacement| := by
  rw [c.signedSweepArea_eq _ _ logHeightPrimitive_derivative continuous_logHeightDensity R]
  exact (abs_sub _ _).trans <| by
    simpa only [add_comm] using
      add_le_add_right c.abs_logHeightPrimitiveIntegral_le
        |Real.exp (-R) * c.displacement|

theorem tendsto_logHeight_signedSweepArea (c : LiftedCurve) :
    Tendsto (c.signedSweepArea (fun r => -Real.exp (-r))) atTop
      (𝓝 (-c.primitiveIntegral (fun r => Real.exp (-r)))) := by
  have h : c.signedSweepArea (fun r => -Real.exp (-r)) =
      fun R => Real.exp (-R) * c.displacement -
        c.primitiveIntegral (fun r => Real.exp (-r)) :=
    funext (c.signedSweepArea_eq _ _ logHeightPrimitive_derivative continuous_logHeightDensity)
  rw [h]
  simpa only [zero_mul, zero_sub] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const c.displacement).sub_const
      (c.primitiveIntegral (fun r => Real.exp (-r)))

/-- A closed lift has zero horizontal displacement. Its final image in
the explicit interpolation is a single point, with zero boundary term. -/
theorem abs_contractible_signedSweepArea_le (c : LiftedCurve) (R : ℝ)
    (h : c.displacement = 0) :
    |c.signedSweepArea (fun r => -Real.exp (-r)) R| ≤
      ∫ θ in (0 : ℝ)..1, c.logHeightSpeed θ := by
  simpa only [h, mul_zero, abs_zero, add_zero] using c.abs_logHeight_signedSweepArea_le R

end LiftedCurve

end WP.Spectral.RelativeGeodesic
