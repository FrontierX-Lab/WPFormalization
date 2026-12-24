import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicLiftedAreaGeometry
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSideAreaLimit
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSurgery
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTraceBounds

/-! The signed area budget in (M.2). Endpoint contributions vanish in the
three coordinate models used by the proof. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace WP.Spectral.RelativeGeodesic

/-- Cover coordinates for the initial loop and the sequence of terminal
parallels, horocycles, or contracted points. -/
inductive StraighteningTrace where
  | axial (curve : LiftedCurve) (ell : ℝ) (radius : ℕ → ℝ)
      (approach : Tendsto radius atTop (𝓝 0))
  | cusp (curve : LiftedCurve) (height : ℕ → ℝ)
      (approach : Tendsto height atTop atTop)
  | contractible (curve : LiftedCurve) (terminal : ℕ → LiftedCurve)
      (closed : curve.displacement = 0) (terminal_closed : ∀ k, (terminal k).displacement = 0)
      (shrinking : Tendsto (fun k => ∫ θ in (0 : ℝ)..1, (terminal k).logHeightSpeed θ)
        atTop (𝓝 0))

namespace StraighteningTrace

def primitiveCoefficient : StraighteningTrace → ℝ → ℝ
  | .axial _ ell _ _ => fermiPrimitiveCoefficient ell
  | .cusp _ _ _ | .contractible _ _ _ _ _ => fun r => Real.exp (-r)

/-- A terminal parallel or horocycle prescribes its radial coordinate.
The longitudinal coordinate is read from the actual lifted motion. In the
contractible case the whole terminal path records the contracting curve. -/
def IsTerminalCurve (k : ℕ) (q : LiftedCurve) : StraighteningTrace → Prop
  | .axial _ _ R _ => ∀ t ∈ Icc (0 : ℝ) 1, q.radial t = R k
  | .cusp _ R _ => ∀ t ∈ Icc (0 : ℝ) 1, q.radial t = R k
  | .contractible _ terminal _ _ _ => q = terminal k

def HasTerminalDisplacement (q : LiftedCurve) : StraighteningTrace → Prop
  | .axial c ell _ _ => ell * q.displacement = ell * c.displacement
  | .cusp c _ _ => q.displacement = c.displacement
  | .contractible _ _ _ _ _ => True

def originalSpeedIntegral : StraighteningTrace → ℝ
  | .axial c ell _ _ => ∫ θ in (0 : ℝ)..1, c.fermiSpeed ell θ
  | .cusp c _ _ | .contractible c _ _ _ _ => ∫ θ in (0 : ℝ)..1, c.logHeightSpeed θ

def signedSweep (k : ℕ) : StraighteningTrace → ℝ
  | .axial c ell R _ => c.signedSweepArea (fun r => ell * Real.cosh r) (R k)
  | .cusp c R _ => c.signedSweepArea (fun r => -Real.exp (-r)) (R k)
  | .contractible c terminal _ _ _ =>
    (terminal k).primitiveIntegral (fun r => Real.exp (-r)) -
      c.primitiveIntegral (fun r => Real.exp (-r))

def signedLimit : StraighteningTrace → ℝ
  | .axial c ell _ _ => -c.primitiveIntegral (fermiPrimitiveCoefficient ell)
  | .cusp c _ _ | .contractible c _ _ _ _ => -c.primitiveIntegral (fun r => Real.exp (-r))

private theorem primitiveIntegral_const_radius (q : LiftedCurve) (p : ℝ → ℝ) (R : ℝ)
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, q.radial t = R) :
    q.primitiveIntegral p = p R * q.displacement := by
  unfold LiftedCurve.primitiveIntegral LiftedCurve.displacement
  rw [← traceIntegral_const_coefficient (p R) 0 1 q.longitudinal_smooth]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [hR t (by simpa only [uIcc_of_le zero_le_one] using ht)]

/-- The terminal primitive contribution depends on the signed displacement,
which allows a general longitudinal parametrization of each parallel. -/
theorem primitiveDifference_eq_signedSweep (A : StraighteningTrace) (k : ℕ)
    (q : LiftedCurve) (hModel : A.IsTerminalCurve k q)
    (hDisplacement : A.HasTerminalDisplacement q) :
    q.primitiveIntegral A.primitiveCoefficient + A.signedLimit = A.signedSweep k := by
  cases A with
  | axial c ell R hR =>
    change q.primitiveIntegral (fermiPrimitiveCoefficient ell) -
      c.primitiveIntegral (fermiPrimitiveCoefficient ell) =
      c.signedSweepArea (fun r => ell * Real.cosh r) (R k)
    rw [primitiveIntegral_const_radius q _ _ hModel,
      c.signedSweepArea_eq (fermiPrimitiveCoefficient ell) _
        (fun r => (Real.hasDerivAt_sinh r).const_mul ell) (continuous_const.mul Real.continuous_cosh)]
    congr 1
    unfold fermiPrimitiveCoefficient
    rw [mul_right_comm, hDisplacement, mul_right_comm]
  | cusp c R hR =>
    change q.primitiveIntegral (fun r => Real.exp (-r)) -
      c.primitiveIntegral (fun r => Real.exp (-r)) =
      c.signedSweepArea (fun r => -Real.exp (-r)) (R k)
    rw [primitiveIntegral_const_radius q _ _ hModel, hDisplacement,
      c.logHeight_signedSweepArea_eq]
  | contractible c terminal hc htc hShort =>
    change q = terminal k at hModel
    subst q
    simp only [primitiveCoefficient, signedLimit, signedSweep, sub_eq_add_neg]

theorem tendsto_signedSweep (trace : StraighteningTrace) :
    Tendsto (fun k => trace.signedSweep k) atTop (𝓝 trace.signedLimit) := by
  cases trace with
  | axial c ell R hR => exact (c.tendsto_fermi_signedSweepArea ell).comp hR
  | cusp c R hR => exact c.tendsto_logHeight_signedSweepArea.comp hR
  | contractible c terminal hc ht hShort =>
    have hSmall : Tendsto (fun k => (terminal k).primitiveIntegral (fun r => Real.exp (-r)))
        atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ hShort
      exact Eventually.of_forall (fun k => (terminal k).abs_logHeightPrimitiveIntegral_le)
    simpa only [signedSweep, signedLimit, zero_sub] using
      hSmall.sub_const (c.primitiveIntegral (fun r => Real.exp (-r)))

theorem abs_signedLimit_le_originalSpeedIntegral (trace : StraighteningTrace) :
    |trace.signedLimit| ≤ trace.originalSpeedIntegral := by
  cases trace with
  | axial c ell R hR =>
    simpa only [signedLimit, originalSpeedIntegral, abs_neg] using
      c.abs_fermiPrimitiveIntegral_le ell
  | cusp c R hR =>
    simpa only [signedLimit, originalSpeedIntegral, abs_neg] using
      c.abs_logHeightPrimitiveIntegral_le
  | contractible c terminal hc ht hShort =>
    simpa only [signedLimit, originalSpeedIntegral, abs_neg] using
      c.abs_logHeightPrimitiveIntegral_le

end StraighteningTrace

/-- The smaller-side estimate from actual area convergence and the finite
signed sweep identity. The three terminal models determine all length
charges, including the zero endpoint terms. -/
theorem smaller_side_area_from_signed_sweeps {X : Type*} [MeasurableSpace X]
    {ι : Type*} [Fintype ι] (μ : Measure X) (old new : Set X) (side : ℕ → Set X)
    (trace : ι → StraighteningTrace) (orientation : ι → ℝ)
    (hOrientation : ∀ i, |orientation i| = 1)
    (hArea : Tendsto (fun k => μ.real (side k)) atTop (𝓝 (μ.real new)))
    (hTransport : ∀ k, μ.real (side k) - μ.real old = ∑ i, orientation i * (trace i).signedSweep k) :
    min (μ.real old) (μ.real univ - μ.real old) - ∑ i, (trace i).originalSpeedIntegral ≤
      min (μ.real new) (μ.real univ - μ.real new) := by
  apply smaller_side_area_after_straightening (fun i => (trace i).originalSpeedIntegral)
    (fun i => orientation i * (trace i).signedLimit)
  · have hSweep : Tendsto (fun k => ∑ i, orientation i * (trace i).signedSweep k) atTop
        (𝓝 (∑ i, orientation i * (trace i).signedLimit)) :=
      tendsto_finsetSum _ (fun i _ => (trace i).tendsto_signedSweep.const_mul _)
    exact tendsto_nhds_unique (hArea.sub_const _) (by simpa only [hTransport] using hSweep)
  · intro i
    rw [abs_mul, hOrientation i, one_mul]
    exact (trace i).abs_signedLimit_le_originalSpeedIntegral

end WP.Spectral.RelativeGeodesic
