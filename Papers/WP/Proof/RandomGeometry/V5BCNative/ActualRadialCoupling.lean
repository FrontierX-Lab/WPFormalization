import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRadialProfile
import Papers.WP.Proof.Geometry.ProperGPBallMass
import Papers.WP.Proof.Geometry.MeasuredScaling.ScaleProper

/-! The full-area observable on the identical scaled proper surface of
(21.4). Theorem 21.1's coupling remains a separate premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace WP.V5.Brownian

open WP.Geometry.HyperbolicModel WP.V5.MeasuredGeometry
open Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology UpperHalfPlane MatrixGroups

/-- The entire actual surface with the original root and area. -/
def fullAreaProper (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : OrbitSurface Γ) : ProperPointedMeasured where
  Carrier := OrbitSurface Γ
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := o
  measure := OrbitSurface.area Γ
  proper := inferInstance
  locallyFinite := inferInstance

/-- The literal scaling in (21.4) including the original constants. -/
def scaledFullAreaProper (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : OrbitSurface Γ) (L : ℝ) (hL : 0 < L) : ProperPointedMeasured :=
  scaleProper L⁻¹ (inv_pos.mpr hL) ((vWP * L^4)⁻¹).toNNReal (fullAreaProper Γ o)

theorem scaledFullAreaProper_ball_mass (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : OrbitSurface Γ) (L : ℝ) (hL : 0 < L) (r : ℝ≥0) :
    let X := scaledFullAreaProper Γ o L hL
    (X.measure (closedBall X.root (r:ℝ))).toReal = OrbitSurface.fullAreaProfile Γ o L vWP r := by
  dsimp only [scaledFullAreaProper]
  rw [scaleProper_closedBall_measure]
  change ((((vWP*L^4)⁻¹).toNNReal : ℝ≥0∞) *
     OrbitSurface.area Γ (closedBall o ((r:ℝ)/L⁻¹))).toReal = _
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,Real.coe_toNNReal _
    (inv_nonneg.mpr (mul_nonneg AnalyticClosure.actual_vWP_pos.le (by positivity))),
    div_inv_eq_mul,OrbitSurface.fullAreaProfile_apply,div_eq_mul_inv,mul_comm (r:ℝ) L,mul_comm]

/-- On an almost sure representation of the actual scaled original full
surfaces, local pointed GP convergence proves the joint finite-radius laws,
the continuous radial law, and the logarithmic volume exponent. -/
theorem actual_radial_profile_and_exponent_of_localGP_coupling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Γ : ℕ → Ω → Subgroup SL(2,ℝ))
    [∀ n ω, DiscreteTopology (Γ n ω)] [∀ n ω, IsCancelSMul (Γ n ω) ℍ]
    (o : (n : ℕ) → (ω : Ω) → OrbitSurface (Γ n ω))
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop)
    (Y : Ω → ProperPointedMeasured)
    (hNull : ∀ (ω : Ω) (r : ℝ), (Y ω).measure (sphere (Y ω).root r) = 0)
    (hPos : ∀ᵐ ω ∂P, 0 < ((Y ω).measure (closedBall (Y ω).root 1)).toReal)
    (hMass : ∀ (n : ℕ) (r : ℝ≥0), Measurable (fun ω : Ω =>
      (OrbitSurface.area (Γ n ω) (closedBall (o n ω) (L n*r))).toReal))
    (hLimit : ∀ r : ℝ≥0, Measurable (fun ω : Ω =>
      ((Y ω).measure (closedBall (Y ω).root (r:ℝ))).toReal))
    (hCoupling : ∀ᵐ ω ∂P, Tendsto (fun n =>
      localGP (scaledFullAreaProper (Γ n ω) (o n ω) (L n) (hL n)) (Y ω)) atTop (𝓝 0)) :
    WP.Probability.LawConverges (fun _ : ℕ => P)
      (fun n ω => OrbitSurface.fullAreaProfile (Γ n ω) (o n ω) (L n) vWP)
      P (fun ω => properLimitAreaProfile (Y ω) (hNull ω)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => P {ω | ε ≤ |Real.log ((OrbitSurface.area (Γ n ω) (closedBall (o n ω) (L n))).toReal) /
        Real.log (L n)-4|}) atTop (𝓝 0) := by
  apply actual_radial_profile_and_exponent_of_finite_masses (fun _ => P) P Γ o L hL hScale Y
    hNull hPos hMass hLimit
  intro d times
  let V := fun n ω i =>
    (OrbitSurface.area (Γ n ω) (closedBall (o n ω) (L n*times i))).toReal / (vWP*(L n)^4)
  let Z := fun ω i => ((Y ω).measure (closedBall (Y ω).root (times i:ℝ))).toReal
  have hV (n : ℕ) : AEMeasurable (V n) P :=
    (measurable_pi_iff.mpr (fun i => (hMass n (times i)).div_const _)).aemeasurable
  have hZ : AEMeasurable Z P := (measurable_pi_iff.mpr (fun i => hLimit (times i))).aemeasurable
  have hAe : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [hCoupling] with ω hω
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases h : 0 < times i
    · have hRad : ContinuousAt (fun s : ℝ => ((Y ω).measure (closedBall (Y ω).root s)).toReal)
          (times i : ℝ) :=
        (continuous_real_closedBall_mass_of_sphere_zero (Y ω).measure (Y ω).root (hNull ω)).continuousAt
      have hT := proper_ball_mass_tendsto_of_localGP_of_continuousAt
        (fun n => scaledFullAreaProper (Γ n ω) (o n ω) (L n) (hL n)) (Y ω) hω
        (times i : ℝ) (show 0 < (times i : ℝ) from h) hRad
      apply hT.congr
      intro n
      exact scaledFullAreaProper_ball_mass (Γ n ω) (o n ω) (L n) (hL n) (times i)
    · have hi : times i = 0 := le_antisymm (le_of_not_gt h) (zero_le)
      have hV₀ (n : ℕ) : V n ω i = 0 := by
        simp only [V,hi,NNReal.coe_zero,mul_zero,OrbitSurface.area_closedBall_eq_ball,ball_zero,
          measure_empty,ENNReal.toReal_zero,zero_div]
      have hZ₀ : Z ω i = 0 := by
        have hb := hNull ω 0
        rw [sphere_zero] at hb
        simp only [Z,hi,NNReal.coe_zero,closedBall_zero,hb,ENNReal.toReal_zero]
      rw [hZ₀]
      exact tendsto_const_nhds.congr (fun n => (hV₀ n).symm)
  exact (WP.Probability.lawConverges_iff_tendstoInDistribution (fun _ => P) V P Z hV hZ).mpr
    (tendstoInDistribution_of_ae_tendsto hV hZ hAe)

end WP.V5.Brownian
