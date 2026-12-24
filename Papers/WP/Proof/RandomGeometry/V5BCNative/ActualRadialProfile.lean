import Papers.WP.Proof.Geometry.ProperRadialAreaProfile
import Papers.WP.Proof.Geometry.V5PointedMeasured
import Papers.WP.Proof.RandomGeometry.V5BrownianProfileStatements
import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticClosure.BadTransportNumeric

/-! The profile and exponent conclusion of Corollary 21.2 after the
finite-radius law transfer from Theorem 21.1. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace WP.V5.Brownian

open WP.Geometry.HyperbolicModel WP.V5.MeasuredGeometry
open Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology UpperHalfPlane MatrixGroups

/-- The limit profile is evaluated on the given measured space itself. -/
def properLimitAreaProfile (Y : ProperPointedMeasured)
    (hNull : ∀ r : ℝ, Y.measure (sphere Y.root r) = 0) : C(ℝ≥0,ℝ) :=
  ⟨fun r => (Y.measure (closedBall Y.root (r:ℝ))).toReal,
    (continuous_real_closedBall_mass_of_sphere_zero Y.measure Y.root hNull).comp continuous_subtype_val⟩

/-- Original hyperbolic prelimit profiles and the measured limit in (21.5).
The hypotheses display the remaining random-source work: measurable ball
mass coordinates, their joint limits, and the null-sphere and positive-mass
properties of the measured limit. -/
theorem actual_radial_profile_and_exponent_of_finite_masses
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ωlimit : Type*} [MeasurableSpace Ωlimit]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Ωlimit) [IsProbabilityMeasure Q]
    (Γ : (n : ℕ) → Ω n → Subgroup SL(2,ℝ))
    [∀ n ω, DiscreteTopology (Γ n ω)] [∀ n ω, IsCancelSMul (Γ n ω) ℍ]
    (o : (n : ℕ) → (ω : Ω n) → OrbitSurface (Γ n ω))
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop)
    (Y : Ωlimit → ProperPointedMeasured)
    (hNull : ∀ (ω : Ωlimit) (r : ℝ), (Y ω).measure (sphere (Y ω).root r) = 0)
    (hPos : ∀ᵐ ω ∂Q, 0 < ((Y ω).measure (closedBall (Y ω).root 1)).toReal)
    (hMass : ∀ (n : ℕ) (r : ℝ≥0), Measurable (fun ω : Ω n =>
      (OrbitSurface.area (Γ n ω) (closedBall (o n ω) (L n*r))).toReal))
    (hLimit : ∀ r : ℝ≥0, Measurable (fun ω : Ωlimit =>
      ((Y ω).measure (closedBall (Y ω).root (r:ℝ))).toReal))
    (hFinite : ∀ (d : ℕ) (times : Fin d → ℝ≥0),
      WP.Probability.LawConverges P (fun n ω i =>
        (OrbitSurface.area (Γ n ω) (closedBall (o n ω) (L n*times i))).toReal / (vWP*(L n)^4))
        Q (fun ω i => ((Y ω).measure (closedBall (Y ω).root (times i:ℝ))).toReal)) :
    WP.Probability.LawConverges P (fun n ω => OrbitSurface.fullAreaProfile (Γ n ω) (o n ω) (L n) vWP)
      Q (fun ω => properLimitAreaProfile (Y ω) (hNull ω)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => P n {ω | ε ≤ |Real.log ((OrbitSurface.area (Γ n ω) (closedBall (o n ω) (L n))).toReal) /
        Real.log (L n)-4|}) atTop (𝓝 0) := by
  let V : (n : ℕ) → Ω n → C(ℝ≥0,ℝ) := fun n ω =>
    OrbitSurface.fullAreaProfile (Γ n ω) (o n ω) (L n) vWP
  let Z : Ωlimit → C(ℝ≥0,ℝ) := fun ω => properLimitAreaProfile (Y ω) (hNull ω)
  have hv := AnalyticClosure.actual_vWP_pos
  have hV (n : ℕ) : Measurable (V n) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro r
    exact (hMass n r).div_const _
  have hZ : Measurable Z := ContinuousMap.measurable_iff_eval.mpr hLimit
  have hLaw : WP.Probability.LawConverges P V Q Z := monotone_profile_law_upgrade
    P Q V Z (fun n => (hV n).aemeasurable) hZ.aemeasurable
    (fun n => Eventually.of_forall fun ω => OrbitSurface.fullAreaProfile_monotone
      (Γ n ω) (o n ω) (hL n).le hv.le) hFinite
  refine ⟨hLaw,?_⟩
  let M : (n : ℕ) → Ω n → ℝ := fun n ω =>
    (OrbitSurface.area (Γ n ω) (closedBall (o n ω) (L n))).toReal
  have hM (n : ℕ) : AEMeasurable (M n) (P n) := by
    simpa only [M,NNReal.coe_one,mul_one] using (hMass n 1).aemeasurable
  have hAtOne := WP.Probability.lawConverges_continuous_comp P V Q Z
    (fun f : C(ℝ≥0,ℝ) => f 1) (continuous_eval_const _ ) hLaw
  have hNorm : WP.Probability.LawConverges P (fun n ω => M n ω / (vWP*(L n)^4))
      Q (fun ω => (Z ω) 1) := by
    simpa only [V,OrbitSurface.fullAreaProfile_apply,M,NNReal.coe_one,mul_one] using hAtOne
  exact volume_log_exponent P Q M (fun ω => (Z ω) 1) hM (hLimit 1).aemeasurable
    (Eventually.of_forall fun n => Eventually.of_forall fun ω =>
      ENNReal.toReal_pos (OrbitSurface.area_closedBall_pos (Γ n ω) (o n ω) (hL n)).ne'
        (OrbitSurface.area_closedBall_ne_top (Γ n ω) (o n ω) (L n)))
    (by simpa only [Z,properLimitAreaProfile,ContinuousMap.coe_mk,NNReal.coe_one] using hPos)
    L hScale vWP hv hNorm

end WP.V5.Brownian
