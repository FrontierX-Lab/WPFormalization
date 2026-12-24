import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBrownianRadialSource
import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeRawFromProjected
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteMesoscopicRawLimit

/-! Use the same ordinary physical root, coherent lift and Borel full
area on both original WP sources of Theorem 21.1. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
open MeasureTheory Set Filter Metric WP.V5.MeasuredGeometry
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Brownian

open TangentCoding
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.SurfaceRooting
open WP.V5.Local.TupleIntegral WP.V5.Local.AreaRootedClasses WP.V5.Local.QuotientClassBorel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicModel hiding OrbitSurface

/-- The original lifted and native descriptions carry the same full
surface, physical point and uncut area. -/
theorem lifted_fullAreaProper_eq_rootedNativeClass (C : QuotientClassicalGeometry)
    (G : SurfaceGroup) (l : SL2Lift (Deck G))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (z : ℍ) :
    toProperGHP (fullAreaProper l.group (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z)) =
      toProperGHP (quotientPointedAt C G (projection G z)) := by
  let X := fullAreaProper l.group (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z)
  let Y := quotientPointedAt C G (projection G z)
  let e : X ≃ᵢ Y := liftIsometryEquiv G l (C.geometry G)
  exact Quot.sound ⟨e,rfl,(actual_lift_area_preserving G l).map_eq⟩

/-- The raw weak GP conclusion on the native measured class reads the
radial law and exponent of the exact lifted original hyperbolic areas. -/
theorem actual_rooted_profile_of_original_raw_weak
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ωlimit : Type*} [MeasurableSpace Ωlimit]
    (C : QuotientClassicalGeometry) (P : ∀ n, ProbabilityMeasure (Ω n)) (Q : ProbabilityMeasure Ωlimit)
    (G : ∀ n, Ω n → SurfaceGroup) (hG : ∀ n, Measurable (G n))
    (z : ∀ n, Ω n → ℍ) (hz : ∀ n, Measurable (z n))
    (l : ∀ n ω, SL2Lift (Deck (G n ω)))
    [∀ n ω, DiscreteTopology (l n ω).group] [∀ n ω, IsCancelSMul (l n ω).group ℍ]
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop)
    (plane : Ωlimit → NonnegativeProperPlanePaths) (hPlane : Measurable plane)
    (hAC : ∀ ω, PlaneRadialAbsoluteContinuity (plane ω)) :
    let rawClass (n : ℕ) (ω : Ω n) := toProperGHP (quotientPointedAt C (G n ω) (projection (G n ω) (z n ω)))
    let scaledReadout (n : ℕ) := properGHPToGP ∘ properGHPRescale (L n)⁻¹
      (inv_pos.mpr (hL n)) ((vWP * (L n)^4)⁻¹).toNNReal ∘ rawClass n
    Tendsto (fun n => (P n).map (scaledReadout n)) atTop
      (𝓝 (Q.map (fun ω => toProperGP (labelledPlane (plane ω).val)))) →
    let Γ (n : ℕ) (ω : Ω n) := (l n ω).group
    let o (n : ℕ) (ω : Ω n) := WP.Geometry.HyperbolicModel.OrbitSurface.projection (Γ n ω) (z n ω)
    let Y (ω : Ωlimit) := labelledPlane (plane ω).val
    let hNull := fun ω => labelledPlane_null_sphere_of_radial_absCont (plane ω).val (hAC ω)
    Tendsto (fun n => (P n).map (fun ω =>
      WP.Geometry.HyperbolicModel.OrbitSurface.fullAreaProfile (Γ n ω) (o n ω) (L n) vWP))
      atTop (𝓝 (Q.map (fun ω => properLimitAreaProfile (Y ω) (hNull ω)))) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => (P n).toMeasure {ω | ε ≤ |Real.log ((WP.Geometry.HyperbolicModel.OrbitSurface.area (Γ n ω) (closedBall (o n ω) (L n))).toReal) /
        Real.log (L n)-4|}) atTop (𝓝 0) := by
  intro rawClass scaledReadout hWeak Γ o Y hNull
  have hClass (n : ℕ) : Measurable (rawClass n) := by
    let f (ω : Ω n) := (G n ω,(z n ω,(0:ℝ)))
    have hf : Measurable f := (hG n).prodMk ((hz n).prodMk measurable_const)
    have h := (measurable_quotientClass_proved C).comp (measurable_coordinateSurface.comp hf)
    change Measurable (fun ω => quotientClass C (reframedSurface (G n ω) (modelFrame (z n ω,0)))) at h
    simpa only [quotientClass_modelFrame_eq_rootAt] using h
  have hObs (n : ℕ) : (fun ω => toProperGP (scaledFullAreaProper (Γ n ω) (o n ω) (L n) (hL n))) =
      scaledReadout n := by
    funext ω
    have he := lifted_fullAreaProper_eq_rootedNativeClass C (G n ω) (l n ω) (z n ω)
    change toProperGHP (fullAreaProper (Γ n ω) (o n ω)) = rawClass n ω at he
    change toProperGP (scaledFullAreaProper (Γ n ω) (o n ω) (L n) (hL n)) =
      properGHPToGP (properGHPRescale (L n)⁻¹ (inv_pos.mpr (hL n))
        ((vWP*(L n)^4)⁻¹).toNNReal (rawClass n ω))
    rw [←he,properGHPRescale_mk,properGHPToGP_mk]
    rfl
  have hR (n : ℕ) : Measurable (scaledReadout n) :=
    continuous_properGHPToGP.measurable.comp ((measurable_properGHPRescale _ _ _).comp (hClass n))
  have hObsMeas (n : ℕ) : Measurable (fun ω : Ω n =>
      toProperGP (scaledFullAreaProper (Γ n ω) (o n ω) (L n) (hL n))) := (hObs n).symm ▸ hR n
  have hWeak' : Tendsto (fun n => (P n).map (fun ω =>
      toProperGP (scaledFullAreaProper (Γ n ω) (o n ω) (L n) (hL n)))) atTop
      (𝓝 (Q.map (fun ω => toProperGP (labelledPlane (plane ω).val)))) := by
    simpa only [hObs] using hWeak
  obtain ⟨hProfile,hExponent⟩ :=
    actual_brownian_plane_profile_of_borel_localGP_laws P Q Γ o L hL hScale plane hPlane hAC hObsMeas hWeak'
  let profile (n : ℕ) (ω : Ω n) :=
    WP.Geometry.HyperbolicModel.OrbitSurface.fullAreaProfile (Γ n ω) (o n ω) (L n) vWP
  let limit (ω : Ωlimit) := properLimitAreaProfile (Y ω) (hNull ω)
  have hProf (n : ℕ) : Measurable (profile n) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro r
    exact (measurable_actual_ball_mass_of_borel_localGP (Γ n) (o n) (L n) (hL n)
      (hObsMeas n) r).div_const _
  have hLim : Measurable limit := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro r
    exact ENNReal.measurable_toReal.comp ((Measurable.of_uncurry_right
      (f := planeClosedBallArea) measurable_planeClosedBallArea (y := (r:ℝ))).comp hPlane)
  exact ⟨((WP.Probability.lawConverges_iff_tendstoInDistribution
    (fun n => (P n).toMeasure) profile Q.toMeasure limit (fun n => (hProf n).aemeasurable)
      hLim.aemeasurable).mp hProfile).tendsto,hExponent⟩

end WP.V5.Brownian
