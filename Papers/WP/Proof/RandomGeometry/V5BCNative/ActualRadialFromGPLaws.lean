import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBrownianPlaneProfile
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRawProperLaw
import Papers.WP.Proof.Probability.SequentialReadout
import Papers.WP.Proof.Geometry.ProperGPBallMass

/-! Read the original radial profile from the actual weak local GP law,
using the original Brownian plane sample to evaluate its natural area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open MeasureTheory Set Filter Metric WP.V5.MeasuredGeometry
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Brownian

open TangentCoding WP.Geometry.HyperbolicModel

/-- The distributional raw local GP conclusion identifies all finite
radial area coordinates of the same old surfaces. A Brownian-plane
limit supplies the original continuous profile and logarithmic exponent. -/
theorem actual_brownian_plane_profile_of_localGP_laws
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ωlimit : Type*} [MeasurableSpace Ωlimit]
    (P : ∀ n, ProbabilityMeasure (Ω n)) (Q : ProbabilityMeasure Ωlimit)
    (Γ : ∀ n, Ω n → Subgroup SL(2,ℝ))
    [∀ n ω, DiscreteTopology (Γ n ω)] [∀ n ω, IsCancelSMul (Γ n ω) ℍ]
    (o : ∀ n ω, OrbitSurface (Γ n ω))
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop)
    (plane : Ωlimit → NonnegativeProperPlanePaths) (hPlane : Measurable plane)
    (hAC : ∀ ω, let Z := labelledPlane (plane ω).val
      (Z.measure.map (fun x : Z => dist x Z.root)) ≪ (volume : Measure ℝ))
    (hMass : ∀ (n : ℕ) (r : ℝ≥0), Measurable (fun ω : Ω n =>
      (OrbitSurface.area (Γ n ω) (closedBall (o n ω) (L n*r))).toReal))
    (hRaw : ∀ n, Measurable (fun ω : Ω n => toProperGP (scaledFullAreaProper (Γ n ω) (o n ω) (L n) (hL n)))) :
    Tendsto (fun n => (P n).map (fun ω => toProperGP (scaledFullAreaProper (Γ n ω) (o n ω) (L n) (hL n))))
      atTop (𝓝 (Q.map (fun ω => toProperGP (labelledPlane (plane ω).val)))) →
    let Y (ω : Ωlimit) := labelledPlane (plane ω).val
    let hNull := fun ω => labelledPlane_null_sphere_of_radial_absCont (plane ω).val (hAC ω)
    WP.Probability.LawConverges (fun n => (P n).toMeasure)
      (fun n ω => OrbitSurface.fullAreaProfile (Γ n ω) (o n ω) (L n) vWP)
      Q.toMeasure (fun ω => properLimitAreaProfile (Y ω) (hNull ω)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => (P n).toMeasure {ω | ε ≤ |Real.log ((OrbitSurface.area (Γ n ω) (closedBall (o n ω) (L n))).toReal) /
        Real.log (L n)-4|}) atTop (𝓝 0) := by
  intro hWeak Y hNull
  let _ : MetricSpace ProperGP := properGPClassMetric
  let X (n : ℕ) (ω : Ω n) := scaledFullAreaProper (Γ n ω) (o n ω) (L n) (hL n)
  have hLimitClass : Measurable (fun ω : Ωlimit => toProperGP (Y ω)) :=
    continuous_properGHPToGP.measurable.comp (measurable_nonnegative_labelledPlane_proper.comp hPlane)
  have hPos : ∀ᵐ ω ∂Q.toMeasure, 0 < ((Y ω).measure (closedBall (Y ω).root 1)).toReal :=
    ae_of_all _ (fun ω => labelledPlane_closedBall_area_pos (plane ω).val zero_lt_one)
  have hLimit (r : ℝ≥0) :
      Measurable (fun ω : Ωlimit => ((Y ω).measure (closedBall (Y ω).root (r:ℝ))).toReal) := by
    let f (w : NonnegativeProperPlanePaths) := planeClosedBallArea w (r:ℝ)
    have hf : Measurable f := Measurable.of_uncurry_right
      (f := planeClosedBallArea) measurable_planeClosedBallArea
    exact ENNReal.measurable_toReal.comp (hf.comp hPlane)
  apply actual_radial_profile_and_exponent_of_finite_masses
    (fun n => (P n).toMeasure) Q.toMeasure Γ o L hL hScale Y hNull hPos hMass hLimit
  intro d times
  let f (n : ℕ) (ω : Ω n) (i : Fin d) :=
    (OrbitSurface.area (Γ n ω) (closedBall (o n ω) (L n * times i))).toReal / (vWP*(L n)^4)
  let g (ω : Ωlimit) (i : Fin d) := ((Y ω).measure (closedBall (Y ω).root (times i:ℝ))).toReal
  have hf (n : ℕ) : Measurable (f n) := measurable_pi_iff.mpr fun i => (hMass n (times i)).div_const _
  have hg : Measurable g := measurable_pi_iff.mpr fun i => hLimit (times i)
  have hFinite := WP.Probability.probability_tendsto_of_sequential_readout_on_source P
    (fun n ω => toProperGP (X n ω)) f hRaw hf (fun _ => univ)
    (by simpa only [compl_univ,measure_empty] using tendsto_const_nhds (x := (0:ℝ≥0∞)))
    Q (fun ω => toProperGP (Y ω)) g hLimitClass hg hWeak
    (ae_of_all _ (fun ω k _ sample _ hClass => by
      have hGP : Tendsto (fun j => localGP (X (k j) (sample j)) (Y ω)) atTop (𝓝 0) := by
        apply (tendsto_iff_dist_tendsto_zero.mp hClass).congr
        intro j
        change localGPDistance (toProperGP (X (k j) (sample j))) (toProperGP (Y ω)) = _
        exact ProperGPSupport.properGP_representative_inf_eq _ _
      apply tendsto_pi_nhds.mpr
      intro i
      by_cases hr : 0 < times i
      · have hN : NullRadialBoundary (Y ω).toPointedMeasured (times i) := hNull ω _
        have h := proper_ball_mass_tendsto_of_localGP
          (fun j => X (k j) (sample j)) (Y ω) hGP (times i) hr hN
        apply h.congr
        intro j
        have hEq := scaledFullAreaProper_ball_mass (Γ (k j) (sample j)) (o (k j) (sample j))
          (L (k j)) (hL (k j)) (times i)
        exact hEq.trans (OrbitSurface.fullAreaProfile_apply (Γ (k j) (sample j))
          (o (k j) (sample j)) (L (k j)) vWP (times i))
      · have he : times i = 0 := le_antisymm (not_lt.mp hr) zero_le
        have hZ₀ : g ω i = 0 := by
          have hZ : (Y ω).measure (sphere (Y ω).root 0) = 0 := hNull ω 0
          rw [sphere_zero] at hZ
          simp only [g,he,NNReal.coe_zero,closedBall_zero,hZ,ENNReal.toReal_zero]
        rw [hZ₀]
        apply tendsto_const_nhds.congr
        intro j
        simp only [f,he,NNReal.coe_zero,mul_zero,OrbitSurface.area_closedBall_eq_ball,ball_zero,
          measure_empty,ENNReal.toReal_zero,zero_div]))
  exact (WP.Probability.lawConverges_iff_tendstoInDistribution
    (fun n => (P n).toMeasure) f Q.toMeasure g (fun n => (hf n).aemeasurable) hg.aemeasurable).mpr
    ⟨fun n => (hf n).aemeasurable,hg.aemeasurable,hFinite⟩

/-- The native measurable rooted GP class already determines the actual
uncut area of every ball of the same quotient. No separate joint
measurability of the original volume is needed. -/
theorem measurable_actual_ball_mass_of_borel_localGP {Ω : Type*} [MeasurableSpace Ω]
    (Γ : Ω → Subgroup SL(2,ℝ)) [∀ ω, DiscreteTopology (Γ ω)] [∀ ω, IsCancelSMul (Γ ω) ℍ]
    (o : ∀ ω, OrbitSurface (Γ ω)) (L : ℝ) (hL : 0 < L)
    (hRaw : Measurable (fun ω => toProperGP (scaledFullAreaProper (Γ ω) (o ω) L hL)))
    (r : ℝ≥0) :
    Measurable (fun ω => (OrbitSurface.area (Γ ω) (closedBall (o ω) (L*r))).toReal) := by
  have hv : vWP * L^4 ≠ 0 := (mul_pos AnalyticClosure.actual_vWP_pos (pow_pos hL 4)).ne'
  have h := ((measurable_properGPClosedBallMass r).comp hRaw).mul_const (vWP*L^4)
  have hEq : (fun ω => properGPClosedBallMass r (toProperGP (scaledFullAreaProper (Γ ω) (o ω) L hL)) *
        (vWP*L^4)) = (fun ω => (OrbitSurface.area (Γ ω) (closedBall (o ω) (L*r))).toReal) := by
    funext ω
    rw [properGPClosedBallMass_toProperGP,scaledFullAreaProper_ball_mass,OrbitSurface.fullAreaProfile_apply,
      div_mul_cancel₀ _ hv]
  rw [←hEq]
  exact h

/-- The radial law uses only the existing original GP source and the
original Brownian-plane area hypothesis. The scalar Borel condition is
proved on the same native full-area source. -/
theorem actual_brownian_plane_profile_of_borel_localGP_laws
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ωlimit : Type*} [MeasurableSpace Ωlimit]
    (P : ∀ n, ProbabilityMeasure (Ω n)) (Q : ProbabilityMeasure Ωlimit)
    (Γ : ∀ n, Ω n → Subgroup SL(2,ℝ))
    [∀ n ω, DiscreteTopology (Γ n ω)] [∀ n ω, IsCancelSMul (Γ n ω) ℍ]
    (o : ∀ n ω, OrbitSurface (Γ n ω))
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop)
    (plane : Ωlimit → NonnegativeProperPlanePaths) (hPlane : Measurable plane)
    (hAC : ∀ ω, let Z := labelledPlane (plane ω).val
      (Z.measure.map (fun x : Z => dist x Z.root)) ≪ (volume : Measure ℝ))
    (hRaw : ∀ n, Measurable (fun ω : Ω n => toProperGP (scaledFullAreaProper (Γ n ω) (o n ω) (L n) (hL n)))) :
    Tendsto (fun n => (P n).map (fun ω => toProperGP (scaledFullAreaProper (Γ n ω) (o n ω) (L n) (hL n))))
      atTop (𝓝 (Q.map (fun ω => toProperGP (labelledPlane (plane ω).val)))) →
    let Y (ω : Ωlimit) := labelledPlane (plane ω).val
    let hNull := fun ω => labelledPlane_null_sphere_of_radial_absCont (plane ω).val (hAC ω)
    WP.Probability.LawConverges (fun n => (P n).toMeasure)
      (fun n ω => OrbitSurface.fullAreaProfile (Γ n ω) (o n ω) (L n) vWP)
      Q.toMeasure (fun ω => properLimitAreaProfile (Y ω) (hNull ω)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => (P n).toMeasure {ω | ε ≤ |Real.log ((OrbitSurface.area (Γ n ω) (closedBall (o n ω) (L n))).toReal) /
        Real.log (L n)-4|}) atTop (𝓝 0) := by
  exact actual_brownian_plane_profile_of_localGP_laws P Q Γ o L hL hScale plane hPlane hAC
    (fun n => measurable_actual_ball_mass_of_borel_localGP (Γ n) (o n) (L n) (hL n) (hRaw n)) hRaw

end WP.V5.Brownian
