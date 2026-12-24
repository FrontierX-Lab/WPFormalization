import Papers.WP.Proof.Spectral.Funnel.Energy.K20HarnackRadial

/-! Integrating the literal angular means over nested balls upstairs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.AmbientSpectral
open WP.V5.Local WP.V5.Local.Representation WP.Geometry.HyperbolicModel.Axial
open scoped UpperHalfPlane MatrixGroups Topology ContDiff ENNReal

namespace WP.V5.Spectral.FunnelModes.Harnack

variable {β : ℝ} {f : ℍ → ℝ}

/-- Our angular integral runs from zero to π in frame coordinates. -/
def Centered (P : Mean β) (f : ℍ → ℝ) (z : ℍ) : Prop :=
  ∀ t : ℝ, P.m t = ∫ θ in Icc 0 Real.pi, f (modelFrame (z, θ) • axis t)

theorem Centered.zero {z : ℍ} {P : Mean β} (hz : Centered P f z) :
    P.m 0 = Real.pi * f z := by
  have hA : axis 0 = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext_re_im <;> simp [UpperHalfPlane.I_re, UpperHalfPlane.I_im]
  have hF (θ : ℝ) : modelFrame (z, θ) • axis 0 = z := by
    rw [hA, modelFrame, mul_smul, WP.V5.RootedHolonomy.psl_mk_smul,
      WP.V5.RootedHolonomy.psl_mk_smul, rotation_smul_I]
    exact UpperHalfPlane.toSL2R_smul_I z
  rw [hz 0]
  simp only [hF, setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]

theorem Centered.mass {z : ℍ} {P : Mean β} (hz : Centered P f z)
    (hc : Continuous f) {r : ℝ} (hr : 0 ≤ r) :
    (∫ y in ball z r, f y) = 2 * P.mass r := by
  let a := UpperHalfPlane.toSL2R z
  have ha : a • UpperHalfPlane.I = z := UpperHalfPlane.toSL2R_smul_I z
  have hMP : MeasurePreserving (fun y : ℍ => a • y) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ a) volume
  have hEq : (∫ y in ball z r, f y) = ∫ y in ball UpperHalfPlane.I r, f (a • y) := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← hMP.integral_comp (measurableEmbedding_const_smul a) ((ball z r).indicator f)]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    have hy : a • y ∈ ball z r ↔ y ∈ ball UpperHalfPlane.I r := by
      rw [mem_ball, mem_ball, ← ha, (isometry_smul ℍ a).dist_eq]
    by_cases h : y ∈ ball UpperHalfPlane.I r
    · exact (indicator_of_mem (hy.mpr h) f).trans
        (indicator_of_mem h (fun x => f (a • x))).symm
    · exact (indicator_of_notMem (mt hy.mp h) f).trans
        (indicator_of_notMem h (fun x => f (a • x))).symm
  have hJ : Continuous (fun y : ℍ => f (a • y)) := hc.comp (continuous_const_smul a)
  rw [hEq, integral_ball_I_eq_frame_polar hJ hr,
    Mean.mass, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  have hF (θ : ℝ) : a • (rotation θ • axis t) = modelFrame (z, θ) • axis t := by
    simp only [modelFrame, mul_smul, WP.V5.RootedHolonomy.psl_mk_smul, a]
  simp only [hz t, hF, rotationAngleLaw, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.pi_pos.le, integral_Ico_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, smul_eq_mul]
  field_simp

theorem compare_centers {z q : ℍ} {P Q : Mean β} (hz : Centered P f z)
    (hq : Centered Q f q) (hβ : 0 ≤ β) (hc : Continuous f) (hp : ∀ y, 0 < f y) :
    f z ≤ Real.exp (2 * dist z q) * f q := by
  let r := Real.log 4
  have hr : 0 < r := Real.log_pos (by norm_num)
  have hi : IntegrableOn f (ball q (r + dist z q)) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall q (r + dist z q))).mono_set
      ball_subset_closedBall
  have hsub : ball z r ⊆ ball q (r + dist z q) := by
    intro y hy
    exact mem_ball.mpr ((dist_triangle y z q).trans_lt (add_lt_add_left (mem_ball.mp hy) _))
  have h := setIntegral_mono_set hi (ae_of_all _ fun y => (hp y).le) (ae_of_all _ @hsub)
  rw [hz.mass hc hr.le, hq.mass hc (by positivity)] at h
  have h' := Mean.compare P Q hβ (@dist_nonneg ℍ _ z q) (le_of_mul_le_mul_left h (by norm_num))
  rw [hz.zero, hq.zero, mul_left_comm] at h'
  exact le_of_mul_le_mul_left h' Real.pi_pos

end WP.V5.Spectral.FunnelModes.Harnack
