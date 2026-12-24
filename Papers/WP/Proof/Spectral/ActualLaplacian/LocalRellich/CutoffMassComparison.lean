import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.BallLiftIntegrals
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.QuotientL2Restriction
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.UpperHalfPlaneL2Area
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.LiftLinearity

/-! The original compact quotient mass is controlled by one actual lifted cutoff. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 1500000 in
-- The proof compares the original quotient integral through the lifted height density.
/-- A lower height bound on the compact ball gives a uniform comparison
of distances for the original quotient L² class and the actual cutoff lift. -/
theorem quotient_restricted_mass_le_cutoff_of_lower_height (o : ℍ) (R : ℝ)
    (K : Set (ActualPDE.Surface Γ)) (hKT : K ⊆ closedBall (OrbitSurface.projection Γ o) R)
    (χ : ℂ → ℝ) (hχOne : ∀ z : ℍ, z ∈ closedBall o R → χ (z : ℂ) = 1)
    (a : ℝ) (ha : 0 < a) (haB : ∀ z ∈ closedBall o R, a ≤ (z : ℍ).im) :
    ∀ u v : ActualPDE.Surface Γ → ℂ, Continuous u → Continuous v →
        ∀ (huLp : MemLp u 2 (ActualPDE.surfaceArea Γ))
        (hvLp : MemLp v 2 (ActualPDE.surfaceArea Γ)),
        let F (z : ℂ) := (χ z : ℂ) * ActualPDE.zeroExtendedLift Γ u z
        let G (z : ℂ) := (χ z : ℂ) * ActualPDE.zeroExtendedLift Γ v z
        Continuous F → Continuous G →
        ∀ (hF : MemLp F 2 volume) (hG : MemLp G 2 volume),
          dist (quotientL2Restrict Γ K (huLp.toLp u)) (quotientL2Restrict Γ K (hvLp.toLp v)) ≤
            a⁻¹ * dist (hF.toLp F) (hG.toLp G) := by
  let B := closedBall o R
  let π := OrbitSurface.projection Γ
  let A := ActualPDE.surfaceArea Γ
  intro u v hu hv huLp hvLp F G hFC hGC hF hG
  let m (p : ActualPDE.Surface Γ) := ‖u p - v p‖ ^ 2
  let q (z : ℂ) := ‖F z - G z‖ ^ 2
  have hm : Continuous m := (hu.sub hv).norm.pow 2
  have hq : Measurable q := ((hFC.sub hGC).norm.pow 2).measurable
  have hmInt : Integrable m A :=
    (memLp_two_iff_integrable_sq_norm (huLp.sub hvLp).aestronglyMeasurable).1 (huLp.sub hvLp)
  have hqInt : Integrable q volume :=
    (memLp_two_iff_integrable_sq_norm (hF.sub hG).aestronglyMeasurable).1 (hF.sub hG)
  have hqPos (z : ℂ) : 0 ≤ q z := sq_nonneg _
  have hmPos (p : ActualPDE.Surface Γ) : 0 ≤ m p := sq_nonneg _
  have hqZero (z : ℂ) (hz : z.im ≤ 0) : q z = 0 := by
    simp [q, F, G, ActualPDE.zeroExtendedLift, not_lt_of_ge hz]
  have hOn (z : ℍ) (hz : z ∈ B) : q (z : ℂ) = m (π z) := by
    have hZ : 0 < (z : ℂ).im := z.im_pos
    simp only [q, m, F, G, ActualPDE.zeroExtendedLift, dite_eq_left hZ, hχOne z hz,
      Complex.ofReal_one, one_mul, π]
  have hLower (z : ℍ) (hz : z ∈ B) :
      ENNReal.ofReal (m (π z)) ≤
        ENNReal.ofReal (a⁻¹ ^ 2) * (ENNReal.ofReal (z.im ^ 2) * ENNReal.ofReal (q (z : ℂ))) := by
    rw [← hOn z hz, ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have haZ := pow_le_pow_left₀ ha.le (haB z hz) 2
    have hProd := (one_le_inv_mul₀ (sq_pos_of_pos ha)).mpr haZ
    rw [← inv_pow] at hProd
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (hqPos _) hProd
  have hMain :
      ENNReal.ofReal (∫ p in K, m p ∂A) ≤ ENNReal.ofReal (a⁻¹ ^ 2 * ∫ z, q z) := by
    rw [ofReal_integral_eq_lintegral_ofReal hmInt.integrableOn (ae_of_all _ hmPos),
      ENNReal.ofReal_mul (sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hqInt (ae_of_all _ hqPos)]
    calc
      _ ≤ ∫⁻ p in closedBall (π o) R, ENNReal.ofReal (m p) ∂A :=
        lintegral_mono' (Measure.restrict_mono hKT le_rfl) le_rfl
      _ ≤ ∫⁻ z in B, ENNReal.ofReal (m (π z)) :=
        lintegral_quotient_closedBall_le_lift Γ o R hm.measurable.ennreal_ofReal
      _ ≤ ∫⁻ z in B, ENNReal.ofReal (a⁻¹ ^ 2) *
          (ENNReal.ofReal (z.im ^ 2) * ENNReal.ofReal (q (z : ℂ))) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) isClosed_closedBall.measurableSet] with z hz
        exact hLower z hz
      _ ≤ ∫⁻ z : ℍ, ENNReal.ofReal (a⁻¹ ^ 2) *
          (ENNReal.ofReal (z.im ^ 2) * ENNReal.ofReal (q (z : ℂ))) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        rw [lintegral_const_mul,
          lintegral_upper_y_sq_cancel hq.ennreal_ofReal (fun z hz ↦ by simp [hqZero z hz])]
        exact ((UpperHalfPlane.continuous_im.pow 2).measurable.ennreal_ofReal).mul
          (hq.ennreal_ofReal.comp UpperHalfPlane.measurable_coe)
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← MemLp.toLp_sub, quotientL2Restrict_toLp,
    ← MemLp.toLp_sub]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr ha.le) (norm_nonneg _))).mp
  have hLp := (huLp.sub hvLp).mono_measure (Measure.restrict_le_self (s := K))
  rw [mul_pow, complexLp_norm_sq_eq_integral hLp, complexLp_norm_sq_eq_integral (hF.sub hG)]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hMain

/-- A cutoff equal to one on the upstairs ball controls restricted mass
on its original projected ball. -/
theorem exists_quotient_restricted_mass_le_cutoff (o : ℍ) (R : ℝ)
    (K : Set (ActualPDE.Surface Γ)) (hKT : K ⊆ closedBall (OrbitSurface.projection Γ o) R)
    (χ : ℂ → ℝ) (hχOne : ∀ z : ℍ, z ∈ closedBall o R → χ (z : ℂ) = 1) :
    ∃ a : ℝ, 0 < a ∧
      ∀ u v : ActualPDE.Surface Γ → ℂ, Continuous u → Continuous v →
        ∀ (huLp : MemLp u 2 (ActualPDE.surfaceArea Γ))
        (hvLp : MemLp v 2 (ActualPDE.surfaceArea Γ)),
        let F (z : ℂ) := (χ z : ℂ) * ActualPDE.zeroExtendedLift Γ u z
        let G (z : ℂ) := (χ z : ℂ) * ActualPDE.zeroExtendedLift Γ v z
        Continuous F → Continuous G →
        ∀ (hF : MemLp F 2 volume) (hG : MemLp G 2 volume),
          dist (quotientL2Restrict Γ K (huLp.toLp u)) (quotientL2Restrict Γ K (hvLp.toLp v)) ≤
            a⁻¹ * dist (hF.toLp F) (hG.toLp G) := by
  obtain ⟨a,ha,h⟩ := (isCompact_closedBall o R).exists_forall_le'
    UpperHalfPlane.continuous_im.continuousOn (fun z _ => z.im_pos)
  exact ⟨a,ha,quotient_restricted_mass_le_cutoff_of_lower_height Γ o R K hKT χ hχOne a ha h⟩

/-- The fixed-height comparison for the upstairs ball centered at `I`
has the explicit factor `exp R` from its lowest possible height. -/
theorem quotient_ball_restricted_mass_le_exp_cutoff (R : ℝ)
    (χ : ℂ → ℝ) (hχOne : ∀ z : ℍ, z ∈ closedBall UpperHalfPlane.I R → χ (z : ℂ) = 1)
    (u : ActualPDE.Surface Γ → ℂ) (hu : Continuous u)
    (huLp : MemLp u 2 (ActualPDE.surfaceArea Γ)) :
    let F (z : ℂ) := (χ z : ℂ) * ActualPDE.zeroExtendedLift Γ u z
    Continuous F → ∀ hF : MemLp F 2 volume,
      ‖quotientL2Restrict Γ (closedBall (OrbitSurface.projection Γ UpperHalfPlane.I) R)
        (huLp.toLp u)‖ ≤ Real.exp R * ‖hF.toLp F‖ := by
  intro F hFC hF
  let a := (Real.exp R)⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.exp_pos _)
  have hHeight (z : ℍ) (hz : z ∈ closedBall UpperHalfPlane.I R) : a ≤ z.im := by
    have h := UpperHalfPlane.im_div_exp_dist_le UpperHalfPlane.I z
    rw [UpperHalfPlane.I_im,one_div,dist_comm] at h
    exact ((inv_le_inv₀ (Real.exp_pos R) (Real.exp_pos _)).mpr
      (Real.exp_le_exp.mpr (mem_closedBall.mp hz))).trans h
  let G (z : ℂ) := (χ z : ℂ) * ActualPDE.zeroExtendedLift Γ (0 : ActualPDE.Surface Γ → ℂ) z
  have hG0 : G = 0 := by
    funext z
    simp [G,WP.V5.Stage1.CriticalTrials.zeroExtendedLift_zero Γ]
  have hG : MemLp G 2 (volume : Measure ℂ) := by rw [hG0]; exact MemLp.zero
  have hGLp : hG.toLp G = 0 := by
    apply Lp.ext
    filter_upwards [hG.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with z hz hz'
    rw [hz,hz',hG0]
  have h := quotient_restricted_mass_le_cutoff_of_lower_height Γ UpperHalfPlane.I R _ Subset.rfl
    χ hχOne a ha hHeight u 0 hu continuous_const huLp MemLp.zero hFC
    (show Continuous G by rw [hG0]; exact continuous_const) hF hG
  change _ ≤ a⁻¹ * dist (hF.toLp F) (hG.toLp G) at h
  simpa only [MemLp.toLp_zero,map_zero,dist_zero_right,hGLp,a,inv_inv] using h

end WP.V5.Task2.CriticalMoving.ActualOperator
