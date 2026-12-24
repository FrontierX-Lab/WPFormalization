import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.Factor
import Papers.WP.Proof.Geometry.ActualPositiveCuspDisk.ActualInverse
import Papers.WP.Proof.Geometry.ActualCuspDisk.Planar
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.FilledTopology

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledCapWeight
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspDisk WP.V5.Spectral.PositiveCuspDisk
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk WP.V5.Local.ConformalWitness.CuspDiskFamily
open Set Filter
open scoped _root_.Topology

abbrev capRadius : ℝ := cuspDiskRadius normInnerCut
lemma capRadius_positive : 0 < capRadius := cuspDiskRadius_pos _

/-- The scalar coefficient in the ORIGINAL, unshrunk stock center chart.
It includes the exact fixed rescaling from the physical cap coordinate. -/
def centerWeight (z : ℂ) : ℝ := diskFactor capCircumference (z/(capRadius:ℂ))/capRadius^2

lemma centerWeight_positive (z : ℂ) : 0 < centerWeight z :=
  div_pos (diskFactor_positive capCircumference_pos _) (sq_pos_of_pos capRadius_positive)

lemma stock_radius_ratio : fillRadius/capRadius = Real.exp (Real.pi/capCircumference) := by
  dsimp only [fillRadius,capRadius]
  rw [←physical_cut_radius fillCut fillCut_pos,←physical_cut_radius normInnerCut normInnerCut_pos,
    ←Real.exp_sub]
  change Real.exp (-2*Real.pi*uniformHeight (1/8:ℝ)-(-2*Real.pi*uniformHeight normInnerCut)) = _
  rw [normInnerCut_height]
  congr 1
  unfold capCircumference uniformHeight
  field_simp
  ring

private lemma diskFactor_smooth_wide {b : ℝ} (hb : 0 < b) {z : ℂ}
    (hz : ‖z‖ ≤ Real.exp (Real.pi/b)) : ContDiffAt ℝ (⊤:ℕ∞) (diskFactor b) z := by
  by_cases h0 : z = 0
  · rw [h0]
    exact diskFactor_smooth_zero hb
  have hlog : Real.log ‖z‖ ≤ Real.pi/b :=
    (Real.log_le_iff_le_exp (norm_pos_iff.mpr h0)).mpr hz
  have hheight : -(1/(2*b)) ≤ diskHeight z := by
    unfold diskHeight
    apply (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
    have he : -(1/(2*b))*(2*Real.pi) = -(Real.pi/b) := by field_simp
    rw [he]
    exact neg_le_neg hlog
  have hden : 0 < 1+b*diskHeight z := by
    have hh := mul_le_mul_of_nonneg_left hheight hb.le
    have he : b*(-(1/(2*b))) = -(1/2:ℝ) := by field_simp
    rw [he] at hh
    linarith
  have hn : ContDiffAt ℝ (⊤:ℕ∞) (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ h0
  have hh : ContDiffAt ℝ (⊤:ℕ∞) diskHeight z := (hn.log (norm_ne_zero_iff.mpr h0)).neg.div_const _
  have hd : ContDiffAt ℝ (⊤:ℕ∞)
      (fun w : ℂ => (CuspDisk.density b (diskHeight w))^2/((2*Real.pi)^2*‖w‖^2)) z :=
    (((density_smooth_at b (diskHeight z) hden.ne').comp z hh).pow 2).div
      (contDiffAt_const.mul (hn.pow 2)) (by positivity [norm_pos_iff.mpr h0])
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds h0] with w hw
  exact ite_eq_right hw

/-- REAL C-infinity across the WHOLE original closed stock disk, including
its filled center and the genuine original outer boundary. -/
theorem centerWeight_smoothAt (z : ℂ) (hz : ‖z‖ ≤ fillRadius) :
    ContDiffAt ℝ (⊤:ℕ∞) centerWeight z := by
  have hnorm : ‖z/(capRadius:ℂ)‖ ≤ Real.exp (Real.pi/capCircumference) := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg capRadius_positive.le,←stock_radius_ratio]
    exact div_le_div_of_nonneg_right hz capRadius_positive.le
  exact ((diskFactor_smooth_wide capCircumference_pos hnorm).comp z
    (contDiffAt_id.div_const _)).div_const _

/-- Fixed positive bounds for the SAME entire stock chart, selected
before every surface, cusp label and frame. -/
theorem fixed_centerWeight_bounds : ∃m M : ℝ, 0 < m ∧ 0 < M ∧
    ∀z : ℂ, ‖z‖ ≤ fillRadius → m ≤ centerWeight z ∧ centerWeight z ≤ M := by
  have hc : ContinuousOn centerWeight (Metric.closedBall (0:ℂ) fillRadius) := by
    intro z hz
    exact (centerWeight_smoothAt z (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)).continuousAt.continuousWithinAt
  have hn : (Metric.closedBall (0:ℂ) fillRadius).Nonempty := ⟨0,by simp [le_of_lt (cuspDiskRadius_pos fillCut)]⟩
  obtain ⟨lo,hlo,hmin⟩ := (isCompact_closedBall (0:ℂ) fillRadius).exists_isMinOn hn hc
  obtain ⟨hi,hhi,hmax⟩ := (isCompact_closedBall (0:ℂ) fillRadius).exists_isMaxOn hn hc
  exact ⟨centerWeight lo,centerWeight hi,centerWeight_positive _,centerWeight_positive _,
    fun z hz => ⟨hmin (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz),
      hmax (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)⟩⟩
end WP.V5.Spectral.FilledCapWeight
