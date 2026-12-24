import Papers.WP.Proof.Geometry.ActualCuspDisk.DensityBound
import Papers.WP.Proof.Geometry.ActualCuspDisk.Radial
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspDisk
open Set Filter
open scoped _root_.Topology

/-- Physical conformal height in the literal punctured unit disk. -/
def diskHeight (z:ℂ):ℝ:=-Real.log ‖z‖/(2*Real.pi)

/-- The actual radial metric factor in z=exp(-2pi(u+i theta)), extended
by its genuine Euclidean value at the filled center. -/
def diskFactor (b:ℝ) (z:ℂ):ℝ:=if z=0 then b^2/(2*Real.pi)^2 else
  (density b (diskHeight z))^2/((2*Real.pi)^2*‖z‖^2)

lemma diskHeight_nonneg {z:ℂ} (hz:‖z‖≤1):0≤diskHeight z:=by
  apply div_nonneg _ (by positivity)
  exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg z) hz)

lemma radius_height_inverse {z:ℂ} (hz:z≠0):
    Real.exp (-2*Real.pi*diskHeight z)=‖z‖:=by
  rw [diskHeight,show -2*Real.pi*(-Real.log ‖z‖/(2*Real.pi))=Real.log ‖z‖ by field_simp]
  exact Real.exp_log (norm_pos_iff.mpr hz)

lemma diskHeight_deep {z:ℂ} (hz:z≠0) (hr:‖z‖≤Real.exp (-4*Real.pi)):
    2≤diskHeight z:=by
  have hh:Real.log ‖z‖≤ -4*Real.pi:=
    (Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)).mpr hr
  unfold diskHeight
  apply (le_div_iff₀ (by positivity:0<2*Real.pi)).mpr
  linarith

/-- A whole genuine open disk around the filled center is EXACTLY flat. -/
lemma diskFactor_flat {b:ℝ} (hb:0<b) {z:ℂ}
    (hz:‖z‖≤Real.exp (-4*Real.pi)):
    diskFactor b z=b^2/(2*Real.pi)^2:=by
  by_cases h0:z=0
  · simp [diskFactor,h0]
  rw [diskFactor,ite_eq_right h0,←radius_height_inverse h0]
  exact flat_polar_metric hb (diskHeight_deep h0 hz)

lemma diskFactor_positive {b:ℝ} (hb:0<b) (z:ℂ):0<diskFactor b z:=by
  by_cases hz:z=0
  · simp only [diskFactor,ite_eq_left hz]
    positivity
  · rw [diskFactor,ite_eq_right hz]
    exact div_pos (sq_pos_of_pos (density_positive _ _))
      (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (norm_pos_iff.mpr hz)))

/-- Smoothness at zero is proved by a locally constant Euclidean factor;
no analytic or compact-support test is substituted for smoothness. -/
lemma diskFactor_smooth_zero {b:ℝ} (hb:0<b):
    ContDiffAt ℝ (⊤:ℕ∞) (diskFactor b) (0:ℂ):=by
  apply contDiffAt_const.congr_of_eventuallyEq
  have hh:∀ᶠ z:ℂ in 𝓝 (0:ℂ),‖z‖<Real.exp (-4*Real.pi):=
    Metric.eventually_nhds_iff.mpr ⟨Real.exp (-4*Real.pi),Real.exp_pos _,by
      intro z hz
      simpa only [dist_zero_right] using hz⟩
  filter_upwards [hh] with z hz
  exact diskFactor_flat hb hz.le

/-- Smoothness on the ENTIRE filled closed disk, including its original
boundary. The exterior hyperbolic buffer is retained by density_eq_old. -/
theorem diskFactor_smooth_at {b:ℝ} (hb:0<b) {z:ℂ} (hz:‖z‖≤1):
    ContDiffAt ℝ (⊤:ℕ∞) (diskFactor b) z:=by
  by_cases h0:z=0
  · rw [h0]
    exact diskFactor_smooth_zero hb
  have hn:ContDiffAt ℝ (⊤:ℕ∞) (fun z:ℂ=>‖z‖) z:=contDiffAt_norm ℝ h0
  have hh:ContDiffAt ℝ (⊤:ℕ∞) diskHeight z:=
    (hn.log (norm_ne_zero_iff.mpr h0)).neg.div_const _
  have hp:1+b*diskHeight z≠0:=ne_of_gt (by positivity [diskHeight_nonneg hz])
  have hd:ContDiffAt ℝ (⊤:ℕ∞)
      (fun z:ℂ=>(density b (diskHeight z))^2/((2*Real.pi)^2*‖z‖^2)) z:=
    (((density_smooth_at b (diskHeight z) hp).comp z hh).pow 2).div
      (contDiffAt_const.mul (hn.pow 2)) (by positivity [norm_pos_iff.mpr h0])
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds h0] with w hw
  exact ite_eq_right hw

lemma diskHeight_cuspPolarDisk (theta:AddCircle (1:ℝ)) (u:Ici (0:ℝ)):
    diskHeight (cuspPolarDisk (theta,u)).val=u.val:=by
  rw [diskHeight,cuspPolarDisk_norm,Real.log_exp]
  field_simp

/-- Exact tensor/Jacobian conversion on the actual period-one disk chart. -/
lemma diskFactor_polar {b:ℝ} (theta:AddCircle (1:ℝ)) (u:Ici (0:ℝ)):
    diskFactor b (cuspPolarDisk (theta,u)).val*
      ((2*Real.pi)^2*‖(cuspPolarDisk (theta,u)).val‖^2)=(density b u.val)^2:=by
  have hz:(cuspPolarDisk (theta,u)).val≠0:=(cuspPolarDisk (theta,u)).property.2
  rw [diskFactor,ite_eq_right hz,diskHeight_cuspPolarDisk]
  exact div_mul_cancel₀ _ (by positivity [norm_pos_iff.mpr hz])

/-- Positive upper/lower bounds on the full fixed filled disk. Constants
are chosen BEFORE any cusp or ambient surface; no metric bound is assumed. -/
theorem fixed_disk_uniform_bounds {b:ℝ} (hb:0<b):
    ∃m M:ℝ,0<m ∧ 0<M ∧ ∀z:ℂ,‖z‖≤1→m≤diskFactor b z ∧ diskFactor b z≤M:=by
  have hc:ContinuousOn (diskFactor b) (Metric.closedBall (0:ℂ) 1):=by
    intro z hz
    have hz1:‖z‖≤1:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    exact (diskFactor_smooth_at hb hz1).continuousAt.continuousWithinAt
  have hn:(Metric.closedBall (0:ℂ) 1).Nonempty:=⟨0,by simp⟩
  obtain ⟨zmin,hmin,hminval⟩:=(isCompact_closedBall (0:ℂ) 1).exists_isMinOn hn hc
  obtain ⟨zmax,hmax,hmaxval⟩:=(isCompact_closedBall (0:ℂ) 1).exists_isMaxOn hn hc
  refine ⟨diskFactor b zmin,diskFactor b zmax,diskFactor_positive hb _,diskFactor_positive hb _,?_⟩
  intro z hz
  have hz1:z∈Metric.closedBall (0:ℂ) 1:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
  exact ⟨hminval hz1,hmaxval hz1⟩

end WP.V5.Spectral.CuspDisk
