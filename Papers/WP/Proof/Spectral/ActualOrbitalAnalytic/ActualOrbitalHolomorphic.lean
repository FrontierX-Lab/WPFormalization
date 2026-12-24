import Papers.WP.Proof.Spectral.ActualWPHeatSupTail.ActualCompactTimeContinuity
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OrbitalExtension
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Holomorphicity of the SAME actual full primitive/repetition heat and
all bounded length cutoffs. A real-heat summable majorant is constructed;
no analytic source field or statistical limit is assumed. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators MatrixGroups UpperHalfPlane Topology
namespace WP.V5.Stage1.RegularizedHeat.HeatAnalytic
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Stage1.OrbitalGaussian WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RegularizedHeat.HeatSupTail

lemma cutoffHeatRepetition_factor_full (ell : ℝ) (chi : ℝ → ℝ) (z : ℂ) (n : ℕ) :
    cutoffHeatRepetition ell chi z n =
      ((1 - chi (((n : ℝ) + 1) * ell) : ℝ) : ℂ) *
        cutoffHeatRepetition ell (fun _ => 0) z n := by
  unfold cutoffHeatRepetition
  push_cast
  ring

theorem bounded_cutoff_absolute_summable
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (hf : OrbitSurface.area Gamma univ ≠ ⊤) (chi : ℝ → ℝ)
    (hchi : ∀ u, 0 ≤ chi u ∧ chi u ≤ 1) (z : ℂ) (hz : 0 < z.re) :
    Summable (fun p : Classes.Primitive Gamma × ℕ =>
      ‖cutoffHeatRepetition (Classes.length Gamma p.1) chi z p.2‖) := by
  have hs := (WP.V5.Stage1.RegularizedHeat.full_orbital_heat_summable Gamma hf z hz).norm
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro p
  rw [cutoffHeatRepetition_factor_full, norm_mul]
  have hc : ‖((1 - chi (((p.2 : ℝ) + 1) * Classes.length Gamma p.1) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hchi (((p.2 : ℝ) + 1) * Classes.length Gamma p.1)).2],
      by linarith [(hchi (((p.2 : ℝ) + 1) * Classes.length Gamma p.1)).1]⟩
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (one_mul _)

lemma geodesicHeatKernel_differentiableAt (u : ℝ) (z : ℂ) (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w : ℂ => geodesicHeatKernel w u) z := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    exact (lt_irrefl (0 : ℝ)) hz
  have hd0 : (4 : ℂ) * (Real.pi : ℂ) * z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hz0
  have hdc : DifferentiableAt ℂ (fun w : ℂ => Complex.sqrt (4 * (Real.pi : ℂ) * w)) z := by
    have hb : DifferentiableAt ℂ (fun w : ℂ => 4 * (Real.pi : ℂ) * w) z :=
      (differentiableAt_const _).mul differentiableAt_id
    have hre : 0 < (4 * (Real.pi : ℂ) * z).re := by
      norm_num [Complex.mul_re]
      positivity
    exact (Complex.differentiableAt_sqrt (Or.inl hre)).comp z hb
  have hds : Complex.sqrt (4 * (Real.pi : ℂ) * z) ≠ 0 := by
    intro h
    have he := principal_sqrt_norm (4 * (Real.pi : ℂ) * z)
    rw [h, norm_zero] at he
    have hp := Real.sqrt_pos.mpr (norm_pos_iff.mpr hd0)
    linarith
  have hi : DifferentiableAt ℂ (fun w : ℂ => (u : ℂ) ^ 2 / (4 * w)) z :=
    (differentiableAt_const _).div ((differentiableAt_const _).mul differentiableAt_id)
      (mul_ne_zero (by norm_num) hz0)
  unfold geodesicHeatKernel
  exact ((differentiableAt_id.neg.div_const 4).sub hi).cexp.div hdc hds

theorem actual_orbital_cutoff_differentiableOn_interior
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (hf : OrbitSurface.area Gamma univ ≠ ⊤) (K : Set ℂ) (hK : IsCompact K)
    (hKre : ∀ z ∈ K, 0 < z.re) (chi : ℝ → ℝ)
    (hchi : ∀ u, 0 ≤ chi u ∧ chi u ≤ 1) :
    DifferentiableOn ℂ (actualHeatOrbitalTail Gamma chi) (interior K) := by
  obtain ⟨t, D, ht, _, hbound⟩ := compact_kernel_real_heat_domination K hK hKre
  have hs := (bounded_cutoff_absolute_summable Gamma hf chi hchi (t : ℂ)
    (by simpa only [Complex.ofReal_re] using ht)).mul_left D
  unfold actualHeatOrbitalTail
  refine Complex.differentiableOn_tsum_of_summable_norm hs ?_ isOpen_interior ?_
  · intro p z hz
    unfold cutoffHeatRepetition
    exact ((differentiableAt_const _).mul
      (geodesicHeatKernel_differentiableAt _ z (hKre z (interior_subset hz)))).div_const _
      |>.differentiableWithinAt
  · intro p z hz
    exact cutoff_norm_compare _ chi p.2 z (t : ℂ) D (hbound z (interior_subset hz) _)

theorem actual_orbital_cutoff_analyticOnNhd
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (hf : OrbitSurface.area Gamma univ ≠ ⊤) (chi : ℝ → ℝ)
    (hchi : ∀ u, 0 ≤ chi u ∧ chi u ≤ 1) :
    AnalyticOnNhd ℂ (actualHeatOrbitalTail Gamma chi) {z : ℂ | 0 < z.re} := by
  intro z hz
  change 0 < z.re at hz
  let r := z.re / 2
  have hr : 0 < r := half_pos hz
  have hKre : ∀ w ∈ Metric.closedBall z r, 0 < w.re := by
    intro w hw
    have hd : ‖w - z‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
    have he := (Complex.abs_re_le_norm (w - z)).trans hd
    rw [Complex.sub_re] at he
    have hl := neg_le_abs (w.re - z.re)
    dsimp [r] at he
    linarith
  have hc : z ∈ interior (Metric.closedBall z r) :=
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)
  exact (actual_orbital_cutoff_differentiableOn_interior Gamma hf (Metric.closedBall z r)
    (isCompact_closedBall z r) hKre chi hchi).analyticAt (isOpen_interior.mem_nhds hc)

theorem actual_full_orbital_heat_analyticOnNhd
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (hf : OrbitSurface.area Gamma univ ≠ ⊤) :
    AnalyticOnNhd ℂ (actualHeatOrbitalTail Gamma (fun _ => 0)) {z : ℂ | 0 < z.re} :=
  actual_orbital_cutoff_analyticOnNhd Gamma hf (fun _ => 0) (by intro u; norm_num)

end WP.V5.Stage1.RegularizedHeat.HeatAnalytic
