import Papers.WP.Proof.Volumes.PlanarInverseBoundary
import Papers.WP.Proof.Volumes.CriticalModelLens
import Papers.WP.Proof.Volumes.CriticalPuiseux
import Mathlib.Analysis.Analytic.OfScalars

/-! Exact radius upper obstruction for the actual planar inverse. If its true
Taylor series converged beyond xc, its analytic sum would continue the actual
inverse across xc. The actual limit is y0, where X' vanishes; differentiating
X composed with the continuation gives 0=1. This proves the paper-specific
radius conclusion without Pringsheim or a new external input. -/
noncomputable section
namespace WP.V5.Stage1.InverseCusp
open WP WP.Analysis WP.PositiveConvolution Set Filter
open scoped Topology NNReal

lemma exact_inverse_radius (P : PsiTheory) :
    ∀ R : ℝ, xCritical < R → ∃ z : ℂ, ‖z‖ < R ∧
      ¬Summable (fun k : ℕ => WP.coeff (planarInverse P) k*z^k) := by
  intro R hR
  by_contra hn
  push Not at hn
  let r : ℝ := (xCritical+R)/2
  have hr : 0 < r := by dsimp [r];linarith only [critical_x_pos,hR]
  have hxcr : xCritical < r := by dsimp [r];linarith only [hR]
  have hrR : r < R := by dsimp [r];linarith only [hR]
  let c : ℕ → ℂ := WP.coeff (planarInverse P)
  let q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hs : Summable (fun k : ℕ => c k*(r:ℂ)^k) := hn (r:ℂ)
    (by simpa only [Complex.norm_of_nonneg hr.le] using hrR)
  have ht := hs.tendsto_atTop_zero.norm
  have hev : ∀ᶠ k : ℕ in atTop, ‖q k‖*r^k ≤ 1 := by
    filter_upwards [ht.eventually (eventually_lt_nhds (show ‖(0:ℂ)‖ < (1:ℝ) by norm_num))] with k hk
    simpa only [q,FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,
      Complex.norm_of_nonneg hr.le] using hk.le
  let rr : NNReal := ⟨r,hr.le⟩
  have hrad : (rr:ENNReal) ≤ q.radius :=
    q.le_radius_of_eventually_le (r:=rr) 1 hev
  let F : ℂ → ℂ := q.sum
  have hFa : AnalyticOnNhd ℂ F (Metric.ball 0 r) := by
    intro z hz
    apply q.analyticOnNhd z
    have hnz : ‖z‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    change edist z 0 < q.radius
    apply lt_of_lt_of_le _ hrad
    rw [edist_dist,dist_zero_right]
    change ENNReal.ofReal ‖z‖ < (rr:ENNReal)
    rw [←ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hnz
  have hsum (z : ℂ) : F z=∑' k : ℕ, c k*z^k := by
    simpa only [F,q,FormalMultilinearSeries.ofScalarsSum,smul_eq_mul] using
      FormalMultilinearSeries.ofScalars_sum_eq c z
  have hmatch (z : ℂ) (hz : ‖z‖ < xCritical) : F z=planarInverse P z := by
    rw [hsum]
    exact (analytic_ball_hasSum (planarInverse P) xCritical critical_x_pos
      (planarInverse_analyticAt P) z hz).tsum_eq
  have hxc : (xCritical:ℂ) ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_of_nonneg critical_x_pos.le] using hxcr
  have hFxc := hFa _ hxc
  have hleft : Tendsto (fun x : ℝ => F (x:ℂ)) (𝓝[<] xCritical) (𝓝 (y₀:ℂ)) := by
    have he : (fun x : ℝ => F (x:ℂ)) =ᶠ[𝓝[<] xCritical] (fun x : ℝ => (inverseY x:ℂ)) := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_gt_nhds critical_x_pos).filter_mono nhdsWithin_le_nhds] with x hx hxp
      change x < xCritical at hx
      rw [hmatch _ (by simpa only [Complex.norm_of_nonneg hxp.le] using hx),
        planarInverse_ofReal P x ⟨hxp.le,hx⟩]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp inverseY_tendsto_critical_left).congr' he.symm
  have hFxcval : F (xCritical:ℂ)=(y₀:ℂ) := by
    have he : Tendsto (fun x : ℝ => F (x:ℂ)) (𝓝[<] xCritical) (𝓝 (F (xCritical:ℂ))) :=
      (hFxc.continuousAt.comp Complex.continuous_ofReal.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique he hleft
  have hXa : AnalyticOnNhd ℂ (fun z : ℂ => X (F z)) (Metric.ball 0 r) := by
    intro z hz
    exact (X_differentiable.analyticAt _).comp (hFa z hz)
  have hzero : (0:ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have he0 : (fun z : ℂ => X (F z)) =ᶠ[𝓝 0] id := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) critical_x_pos] with z hz
    have hnz : ‖z‖ < xCritical := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    rw [hmatch z hnz,X_planarInverse_eq P z hnz]
    rfl
  have heq : EqOn (fun z : ℂ => X (F z)) id (Metric.ball 0 r) :=
    hXa.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id (convex_ball (0:ℂ) r).isPreconnected hzero he0
  have hexc : (fun z : ℂ => X (F z)) =ᶠ[𝓝 (xCritical:ℂ)] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxc] with z hz
    exact heq hz
  have hd := (X_differentiable (F (xCritical:ℂ))).hasDerivAt.comp (xCritical:ℂ) hFxc.differentiableAt.hasDerivAt
  rw [hFxcval,derivX_y₀_zero,zero_mul] at hd
  have hid := hd.congr_of_eventuallyEq hexc.symm
  have h01 := hid.unique (hasDerivAt_id (xCritical:ℂ))
  exact zero_ne_one h01

end WP.V5.Stage1.InverseCusp

#print axioms WP.V5.Stage1.InverseCusp.exact_inverse_radius
