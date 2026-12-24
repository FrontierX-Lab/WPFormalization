import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenPullback
/-! Local openness of an equidimensional differentiable map with discrete fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set MeasureTheory Module ContinuousLinearMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree

variable {r : ℕ}
local notation "E" => Fin r → ℝ


local notation "V" => Fin (r + 1) → ℝ
local notation "b" => Pi.basisFun ℝ (Fin (r + 1))

theorem compact_zero {K : Set V} (hK : IsCompact K) {f : V → V} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {ψ : V → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v : V)
    (he : ∀ y ∈ frontier K, f y ∉ tsupport ψ) :
    (∫ y in K, fderiv ℝ ψ (f y) v * (fderiv ℝ f y).det) = 0 := by
  have hm : ∀ᶠ n in atTop, ∀ y ∈ frontier K, smooth f n y ∉ tsupport ψ := by
    apply on_compact (hK.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans hK.isClosed.closure_eq.le))
    intro y hy
    exact (smooth_limit hf.continuous y).eventually
      ((isClosed_tsupport ψ).isOpen_compl.eventually_mem (he y hy))
  let D (g : V → V) (y : V) := fderiv ℝ ψ (g y) v * (fderiv ℝ g y).det
  have hd (g : V → V) (hg : ContDiff ℝ 1 g) : Continuous (D g) :=
    (((hψ.continuous_fderiv (by simp)).comp hg.continuous).clm_apply continuous_const).mul
      (continuous_det.comp (hg.continuous_fderiv one_ne_zero))
  have ht (y : V) : Tendsto (fun p : ℕ × V => D (smooth f p.1) p.2)
      (atTop ×ˢ 𝓝 y) (𝓝 (D f y)) := by
    simp only [D,smooth_derivative hf hc]
    have hdψ := ((hψ.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := v))).tendsto (f y)
    exact (hdψ.comp (smooth_limit hf.continuous y)).mul
      ((continuous_det.tendsto _).comp (smooth_limit (hf.continuous_fderiv one_ne_zero) y))
  have hl := compact_limit hK (fun n => hd (smooth f n)
    ((smooth_all hf.continuous n).of_le (by simp))) (hd f hf) ht
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' (hm.mono fun n hn =>
    (smooth_zero hK (smooth_all hf.continuous n) hψ v hn).symm))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree
