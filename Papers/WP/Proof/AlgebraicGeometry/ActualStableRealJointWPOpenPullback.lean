import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenCut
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

theorem smooth_zero {K : Set V} (hK : IsCompact K) {f : V → V} (hf : ContDiff ℝ ∞ f)
    {ψ : V → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v : V)
    (he : ∀ y ∈ frontier K, f y ∉ tsupport ψ) :
    (∫ y in K, fderiv ℝ ψ (f y) v * (fderiv ℝ f y).det) = 0 := by
  let α := contraction ψ v
  let β := fun y => (α (f y)).compContinuousLinearMap (fderiv ℝ f y)
  have ha : ContDiff ℝ ∞ α := contraction_smooth hψ v
  have hb : ContDiff ℝ ∞ β :=
    contDiffOn_univ.mp (contDiffOn_alternating_pullback _ _
      (ha.comp hf).contDiffOn (hf.fderiv_right (by simp)).contDiffOn)
  have ht (y : V) (hy : y ∈ frontier K) : β =ᶠ[𝓝 y] 0 := by
    have hu := (isClosed_tsupport ψ).isOpen_compl.eventually_mem (he y hy)
    filter_upwards [(hf.continuous.tendsto y).eventually hu] with x hx
    have hv : ψ (f x) = 0 := image_eq_zero_of_notMem_tsupport hx
    ext w
    simp [β,α,contraction,hv]
  refine Eq.trans ?_ (cut_stokes hK β hb ht)
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [β]
  rw [extDeriv_pullback (ha.differentiable (by simp) _) (hf.contDiffAt) (by simp),
    ContinuousAlternatingMap.compContinuousLinearMap_apply,vol_change,
    contraction_derivative (hψ.differentiable (by simp) _)]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree
