import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenDerivative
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

theorem cut_stokes {K : Set V} (hK : IsCompact K) (α : V → V [⋀^Fin r]→L[ℝ] ℝ)
    (hα : ContDiff ℝ ∞ α) (he : ∀ x ∈ frontier K, α =ᶠ[𝓝 x] 0) :
    (∫ y in K, extDeriv α y (b)) = 0 := by
  have hin (x : V) (hx : x ∈ K) : K.indicator α =ᶠ[𝓝 x] α := by
    by_cases h : x ∈ interior K
    · filter_upwards [mem_interior_iff_mem_nhds.mp h] with z hz
      exact indicator_of_mem hz _
    filter_upwards [he x ⟨subset_closure hx,h⟩] with z hz
    by_cases h' : z ∈ K
    · exact indicator_of_mem h' _
    rw [indicator_of_notMem h',hz]
    rfl
  have hout (x : V) (hx : x ∉ K) : K.indicator α =ᶠ[𝓝 x] 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.eventually_mem hx] with z hz
    exact indicator_of_notMem hz _
  have hd : ContDiff ℝ 1 (K.indicator α) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ K
    · exact ((hα.of_le (by simp)).contDiffAt).congr_of_eventuallyEq (hin x hx)
    exact contDiffAt_const.congr_of_eventuallyEq (hout x hx)
  have hc : HasCompactSupport (K.indicator α) :=
    .intro hK fun _ hx => indicator_of_notMem hx _
  rw [← integral_indicator hK.measurableSet]
  refine Eq.trans ?_ (integral_compactExtDeriv_eq_zero volume _ hd hc (b))
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx,(hin x hx).extDeriv_eq]
  rw [indicator_of_notMem hx,(hout x hx).extDeriv_eq]
  have hz : DifferentiableAt ℝ (0 : V → V [⋀^Fin r]→L[ℝ] ℝ) x := differentiableAt_const _
  rw [extDeriv_apply hz]
  simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree
