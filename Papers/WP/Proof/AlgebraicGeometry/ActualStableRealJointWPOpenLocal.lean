import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenPositive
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


theorem localization {f : E → E} {x : E} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y) :
    ∃ g : E → E, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ f =ᶠ[𝓝 x] g := by
  obtain ⟨δ,hδ,h⟩ := nhds_basis_closedBall.mem_iff.mp hf
  let ψ : ContDiffBump x := ⟨δ / 2,δ,half_pos hδ,half_lt_self hδ⟩
  refine ⟨fun y => ψ y • f y,?_,ψ.hasCompactSupport.smul_right,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport ψ
    · rw [ψ.tsupport_eq] at hy
      exact (ψ.contDiff (n := 1)).contDiffAt.smul (h hy)
    apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    rw [hz,Pi.zero_apply,zero_smul]
  · filter_upwards [ψ.eventuallyEq_one] with z hz
    rw [hz,Pi.one_apply,one_smul]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree
