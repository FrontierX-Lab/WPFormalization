import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinShield
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiAnnulus

/-! The simple-pole contribution is integrable against every test derivative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology ContDiff ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville

local notation "D₀" => mirror ((1, Complex.I) : ℂ × ℂ)


namespace Puncture
open MeasureTheory Set Metric
open scoped Real

open ComplexEtale.Pieces.Moving
variable {w : ℂ → ℝ}

theorem spin_kernel_support (_hw : FibreIntegral.Test w) {z : ℂ} (hz : z ∉ tsupport w) :
    dz (D₀) (asComplex w) z = 0 := by
  have he : asComplex w =ᶠ[𝓝 z] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with a ha
    simp [asComplex,ha]
  rw [dz_congr he]
  simp [dz,rd]

theorem spin_kernel_int (hw : FibreIntegral.Test w) (c : ℂ) :
    Integrable (fun z => dz (D₀) (asComplex w) z * (c / z)) := by
  let K := tsupport w
  have hk : IsCompact K := hw.compact
  have hs : Continuous (dz (D₀) (asComplex w)) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (dz_smooth (asComplex_smooth hw.smooth.contDiffAt) _).continuousAt
  obtain ⟨R,hR⟩ := hk.isBounded.subset_ball 0
  have hi : IntegrableOn (fun z : ℂ => c / z) (ball (0 : ℂ) R) := by
    refine integrableOn_ball_of_norm_le_rpow (C := ‖c‖) (α := 1) ?_ ?_ ?_ ?_
    · simp
    · simp
    · filter_upwards with z
      rw [norm_div,Real.rpow_neg_one,div_eq_mul_inv]
    · exact (show Measurable (fun z : ℂ => c / z) by fun_prop).aestronglyMeasurable
  apply ((hi.mono_set hR).continuousOn_mul hs.continuousOn hk).integrable_of_forall_notMem_eq_zero
  intro z hz
  rw [spin_kernel_support hw hz,zero_mul]

end Puncture
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville
