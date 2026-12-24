import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinCircle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinHole

/-! Distributional simple-pole formula with the actual Wirtinger sign and area measure. -/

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

open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open ComplexEtale.Pieces.Moving
variable {w : ℂ → ℝ}
local notation "T" => Ioo (-π) π

theorem spin_cauchy (hw : FibreIntegral.Test w) (c : ℂ) :
    (∫ z, dz (D₀) (asComplex w) z * (c / z)) = -π * asComplex w 0 * c := by
  obtain ⟨R,hR⟩ := (hw.compact.isCompact.insert (0 : ℂ)).isBounded.subset_ball 0
  have hp : 0 < R := pos_of_mem_ball (hR (mem_insert _ _))
  have ho (z : ℂ) (hz : R ≤ ‖z‖) : z ∉ tsupport w :=
    fun h => hz.not_gt (mem_ball_zero_iff.mp (hR (mem_insert_of_mem _ h)))
  have ht := spin_hole (spin_kernel_int hw c) (R := R)
    (fun z hz => by rw [spin_kernel_support hw (ho z hz),zero_mul])
  let F := fun r θ => -(asComplex w (Beltrami.ray r θ) * c) / 2
  have hs : Continuous F.uncurry := by
    have hc : Continuous (asComplex w) := Complex.continuous_ofReal.comp hw.smooth.continuous
    exact (((hc.comp continuous_ray).mul continuous_const).neg).div_const _
  have hh : Continuous (fun r => ∫ θ in T, F r θ) := by
    simp_rw [← integral_Icc_eq_integral_Ioo]
    exact continuous_parametric_integral_of_continuous hs isCompact_Icc
  have he := tendsto_nhds_unique_of_eventuallyEq ht
    (hh.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0))
    (show _ =ᶠ[𝓝[>] (0 : ℝ)] _ from by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)]
        with r hr hR'
      exact spin_circle hw c hr (le_of_lt hR') ho)
  rw [he]
  simp only [F,Beltrami.ray,Complex.ofReal_zero,zero_mul,setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos] : -π ≤ π),Complex.real_smul,
    Complex.ofReal_sub,Complex.ofReal_neg]
  ring

end Puncture
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville
