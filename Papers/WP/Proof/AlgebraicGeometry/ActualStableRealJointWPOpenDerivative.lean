import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenVolume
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

def contraction (ψ : V → ℝ) (v : V) (y : V) : V [⋀^Fin r]→L[ℝ] ℝ :=
  ψ y • vol.curryLeft v

theorem contraction_smooth {ψ : V → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v : V) :
    ContDiff ℝ ∞ (contraction ψ v) := hψ.smul contDiff_const

theorem contraction_derivative {ψ : V → ℝ} {y : V} (hψ : DifferentiableAt ℝ ψ y)
    (v : V) : extDeriv (contraction ψ v) y (b) = fderiv ℝ ψ y v := by
  have hd : DifferentiableAt ℝ (contraction ψ v) y :=
    hψ.smul (differentiableAt_const _)
  rw [extDeriv_apply hd]
  have he := congrArg (fderiv ℝ ψ y) ((b).sum_repr v)
  rw [← he,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : (-1 : ℤ) ^ i.val • (vol.curryLeft v) (i.removeNth (b)) = (b).repr v i := by
    rw [ContinuousAlternatingMap.curryLeft_apply_apply,← vol.map_insertNth i,
      Fin.insertNth_removeNth,update_vol]
  simp only [contraction,ContinuousAlternatingMap.smul_apply,smul_eq_mul,fderiv_mul_const hψ,
    smul_apply,map_smul,← hm]
  simp [zsmul_eq_mul,mul_assoc]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree
