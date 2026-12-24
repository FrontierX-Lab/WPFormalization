import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenIntegral
import Papers.WP.Proof.Analysis.Cohomology.ActualSmoothAlternatingPullback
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


local notation "e" => Pi.basisFun ℝ (Fin r)

def vol : E [⋀^Fin r]→L[ℝ] ℝ :=
  { (e).det with
    cont := by
      change Continuous (fun m => (e).det m)
      simp_rw [Pi.basisFun_det_apply]
      exact Continuous.matrix_det continuous_id }

theorem read_vol (v : Fin r → E) : vol v = (e).det v := rfl

theorem vol_change (α : E [⋀^Fin r]→L[ℝ] ℝ) (A : E →L[ℝ] E) :
    α (A ∘ (e)) = α (e) * A.det := by
  change α.toAlternatingMap (A.toLinearMap ∘ (e)) = _
  rw [AlternatingMap.eq_smul_basis_det (e) α.toAlternatingMap,AlternatingMap.smul_apply,
    Basis.det_comp,Basis.det_self,mul_one,smul_eq_mul]
  rfl

theorem update_vol (i : Fin r) (v : E) :
    vol (Function.update ⇑(e) i v) = (e).repr v i := by
  have he : (e).det.toMultilinearMap.toLinearMap (e) i = (e).coord i := by
    apply (e).ext
    intro j
    rw [MultilinearMap.toLinearMap_apply]
    by_cases h : j = i
    · subst j
      rw [Function.update_eq_self]
      exact (e).det_self.trans (by simp)
    have hz : (e).det (Function.update ⇑(e) i ((e) j)) = 0 :=
      (e).det.map_eq_zero_of_eq _ (by simp [h]) h
    rw [show (e).coord i ((e) j) = 0 by simp [Ne.symm h]]
    exact hz
  exact DFunLike.congr_fun he v

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree
