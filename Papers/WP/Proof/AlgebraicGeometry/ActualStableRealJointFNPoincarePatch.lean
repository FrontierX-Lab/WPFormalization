import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPoincareProduct

/-! The pulled-back Poincaré frame matches a bounded change of variables. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

namespace Poincare

variable {d : ℕ}
local notation "E" => RealModel d

/-- A system of local coordinates in which some components avoid zero. -/
structure Patch (S : Set (RealModel d)) where
  punctured : Fin d → Bool
  coord : E → Model d
  chart : MapsTo coord S (poly punctured)
  inj : InjOn coord S
  deriv : E → E ≃L[ℝ] Model d
  differentiable : ∀ x ∈ S, HasFDerivAt coord (deriv x).toContinuousLinearMap x

namespace Patch

variable {S : Set (RealModel d)} (P : Patch S)

def frame (x : E) : E →L[ℝ] E :=
  (P.deriv x).symm.toContinuousLinearMap.comp ((diagonal P.punctured (P.coord x)).comp
    (complexify d).toContinuousLinearMap)

def auxiliary (x : E) : E :=
  (complexify d).symm (compress P.punctured (P.coord x))

theorem injective : InjOn P.auxiliary S := by
  intro x hx y hy h
  exact P.inj hx hy (compress_injective _ (P.chart hx) (P.chart hy)
    ((complexify d).symm.injective h))

theorem bounded : Bornology.IsBounded (P.auxiliary '' S) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨‖(complexify d).symm.toContinuousLinearMap‖,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ((complexify d).symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (compress_bound _ (P.chart hx)))

theorem bound_frame {x : E} (hx : x ∈ S) :
    ‖P.frame x‖ ≤ ‖(P.deriv x).symm.toContinuousLinearMap‖ *
      (3 * ‖(complexify d).toContinuousLinearMap‖) := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (diagonal_bound _ (P.chart hx)) (norm_nonneg _))

theorem derivative {x : E} (hx : x ∈ S) :
    HasFDerivAt P.auxiliary ((complexify d).symm.toContinuousLinearMap.comp
      ((fderiv ℝ (compress P.punctured) (P.coord x)).comp
        (P.deriv x).toContinuousLinearMap)) x :=
  (complexify d).symm.hasFDerivAt.comp x
    ((compress_deriv _ (P.chart hx)).differentiableAt.hasFDerivAt.comp x (P.differentiable x hx))

theorem differentiableOn : DifferentiableOn ℝ P.auxiliary S :=
  fun _ hx => (P.derivative hx).differentiableAt.differentiableWithinAt

theorem det {x : E} (hx : x ∈ S) :
    |(P.frame x).det| * |(fderiv ℝ P.auxiliary x).det| = 1 := by
  let D := diagonal P.punctured (P.coord x)
  let B := fderiv ℝ (compress P.punctured) (P.coord x)
  let e := (P.deriv x).symm.toLinearEquiv
  have hm : (P.frame x).toLinearMap.comp (fderiv ℝ P.auxiliary x).toLinearMap =
      e.toLinearMap.comp ((D.toLinearMap.comp B.toLinearMap).comp e.symm.toLinearMap) := by
    rw [(P.derivative hx).fderiv]
    apply LinearMap.ext
    intro y
    change (P.deriv x).symm
      (D (complexify d ((complexify d).symm (B (P.deriv x y))))) =
      (P.deriv x).symm (D (B (P.deriv x y)))
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [← abs_mul,ContinuousLinearMap.det,ContinuousLinearMap.det,← LinearMap.det_comp,
    hm,LinearMap.det_conj,LinearMap.det_comp]
  change |D.det * B.det| = _
  rw [show D.det * B.det = 1 from determinant _ (P.chart hx),abs_one]

end Patch
end Poincare
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
