import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNScalarBounds

/-! Complex positive forms pull back the standard alternating form in the chosen orientation. -/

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

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving ContinuousAlternatingMap
namespace SmoothCurves
local notation "R" => comparisons hr


namespace PositiveLevi

open Matrix
open scoped MatrixOrder ComplexOrder
variable {d : ℕ}

theorem factor (B : Model d →ₗ⋆[ℂ] Model d →ₗ[ℂ] ℂ) (h : B.IsPosSemidef) :
    ∃ T : Model d →ₗ[ℂ] Model d, ∀ u v, B u v = star (T u) ⬝ᵥ T v := by
  let b := Pi.basisFun ℂ (Fin d)
  have hm := (LinearMap.isPosSemidef_iff_posSemidef_toMatrix b).mp h
  obtain ⟨K,hK⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
  refine ⟨K.mulVecLin,fun u v => ?_⟩
  have he := star_dotProduct_toMatrix₂_mulVec (B := B) b u v
  rw [show b.equivFun = _ from Pi.basisFun_equivFun _ _,hK,star_eq_conjTranspose,
    dotProduct_mulVec,← vecMul_vecMul,← star_mulVec,← dotProduct_mulVec] at he
  exact he.symm

theorem standard_complex (u v : RealModel d) :
    standard d ![u, v] = (star (complexify d u) ⬝ᵥ complexify d v).im := by
  rw [standard_eval,dotProduct,Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.star_apply,complexify_apply,even,odd,Complex.mul_im,Complex.mul_re,sub_eq_add_neg]

theorem realize (α : Alt d 2) (B : Model d →ₗ⋆[ℂ] Model d →ₗ[ℂ] ℂ) (h : B.IsPosSemidef)
    (he : ∀ u v, (B (complexify d u) (complexify d v)).im = α ![u, v]) :
    0 ≤ liouville α := by
  obtain ⟨T,hT⟩ := factor B h
  let e := complexify d
  let A := e.symm.toContinuousLinearMap.comp
    ((T.toContinuousLinearMap.restrictScalars ℝ).comp e.toContinuousLinearMap)
  have hA (x : RealModel d) : complexify d (A x) = T (complexify d x) :=
    e.apply_symm_apply _
  have hα : α = (standard d).compContinuousLinearMap A := by
    apply ContinuousAlternatingMap.ext
    intro w
    have hw : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
    rw [hw,compContinuousLinearMap_apply,show A ∘ ![w 0,w 1] = ![A (w 0),A (w 1)] by
      funext i; fin_cases i <;> rfl,standard_complex,hA,hA,← hT,he]
  rw [hα,liouville_pullback,liouville_standard,mul_one]
  change 0 ≤ LinearMap.det (e.symm.toLinearEquiv.toLinearMap ∘ₗ
    (T.restrictScalars ℝ) ∘ₗ e.symm.toLinearEquiv.symm.toLinearMap)
  rw [LinearMap.det_conj (T.restrictScalars ℝ) e.symm.toLinearEquiv,
    LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
  exact Complex.normSq_nonneg _

end PositiveLevi
end SmoothCurves
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
