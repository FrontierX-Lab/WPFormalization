import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNScalarBounds

/-! Complex invariance of the real Levi form from symmetry of the ordinary Hessian. -/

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


variable {d : ℕ}

theorem complex_rotation (v : RealModel d) :
    complexify d (rotation d v) = Complex.I • complexify d v := by
  change complexify d ((complexify d).symm (Complex.I • complexify d v)) = _
  exact (complexify d).apply_symm_apply _

theorem rotation_two (v : RealModel d) : rotation d (rotation d v) = -v := by
  apply (complexify d).injective
  rw [complex_rotation,complex_rotation,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]

theorem second_directional (f : RealModel d → ℝ) (x : RealModel d)
    (h : ContDiffAt ℝ ∞ f x) (u v : RealModel d) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fderiv ℝ f) x u v := by
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  let T := ContinuousLinearMap.apply ℝ ℝ v
  change fderiv ℝ (T ∘ fderiv ℝ f) x u = _
  rw [fderiv_comp _ T.differentiableAt hd,ContinuousLinearMap.fderiv]
  rfl

namespace Scalar
variable {hr} {L : Fin n → ℝ} (P : Scalar hr L)
local notation "C" => complexAtlas hr
local notation "Arr" => Arrow (comparisons hr)

theorem levi_rotate (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) (u v : V) :
    P.levi i x (rotation d₀ u) (rotation d₀ v) = P.levi i x u v := by
  have h := P.smooth i x hx
  simp only [levi,second_directional _ _ h]
  simp only [rotation_two,map_neg]
  rw [h.isSymmSndFDerivAt (by simp) (rotation d₀ u) v,
    h.isSymmSndFDerivAt (by simp) (rotation d₀ v) u]
  ring

end Scalar
end SmoothCurves
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
