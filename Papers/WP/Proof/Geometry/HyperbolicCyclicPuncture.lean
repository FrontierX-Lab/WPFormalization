import Papers.WP.Proof.Geometry.HyperbolicCyclicQuotient
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

/-- Exponential radius, with its actual logarithmic inverse. -/
def exponentialRadius : ℝ ≃ₜ Ioi (0 : ℝ) where
  toFun x := ⟨Real.exp x, Real.exp_pos x⟩
  invFun r := Real.log r
  left_inv := Real.log_exp
  right_inv r := Subtype.ext (Real.exp_log r.property)
  continuous_toFun := Real.continuous_exp.subtype_mk _
  continuous_invFun := continuous_subtype_val.log (fun r => ne_of_gt r.property)

/-- The literal nonzero complex plane, identified with a cylinder by genuine
polar coordinates and Mathlib's circle equivalence. -/
def cylinderPuncture (L : ℝ) (hL : L ≠ 0) :
    (ℝ × AddCircle L) ≃ₜ {z : ℂ // z ≠ 0} :=
  (((Homeomorph.prodComm ℝ (AddCircle L)).trans
    ((AddCircle.homeomorphCircle hL).prodCongr exponentialRadius)).trans
    (homeomorphUnitSphereProd ℂ).symm).trans
    (Homeomorph.setCongr (by ext z; change (z ≠ 0) ↔ (z ≠ 0); rfl))

/-- The actual cyclic orbit space of any hyperbolic real SL matrix is the
punctured complex plane. No arbitrary surface or replacement quotient is used. -/
def quotientPuncture (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) :
    OrbitSurface (Subgroup.zpowers A) ≃ₜ {z : ℂ // z ≠ 0} :=
  (quotientHomeomorph A hA).trans
    (cylinderPuncture (translationLength A) (Classification.translationLength_pos A hA).ne')

end WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
