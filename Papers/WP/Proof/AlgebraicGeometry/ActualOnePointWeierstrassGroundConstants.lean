import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveIntegral
import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Global constants on the original proper integral short cubic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (K : Type) [Field K] (A B : K)

/-- The original global sections of the short cubic over a field are its ground constants.
Properness makes them integral over the field, and the original mark evaluates them there. -/
theorem projectiveCurve_integral_groundConstants_bijective :
    Function.Bijective (constants (toBase K A B)) := by
  let X := projectiveCurve K A B
  let q := toBase K A B
  let m := mark K A B
  let B₀ := Γ(X, ⊤)
  let : IsIntegral X := projectiveCurve_isIntegral K A B
  let : IsProper q := toBase_isProper K A B
  let : Field B₀ := (isField_of_universallyClosed K q).toField
  let c := constants q
  let e := evaluation m
  have he : Function.LeftInverse e c := fun r =>
    congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of K => f r)
      (constants_evaluation q m (mark_section K A B))
  have hInjective : Function.Injective e := RingHom.injective e.hom
  exact ⟨he.injective, fun b => ⟨e b, hInjective (he (e b))⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
