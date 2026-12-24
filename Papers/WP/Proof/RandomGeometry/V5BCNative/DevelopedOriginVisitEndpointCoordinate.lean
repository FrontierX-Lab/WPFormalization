import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedRay

/-! One exact real abscissa reads both finite and ideal endpoints in
the marked root lift of an original red edge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

/-- The literal abscissa of a Klein point in its specified root frame. -/
def finiteOriginKleinRootAbscissa (A : SL(2,ℝ)) (q : ℂ) : ℝ :=
  let p := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) q
  p.re/(1-p.im)

theorem finiteOriginKleinRootAbscissa_finite (A : SL(2,ℝ)) (z : ℍ) :
    finiteOriginKleinRootAbscissa A (klein z) = (A • z).re := by
  unfold finiteOriginKleinRootAbscissa
  rw [kleinAction_klein]
  change (klein (A • z)).re/(1-(klein (A • z)).im) = (A • z).re
  rw [klein_one_sub_im]
  change (2*(A • z).re/kleinDenom (A • z))/(2/kleinDenom (A • z)) = _
  field_simp [(kleinDenom_pos (A • z)).ne']

end WP.V5.Brownian.BC
