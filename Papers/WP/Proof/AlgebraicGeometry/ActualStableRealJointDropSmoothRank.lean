import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRankSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDrop

/-! Submersion over the smooth target on the chosen smaller source atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

open ComplexEtale ComplexEtale.Forget ComplexEtale.Pieces
open Collision (stable_succ)

variable {g n : ℕ} (hr : 2 < 2 * g + n)

local notation "hr₁" => stable_succ hr

theorem rank_smooth (i : Index (families hr₁)) {z : Model (WP.dimension g (n + 1))}
    (hz : z ∈ (source hr i).coordinates.domain)
    (h : Smooth ((domains hr).curve ((forget hr).onIndex i)
      ((forget hr).onChart i z)).prestable.projection) :
    Function.Surjective (fderiv ℂ ((forget hr).onChart i) z) :=
  (forget hr).rank_smooth hr (atlas hr) (atlas hr₁) i hz h

theorem rank_smooth_real (i : Index (families hr₁)) {x : RealModel (WP.dimension g (n + 1))}
    (hx : x ∈ (realDiagram (arrows hr)).chart i)
    (h : Smooth ((domains hr).curve ((forget hr).onIndex i)
      ((forget hr).onChart i (complexify _ x))).prestable.projection) :
    Function.Surjective (fderiv ℝ ((forget hr).chartMap i) x) :=
  (forget hr).rank_smooth_real hr (atlas hr) (atlas hr₁) i hx h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
