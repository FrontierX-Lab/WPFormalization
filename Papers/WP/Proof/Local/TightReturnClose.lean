import Papers.WP.Proof.Local.TightReturnExtension
import Papers.WP.Proof.Tight.JointTightSurgery

/-! The actual extension holds on every marked slice. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightReturn

open WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

theorem ready {g n : ℕ} (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0)) :
    TightSurgery.Ready X := by
  intro r k hg ht Γ hΓ B H hB hH hL ρ hρ A hA hLA hKeep hTotal hInject hN hArc
  exact extend X ρ hg ht Γ hΓ B H hB hH hL hρ A hA hLA hKeep hTotal hInject hN hArc

end WP.V5.GenuineChildCut.TightReturn
end
