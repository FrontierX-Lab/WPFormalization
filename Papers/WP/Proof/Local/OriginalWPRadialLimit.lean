import Papers.WP.Proof.Local.OriginalWPFamilyLimit
import Papers.WP.Proof.Local.RadialPlaneWindows

/-! The radial input to Corollary 21.2 is supplied by the same minimum identity. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

/-- The native and finite WP profiles, including the logarithmic volume exponent. -/
theorem originalWPCorollary21_2 (hMin : PublishedBrownianMinimumDistanceLaw) :
    type_of% (originalWPCorollary21_2_of_radial_ac hMin (original_plane_radial_ac hMin)) :=
  originalWPCorollary21_2_of_radial_ac hMin (original_plane_radial_ac hMin)

end WP.V5.Brownian.BC.WPQStarClassCoupling
