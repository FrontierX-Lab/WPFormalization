import Papers.WP.Proof.External.FixedFrameHaar
import Papers.WP.Proof.Local.FrameFundamental.Domain

noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.FrameHaar
open WP.V5.Local.TupleIntegral

/-- The original Haar geometry on the literal PSL frames. The exact
fundamental set is obtained directly from the native Dirichlet domain. -/
theorem fixedFrameHaarGeometry : FixedFrameHaarGeometry :=
  FrameFundamental.fixedFrameHaarGeometry_of_haar Classical.modelFrameHaar_isHaarMeasure

end WP.V5.Local.FrameHaar
