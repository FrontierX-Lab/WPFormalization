import Papers.WP.Proof.Local.FrameCosetBorel.TransportTarget
import Papers.WP.Proof.Local.FrameHaar.Geometry
import Papers.WP.Proof.Local.SurfaceRooting.SurfaceBorel
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.Local.FrameCoset
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral

/-- Both actual outer expectations in the candidate use genuine Borel
nonnegative functions; no nonmeasurable-map/integral fallback is involved. -/
theorem measurable_frame_left_integral (F : SurfaceGroup × PSL2 → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun Γ => ∫⁻ g in frameFundamentalSet Γ, F (Γ,g) ∂modelFrameHaar) := by
  let : Measure.IsHaarMeasure modelFrameHaar := FrameHaar.fixedFrameHaarGeometry.haar
  have hm := (hF.indicator measurableSet_frameFD_relation).lintegral_prod_right'
    (ν := modelFrameHaar)
  convert hm using 1
  funext Γ
  exact (lintegral_indicator (measurableSet_frameFundamentalSet Γ) _).symm

theorem measurable_frame_right_integral (F : SurfaceGroup × PSL2 → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun Γ => ∫⁻ g in frameFundamentalSet Γ,
      F (reframedSurface Γ g,g⁻¹) ∂modelFrameHaar) := by
  exact measurable_frame_left_integral
    (fun p : SurfaceGroup × PSL2 => F (reframedSurface p.1 p.2,p.2⁻¹))
    (hF.comp (SurfaceRooting.measurable_reframedSurface.prodMk measurable_snd.inv))

end WP.V5.Local.FrameCoset
