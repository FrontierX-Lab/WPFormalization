import Papers.WP.Proof.Spectral.WeilPetersson.OrbitRestriction
import Papers.WP.Proof.Spectral.WeilPetersson.ActualOrbitGluing

/-! The restriction geometry of the original labelled WP source. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Task2.CriticalMoving.Wrappers

open WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.WPSource

universe u v w z
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B : WP.V5.Local.Joint.SourceBundle A hc}

def actualOrbitRestriction (W : ClassicalWPSource B)
    (T : MulticurveTopology.{u, v, w, z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T hc) (Ends : LabelledCutEndCompatibility W T Cuts) :
    MulticurveRestrictionGeometry G H T :=
  T.restrictionOfGluing (actual_orbit_gluing W T AC Cuts Ends)

end WP.V5.Task2.CriticalMoving.Wrappers
