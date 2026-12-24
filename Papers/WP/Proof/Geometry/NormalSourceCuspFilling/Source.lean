import Papers.WP.Proof.Geometry.NormalSourceCuspFilling.Compact
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.SourceCuspFilling
open WP.External WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Local.ConformalWitness.CuspDiskFamily

/-- The EXISTING original effective-PSL filling, with its unchanged actual
old points and original cusp-class centers, is compact for normal C. -/
theorem normal_native_source_filling_compact {Gamma:SurfaceGroup} {n:ℕ}
    (C:LabelledCuspGeometry Gamma n):CompactSpace (NativeFilledPoint Gamma C.lift):=by
  have :=C.discrete
  have :=C.free
  have :=normal_source_filling_compact C
  exact (filledLiftHomeomorph Gamma C.lift).compactSpace

variable {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:WP.External.HyperbolicPacking.AmbientRealization H}
  {hc:CompleteAmbient A} {B:SourceBundle A hc} (W:ClassicalWPSource B)

/-- Direct SAME-WP-source endpoint, on the literal group used by the actual
closed differential graph. W/FN/area and spectral certificates are unchanged. -/
theorem source_filling_compact (g n:ℕ) (hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0)):
    CompactSpace (FilledPoint (sourceLift W g n hs X).group):=
  normal_source_filling_compact ((W.typeData g n hs).sourceCusps X)

/-- The original effective PSL carrier as well, with the original point
inclusion and the SAME supplied coherent lift, never a genus-only model. -/
theorem source_native_filling_compact (g n:ℕ) (hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0)):
    CompactSpace (NativeFilledPoint (B.group g n hs X) (sourceLift W g n hs X)):=
  normal_native_source_filling_compact ((W.typeData g n hs).sourceCusps X)

end WP.V5.Spectral.SourceCuspFilling
