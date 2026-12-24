import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryFamily
import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalCarrierGeometry

/-! The carrier realization of the same ambient WP source and labelled boundary models. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Spectral WP.V5.Local.Joint WP.V5.Local.WPSource

universe v z

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
    {H : HyperbolicCurveGeometry.{0, v, 0} G} {A : AmbientRealization H}
    {T : MulticurveTopology.{0, v, 0, z} G H} (AC : AmbientCurveCompatibility A T)
    {B : SourceBundle A AC.complete_domain} {W : ClassicalWPSource B}
    (D : ClassicalBorderedSlices W) (MI : MirzakhaniIntegration G H T)

/-- Both the underlying quotient and its WP source are unchanged. -/
def markedBoundaryCarrier : HuangCarrierGeometry G H :=
  TypedCarrier.originalHuangCarrierGeometryOfNativeCuts A AC.complete_domain W D
    (markedBoundaryFamily D) (markedBoundarySource D).native T MI AC.simple_iff

@[simp] theorem markedBoundaryCarrier_ambient : (markedBoundaryCarrier AC D MI).ambient = A := rfl

@[simp] theorem markedBoundaryCarrier_bordered :
    (markedBoundaryCarrier AC D MI).bordered = markedBoundaryFamily D := rfl

end WP.V5.Local.BorderedSource
