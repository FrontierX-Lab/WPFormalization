import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions

/-! The literal compact-to-proper quotient map. No chosen representative or
new class sigma algebra defines the observable. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.MeasuredGeometry.CompactProper

def compactToProperClass : CompactGHP → ProperGHP :=
  Quot.lift (fun X : CompactPointedMeasured => toProperGHP X.toProper)
    (fun _ _ h => Quot.sound h)

theorem compactToProperClass_mk (X : CompactPointedMeasured) :
    compactToProperClass (toCompactGHP X) = toProperGHP X.toProper := rfl

end WP.V5.MeasuredGeometry.CompactProper
