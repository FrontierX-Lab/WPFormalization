import Papers.WP.Proof.RandomGeometry.V5BCNative.RootSourceAttachment.BlackKestenAttachment

/-! The strict black Kesten spine and its joint distribution with the other children. -/

namespace WP.V5.Brownian.BC.RootSourceAttachment

open MeasureTheory Common VertexRoot RootCone RootPrefixGeometry OrdinaryOffspring

/-- The selected half-type spine has the same product law alone and in the area-root law. -/
theorem joint_strict_black_kesten :
    let S : ClassicalSpineSource halfType :=
      ⟨SourceConstruction.strictLaw halfType, inferInstance,
        SourceConstruction.strictLaw_cylinders halfType⟩
    let K := Measure.infinitePi (fun _ : ℕ => originalBlackKestenRootAndSides)
    Measurable originalBlackKestenSpineReadout ∧
    Measurable originalAreaRootKestenReadout ∧
    (sourceTrajectoryLaw halfType S).map originalBlackKestenSpineReadout = K ∧
    (infiniteStarLaw S).map originalAreaRootKestenReadout = infiniteCompleteDecorationLaw.prod K
      :=
  ⟨measurable_originalBlackKestenSpineReadout, measurable_originalAreaRootKestenReadout,
    original_halfType_blackKesten_identification _,
    actual_strict_infiniteStarLaw_complete_blackKesten⟩

end WP.V5.Brownian.BC.RootSourceAttachment
