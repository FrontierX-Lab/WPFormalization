import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedPullbackFrames

/-! The marked frame pulled to a test scheme as an actual conormal map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.IntrinsicConormalMatching.Coherence

variable {S T : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n) (p : T ⟶ S)
    (i : Fin n) (r : unit S ≅ markedCotangent F i)

theorem pulledFrame_hom :
    (pulledFrame F p i r).hom = (framePullback p r).hom ≫
      conormalMap (F.prestable.marks i) ((cartesianStableFamily F p).prestable.marks i)
        (pullback.fst F.prestable.projection p) p
        (cartesianMarks_fst F.prestable.projection p F.prestable.marks F.prestable.section_eq i) :=
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Deligne
