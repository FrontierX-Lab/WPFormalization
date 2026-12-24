import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalMarkedStability
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCotangentCanonicalBaseChange

/-! The original universal one-marked family carries its canonical cotangent line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.SectionConormal WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
    {g : ℕ} (F : StableMarkedCurveFamily S g 0)

/-- The genuine original universal cotangent is the conormal of the canonical
mark of this same actual stable one-pointed family. -/
theorem stableUnpointedUniversalCanonicalCotangent_eq_markedCotangent :
    stableUnpointedUniversalCanonicalCotangent F =
      markedCotangent (stableUnpointedUniversalStableMarkedFamily F) 0 :=
  rfl

/-- The intrinsic universal cotangent is a line on each actual affine open
cover chart of the original parameter curve. -/
theorem stableUnpointedUniversalCanonicalCotangent_locallyTrivial (x : F.prestable.curve) :
    ∃ (U : F.prestable.curve.Opens) (hU : IsAffineOpen U), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback hU.fromSpec).obj (stableUnpointedUniversalCanonicalCotangent F) ≅
        unit (Spec Γ(F.prestable.curve, U))) :=
  stableMarkedCotangent_locallyTrivial (stableUnpointedUniversalStableMarkedFamily F) 0 x

/-- The actual universal cotangent is locally free over the literal original
parameter curve of choices of a point. -/
theorem stableUnpointedUniversalCanonicalCotangent_locallyFree :
    (stableUnpointedUniversalCanonicalCotangent F).IsLocallyFree :=
  stableMarkedCotangent_locallyFree (stableUnpointedUniversalStableMarkedFamily F) 0

/-- The canonical universal cotangent line compares to the cotangent
of its actual pulled-back stable family along any morphism. -/
def stableUnpointedUniversalCanonicalCotangent_cartesianIso {T : Scheme.{0}}
    (v : T ⟶ F.prestable.curve) :
    (Scheme.Modules.pullback v).obj (stableUnpointedUniversalCanonicalCotangent F) ≅
      markedCotangent (cartesianStableFamily (stableUnpointedUniversalStableMarkedFamily F) v) 0 :=
  @asIso _ _ _ _ (stableMarkedCotangent_baseChangeMap (stableUnpointedUniversalStableMarkedFamily F) v 0)
    (stableMarkedCotangent_baseChangeMap_isIso (stableUnpointedUniversalStableMarkedFamily F) v 0)

end WP.AlgebraicGeometry.MarkedCurves
