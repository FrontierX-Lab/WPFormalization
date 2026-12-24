import Papers.WP.Proof.Geometry.ActualFourMarkedGlobalLogarithmicLine
import Papers.WP.Proof.Geometry.ActualFourMarkedLocalLogarithmicLineComparison
import Papers.WP.Proof.Geometry.ActualFourMarkedCanonicalLogarithmicTwistOnConic
import Papers.WP.Proof.Geometry.ActualFourMarkedCanonicalExtLineComparison

/-! On each original base chart, the actual fixed-plane logarithmic
line is the canonical logarithmic twist of the original stable family. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.GlobalFourMarked WP.Geometry.OriginalMarkedCartier
open WP.Geometry.OriginalMarkedLogExt WP.Geometry.ModuleHomSheaf

namespace WP.Geometry.GlobalConormal

open ProjectiveMarkedSmoothing

variable (K : Type) [Field K]

private theorem originalConic_isSeparated : (Family K).IsSeparated := by
  let f := structureMorphism K ≫ (markedBaseIso K).hom
  let : IsProper (structureMorphism K) := structureMorphism_proper K
  let : IsProper f := inferInstanceAs (IsProper (structureMorphism K ≫ (markedBaseIso K).hom))
  constructor
  rw [← terminal.comp_from f]
  infer_instance

/-- The line formed from the actual canonical module and actual
stable marking divisor reads as the original conic logarithmic Ext line. -/
def actualFourMarkedOriginalStableCanonicalLogExtIso (i : Fin 3) :
    actualFourMarkedOriginalStableCanonicalLogLine K i ≅ logExt K := by
  let := originalConic_isSeparated K
  exact actualFourMarkedStableCanonicalLogarithmicTwistOnConic K i ≪≫
    Pullback.homIso (Family K) (Iso.refl (markedIdealSheaf K))
      (actualFourMarkedCanonicalExtLineIso K)

/-- The global fixed-plane line is the actual stable canonical
logarithmic twist after restriction to this original affine base chart. -/
def actualFourMarkedGlobalLogarithmicLine_stableLocalIso (i : Fin 3) :
    (Scheme.Modules.pullback (localInclusion K i)).obj (actualFourMarkedGlobalLogarithmicLine K) ≅
      actualFourMarkedOriginalStableCanonicalLogLine K i :=
  actualFourMarkedGlobalLogarithmicLine_local K i ≪≫
    actualMarkedLogarithmicLocalPositiveIso K i ≪≫
    (actualFourMarkedOriginalStableCanonicalLogExtIso K i).symm

end WP.Geometry.GlobalConormal
