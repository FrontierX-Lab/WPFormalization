import Papers.WP.Proof.Geometry.ActualAbsoluteProjectivePlanePositive
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicGlobalPlaneMap

/-! The pullback of the fixed positive plane line on the actual glued
four-marked family, with its two actual complementary sections. -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.GlobalFourMarked WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

/-- The actual positive-plane line pulled back to the original global family. -/
def actualFourMarkedGlobalLogarithmicLine : (Total K).Modules :=
  (Scheme.Modules.pullback (actualFourMarkedLogarithmicPlaneMap K)).obj
    (absoluteLogarithmicPlanePositive K)

/-- The two original linear logarithmic sections on the actual total scheme. -/
def actualFourMarkedGlobalLogarithmicSection (b : Bool) :
    SheafOfModules.unit (Total K).ringCatSheaf ⟶ actualFourMarkedGlobalLogarithmicLine K :=
  (unitPullbackIso (actualFourMarkedLogarithmicPlaneMap K)).inv ≫
    (Scheme.Modules.pullback (actualFourMarkedLogarithmicPlaneMap K)).map
      (absoluteLogarithmicPlaneComplementarySection K b)

/-- The comparison uses the exact actual local inclusion and the same
coefficient plane, before comparing with the original relative log Ext line. -/
def actualFourMarkedGlobalLogarithmicLine_local (i : Fin 3) :
    (Scheme.Modules.pullback (localInclusion K i)).obj (actualFourMarkedGlobalLogarithmicLine K) ≅
      (Scheme.Modules.pullback (actualMarkedLogarithmicLocalMap K i)).obj
        (absoluteLogarithmicPlanePositive K) :=
  (Scheme.Modules.pullbackComp (localInclusion K i) (actualFourMarkedLogarithmicPlaneMap K)).app
      (absoluteLogarithmicPlanePositive K) ≪≫
    (Scheme.Modules.pullbackCongr (actualFourMarkedLogarithmicPlaneMap_local K i)).app
      (absoluteLogarithmicPlanePositive K)

end WP.Geometry.GlobalConormal
