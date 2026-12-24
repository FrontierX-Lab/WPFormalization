import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodalAdjunctionLine
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothAffineKaehlerLine
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeSmoothAdjunction

/-! The descended nodal line has its actual relative Kähler realization on
the common smooth refinement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {R A C B : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing B]
  [Algebra R B]

private abbrev N (a : C) := NodeTensor.CoordinateRing C a
local instance affineNodeSmoothLineRing (a : C) : CommRing (N a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing C a))

/-- The smooth overlap uses the same ordered node map and its exact
relative Kähler module. -/
def actualEtaleNodeAdjunctionAffineSmoothIso [Algebra.FormallySmooth R B]
    (c : ActualAffineRelativeNodeChartMaps R C B) :
    ModuleCat.of B Ω[B⁄R] ≅ actualEtaleNodeAdjunctionAffineModule c := by
  letI : Algebra R C := c.coefficient.toAlgebra
  letI : Algebra (N c.smoothing) B := c.coordinate.toAlgebra
  letI : Algebra C B := (c.coordinate.comp (algebraMap C (N c.smoothing))).toAlgebra
  letI : IsScalarTower R C B := IsScalarTower.of_algebraMap_eq' c.ground_eq.symm
  letI : IsScalarTower C (N c.smoothing) B := IsScalarTower.of_algebraMap_eq' rfl
  letI := c.coefficient_etale.toAlgebra
  letI := c.coordinate_etale.toAlgebra
  exact (actualEtaleNodeGroundAdjunctionSmoothIso R C B c.smoothing).toModuleIso

variable [Algebra R A] [Algebra A B] [IsScalarTower R A B]
  [Algebra.Etale A B] [Module.FaithfullyFlat A B]

/-- On an original common smooth affine refinement the recovered node line
is the actual Kähler line over the original relative base. -/
def actualEtaleNodeAdjunctionCechSheaf_pullback_smooth [Algebra.FormallySmooth R B]
    (c : ActualAffineRelativeNodeChartMaps R C B) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (actualEtaleNodeAdjunctionCechSheaf (A := A) c) ≅
        actualSmoothAffineKaehlerLine (R := R) (A := B) :=
  actualEtaleNodeAdjunctionCechSheaf_pullback_native c ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso (actualEtaleNodeAdjunctionAffineSmoothIso c).symm

/-- The two literal original line sheaves on an affine smooth overlap
agree after pullback to their common étale refinement. -/
def actualAffineNodeSmoothLineComparison_onRefinement [Algebra.FormallySmooth R A]
    (c : ActualAffineRelativeNodeChartMaps R C B) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (actualEtaleNodeAdjunctionCechSheaf (A := A) c) ≅
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (actualSmoothAffineKaehlerLine (R := R) (A := A)) := by
  letI : Algebra.FormallySmooth R B := Algebra.FormallySmooth.comp R A B
  exact actualEtaleNodeAdjunctionCechSheaf_pullback_smooth c ≪≫
    (actualSmoothAffineKaehlerLine_etalePullback (R := R) (A := A) (T := B)).symm

end WP.AlgebraicGeometry.UniversalSmoothing
