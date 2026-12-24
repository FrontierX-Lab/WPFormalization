import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodalAdjunctionNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeAdjunctionCechDescent

/-! Affine descent gives the actual framed relative adjunction on the
chosen original Zariski neighbourhood of a curve point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace WP.AlgebraicGeometry
namespace UniversalSmoothing

variable {R A C B : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [Algebra.Etale A B] [Module.FaithfullyFlat A B]

/-- Pullback of the descended line is the native ordered node adjunction module. -/
def actualEtaleNodeAdjunctionCechSheaf_pullback_native (c : ActualAffineRelativeNodeChartMaps R C B) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (actualEtaleNodeAdjunctionCechSheaf (A := A) c) ≅
        tilde (R := CommRingCat.of B) (actualEtaleNodeAdjunctionAffineModule c) :=
  actualEtaleNodeAdjunctionCechSheaf_pullback c ≪≫ tildeSelf.symm ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso (actualEtaleNodeAdjunctionAffineFrame c)

end UniversalSmoothing

namespace MarkedCurves

open UniversalSmoothing

variable {R : Type} [CommRing R] {X Y : Scheme.{0}}
  {p : X ⟶ Spec (CommRingCat.of R)} {j : Y ⟶ X} {x : X}
  {c : ActualRelativeStandardNodeChart p j}
  (N : ActualAffineNodalAdjunctionNeighbourhood p j x c)

/-- The relative node adjunction sheaf on the original affine neighbourhood. -/
def ActualAffineNodalAdjunctionNeighbourhood.adjunctionSheaf :
    letI := N.ringA
    (Spec (CommRingCat.of N.A)).Modules := by
  letI := N.ringA
  letI := N.ringB
  letI := N.groundA
  letI := N.groundB
  letI := N.coverAlgebra
  letI := N.groundTower
  letI := N.coverEtale
  letI := N.coverFaithfullyFlat
  letI := c.coeffRing
  exact actualEtaleNodeAdjunctionCechSheaf (A := N.A) N.chartMaps

/-- The actual relative adjunction sheaf is locally free on that neighbourhood. -/
theorem ActualAffineNodalAdjunctionNeighbourhood.adjunctionSheaf_locallyFree :
    letI := N.ringA
    N.adjunctionSheaf.IsLocallyFree := by
  let := N.ringA
  let := N.ringB
  let := N.groundA
  let := N.groundB
  let := N.coverAlgebra
  let := N.groundTower
  let := N.coverEtale
  let := N.coverFaithfullyFlat
  let := c.coeffRing
  exact actualEtaleNodeAdjunctionCechSheaf_locallyFree (A := N.A) N.chartMaps

/-- Its pullback is the original node line on the actual affine refinement. -/
def ActualAffineNodalAdjunctionNeighbourhood.adjunctionSheaf_pullback :
    letI := N.ringA
    letI := N.ringB
    letI := N.coverAlgebra
    letI := N.groundB
    letI := c.coeffRing
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap N.A N.B)))).obj
      N.adjunctionSheaf ≅ tilde (R := CommRingCat.of N.B) (actualEtaleNodeAdjunctionAffineModule N.chartMaps) := by
  letI := N.ringA
  letI := N.ringB
  letI := N.groundA
  letI := N.groundB
  letI := N.coverAlgebra
  letI := N.groundTower
  letI := N.coverEtale
  letI := N.coverFaithfullyFlat
  letI := c.coeffRing
  exact actualEtaleNodeAdjunctionCechSheaf_pullback_native N.chartMaps

end MarkedCurves
end WP.AlgebraicGeometry
