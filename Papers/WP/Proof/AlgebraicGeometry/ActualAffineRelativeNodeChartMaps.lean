import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeRelativeAdjunctionFrameUnitBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeRelativeAdjunctionFrameUnitDiagonal
import Mathlib.RingTheory.RingHom.Etale

/-! Actual affine node chart maps remember which of the coinciding scalar
types acts through each projection of an overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

namespace WP.AlgebraicGeometry.UniversalSmoothing

private abbrev A (C : Type) [CommRing C] (a : C) := NodeTensor.CoordinateRing C a
local instance affineRelativeNodeMapRing (C : Type) [CommRing C] (a : C) : CommRing (A C a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing C a))

variable {R C D H B T : Type} [CommRing R] [CommRing C] [CommRing D] [CommRing H]
  [CommRing B] [CommRing T] [Algebra R B] [Algebra R T]

/-- The two genuine étale ring homomorphisms of an affine node chart,
with their actual composition to the original ground. -/
structure ActualAffineRelativeNodeChartMaps (R C B : Type) [CommRing R] [CommRing C]
    [CommRing B] [Algebra R B] where
  smoothing : C
  coefficient : R →+* C
  coordinate : A C smoothing →+* B
  coefficient_etale : coefficient.Etale
  coordinate_etale : coordinate.Etale
  ground_eq : (coordinate.comp (algebraMap C (A C smoothing))).comp coefficient = algebraMap R B

namespace ActualAffineRelativeNodeChartMaps

variable (L : ActualAffineRelativeNodeChartMaps R C B)

private abbrev coordinateRing := A C L.smoothing
private abbrev groundAlgebra := L.coefficient.toAlgebra
private abbrev coordinateAlgebra := L.coordinate.toAlgebra
private abbrev coefficientAlgebra := (L.coordinate.comp (algebraMap C L.coordinateRing)).toAlgebra

private theorem coordinateTower :
    letI := L.coordinateAlgebra
    letI := L.coefficientAlgebra
    IsScalarTower C L.coordinateRing B := by
  let := L.coordinateAlgebra
  let := L.coefficientAlgebra
  exact IsScalarTower.of_algebraMap_eq' rfl

private theorem groundTower :
    letI := L.groundAlgebra
    letI := L.coefficientAlgebra
    IsScalarTower R C B := by
  let := L.groundAlgebra
  let := L.coefficientAlgebra
  exact IsScalarTower.of_algebraMap_eq' L.ground_eq.symm

/-- Restrict the same affine chart along a literal étale ring map. -/
def refine (ρ : B →ₐ[R] T) (hρ : ρ.toRingHom.Etale) : ActualAffineRelativeNodeChartMaps R C T where
  smoothing := L.smoothing
  coefficient := L.coefficient
  coordinate := ρ.toRingHom.comp L.coordinate
  coefficient_etale := L.coefficient_etale
  coordinate_etale := RingHom.Etale.stableUnderComposition _ _ L.coordinate_etale hρ
  ground_eq := by
    ext x
    change ρ ((L.coordinate.comp (algebraMap C L.coordinateRing)).comp L.coefficient x) = _
    rw [RingHom.congr_fun L.ground_eq x, ρ.commutes]

/-- The literal pair-overlap transition unit using both original affine chart maps. -/
def frameUnit (M : ActualAffineRelativeNodeChartMaps R D B) : Bˣ := by
  letI := L.groundAlgebra
  letI := M.groundAlgebra
  letI := L.coefficientAlgebra
  letI := M.coefficientAlgebra
  letI := L.coordinateAlgebra
  letI := M.coordinateAlgebra
  letI := L.groundTower
  letI := M.groundTower
  letI := L.coordinateTower
  letI := M.coordinateTower
  letI := L.coefficient_etale.toAlgebra
  letI := M.coefficient_etale.toAlgebra
  letI := L.coordinate_etale.toAlgebra
  letI := M.coordinate_etale.toAlgebra
  exact actualEtaleNodeGroundAdjunctionFrameUnit R C D B L.smoothing M.smoothing

/-- The literal affine transition on the diagonal is the identity. -/
theorem frameUnit_diag : L.frameUnit L = 1 := by
  let := L.groundAlgebra
  let := L.coefficientAlgebra
  let := L.coordinateAlgebra
  let := L.groundTower
  let := L.coordinateTower
  let := L.coefficient_etale.toAlgebra
  let := L.coordinate_etale.toAlgebra
  exact actualEtaleNodeGroundAdjunctionFrameUnit_diag R C B L.smoothing

/-- On an actual triple overlap the affine transition through the middle
node chart is the product of the two affine units. -/
theorem frameUnit_cocycle (M : ActualAffineRelativeNodeChartMaps R D B)
    (N : ActualAffineRelativeNodeChartMaps R H B) :
    L.frameUnit N = L.frameUnit M * M.frameUnit N := by
  let := L.groundAlgebra
  let := M.groundAlgebra
  let := N.groundAlgebra
  let := L.coefficientAlgebra
  let := M.coefficientAlgebra
  let := N.coefficientAlgebra
  let := L.coordinateAlgebra
  let := M.coordinateAlgebra
  let := N.coordinateAlgebra
  let := L.groundTower
  let := M.groundTower
  let := N.groundTower
  let := L.coordinateTower
  let := M.coordinateTower
  let := N.coordinateTower
  let := L.coefficient_etale.toAlgebra
  let := M.coefficient_etale.toAlgebra
  let := N.coefficient_etale.toAlgebra
  let := L.coordinate_etale.toAlgebra
  let := M.coordinate_etale.toAlgebra
  let := N.coordinate_etale.toAlgebra
  exact actualEtaleNodeGroundAdjunctionFrameUnit_cocycle R C D B L.smoothing M.smoothing H N.smoothing

/-- Restrictions of the actual charts commute with successive coefficient maps. -/
theorem refine_comp {V : Type} [CommRing V] [Algebra R V]
    (ρ : B →ₐ[R] T) (σ : T →ₐ[R] V)
    (hρ : ρ.toRingHom.Etale) (hσ : σ.toRingHom.Etale)
    (h : (σ.comp ρ).toRingHom.Etale) :
    (L.refine ρ hρ).refine σ hσ = L.refine (σ.comp ρ) h := by
  cases L
  rfl

/-- Restriction through the identity leaves the same chart. -/
theorem refine_id (h : (AlgHom.id R B).toRingHom.Etale) : L.refine (AlgHom.id R B) h = L := by
  cases L
  rfl

/-- A literal map of étale refinements carries the pair unit to the
unit of the two refined charts. -/
theorem frameUnit_refine (M : ActualAffineRelativeNodeChartMaps R D B)
    (ρ : B →ₐ[R] T) (hρ : ρ.toRingHom.Etale) :
    Units.map ρ.toMonoidHom (L.frameUnit M) = (L.refine ρ hρ).frameUnit (M.refine ρ hρ) := by
  let L' := L.refine ρ hρ
  let M' := M.refine ρ hρ
  let := L.groundAlgebra
  let := M.groundAlgebra
  let := L.coefficientAlgebra
  let := M.coefficientAlgebra
  let := L.coordinateAlgebra
  let := M.coordinateAlgebra
  let : Algebra C T := L'.coefficientAlgebra
  let : Algebra D T := M'.coefficientAlgebra
  let : Algebra L.coordinateRing T := L'.coordinateAlgebra
  let : Algebra M.coordinateRing T := M'.coordinateAlgebra
  let := ρ.toRingHom.toAlgebra
  let := L.groundTower
  let := M.groundTower
  let : IsScalarTower R C T := L'.groundTower
  let : IsScalarTower R D T := M'.groundTower
  let := L.coordinateTower
  let := M.coordinateTower
  let : IsScalarTower C L.coordinateRing T := L'.coordinateTower
  let : IsScalarTower D M.coordinateRing T := M'.coordinateTower
  let : IsScalarTower R B T := IsScalarTower.of_algebraMap_eq' ρ.comp_algebraMap.symm
  let : IsScalarTower L.coordinateRing B T := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower M.coordinateRing B T := IsScalarTower.of_algebraMap_eq' rfl
  let := L.coefficient_etale.toAlgebra
  let := M.coefficient_etale.toAlgebra
  let := L.coordinate_etale.toAlgebra
  let := M.coordinate_etale.toAlgebra
  let : Algebra.Etale L.coordinateRing T := L'.coordinate_etale.toAlgebra
  let : Algebra.Etale M.coordinateRing T := M'.coordinate_etale.toAlgebra
  let := hρ.toAlgebra
  exact actualEtaleNodeGroundAdjunctionFrameUnit_baseChange R C D B T L.smoothing M.smoothing

end ActualAffineRelativeNodeChartMaps

end WP.AlgebraicGeometry.UniversalSmoothing
