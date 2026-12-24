import Papers.WP.Proof.Geometry.Node.ProjectiveSmoothingGrading
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! The genuine proper Proj smoothing over Spec K[T] and its standard Z-chart. -/
noncomputable section
namespace WP.Geometry.ProjectiveSmoothing
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped WP.Geometry.ProjectiveSmoothing
variable (K : Type*) [CommRing K]

abbrev totalScheme : Scheme := Proj (grading K)

def structureMorphism : totalScheme K ⟶ Spec (CommRingCat.of (Base K)) :=
  Proj.toSpecZero (grading K) ≫ Spec.map (CommRingCat.ofHom (algebraMap (Base K) (grading K 0)))

theorem structureMorphism_proper : IsProper (structureMorphism K) := by
  let : IsProper (Proj.toSpecZero (grading K)) := inferInstance
  let : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap (Base K) (grading K 0)))) :=
    IsClosedImmersion.spec_of_surjective _ (degreeZero_algebraMap_surjective K)
  let : IsProper (Spec.map (CommRingCat.ofHom (algebraMap (Base K) (grading K 0)))) :=
    inferInstance
  change IsProper (_ ≫ _)
  infer_instance

def zChart : (totalScheme K).Opens := Proj.basicOpen (grading K) (variableClass K 2)
abbrev ChartRing := HomogeneousLocalization.Away (grading K) (variableClass K 2)

def zChartIso : (zChart K).toScheme ≅ Spec (CommRingCat.of (ChartRing K)) :=
  Proj.basicOpenIsoSpec (grading K) (variableClass K 2) (variableClass_degree_one K 2)
    Nat.zero_lt_one

def chartGroundMap : Base K →+* ChartRing K :=
  (HomogeneousLocalization.fromZeroRingHom (grading K) _).comp
    (algebraMap (Base K) (grading K 0))
scoped instance (priority := 2000) chartBaseAlgebra : Algebra (Base K) (ChartRing K) := (chartGroundMap K).toAlgebra

scoped instance (priority := 2000) chartBaseModule : Module (Base K) (ChartRing K) :=
  (chartGroundMap K).toAlgebra.toModule
scoped instance (priority := 2000) chartBaseSMul : SMul (Base K) (ChartRing K) :=
  (chartGroundMap K).toAlgebra.toSMul

scoped instance chartKAlgebra : Algebra K (ChartRing K) :=
  ((chartGroundMap K).comp (algebraMap K (Base K))).toAlgebra
scoped instance chartTower : IsScalarTower K (Base K) (ChartRing K) :=
  IsScalarTower.of_algebraMap_eq (R := K) (S := Base K) (A := ChartRing K) (fun _ => rfl)
open scoped WP.Geometry.ProjectiveSmoothing

@[reassoc] theorem zChartIso_base :
    (zChartIso K).inv ≫ (zChart K).ι ≫ structureMorphism K =
      Spec.map (CommRingCat.ofHom (chartGroundMap K)) := by
  change Proj.awayι (grading K) (variableClass K 2) (variableClass_degree_one K 2)
    Nat.zero_lt_one ≫ structureMorphism K = _
  rw [structureMorphism, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

def groundMorphism : totalScheme K ⟶ Spec (CommRingCat.of K) :=
  structureMorphism K ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Base K)))

end WP.Geometry.ProjectiveSmoothing
