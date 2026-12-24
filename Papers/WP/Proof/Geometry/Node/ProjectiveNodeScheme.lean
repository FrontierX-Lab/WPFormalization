import Papers.WP.Proof.Geometry.Node.ProjectiveNodeGrading
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.Analysis.Complex.Basic

/-! The genuine scheme Proj(K[X,Y,Z]/(XY)), its structure morphism and
canonical standard Z-chart. No point quotient is substituted for Proj. -/
noncomputable section
namespace WP.Geometry.ProjectiveNode
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped WP.Geometry.ProjectiveNode

variable (K : Type*) [CommRing K]

abbrev conic : Scheme := Proj (grading K)

def structureMorphism : conic K ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero (grading K) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (grading K 0)))

theorem structureMorphism_proper : IsProper (structureMorphism K) := by
  let : IsProper (Proj.toSpecZero (grading K)) := inferInstance
  let : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap K (grading K 0)))) :=
    IsClosedImmersion.spec_of_surjective _ (degreeZero_algebraMap_surjective K)
  let : IsProper (Spec.map (CommRingCat.ofHom (algebraMap K (grading K 0)))) := inferInstance
  change IsProper (_ ≫ _)
  infer_instance

def zChart : (conic K).Opens := Proj.basicOpen (grading K) (variableClass K 2)
abbrev ChartRing := HomogeneousLocalization.Away (grading K) (variableClass K 2)

def zChartIso : (zChart K).toScheme ≅ Spec (CommRingCat.of (ChartRing K)) :=
  Proj.basicOpenIsoSpec (grading K) (variableClass K 2) (variableClass_degree_one K 2)
    Nat.zero_lt_one

def chartGroundMap : K →+* ChartRing K :=
  (HomogeneousLocalization.fromZeroRingHom (grading K) _).comp (algebraMap K (grading K 0))

scoped instance chartAlgebra : Algebra K (ChartRing K) := (chartGroundMap K).toAlgebra

open scoped WP.Geometry.ProjectiveNode

theorem zChartIso_base :
    (zChartIso K).inv ≫ (zChart K).ι ≫ structureMorphism K =
      Spec.map (CommRingCat.ofHom (chartGroundMap K)) := by
  change Proj.awayι (grading K) (variableClass K 2) (variableClass_degree_one K 2)
    Nat.zero_lt_one ≫ structureMorphism K = _
  rw [structureMorphism, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

def complexConic : Scheme := conic ℂ

theorem complex_structureMorphism_proper : IsProper (structureMorphism ℂ) :=
  structureMorphism_proper ℂ

end WP.Geometry.ProjectiveNode
