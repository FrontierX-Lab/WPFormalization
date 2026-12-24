import Papers.WP.Proof.Geometry.Node.ProjectiveZeroInfinityComparison

/-! The canonical old-conic comparison is an isomorphism onto the literal
categorical zero fibre of the unchanged proper smoothing. The proof is local
on the actual three pulled-back standard opens, with both projections. -/
noncomputable section
namespace WP.Geometry.ProjectiveZeroFiber
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.ProjectiveZeroFiber
variable (K : Type*) [Field K]

def fiberStandardChart (i : Fin 3) : (ZeroFiber K).Opens :=
  pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K) ⁻¹ᵁ
    ProjectiveSmoothing.standardChart K i

theorem fiberStandardCharts_cover : ⨆ i : Fin 3, fiberStandardChart K i = ⊤ :=
  Scheme.Hom.iSup_preimage_eq_top _ (ProjectiveSmoothing.standardCharts_cover K)

theorem comparison_isIso : IsIso (comparison K) := by
  apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme) (f := comparison K)
    (fiberStandardChart K) (fiberStandardCharts_cover K)).mpr
  intro i
  fin_cases i
  · exact comparison_restrict_infinity_isIso K false
  · exact comparison_restrict_infinity_isIso K true
  · exact comparison_restrict_z_isIso K

scoped instance comparisonIsoInstance : IsIso (comparison K) := comparison_isIso K
open scoped WP.Geometry.ProjectiveZeroFiber

def zeroFibreIso : ProjectiveNode.conic K ≅ ZeroFiber K := asIso (comparison K)

@[reassoc] theorem zeroFibreIso_hom_fst : (zeroFibreIso K).hom ≫
    pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K) =
      specializationMorphism K := comparison_fst K

@[reassoc] theorem zeroFibreIso_hom_snd : (zeroFibreIso K).hom ≫
    pullback.snd (ProjectiveSmoothing.structureMorphism K) (zeroPoint K) =
      ProjectiveNode.structureMorphism K := comparison_snd K

@[reassoc] theorem zeroFibreIso_hom_ground : (zeroFibreIso K).hom ≫
    pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K) ≫
      ProjectiveSmoothing.groundMorphism K = ProjectiveNode.structureMorphism K :=
  comparison_ground K

@[reassoc] theorem zeroFibreIso_inv_specialization : (zeroFibreIso K).inv ≫
    specializationMorphism K =
      pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K) := by
  rw [← zeroFibreIso_hom_fst, Iso.inv_hom_id_assoc]

@[reassoc] theorem zeroFibreIso_inv_structure : (zeroFibreIso K).inv ≫
    ProjectiveNode.structureMorphism K =
      pullback.snd (ProjectiveSmoothing.structureMorphism K) (zeroPoint K) := by
  rw [← zeroFibreIso_hom_snd, Iso.inv_hom_id_assoc]

theorem specialization_isPullback : IsPullback (specializationMorphism K)
    (ProjectiveNode.structureMorphism K) (ProjectiveSmoothing.structureMorphism K)
      (zeroPoint K) :=
  IsPullback.of_iso_pullback ⟨specializationMorphism_base K⟩ (zeroFibreIso K)
    (zeroFibreIso_hom_fst K) (zeroFibreIso_hom_snd K)

def complexZeroFibreIso : ProjectiveNode.conic ℂ ≅ ZeroFiber ℂ := zeroFibreIso ℂ

theorem complexComparison_isIso : IsIso (comparison ℂ) := comparison_isIso ℂ

theorem complexSpecialization_isPullback : IsPullback (specializationMorphism ℂ)
    (ProjectiveNode.structureMorphism ℂ) (ProjectiveSmoothing.structureMorphism ℂ)
      (zeroPoint ℂ) := specialization_isPullback ℂ

end WP.Geometry.ProjectiveZeroFiber
