import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGlobalComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedPolynomialSectionMap
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveVariableCover
import Papers.WP.Proof.AlgebraicGeometry.ActualProjMapFromPreimageCoverOver
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! A finite subsystem of the original powers gives an integral map
from the full canonical section Proj and an actual proper kernel image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev weighted {R J : Type} [CommRing R] (d : ℕ) :=
  weightedHomogeneousSubmodule R (fun _ : J => d)

local instance {R J : Type} [CommRing R] (d : ℕ) : GradedAlgebra (weighted (R := R) (J := J) d) :=
  weightedGradedAlgebra _ _

private theorem weightedProjection_locallyOfFiniteType
    {R J : Type} [CommRing R] [Finite J] (d : ℕ) :
    LocallyOfFiniteType (gradedProjToCoefficients (weighted (R := R) (J := J) d)) := by
  let G := weighted (R := R) (J := J) d
  let A := MvPolynomial J R
  let a : A →ₐ[R] G 0 := {
    __ := GradedRing.projZeroRingHom' G
    commutes' := fun r => by
      change GradedRing.projZeroRingHom' G ((algebraMap R (G 0) r : G 0) : A) = _
      exact GradedRing.projZeroRingHom'_apply_coe G _ }
  let _ : Algebra.FiniteType R (G 0) :=
    Algebra.FiniteType.of_surjective a (GradedRing.projZeroRingHom'_surjective G)
  let _ : IsScalarTower R (G 0) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra.FiniteType (G 0) A := Algebra.FiniteType.of_restrictScalars_finiteType R (G 0) A
  let _ : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R (G 0)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact inferInstanceAs (LocallyOfFiniteType (Proj.toSpecZero G ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (G 0)))))

private theorem properImage_of_composite {X Y S : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ S)
    [IsProper (a ≫ b)] [IsSeparated b] [LocallyOfFiniteType b] : IsProper (a.imageι ≫ b) := by
  let _ : IsProper a := IsProper.of_comp a b
  let _ : IsProper (a.toImage ≫ a.imageι) := a.toImage_imageι.symm ▸ (inferInstance : IsProper a)
  let _ : IsProper a.toImage := IsProper.of_comp a.toImage a.imageι
  have hRange : Set.range a.toImage = Set.univ :=
    a.toImage.isClosedMap.isClosed_range.closure_eq.symm.trans a.toImage.denseRange.closure_eq
  let _ : Surjective a.toImage := ⟨Set.range_eq_univ.mp hRange⟩
  let _ : UniversallyClosed (a.toImage ≫ a.imageι ≫ b) := by
    rw [← Category.assoc, a.toImage_imageι]
    infer_instance
  let _ := UniversallyClosed.of_comp_surjective a.toImage (a.imageι ≫ b)
  exact { }

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R] {g m : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)

private abbrev X := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev H := actualAffineSectionRing_grade (p F) O (u F O A)

set_option maxRecDepth 5400 in
set_option maxHeartbeats 8000000 in
-- Compare the section Proj itself with the finite choice by its actual affine standard opens.
/-- A finite choice of generating powers gives an integral morphism of
the full original canonical Proj to the corresponding equal-weight Proj.
The original curve's image there is a proper scheme over the original base. -/
theorem actualForgetOnlyMarkCanonical_exists_integral_finiteSubsystem
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    ∃ (J : Type) (_ : Fintype J) (d : ℕ) (_ : 0 < d)
      (s : J → actualZariskiLinePowerSections O (u F O A) d),
      let G := weighted (R := R) (J := J) d
      ∃ a : Proj (H F O A) ⟶ Proj G,
        IsIntegralHom a ∧ a ≫ gradedProjToCoefficients G = gradedProjToCoefficients (H F O A) ∧
        (∀ i, a ⁻¹ᵁ Proj.basicOpen G (MvPolynomial.X i) = Proj.basicOpen (H F O A)
          (actualAffineSectionRing_gradeInclusion (p F) O (u F O A) d (s i))) ∧
        IsProper ((actualForgetOnlyMarkCanonical_globalComparison F O A hO hAff hRange ≫ a).imageι ≫
          gradedProjToCoefficients G) := by
  let _ : IsProper (p F) := F.prestable.proper
  let _ : CompactSpace (X F) := QuasiCompact.compactSpace_of_compactSpace (p F)
  have hGen := (actualZariskiLineSectionProj_generatedOpen_eq_top_iff O (u F O A)).mp
    (actualForgetOnlyMarkCanonical_generatedOpen_eq_top F O A hO hAff hRange)
  obtain ⟨J, hJ, d, hd, s, hs⟩ := exists_actualZariskiLinePowerSections_finite_common_degree_cover
    O (u F O A) hGen
  let _ : Fintype J := hJ
  let G := weighted (R := R) (J := J) d
  let c := actualForgetOnlyMarkCanonical_globalComparison F O A hO hAff hRange
  obtain ⟨hProper, hSurj, hOver⟩ := actualForgetOnlyMarkCanonical_globalComparison_properSurjective
    F O A hO hAff hRange
  let _ : IsProper c := hProper
  let _ : Surjective c := hSurj
  let ϕ (i : J) := actualAffineSectionRing_gradeInclusion (p F) O (u F O A) d (s i)
  have hϕ (i : J) : ϕ i ∈ H F O A d := by
    change ϕ i ∈ actualAffineSectionRing_grade (p F) O (u F O A) d
    rw [actualAffineSectionRing_grade_eq_range]
    exact ⟨s i, rfl⟩
  let f : G →+*ᵍ H F O A := actualWeightedPolynomialSectionMap (H F O A) (fun _ => d) ϕ hϕ
  let v (i : J) : MvPolynomial J R := MvPolynomial.X i
  have hv (i : J) : v i ∈ G d := isWeightedHomogeneous_X R (fun _ : J => d) i
  have hf (i : J) : f (v i) = ϕ i :=
    actualWeightedPolynomialSectionMap_X (H F O A) (fun _ => d) ϕ hϕ i
  have hCover : (⨆ i, (𝟙 (Proj (H F O A))) ⁻¹ᵁ Proj.basicOpen (H F O A) (f (v i))) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨y, rfl⟩ := c.surjective x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hs.symm ▸ Opens.mem_top y)
    refine Opens.mem_iSup.mpr ⟨i, ?_⟩
    rw [Scheme.Hom.id_preimage, hf]
    change y ∈ c ⁻¹ᵁ Proj.basicOpen (H F O A) (ϕ i)
    rw [show c ⁻¹ᵁ Proj.basicOpen (H F O A) (ϕ i) =
      actualZariskiLinePowerSections_nonvanishing O (u F O A) (s i) from
      actualForgetOnlyMarkCanonical_globalComparison_preimage_positive
        F O A hO hAff hRange (s i) hd]
    exact hi
  obtain ⟨a, ha, hCharts⟩ := exists_actualProjMap_from_preimageCover
    (𝟙 (Proj (H F O A))) f v (fun _ => d) hv (fun _ => hd) hCover
  have hBase (r : R) : f (algebraMap R (MvPolynomial J R) r) =
      algebraMap R (actualAffineSectionRing (p F) O (u F O A)) r :=
    (MvPolynomial.aeval ϕ).commutes r
  have hOver' : a ≫ gradedProjToCoefficients G = gradedProjToCoefficients (H F O A) := by
    simpa only [Category.id_comp] using actualProjMapFromPreimageCover_over
      (𝟙 (Proj (H F O A))) f v (fun _ => d) hv (fun _ => hd) hBase hCover a ha
  have hPre (i : J) : a ⁻¹ᵁ Proj.basicOpen G (v i) = Proj.basicOpen (H F O A) (ϕ i) := by
    simpa only [Scheme.Hom.id_preimage, hf] using hCharts (hv i) hd
  have hAffine : IsAffineHom a := isAffineHom_of_forall_exists_isAffineOpen a (fun x => by
    obtain ⟨i, hi⟩ := actualWeightedProjective_variableCover d hd x
    exact ⟨_, hi, Proj.isAffineOpen_basicOpen G _ (hv i) hd,
      (hPre i).symm ▸ Proj.isAffineOpen_basicOpen (H F O A) _ (hϕ i) hd⟩)
  let b := gradedProjToCoefficients G
  let _ : IsSeparated b := by unfold b gradedProjToCoefficients; infer_instance
  let _ : LocallyOfFiniteType b := weightedProjection_locallyOfFiniteType d
  let _ : IsProper ((c ≫ a) ≫ b) := by
    rw [Category.assoc, hOver', hOver]
    infer_instance
  let _ : IsProper (c ≫ a) := IsProper.of_comp _ b
  have hIntegral : IsIntegralHom a := IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr
    ⟨UniversallyClosed.of_comp_surjective c a, hAffine⟩
  exact ⟨J, hJ, d, hd, s, a, hIntegral, hOver', hPre, properImage_of_composite (c ≫ a) b⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3400000 in
-- The target is finite type independently of finite generation of the canonical ring.
/-- The finite subsystem factors the canonical projection through an affine
morphism to a separated scheme locally of finite type over the original base. -/
theorem actualForgetOnlyMarkCanonical_exists_affineTarget
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    ∃ (P : Scheme.{0}) (p : P ⟶ Spec (CommRingCat.of R)) (a : Proj (H F O A) ⟶ P),
      IsSeparated p ∧ LocallyOfFiniteType p ∧ IsAffineHom a ∧
        a ≫ p = gradedProjToCoefficients (H F O A) := by
  obtain ⟨J, hJ, d, _, _, a, ha, hv, _, _⟩ :=
    actualForgetOnlyMarkCanonical_exists_integral_finiteSubsystem F O A hO hAff hRange
  let _ : Fintype J := hJ
  let _ : IsIntegralHom a := ha
  let G := weighted (R := R) (J := J) d
  refine ⟨Proj G, gradedProjToCoefficients G, a, ?_,
    weightedProjection_locallyOfFiniteType d, inferInstance, hv⟩
  unfold gradedProjToCoefficients
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves
