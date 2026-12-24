import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveMonicCanonicalSourceOpen

/-! Actual normalized monic coordinates match the original principal
coefficient open and the literal source restriction maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite Polynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.ActualProjectiveLineMonicPresentation

variable {K : Type} [Field K] {X : Scheme.{0}} {f : X ⟶ projectiveLine K}
  (C : ActualProjectiveLineMonicPresentation f)

private abbrev j := linePolynomialChart K C.chart
private abbrev U := (j C).opensRange
private abbrev V := f ⁻¹ᵁ C.openSet
private abbrev R := Localization.Away C.coefficient
private abbrev S := Localization.Away C.polynomialCoefficient
private abbrev T₀ := Γ(projectiveLine K, C.openSet)
private abbrev B₀ := Γ(X, V C)
private abbrev P₀ := AdjoinRoot C.absolutePolynomial
private abbrev hA := isAffineOpen_opensRange (j C)

local instance monicActualSectionAction : Algebra (T₀ C) (B₀ C) :=
  (f.app C.openSet).hom.toAlgebra

/-- The original monic polynomial coefficient localization is the
literal section ring of the actual principal target open. -/
def absolutePrincipalCoefficientEquiv : S C ≃+* T₀ C :=
  C.polynomialCoefficientEquiv.symm.trans
    (actualAffineBasicOpenCoefficientEquiv (U C) (hA C) C.coefficient).toRingEquiv

/-- The monic source equation acts through exactly the original
principal-open map on the original source section ring. -/
theorem absolutePrincipalCoefficient_source (s : S C) :
    letI := C.absoluteSourceGround
    C.absoluteGroundComparison (algebraMap (S C) (P₀ C) s) =
      algebraMap (T₀ C) (B₀ C) (C.absolutePrincipalCoefficientEquiv s) := by
  let := C.absoluteSourceGround
  let := C.absoluteAlgebra
  change C.absoluteComparison (algebraMap (S C) (P₀ C) s) = _
  rw [C.absoluteComparison.commutes]
  rfl

set_option maxHeartbeats 850000 in
-- Preserve the literal polynomial coordinate while transporting the localization.
/-- Original polynomial functions of the line restrict to the same
actual section on the monic coefficient open. -/
theorem absolutePrincipalCoefficient_polynomial (g : K[X]) :
    C.absolutePrincipalCoefficientEquiv (algebraMap K[X] (S C) g) =
      (projectiveLine K).presheaf.map
        (homOfLE ((projectiveLine K).basicOpen_le C.coefficient)).op
          ((affineImageSectionsIso (j C)).inv g) := by
  let e := (affineImageSectionsIso (j C)).commRingCatIsoToRingEquiv
  let ρ := (projectiveLine K).presheaf.map
    (homOfLE ((projectiveLine K).basicOpen_le C.coefficient)).op
  let : Algebra Γ(projectiveLine K, U C) (T₀ C) := ρ.hom.toAlgebra
  let d := actualAffineBasicOpenCoefficientEquiv (U C) (hA C) C.coefficient
  have h : C.polynomialCoefficientEquiv
      (algebraMap Γ(projectiveLine K, U C) (R C) (e.symm g)) = algebraMap K[X] (S C) g := by
    rw [polynomialCoefficientEquiv, IsLocalization.ringEquivOfRingEquiv_eq]
    change algebraMap K[X] (S C) (e (e.symm g)) = _
    rw [RingEquiv.apply_symm_apply]
  have h' := congrArg C.polynomialCoefficientEquiv.symm h
  rw [RingEquiv.symm_apply_apply] at h'
  change d (C.polynomialCoefficientEquiv.symm
    (algebraMap K[X] (S C) g)) = ρ (e.symm g)
  rw [← h', d.commutes]
  rfl

variable [IsFinite f] {W : X.Opens} (hW : IsAffineOpen W)
  (h : W ≤ C.absoluteSourceToOriginal.opensRange)

include h in
private theorem hWV : W ≤ V C := by
  have hr : C.absoluteSourceToOriginal.opensRange = V C :=
    C.absoluteSourceToOriginal_opensRange
  exact h.trans hr.le
private abbrev hV : IsAffineOpen (V C) := ((hA C).basicOpen C.coefficient).preimage f

/-- On its original affine source open the normalized monic spectrum
is the spectrum of the actual source section isomorphism. -/
theorem absoluteSourceToOriginal_specMap :
    letI := C.absoluteSourceGround
    C.absoluteSourceToOriginal =
      Spec.map (CommRingCat.ofHom C.absoluteGroundComparison.symm.toRingHom) ≫ (hV C).fromSpec := by
  let := C.absoluteSourceGround
  change (Spec.map (CommRingCat.ofHom C.absoluteGroundComparison.symm.toRingHom) ≫
    (hV C).isoSpec.inv) ≫ (V C).ι = _
  rw [Category.assoc, (hV C).isoSpec_inv_ι]

/-- The source section ring of an actual smaller open is a literal
algebra over the original principal-open source section ring. -/
@[instance_reducible]
def actualAffineSourceRestrictionAlgebra : Algebra (B₀ C) Γ(X, W) :=
  (X.presheaf.map (homOfLE (hWV C h)).op).hom.toAlgebra

set_option maxRecDepth 4200 in
set_option maxHeartbeats 1550000 in
-- Compare the actual two affine maps into the literal original source.
/-- The actual source subopen action agrees with the literal source
restriction after identifying the original monic section ring. -/
theorem actualAffineSourceAlgebra_absoluteSourceGroundRestriction (a : P₀ C) :
    letI := C.absoluteSourceGround
    letI := C.actualAffineSourceAlgebra hW h
    letI := C.actualAffineSourceRestrictionAlgebra h
    algebraMap (P₀ C) Γ(X, W) a =
      algebraMap (B₀ C) Γ(X, W) (C.absoluteGroundComparison a) := by
  let := C.absoluteSourceGround
  let := C.actualAffineSourceAlgebra hW h
  let := C.actualAffineSourceRestrictionAlgebra h
  let e := C.absoluteGroundComparison
  let g := Spec.map (CommRingCat.ofHom e.toRingHom)
  let i := actualAffineSubopenMap (hV C) hW (hWV C h)
  have hg : g ≫ C.absoluteSourceToOriginal = (hV C).fromSpec := by
    rw [C.absoluteSourceToOriginal_specMap, ← Category.assoc, ← Spec.map_comp]
    have he : CommRingCat.ofHom e.symm.toRingHom ≫ CommRingCat.ofHom e.toRingHom =
        𝟙 (CommRingCat.of (B₀ C)) := by
      ext x
      exact e.apply_symm_apply x
    rw [he, Spec.map_id, Category.id_comp]
  have hi : i ≫ g = C.fromActualAffineSourceOpen hW h := by
    apply (cancel_mono C.absoluteSourceToOriginal).mp
    rw [Category.assoc, hg, actualAffineSubopenMap_comp, fromActualAffineSourceOpen_comp]
  have hI := ActualRelativeCanonicalModuleFrame.actualAffineSubopenMap_eq_Spec_map
    (hV C) hW (hWV C h)
  change i = _ at hI
  change (Spec.preimage (C.fromActualAffineSourceOpen hW h)).hom a = _
  rw [← hi, hI, Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.ActualProjectiveLineMonicPresentation
