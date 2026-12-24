import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeLineFieldCoordinateIso
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! The actual finite polynomial chart and its scheme coordinate commute
with coefficient change of the original relative line. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev P (R : Type) [CommRing R] := Spec (CommRingCat.of (Polynomial R))
private abbrev p (R : Type) [CommRing R] :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))

/-- The actual polynomial variable after coefficient change gives the
literal coefficient-change map of the original affine polynomial schemes. -/
theorem actualPolynomialChart_sectionMorphism_X_scalarChange
    {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T) :
    sectionMorphism (p T ≫ Spec.map (CommRingCat.ofHom φ))
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial T))).inv X) =
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) := by
  let E := Scheme.ΓSpecIso (CommRingCat.of (Polynomial T))
  have hC : constants (p T ≫ Spec.map (CommRingCat.ofHom φ)) =
      CommRingCat.ofHom φ ≫ CommRingCat.ofHom Polynomial.C ≫ E.inv := by
    unfold constants
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  apply ext_to_Spec
  rw [Scheme.Γ_map_op, Scheme.Γ_map_op, sectionMorphism_coordinates,
    ← Scheme.ΓSpecIso_inv_naturality]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change Polynomial.eval₂ (constants (p T ≫ Spec.map (CommRingCat.ofHom φ))).hom
      (E.inv X) (C r) = E.inv (Polynomial.map φ (C r))
    rw [Polynomial.eval₂_C, hC, Polynomial.map_C]
    rfl
  · change Polynomial.eval₂ (constants (p T ≫ Spec.map (CommRingCat.ofHom φ))).hom
      (E.inv X) X = E.inv (Polynomial.map φ X)
    rw [Polynomial.eval₂_X, Polynomial.map_X]

variable {K R T : Type} [Field K] [CommRing R] [CommRing T]
    (ρ : Polynomial K →+* R) (φ : R →+* T)
private abbrev r := Spec.map (CommRingCat.ofHom φ)

private theorem composed_basePoint :
    r φ ≫ basePoint K R ρ = basePoint K T (φ.comp ρ) := by
  rw [basePoint, basePoint, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1

/-- The actual inclusion of the scalar-changed original line is its
canonical pullback map to the original relative line. -/
def actualRelativeLine_affineBaseChangeIso :
    pullback (toBase K R ρ) (r φ) ≅ Line K T (φ.comp ρ) :=
  iteratedPullbackIso (WP.Geometry.NonzeroProjectiveLine.lineStructureMorphism K)
    (basePoint K R ρ) (r φ) ≪≫ pullback.congrHom rfl (composed_basePoint ρ φ)

private theorem actualRelativeLine_affineBaseChangeIso_inv_original :
    (actualRelativeLine_affineBaseChangeIso ρ φ).inv ≫
      pullback.fst (toBase K R ρ) (r φ) ≫ toLine K R ρ = toLine K T (φ.comp ρ) := by
  let q₀ := WP.Geometry.NonzeroProjectiveLine.lineStructureMorphism K
  let a := iteratedPullbackIso q₀ (basePoint K R ρ) (r φ)
  have ha : a.inv ≫ pullback.fst (toBase K R ρ) (r φ) ≫ toLine K R ρ =
      pullback.fst q₀ (r φ ≫ basePoint K R ρ) := by
    change a.inv ≫ pullback.fst (pullback.snd q₀ (basePoint K R ρ)) (r φ) ≫
      pullback.fst q₀ (basePoint K R ρ) = _
    rw [← iteratedPullbackIso_fst q₀ (basePoint K R ρ) (r φ), a.inv_hom_id_assoc]
  simp only [actualRelativeLine_affineBaseChangeIso, Iso.trans_inv, Category.assoc]
  change (pullback.congrHom (show q₀ = q₀ from rfl) (composed_basePoint ρ φ)).inv ≫
    a.inv ≫ pullback.fst (toBase K R ρ) (r φ) ≫ toLine K R ρ = _
  rw [ha]
  simp [pullback.congrHom, toLine, q₀]

/-- The comparison is Cartesian over the actual new base. -/
@[reassoc]
theorem actualRelativeLine_affineBaseChangeIso_inv_over :
    (actualRelativeLine_affineBaseChangeIso ρ φ).inv ≫
      pullback.snd (toBase K R ρ) (r φ) = toBase K T (φ.comp ρ) := by
  let q₀ := WP.Geometry.NonzeroProjectiveLine.lineStructureMorphism K
  let a := iteratedPullbackIso q₀ (basePoint K R ρ) (r φ)
  have ha : a.inv ≫ pullback.snd (toBase K R ρ) (r φ) =
      pullback.snd q₀ (r φ ≫ basePoint K R ρ) := by
    change a.inv ≫ pullback.snd (pullback.snd q₀ (basePoint K R ρ)) (r φ) = _
    rw [← iteratedPullbackIso_snd q₀ (basePoint K R ρ) (r φ), a.inv_hom_id_assoc]
  simp only [actualRelativeLine_affineBaseChangeIso, Iso.trans_inv, Category.assoc]
  change (pullback.congrHom (show q₀ = q₀ from rfl) (composed_basePoint ρ φ)).inv ≫
    a.inv ≫ pullback.snd (toBase K R ρ) (r φ) = _
  rw [ha]
  simp [pullback.congrHom, toBase, q₀]

set_option maxHeartbeats 1450000 in
-- The original projective and ground projections determine the actual chart comparison.
/-- The literal original polynomial chart has exactly the expected
coefficient-change square on the same actual relative line. -/
@[reassoc]
theorem actualRelativeLine_affineBaseChangeIso_inv_chart (b : Bool) :
    polynomialChart K T (φ.comp ρ) b ≫ (actualRelativeLine_affineBaseChangeIso ρ φ).inv ≫
      pullback.fst (toBase K R ρ) (r φ) =
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ)) ≫ polynomialChart K R ρ b := by
  apply pullback.hom_ext
  · change _ ≫ toLine K R ρ = _ ≫ toLine K R ρ
    simp only [Category.assoc, actualRelativeLine_affineBaseChangeIso_inv_original,
      polynomialChart_original]
    rw [← Category.assoc (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))),
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, Polynomial.mapRingHom_comp]
    rfl
  · change _ ≫ toBase K R ρ = _ ≫ toBase K R ρ
    simp only [Category.assoc, polynomialChart_ground, pullback.condition,
      actualRelativeLine_affineBaseChangeIso_inv_over_assoc]
    rw [← Category.assoc (polynomialChart K T (φ.comp ρ) b), polynomialChart_ground,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact (Polynomial.map_C φ).symm

end WP.AlgebraicGeometry.MarkedCurves
