import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeLineSameGround
import Papers.WP.Proof.Geometry.Node.ProjectiveLineSchemeThreePointRigidity

/-! The literal polynomial coordinate on the original finite affine
chart tests the whole original relative projective-line isomorphism. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineRigidity
open WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev polynomialProjection (R : Type) [CommRing R] :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))

/-- The literal polynomial variable on the original affine polynomial
chart generates its actual identity morphism. -/
theorem actualPolynomialChart_sectionMorphism_X (R : Type) [CommRing R] :
    sectionMorphism (polynomialProjection R)
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv X) = 𝟙 _ := by
  let E := Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))
  have hc : constants (polynomialProjection R) =
      CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R) ≫ E.inv := by
    apply (cancel_mono E.hom).mp
    rw [constants, Category.assoc, show (polynomialProjection R).appTop ≫ E.hom =
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ CommRingCat.ofHom Polynomial.C
      from Scheme.ΓSpecIso_naturality (CommRingCat.ofHom Polynomial.C),
      Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply ext_to_Spec
  rw [Scheme.Γ_map_op, Scheme.Γ_map_op, sectionMorphism_coordinates,
    Scheme.Hom.id_appTop, Category.comp_id]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change Polynomial.eval₂ (constants (polynomialProjection R)).hom (E.inv X) (C r) = E.inv (C r)
    rw [Polynomial.eval₂_C, hc]
    rfl
  · change Polynomial.eval₂ (constants (polynomialProjection R)).hom (E.inv X) X = E.inv X
    rw [Polynomial.eval₂_X]

variable (K : Type) [Field K]
private abbrev ρ := Polynomial.evalRingHom (0 : K)

private theorem fieldBasePoint_id : basePoint K K (ρ K) = 𝟙 _ := by
  rw [basePoint, ← Spec.map_id]
  congr 1
  ext r
  exact Polynomial.eval_C

/-- The original relative projective line over its own field is the
actual original projective line, through its genuine base-change map. -/
def actualRelativeLine_selfFieldIso : Line K K (ρ K) ≅ projectiveLine K := by
  let : IsIso (basePoint K K (ρ K)) :=
    (fieldBasePoint_id K).symm ▸ inferInstanceAs (IsIso (𝟙 _))
  let : IsIso (toLine K K (ρ K)) := by
    change IsIso (pullback.fst (lineStructureMorphism K) (basePoint K K (ρ K)))
    infer_instance
  exact asIso (toLine K K (ρ K))

/-- The self-field comparison preserves the genuine finite polynomial chart. -/
@[reassoc]
theorem actualRelativeLine_selfFieldIso_finite_chart :
    polynomialChart K K (ρ K) false ≫ (actualRelativeLine_selfFieldIso K).hom =
      lineChartEmbedding K := by
  change polynomialChart K K (ρ K) false ≫ toLine K K (ρ K) = _
  have h : coefficientMap K K (ρ K) = RingHom.id K := by
    ext r
    exact Polynomial.eval_C
  rw [polynomialChart_original, h, Polynomial.mapRingHom_id]
  change Spec.map (𝟙 (CommRingCat.of (Polynomial K))) ≫ lineChartEmbedding K = _
  rw [Spec.map_id, Category.id_comp]

set_option maxHeartbeats 1350000 in
-- The dense affine chart is that of the actual projective line over the field.
/-- A morphism from the original self-field line to any original relative
line on that field, over the actual ground and with finite coordinate X,
is exactly the original same-ground isomorphism. -/
theorem actualRelativeLine_fieldMorphism_eq_sameGroundIso
    {L : Type} [Field L] (σ : Polynomial L →+* K) (a : Line K K (ρ K) ⟶ Line L K σ)
    (hOver : a ≫ toBase L K σ = toBase K K (ρ K))
    (hChart : polynomialChart K K (ρ K) false ≫ a =
      sectionMorphism (polynomialChart K K (ρ K) false ≫ toBase K K (ρ K))
          ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv X) ≫
        polynomialChart L K σ false) :
    a = (actualRelativeLine_sameGroundIso (ρ K) σ).hom := by
  let e := actualRelativeLine_selfFieldIso K
  let w := actualRelativeLine_sameGroundIso (ρ K) σ
  let q := toBase L K σ
  have hA : polynomialChart K K (ρ K) false ≫ a = polynomialChart L K σ false := by
    rw [hChart, WP.Geometry.RelativeP1.polynomialChart_ground]
    change sectionMorphism (polynomialProjection K) _ ≫ _ = _
    rw [actualPolynomialChart_sectionMorphism_X, Category.id_comp]
  have hE : lineChartEmbedding K ≫ e.inv = polynomialChart K K (ρ K) false := by
    have hh : polynomialChart K K (ρ K) false ≫ e.hom = lineChartEmbedding K :=
      actualRelativeLine_selfFieldIso_finite_chart K
    rw [← hh, Category.assoc, e.hom_inv_id, Category.comp_id]
  have hQ : e.inv ≫ a ≫ q = e.inv ≫ w.hom ≫ q := by
    rw [hOver, actualRelativeLine_sameGroundIso_over]
  let : IsProper (lineStructureMorphism L) := lineStructure_proper L
  let : IsSeparated q := by
    change IsSeparated (pullback.snd (lineStructureMorphism L) (basePoint L K σ))
    infer_instance
  let : IsReduced (projectiveLine K) := WP.Geometry.ProjectiveLineGeometry.projectiveLine_reduced K
  let : IsDominant (lineChartEmbedding K) := primary_dominant K
  apply (cancel_epi e.inv).mp
  refine ext_of_isDominant_of_isSeparated q (by simpa only [Category.assoc] using hQ)
    (lineChartEmbedding K) ?_
  rw [← Category.assoc, ← Category.assoc, hE, hA]
  exact (actualRelativeLine_sameGroundIso_chart (ρ K) σ false).symm

end WP.AlgebraicGeometry.MarkedCurves
