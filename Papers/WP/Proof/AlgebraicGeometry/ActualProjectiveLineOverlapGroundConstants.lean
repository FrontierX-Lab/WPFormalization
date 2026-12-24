import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineFramedNativeH1Dual

/-! Record the original scalar action on the actual Laurent overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite LaurentPolynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ projectiveLine K)

private abbrev W (K : Type) [Field K] := (lineOverlap K).opensRange
private abbrev V := f ⁻¹ᵁ W K
private abbrev q := f ≫ lineStructureMorphism K

set_option maxHeartbeats 650000 in
-- Track the original ground morphism through the actual Laurent section comparison.
/-- Literal original ground constants are the same Laurent constants on the original overlap. -/
theorem actualLineOverlapCoefficient_ground (k : K) :
    affineGroundConstants (q f) (V f) k =
      actualLineOverlapCoefficient f (LaurentPolynomial.C k) := by
  let l := lineOverlap K
  let e := affineImageSectionsIso l
  let π := lineStructureMorphism K
  have hl : l ≫ π =
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : K →+* LaurentPolynomial K)) := by
    unfold l lineOverlap
    rw [Category.assoc, linePolynomialChart_ground K false, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact WP.Geometry.RelativeP1.originalOverlap_C K false
  have ht : (l ≫ π).appLE ⊤ ⊤ (by simp) = (l ≫ π).appTop := by
    change (l ≫ π).appTop ≫ (Spec (CommRingCat.of (LaurentPolynomial K))).presheaf.map
        (𝟙 (op ⊤)) = _
    rw [(Spec (CommRingCat.of (LaurentPolynomial K))).presheaf.map_id (op ⊤), Category.comp_id]
  have he : affineGroundConstants π (W K) ≫ e.hom =
      CommRingCat.ofHom (LaurentPolynomial.C : K →+* LaurentPolynomial K) := by
    dsimp only [e, affineImageSectionsIso, Iso.trans_hom, Iso.symm_hom]
    rw [imageSections_inv, affineGroundConstants, Category.assoc,
      ← Category.assoc _ _ (Scheme.ΓSpecIso _).hom, Scheme.Hom.appLE_comp_appLE, ht, hl,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have hf : affineGroundConstants π (W K) ≫ f.app (W K) = affineGroundConstants (q f) (V f) := by
    unfold affineGroundConstants
    rw [Category.assoc, f.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  have h : affineGroundConstants π (W K) k = e.inv (LaurentPolynomial.C k) := by
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    have hz := ConcreteCategory.congr_hom he k
    change e.hom (affineGroundConstants π (W K) k) = LaurentPolynomial.C k at hz
    rw [hz, Iso.inv_hom_id_apply]
  change affineGroundConstants (q f) (V f) k = f.app (W K) (e.inv (LaurentPolynomial.C k))
  rw [← h, ← ConcreteCategory.comp_apply, hf]

end WP.AlgebraicGeometry.ProjectiveH1
