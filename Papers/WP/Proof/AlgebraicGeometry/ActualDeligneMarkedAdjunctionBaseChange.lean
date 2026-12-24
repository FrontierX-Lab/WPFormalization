import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedAdjunctionNatural

/-! The genuine marked adjunction is compatible with arbitrary affine base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.SectionConormal
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
open TensorProduct KaehlerDifferential Opposite
open scoped TensorProduct

namespace Adjunction

open WP.Geometry.ModuleHomSheaf

variable {g n : ℕ}

open WP.Geometry.SectionConormal.Comparison Sections
variable {R : Type} [CommRing R]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (i : Fin n)

local notation "dualLine" => actualStableCanonicalModuleLine_arbitraryBase
local notation "omegaBase" => actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase

section Scalar

variable (S : Type) [CommRing S] [Algebra R S]

local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))

private def scalarAtlas :
    (Scheme.Modules.pullback (pullback.fst F.prestable.projection f)).obj (dualLine F) ≅
      dualLine (cartesianStableFamily F f) := by
  let := separated F
  exact actualCanonicalModuleAtlasLine_baseChangeIso (S := S)
    (atlas F) (atlas (cartesianStableFamily F f))

private theorem scalarAtlas_eq : omegaBase F f = scalarAtlas F S := by
  have hA : actualAffineMapAlgebra f = ‹Algebra R S› := by
    unfold actualAffineMapAlgebra
    rw [Spec.preimage_map]
    exact toAlgebra_algebraMap
  have h (A B : Algebra R S) (he : A = B) :
      HEq (letI := A; scalarAtlas F S) (letI := B; scalarAtlas F S) := by
    cases he
    rfl
  unfold actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase
  rw [eq_mpr_eq_cast]
  exact eq_of_heq ((cast_heq _ _).trans (h _ _ hA))

end Scalar

set_option maxHeartbeats 1500000 in
-- Relate the literal scalar extension and the canonical atlas chosen along an arbitrary map.
theorem baseChange {S : Type} [CommRing S] (t : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) :
    let G := cartesianStableFamily F t
    let r := pullback.fst F.prestable.projection t
    let u := F.prestable.marks i
    let v := G.prestable.marks i
    let e : v ≫ r = t ≫ u := pullback.lift_fst _ _ _
    conormalMap u v r t e ≫ (marked G i).hom =
      (Scheme.Modules.pullback t).map (marked F i).hom ≫
        induced u v r t e (omegaBase F t).hom := by
  let _ := actualAffineMapAlgebra t
  rw [← actualAffineMapAlgebra_SpecMap t]
  intro G r u v e
  let _ := separated F
  let _ := separated G
  let b := actualCanonicalModuleAtlasLine_baseChangeIso (S := S) (atlas F) (atlas G)
  have hb : Preserves (atlas F) (atlas G) r b.hom := by
    intro y U V hU hp hV j l k x
    exact actualValuationAtlasDerivative_baseChange (S := S) (atlas F) (atlas G)
      hU hp hV j l k x
  rw [scalarAtlas_eq F S]
  let _ : IsAffineHom r := by
    exact MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom (Spec.algebraMap R S))
  exact natural (atlas F) (atlas G) u v r (Spec.algebraMap R S) e b.hom hb
    (marked F i).hom (marked_along F i) (marked G i).hom (marked_along G i)

end Adjunction

end WP.AlgebraicGeometry.MarkedCurves.Deligne
