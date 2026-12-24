import Papers.WP.Proof.Geometry.Node.ProjectiveSmoothingSwap

/-! Both genuine infinity charts of the unchanged projective smoothing
are polynomial affine lines over the original B, with explicit base diagrams. -/
noncomputable section
namespace WP.Geometry.ProjectiveSmoothing
open Polynomial HomogeneousLocalization AlgebraicGeometry CategoryTheory
open scoped WP.Geometry.ProjectiveSmoothing
variable (K : Type*) [CommRing K]

def yGroundMap : Base K →+* YChartRing K :=
  (HomogeneousLocalization.fromZeroRingHom (grading K) _).comp
    (algebraMap (Base K) (grading K 0))
scoped instance (priority := 2000) yChartAlgebra : Algebra (Base K) (YChartRing K) :=
  (yGroundMap K).toAlgebra
scoped instance (priority := 2000) yChartModule : Module (Base K) (YChartRing K) :=
  (yGroundMap K).toAlgebra.toModule
scoped instance (priority := 2000) yChartSMul : SMul (Base K) (YChartRing K) :=
  (yGroundMap K).toAlgebra.toSMul
open scoped WP.Geometry.ProjectiveSmoothing

theorem yXChartEquiv_ground (p : Base K) :
    yXChartEquiv K (algebraMap (Base K) (YChartRing K) p) =
      algebraMap (Base K) (XChartRing K) p := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (swapGraded K (algebraMap (Base K) (CoordinateRing K) p))
    ⟨swapGraded K (variableClass K 1 ^ 0), _⟩ =
      Localization.mk (algebraMap (Base K) (CoordinateRing K) p) 1
  simp only [pow_zero, map_one]
  change Localization.mk (quotientSwap K (algebraMap (Base K) (CoordinateRing K) p)) 1 = _
  rw [AlgHom.commutes]

def yXChartAlgEquiv : YChartRing K ≃ₐ[Base K] XChartRing K where
  __ := yXChartEquiv K
  commutes' := yXChartEquiv_ground K

def yChartPolynomialEquiv : YChartRing K ≃ₐ[Base K] Polynomial (Base K) :=
  (yXChartAlgEquiv K).trans (xChartPolynomialEquiv K)

def yCoordinate (i : Fin 3) : YChartRing K :=
  Away.mk (grading K) (variableClass_degree_one K 1) 1 (variableClass K i)
    (by simpa using variableClass_degree_one K i)

theorem yXChartEquiv_coordinate (i : Fin 3) : yXChartEquiv K (yCoordinate K i) =
    xCoordinate K (Equiv.swap (0 : Fin 3) 1 i) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (swapGraded K (variableClass K i))
    ⟨swapGraded K (variableClass K 1 ^ 1), _⟩ = _
  simp only [map_pow]
  change Localization.mk (quotientSwap K (variableClass K i))
    ⟨quotientSwap K (variableClass K 1) ^ 1, _⟩ = _
  simp only [quotientSwap_variable]
  rfl

@[simp] theorem yChartPolynomialEquiv_coordinate (i : Fin 3) :
    yChartPolynomialEquiv K (yCoordinate K i) =
      ![C (X : Base K) * X ^ 2, 1, (X : Polynomial (Base K))] i := by
  change xChartToPolynomial K (yXChartEquiv K (yCoordinate K i)) = _
  rw [yXChartEquiv_coordinate, xChartToPolynomial_coordinate]
  fin_cases i <;> simp [show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]

def xChartPolynomialIso : (xChart K).toScheme ≅ Spec (CommRingCat.of (Polynomial (Base K))) :=
  Proj.basicOpenIsoSpec (grading K) (variableClass K 0) (variableClass_degree_one K 0)
      Nat.zero_lt_one ≪≫
    Scheme.Spec.mapIso (xChartPolynomialEquiv K).symm.toRingEquiv.toCommRingCatIso.op

def yChartPolynomialIso : (yChart K).toScheme ≅ Spec (CommRingCat.of (Polynomial (Base K))) :=
  Proj.basicOpenIsoSpec (grading K) (variableClass K 1) (variableClass_degree_one K 1)
      Nat.zero_lt_one ≪≫
    Scheme.Spec.mapIso (yChartPolynomialEquiv K).symm.toRingEquiv.toCommRingCatIso.op

@[reassoc] theorem xChartPolynomialIso_base :
    (xChartPolynomialIso K).inv ≫ (xChart K).ι ≫ structureMorphism K =
      Spec.map (CommRingCat.ofHom (algebraMap (Base K) (Polynomial (Base K)))) := by
  change Spec.map (CommRingCat.ofHom (xChartPolynomialEquiv K).toRingHom) ≫
    Proj.awayι (grading K) (variableClass K 0) (variableClass_degree_one K 0)
      Nat.zero_lt_one ≫ structureMorphism K = _
  simp only [structureMorphism]
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  exact (xChartPolynomialEquiv K).commutes p

@[reassoc] theorem yChartPolynomialIso_base :
    (yChartPolynomialIso K).inv ≫ (yChart K).ι ≫ structureMorphism K =
      Spec.map (CommRingCat.ofHom (algebraMap (Base K) (Polynomial (Base K)))) := by
  change Spec.map (CommRingCat.ofHom (yChartPolynomialEquiv K).toRingHom) ≫
    Proj.awayι (grading K) (variableClass K 1) (variableClass_degree_one K 1)
      Nat.zero_lt_one ≫ structureMorphism K = _
  simp only [structureMorphism]
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  exact (yChartPolynomialEquiv K).commutes p

@[reassoc] theorem xChartPolynomialIso_ground :
    (xChartPolynomialIso K).inv ≫ (xChart K).ι ≫ groundMorphism K =
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial (Base K)))) := by
  rw [groundMorphism, xChartPolynomialIso_base_assoc, ← Spec.map_comp]
  congr 1

@[reassoc] theorem yChartPolynomialIso_ground :
    (yChartPolynomialIso K).inv ≫ (yChart K).ι ≫ groundMorphism K =
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial (Base K)))) := by
  rw [groundMorphism, yChartPolynomialIso_base_assoc, ← Spec.map_comp]
  congr 1

theorem polynomialBase_flat : Flat
    (Spec.map (CommRingCat.ofHom (algebraMap (Base K) (Polynomial (Base K))))) := by
  apply Flat.SpecMap_iff.mpr
  apply RingHom.flat_algebraMap_iff.mpr
  infer_instance

theorem xChart_flat : Flat ((xChart K).ι ≫ structureMorphism K) := by
  have h : (xChart K).ι ≫ structureMorphism K = (xChartPolynomialIso K).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap (Base K) (Polynomial (Base K)))) := by
    apply (cancel_epi (xChartPolynomialIso K).inv).mp
    rw [Iso.inv_hom_id_assoc]
    exact xChartPolynomialIso_base K
  rw [h]
  let : Flat (Spec.map (CommRingCat.ofHom (algebraMap (Base K) (Polynomial (Base K))))) :=
    polynomialBase_flat K
  infer_instance

theorem yChart_flat : Flat ((yChart K).ι ≫ structureMorphism K) := by
  have h : (yChart K).ι ≫ structureMorphism K = (yChartPolynomialIso K).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap (Base K) (Polynomial (Base K)))) := by
    apply (cancel_epi (yChartPolynomialIso K).inv).mp
    rw [Iso.inv_hom_id_assoc]
    exact yChartPolynomialIso_base K
  rw [h]
  let : Flat (Spec.map (CommRingCat.ofHom (algebraMap (Base K) (Polynomial (Base K))))) :=
    polynomialBase_flat K
  infer_instance

end WP.Geometry.ProjectiveSmoothing
