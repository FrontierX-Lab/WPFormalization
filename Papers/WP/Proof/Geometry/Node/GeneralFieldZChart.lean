import Papers.WP.Proof.Geometry.Node.GeneralNodeTensorEquivalence
import Papers.WP.Proof.Geometry.Node.GeneralFieldPolynomialCharts
import Papers.WP.Proof.Geometry.Node.ProjectiveNodeComponentCharts

/-! Genuine Z-chart of the fixed K-family fibre at rho, its quotient tensor
model, and the original three-chart cover. Only affine endpoints are identified. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.GeneralFieldFibre
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct Polynomial.Bivariate WP.Geometry.ProjectiveZeroFiber
  WP.Geometry.ProjectiveSmoothing WP.Geometry.GeneralFieldFibre
universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)

abbrev ZChart := pullback (toTotal K L ρ) (ProjectiveZeroFiber.familyZEmbedding K)
def zToFibre : ZChart K L ρ ⟶ Fibre K L ρ := pullback.fst _ _
def zToPlane : ZChart K L ρ ⟶ Spec (CommRingCat.of K[X][Y]) := pullback.snd _ _

scoped instance zToFibre_open : IsOpenImmersion (zToFibre K L ρ) := by
  dsimp only [zToFibre]
  infer_instance
open scoped WP.Geometry.GeneralFieldFibre

@[reassoc] theorem zChart_square : zToFibre K L ρ ≫ toTotal K L ρ =
    zToPlane K L ρ ≫ ProjectiveZeroFiber.familyZEmbedding K := pullback.condition

theorem zChart_isPullback : IsPullback (zToPlane K L ρ)
    (zToFibre K L ρ ≫ structureMorphism K L ρ) (NodeSmoothing.smoothingMorphism K)
      (fieldPoint K L ρ) := by
  have h := (IsPullback.of_hasPullback (toTotal K L ρ)
    (ProjectiveZeroFiber.familyZEmbedding K)).flip.paste_vert
      (IsPullback.of_hasPullback (ProjectiveSmoothing.structureMorphism K) (fieldPoint K L ρ))
  change IsPullback (zToPlane K L ρ) (zToFibre K L ρ ≫ structureMorphism K L ρ)
    (ProjectiveZeroFiber.familyZEmbedding K ≫ ProjectiveSmoothing.structureMorphism K)
      (fieldPoint K L ρ) at h
  rw [ProjectiveZeroFiber.familyZEmbedding_base] at h
  exact h

abbrev AffineFibre := pullback (NodeSmoothing.smoothingMorphism K) (fieldPoint K L ρ)
def zChartAffineFibreIso : ZChart K L ρ ≅ AffineFibre K L ρ := (zChart_isPullback K L ρ).isoPullback

def affineFibreQuotientIso : AffineFibre K L ρ ≅ Spec (CommRingCat.of (AffineQuotient K L ρ)) := by
  letI : Algebra (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterAlgebra K
  letI : Module (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterModule K
  letI : SMul (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterSMul K
  letI : Algebra (Polynomial K) L := pointAlgebra K L ρ
  letI : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  letI : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  exact AlgebraicGeometry.pullbackSpecIso (Polynomial K) K[X][Y] L ≪≫
    Scheme.Spec.mapIso (tensorEquiv K L ρ).symm.toRingEquiv.toCommRingCatIso.op

@[reassoc] theorem affineFibreQuotientIso_inv_fst : (affineFibreQuotientIso K L ρ).inv ≫
    pullback.fst (NodeSmoothing.smoothingMorphism K) (fieldPoint K L ρ) =
      Spec.map (CommRingCat.ofHom (affineQuotientMap K L ρ)) := by
  letI : Algebra (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterAlgebra K
  letI : Module (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterModule K
  letI : SMul (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterSMul K
  letI : Algebra (Polynomial K) L := pointAlgebra K L ρ
  letI : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  letI : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  rw [affineFibreQuotientIso, Iso.trans_inv, Category.assoc]
  change Spec.map (CommRingCat.ofHom (tensorEquiv K L ρ).toRingHom) ≫
    (AlgebraicGeometry.pullbackSpecIso (Polynomial K) K[X][Y] L).inv ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) K[X][Y])))
        (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) L))) = _
  rw [AlgebraicGeometry.pullbackSpecIso_inv_fst]
  rw [← Spec.map_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (tensorEquiv_comp_left K L ρ)

@[reassoc] theorem affineFibreQuotientIso_inv_snd : (affineFibreQuotientIso K L ρ).inv ≫
    pullback.snd (NodeSmoothing.smoothingMorphism K) (fieldPoint K L ρ) =
      Spec.map (CommRingCat.ofHom (algebraMap L (AffineQuotient K L ρ))) := by
  letI : Algebra (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterAlgebra K
  letI : Module (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterModule K
  letI : SMul (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterSMul K
  letI : Algebra (Polynomial K) L := pointAlgebra K L ρ
  letI : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  letI : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  rw [affineFibreQuotientIso, Iso.trans_inv, Category.assoc]
  change Spec.map (CommRingCat.ofHom (tensorEquiv K L ρ).toRingHom) ≫
    (AlgebraicGeometry.pullbackSpecIso (Polynomial K) K[X][Y] L).inv ≫
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) K[X][Y])))
        (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) L))) = _
  rw [AlgebraicGeometry.pullbackSpecIso_inv_snd]
  rw [← Spec.map_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (tensorEquiv_comp_right K L ρ)

def zChartQuotientIso : ZChart K L ρ ≅ Spec (CommRingCat.of (AffineQuotient K L ρ)) :=
  zChartAffineFibreIso K L ρ ≪≫ affineFibreQuotientIso K L ρ

@[reassoc] theorem zChartQuotientIso_inv_plane : (zChartQuotientIso K L ρ).inv ≫ zToPlane K L ρ =
    Spec.map (CommRingCat.ofHom (affineQuotientMap K L ρ)) := by
  have h := (zChart_isPullback K L ρ).isoPullback_hom_fst
  change (zChartAffineFibreIso K L ρ).hom ≫
    pullback.fst (NodeSmoothing.smoothingMorphism K) (fieldPoint K L ρ) = _ at h
  rw [zChartQuotientIso, Iso.trans_inv, Category.assoc, ← h, Iso.inv_hom_id_assoc]
  exact affineFibreQuotientIso_inv_fst K L ρ

@[reassoc] theorem zChartQuotientIso_inv_ground : (zChartQuotientIso K L ρ).inv ≫ zToFibre K L ρ ≫
    structureMorphism K L ρ = Spec.map (CommRingCat.ofHom (algebraMap L (AffineQuotient K L ρ))) := by
  have h := (zChart_isPullback K L ρ).isoPullback_hom_snd
  change (zChartAffineFibreIso K L ρ).hom ≫
    pullback.snd (NodeSmoothing.smoothingMorphism K) (fieldPoint K L ρ) = _ at h
  rw [zChartQuotientIso, Iso.trans_inv, Category.assoc, ← h, Iso.inv_hom_id_assoc]
  exact affineFibreQuotientIso_inv_snd K L ρ

def quotientChart : Spec (CommRingCat.of (AffineQuotient K L ρ)) ⟶ Fibre K L ρ :=
  (zChartQuotientIso K L ρ).inv ≫ zToFibre K L ρ
scoped instance quotientChart_open : IsOpenImmersion (quotientChart K L ρ) := by
  dsimp only [quotientChart]
  infer_instance
open scoped WP.Geometry.GeneralFieldFibre

@[reassoc] theorem quotientChart_total : quotientChart K L ρ ≫ toTotal K L ρ =
    Spec.map (CommRingCat.ofHom (affineQuotientMap K L ρ)) ≫ ProjectiveZeroFiber.familyZEmbedding K := by
  rw [quotientChart, Category.assoc, zChart_square, ← Category.assoc, zChartQuotientIso_inv_plane]

@[reassoc] theorem quotientChart_ground : quotientChart K L ρ ≫ structureMorphism K L ρ =
    Spec.map (CommRingCat.ofHom (algebraMap L (AffineQuotient K L ρ))) :=
  zChartQuotientIso_inv_ground K L ρ

@[reassoc] theorem quotientChart_K : quotientChart K L ρ ≫ toTotal K L ρ ≫
    ProjectiveSmoothing.groundMorphism K =
      Spec.map (CommRingCat.ofHom ((algebraMap L (AffineQuotient K L ρ)).comp (groundMap K L ρ))) := by
  rw [ground_square, quotientChart_ground_assoc, ← Spec.map_comp]
  rfl

theorem quotientChart_range : (quotientChart K L ρ).opensRange = chartOpen K L ρ 2 := by
  change ((zChartQuotientIso K L ρ).inv ≫ zToFibre K L ρ).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  change (pullback.fst (toTotal K L ρ) (ProjectiveZeroFiber.familyZEmbedding K)).opensRange = _
  rw [Scheme.Hom.opensRange_pullbackFst, ProjectiveZeroFiber.familyZEmbedding_range]
  rfl

theorem chartOpens_cover : ⨆ i : Fin 3, chartOpen K L ρ i = ⊤ :=
  Scheme.Hom.iSup_preimage_eq_top _ (ProjectiveSmoothing.standardCharts_cover K)

def chartModel : Fin 3 → Scheme :=
  ![Spec (CommRingCat.of (Polynomial L)), Spec (CommRingCat.of (Polynomial L)),
    Spec (CommRingCat.of (AffineQuotient K L ρ))]
def chartMap : (i : Fin 3) → chartModel K L ρ i ⟶ Fibre K L ρ :=
  Fin.cases (polynomialChart K L ρ false)
    (Fin.cases (polynomialChart K L ρ true)
      (Fin.cases (quotientChart K L ρ) (fun i => False.elim (Nat.not_lt_zero _ i.isLt))))
scoped instance chartMap_open (i : Fin 3) : IsOpenImmersion (chartMap K L ρ i) := by
  fin_cases i
  · exact polynomialChart_open K L ρ false
  · exact polynomialChart_open K L ρ true
  · exact quotientChart_open K L ρ
open scoped WP.Geometry.GeneralFieldFibre

theorem chartMap_range (i : Fin 3) : (chartMap K L ρ i).opensRange = chartOpen K L ρ i := by
  fin_cases i
  · exact polynomialChart_range K L ρ false
  · exact polynomialChart_range K L ρ true
  · exact quotientChart_range K L ρ

def chartCover : (Fibre K L ρ).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin 3) (chartModel K L ρ) (chartMap K L ρ) (by
    intro x
    have hx : x ∈ ⨆ i : Fin 3, chartOpen K L ρ i := by rw [chartOpens_cover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    rw [← chartMap_range] at hi
    obtain ⟨y, hy⟩ := hi
    exact ⟨i, y, hy⟩) (by intro i; infer_instance)


def quotientCoordinates : Fin 3 → AffineQuotient K L ρ :=
  ![Ideal.Quotient.mk (Hyperbola.equationIdeal L (scalarValue K L ρ)) (NodeAlgebra.innerX L),
    Ideal.Quotient.mk (Hyperbola.equationIdeal L (scalarValue K L ρ)) (NodeAlgebra.outerY L), 1]

theorem quotientChart_preimage_standard (i : Fin 3) : quotientChart K L ρ ⁻¹ᵁ chartOpen K L ρ i =
    PrimeSpectrum.basicOpen (quotientCoordinates K L ρ i) := by
  rw [chartOpen, ← Scheme.Hom.comp_preimage, quotientChart_total]
  erw [Scheme.Hom.comp_preimage, ProjectiveMarkedSmoothing.zEmbedding_preimage_chart,
    SpecMap_preimage_basicOpen]
  congr 1
  change affineQuotientMap K L ρ (![NodeAlgebra.innerX K, NodeAlgebra.outerY K, 1] i) = _
  fin_cases i
  · exact affineQuotientMap_inner K L ρ
  · exact affineQuotientMap_outer K L ρ
  · exact map_one _

/-- Only the affine Z model at rho(T)=0 is identified with the old node ring. -/
def zeroNodeEquiv (h0 : scalarValue K L ρ = 0) : AffineQuotient K L ρ ≃ₐ[L]
    NodeAlgebra.CoordinateRing L :=
  Ideal.quotientEquivAlgOfEq L (by
    simp only [Hyperbola.equationIdeal, Hyperbola.equation, h0, map_zero, sub_zero,
      NodeAlgebra.nodeIdeal])

def nodeCoefficientMap : K[X][Y] →+* NodeAlgebra.CoordinateRing L :=
  (Ideal.Quotient.mk (NodeAlgebra.nodeIdeal L)).comp (coefficientPlaneMap K L ρ)

def zChartNodeIso (h0 : scalarValue K L ρ = 0) : ZChart K L ρ ≅
    Spec (CommRingCat.of (NodeAlgebra.CoordinateRing L)) :=
  zChartQuotientIso K L ρ ≪≫ Scheme.Spec.mapIso (zeroNodeEquiv K L ρ h0).symm.toRingEquiv.toCommRingCatIso.op

@[reassoc] theorem zChartNodeIso_inv_plane (h0 : scalarValue K L ρ = 0) :
    (zChartNodeIso K L ρ h0).inv ≫ zToPlane K L ρ =
      Spec.map (CommRingCat.ofHom (nodeCoefficientMap K L ρ)) := by
  rw [zChartNodeIso, Iso.trans_inv, Category.assoc, zChartQuotientIso_inv_plane]
  change Spec.map (CommRingCat.ofHom (zeroNodeEquiv K L ρ h0).toRingHom) ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  rfl

@[reassoc] theorem zChartNodeIso_inv_ground (h0 : scalarValue K L ρ = 0) :
    (zChartNodeIso K L ρ h0).inv ≫ zToFibre K L ρ ≫ structureMorphism K L ρ =
      Spec.map (CommRingCat.ofHom (algebraMap L (NodeAlgebra.CoordinateRing L))) := by
  rw [zChartNodeIso, Iso.trans_inv, Category.assoc, zChartQuotientIso_inv_ground]
  change Spec.map (CommRingCat.ofHom (zeroNodeEquiv K L ρ h0).toRingHom) ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  congr 1

@[reassoc] theorem zChartNodeIso_inv_K (h0 : scalarValue K L ρ = 0) :
    (zChartNodeIso K L ρ h0).inv ≫ zToFibre K L ρ ≫ toTotal K L ρ ≫
      ProjectiveSmoothing.groundMorphism K =
        Spec.map (CommRingCat.ofHom ((algebraMap L (NodeAlgebra.CoordinateRing L)).comp
          (groundMap K L ρ))) := by
  rw [ground_square, zChartNodeIso_inv_ground_assoc, ← Spec.map_comp]
  rfl

def nodeBranchCoefficientMap (b : Bool) : K[X][Y] →+* Polynomial L :=
  (ProjectiveNodeComponents.selectedBranch L b).toRingHom.comp (nodeCoefficientMap K L ρ)

theorem nodeBranchCoefficientMap_inner (b : Bool) : nodeBranchCoefficientMap K L ρ b
    (NodeAlgebra.innerX K) = if b then 0 else X := by
  change ProjectiveNodeComponents.selectedBranch L b
    (Ideal.Quotient.mk (NodeAlgebra.nodeIdeal L) (coefficientPlaneMap K L ρ (NodeAlgebra.innerX K))) = _
  rw [coefficientPlaneMap_inner]
  change ProjectiveNodeComponents.selectedBranch L b (NodeAlgebra.xClass L) = _
  cases b <;> simp [ProjectiveNodeComponents.selectedBranch]

theorem nodeBranchCoefficientMap_outer (b : Bool) : nodeBranchCoefficientMap K L ρ b
    (NodeAlgebra.outerY K) = if b then X else 0 := by
  change ProjectiveNodeComponents.selectedBranch L b
    (Ideal.Quotient.mk (NodeAlgebra.nodeIdeal L) (coefficientPlaneMap K L ρ (NodeAlgebra.outerY K))) = _
  rw [coefficientPlaneMap_outer]
  change ProjectiveNodeComponents.selectedBranch L b (NodeAlgebra.yClass L) = _
  cases b <;> simp [ProjectiveNodeComponents.selectedBranch]

/-- The existing actual node branch maps transported into this very Z-chart. -/
def zNodeBranch (h0 : scalarValue K L ρ = 0) (b : Bool) :
    Spec (CommRingCat.of (Polynomial L)) ⟶ ZChart K L ρ :=
  Spec.map (CommRingCat.ofHom (ProjectiveNodeComponents.selectedBranch L b).toRingHom) ≫
    (zChartNodeIso K L ρ h0).inv

@[reassoc] theorem zNodeBranch_plane (h0 : scalarValue K L ρ = 0) (b : Bool) :
    zNodeBranch K L ρ h0 b ≫ zToPlane K L ρ =
      Spec.map (CommRingCat.ofHom (nodeBranchCoefficientMap K L ρ b)) := by
  rw [zNodeBranch, Category.assoc, zChartNodeIso_inv_plane, ← Spec.map_comp]
  rfl

@[reassoc] theorem zNodeBranch_ground (h0 : scalarValue K L ρ = 0) (b : Bool) :
    zNodeBranch K L ρ h0 b ≫ zToFibre K L ρ ≫ structureMorphism K L ρ =
      Spec.map (CommRingCat.ofHom (algebraMap L (Polynomial L))) := by
  rw [zNodeBranch, Category.assoc, zChartNodeIso_inv_ground, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (ProjectiveNodeComponents.selectedBranch L b).commutes a

def zNodeOrigin (h0 : scalarValue K L ρ = 0) : Spec (CommRingCat.of L) ⟶ ZChart K L ρ :=
  Spec.map (CommRingCat.ofHom (NodeAlgebra.nodeResidue L).toRingHom) ≫ (zChartNodeIso K L ρ h0).inv

@[reassoc] theorem zNodeOrigin_plane (h0 : scalarValue K L ρ = 0) : zNodeOrigin K L ρ h0 ≫
    zToPlane K L ρ = Spec.map (CommRingCat.ofHom
      ((NodeAlgebra.nodeResidue L).toRingHom.comp (nodeCoefficientMap K L ρ))) := by
  rw [zNodeOrigin, Category.assoc, zChartNodeIso_inv_plane, ← Spec.map_comp]
  rfl

@[reassoc] theorem zNodeOrigin_ground (h0 : scalarValue K L ρ = 0) : zNodeOrigin K L ρ h0 ≫
    zToFibre K L ρ ≫ structureMorphism K L ρ = 𝟙 _ := by
  rw [zNodeOrigin, Category.assoc, zChartNodeIso_inv_ground, ← Spec.map_comp]
  rw [← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (NodeAlgebra.nodeResidue L).commutes a

def laurentPlaneMap (hc : scalarValue K L ρ ≠ 0) : K[X][Y] →+* LaurentPolynomial L :=
  (NodeFibreAt.planeLaurentHom L (scalarValue K L ρ) hc).toRingHom.comp (coefficientPlaneMap K L ρ)

@[simp] theorem laurentPlaneMap_inner (hc : scalarValue K L ρ ≠ 0) :
    laurentPlaneMap K L ρ hc (NodeAlgebra.innerX K) = LaurentPolynomial.T 1 := by
  rw [laurentPlaneMap, RingHom.comp_apply, coefficientPlaneMap_inner]
  exact NodeFibreAt.planeLaurentHom_x L (scalarValue K L ρ) hc
@[simp] theorem laurentPlaneMap_outer (hc : scalarValue K L ρ ≠ 0) :
    laurentPlaneMap K L ρ hc (NodeAlgebra.outerY K) =
      LaurentPolynomial.C (scalarValue K L ρ) * LaurentPolynomial.T (-1) := by
  rw [laurentPlaneMap, RingHom.comp_apply, coefficientPlaneMap_outer]
  exact NodeFibreAt.planeLaurentHom_y L (scalarValue K L ρ) hc

/-- Only the affine Z model is identified with the unchanged Laurent ring. -/
def zChartLaurentIso (hc : scalarValue K L ρ ≠ 0) : ZChart K L ρ ≅
    Spec (CommRingCat.of (LaurentPolynomial L)) :=
  zChartQuotientIso K L ρ ≪≫ Scheme.Spec.mapIso
    (Hyperbola.quotientLaurentEquiv L (scalarValue K L ρ) hc).symm.toRingEquiv.toCommRingCatIso.op

@[reassoc] theorem zChartLaurentIso_inv_plane (hc : scalarValue K L ρ ≠ 0) :
    (zChartLaurentIso K L ρ hc).inv ≫ zToPlane K L ρ =
      Spec.map (CommRingCat.ofHom (laurentPlaneMap K L ρ hc)) := by
  rw [zChartLaurentIso, Iso.trans_inv, Category.assoc, zChartQuotientIso_inv_plane]
  change Spec.map (CommRingCat.ofHom
    (Hyperbola.quotientLaurentEquiv L (scalarValue K L ρ) hc).toRingHom) ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  rfl

@[reassoc] theorem zChartLaurentIso_inv_ground (hc : scalarValue K L ρ ≠ 0) :
    (zChartLaurentIso K L ρ hc).inv ≫ zToFibre K L ρ ≫ structureMorphism K L ρ =
      Spec.map (CommRingCat.ofHom (algebraMap L (LaurentPolynomial L))) := by
  rw [zChartLaurentIso, Iso.trans_inv, Category.assoc, zChartQuotientIso_inv_ground]
  change Spec.map (CommRingCat.ofHom
    (Hyperbola.quotientLaurentEquiv L (scalarValue K L ρ) hc).toRingHom) ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (Hyperbola.quotientLaurentEquiv L (scalarValue K L ρ) hc).commutes a

@[reassoc] theorem zChartLaurentIso_inv_K (hc : scalarValue K L ρ ≠ 0) :
    (zChartLaurentIso K L ρ hc).inv ≫ zToFibre K L ρ ≫ toTotal K L ρ ≫
      ProjectiveSmoothing.groundMorphism K =
        Spec.map (CommRingCat.ofHom ((algebraMap L (LaurentPolynomial L)).comp (groundMap K L ρ))) := by
  rw [ground_square, zChartLaurentIso_inv_ground_assoc, ← Spec.map_comp]
  rfl

end WP.Geometry.GeneralFieldFibre
