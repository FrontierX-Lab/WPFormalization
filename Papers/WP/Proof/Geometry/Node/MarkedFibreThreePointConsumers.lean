import Papers.WP.Proof.Geometry.Node.ProjectiveLineSchemeThreePointRigidity
import Papers.WP.Proof.Geometry.Node.ZeroNormalizationMarkCompatibility

/-! The independently defined original marks have coordinates 0,infinity,1
under the same nonzero fibre iso. Consume scheme three-point rigidity there,
and on an already given automorphism of an original normalization branch. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.MarkedFibreRigidity
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ProjectiveNodeComponents ProjectiveLineSpecialPoints NonzeroProjectiveLine
open scoped Polynomial.Bivariate WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
  WP.Geometry.ProjectiveNormalizationMarkedPoints
section Scalar
variable (K : Type*) [Field K] (c : K)

theorem infinity_evaluation :
    (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom.comp
      (coefficientEvaluation K c) =
    (Polynomial.aeval c : Polynomial K →ₐ[K] K).toRingHom.comp
      (Polynomial.aeval (0 : Polynomial K) : Polynomial (Polynomial K) →ₐ[Polynomial K]
        Polynomial K).toRingHom := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro p
    simp [coefficientEvaluation]
  · simp [coefficientEvaluation]

theorem scalar_infinity_chart (b : Bool) :
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom) ≫
      polynomialChart K c b = GeneralMarkedFibre.scalarMark K c (if b then 1 else 0) := by
  apply pullback.hom_ext
  · change (_ ≫ polynomialChart K c b) ≫ ProjectiveScalarFibre.toTotal K c =
      GeneralMarkedFibre.scalarMark K c (if b then 1 else 0) ≫ ProjectiveScalarFibre.toTotal K c
    rw [Category.assoc, polynomialChart_total, GeneralMarkedFibre.scalarMark_total]
    change Spec.map _ ≫ Spec.map _ ≫ ProjectiveZeroFiber.familyInfinityEmbedding K b =
      ProjectiveScalarFibre.scalarPoint K c ≫
        ProjectiveSmoothingSections.fourSections K (if b then 1 else 0)
    cases b <;> change Spec.map _ ≫ Spec.map _ ≫ _ = Spec.map _ ≫ Spec.map _ ≫ _
    all_goals rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    all_goals congr 2
    all_goals exact congrArg CommRingCat.ofHom (infinity_evaluation K c)
  · change (_ ≫ polynomialChart K c b) ≫ ProjectiveScalarFibre.structureMorphism K c =
      GeneralMarkedFibre.scalarMark K c (if b then 1 else 0) ≫
        ProjectiveScalarFibre.structureMorphism K c
    rw [Category.assoc, polynomialChart_ground, GeneralMarkedFibre.scalarMark_ground,
      ← Spec.map_comp]
    have h : CommRingCat.ofHom (algebraMap K (Polynomial K)) ≫
        CommRingCat.ofHom (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom =
        𝟙 (CommRingCat.of K) := by
      ext a
      exact (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).commutes a
    rw [h, Spec.map_id]

variable (hc : c ≠ 0)

theorem scalar_zero_coordinate : affinePoint K 0 ≫ (fibreIso K c hc).inv =
    GeneralMarkedFibre.scalarMark K c 0 := by
  change (Spec.map _ ≫ linePolynomialChart K false) ≫ lineToFibre K c hc = _
  rw [Category.assoc, linePolynomialChart_lineToFibre]
  exact scalar_infinity_chart K c false

theorem scale_zero :
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom) ≫
      (parameterScaleIso K c hc).inv =
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom) := by
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (parameterScale K c hc).symm.toRingHom) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    change Polynomial.aeval (0 : K) ((parameterScale K c hc).symm (C a)) = _
    have hC : (parameterScale K c hc).symm (C a) = C a :=
      (parameterScale K c hc).symm.commutes a
    rw [hC]
    rfl
  · change Polynomial.aeval (0 : K) ((parameterScale K c hc).symm X) = _
    rw [parameterScale_symm_X]
    simp

theorem scalar_infinity_coordinate : infinityPoint K ≫ (fibreIso K c hc).inv =
    GeneralMarkedFibre.scalarMark K c 1 := by
  change (Spec.map _ ≫ linePolynomialChart K true) ≫ lineToFibre K c hc = _
  rw [Category.assoc, linePolynomialChart_lineToFibre]
  change Spec.map _ ≫ (parameterScaleIso K c hc).inv ≫ polynomialChart K c true = _
  rw [← Category.assoc, scale_zero]
  exact scalar_infinity_chart K c true

def laurentOne : LaurentPolynomial K →+* K := LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)

theorem laurentOne_overlap : (laurentOne K).comp (overlapRingMap K c hc false) =
    (Polynomial.aeval (1 : K) : Polynomial K →ₐ[K] K).toRingHom := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    change laurentOne K (overlapRingMap K c hc false (C a)) = _
    rw [overlapRingMap_C]
    change LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) (LaurentPolynomial.C a) =
      Polynomial.aeval (1 : K) (C a)
    rw [LaurentPolynomial.eval₂_C, Polynomial.aeval_C]
    rfl
  · change laurentOne K (overlapRingMap K c hc false X) = _
    rw [overlapRingMap_X_false]
    simp [laurentOne, LaurentPolynomial.eval₂_T]

theorem laurentOne_plane : (laurentOne K).comp (NodeFibreAt.planeLaurentHom K c hc).toRingHom =
    (Polynomial.aeval c : Polynomial K →ₐ[K] K).toRingHom.comp
      (ProjectiveSmoothingSections.movingPlaneMap K true).toRingHom := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      change laurentOne K (NodeFibreAt.planeLaurentHom K c hc (algebraMap K _ a)) =
        Polynomial.aeval c (ProjectiveSmoothingSections.movingPlaneMap K true (algebraMap K _ a))
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
      exact LaurentPolynomial.eval₂_C (RingHom.id K) (1 : Kˣ) a
    · change laurentOne K (NodeFibreAt.planeLaurentHom K c hc (NodeAlgebra.innerX K)) =
        Polynomial.aeval c (ProjectiveSmoothingSections.movingPlaneMap K true (NodeAlgebra.innerX K))
      rw [NodeFibreAt.planeLaurentHom_x, ProjectiveSmoothingSections.movingPlaneMap_x]
      simp [laurentOne, LaurentPolynomial.eval₂_T]
  · change laurentOne K (NodeFibreAt.planeLaurentHom K c hc (NodeAlgebra.outerY K)) =
      Polynomial.aeval c (ProjectiveSmoothingSections.movingPlaneMap K true (NodeAlgebra.outerY K))
    rw [NodeFibreAt.planeLaurentHom_y, ProjectiveSmoothingSections.movingPlaneMap_y]
    simp [laurentOne]

theorem scalar_one_coordinate : affinePoint K 1 ≫ (fibreIso K c hc).inv =
    GeneralMarkedFibre.scalarMark K c 3 := by
  have hp : Spec.map (CommRingCat.ofHom (laurentOne K)) ≫ laurentToPolynomial K c hc false =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (1 : K) : Polynomial K →ₐ[K] K).toRingHom) := by
    rw [← overlapRingMap_Spec, ← Spec.map_comp]
    exact congrArg Spec.map (congrArg CommRingCat.ofHom (laurentOne_overlap K c hc))
  have hl : affinePoint K 1 ≫ (fibreIso K c hc).inv =
      Spec.map (CommRingCat.ofHom (laurentOne K)) ≫ laurentChart K c hc := by
    change (Spec.map _ ≫ linePolynomialChart K false) ≫ lineToFibre K c hc = _
    rw [Category.assoc, linePolynomialChart_lineToFibre]
    change Spec.map _ ≫ polynomialChart K c false = _
    rw [← hp, Category.assoc, laurentToPolynomial_chart]
  rw [hl]
  apply pullback.hom_ext
  · change (_ ≫ laurentChart K c hc) ≫ ProjectiveScalarFibre.toTotal K c =
      GeneralMarkedFibre.scalarMark K c 3 ≫ ProjectiveScalarFibre.toTotal K c
    rw [Category.assoc, laurentChart_total, GeneralMarkedFibre.scalarMark_total]
    change Spec.map _ ≫ Spec.map _ ≫ ProjectiveZeroFiber.familyZEmbedding K =
      Spec.map _ ≫ Spec.map _ ≫ ProjectiveZeroFiber.familyZEmbedding K
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    exact congrArg CommRingCat.ofHom (laurentOne_plane K c hc)
  · change (_ ≫ laurentChart K c hc) ≫ ProjectiveScalarFibre.structureMorphism K c =
      GeneralMarkedFibre.scalarMark K c 3 ≫ ProjectiveScalarFibre.structureMorphism K c
    rw [Category.assoc, laurentChart_ground, GeneralMarkedFibre.scalarMark_ground, ← Spec.map_comp]
    have h : CommRingCat.ofHom (algebraMap K (LaurentPolynomial K)) ≫
        CommRingCat.ofHom (laurentOne K) = 𝟙 (CommRingCat.of K) := by
      ext a
      exact LaurentPolynomial.eval₂_C (RingHom.id K) (1 : Kˣ) a
    rw [h, Spec.map_id]
end Scalar

universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)
  (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 0)

theorem zero_coordinate : affinePoint L 0 ≫ (GeneralFibreGlobal.nonzeroFibreIso K L ρ hc).inv =
    GeneralMarkedFibre.fieldMark K L ρ 0 := by
  apply (cancel_mono (GeneralFibreGlobal.fibreIso K L ρ).hom).mp
  simp only [GeneralFibreGlobal.nonzeroFibreIso, Iso.trans_inv, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, GeneralMarkedFibre.fieldMark_fibreIso]
  exact scalar_zero_coordinate L _ hc

theorem infinity_coordinate : infinityPoint L ≫ (GeneralFibreGlobal.nonzeroFibreIso K L ρ hc).inv =
    GeneralMarkedFibre.fieldMark K L ρ 1 := by
  apply (cancel_mono (GeneralFibreGlobal.fibreIso K L ρ).hom).mp
  simp only [GeneralFibreGlobal.nonzeroFibreIso, Iso.trans_inv, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, GeneralMarkedFibre.fieldMark_fibreIso]
  exact scalar_infinity_coordinate L _ hc

theorem one_coordinate : affinePoint L 1 ≫ (GeneralFibreGlobal.nonzeroFibreIso K L ρ hc).inv =
    GeneralMarkedFibre.fieldMark K L ρ 3 := by
  apply (cancel_mono (GeneralFibreGlobal.fibreIso K L ρ).hom).mp
  simp only [GeneralFibreGlobal.nonzeroFibreIso, Iso.trans_inv, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, GeneralMarkedFibre.fieldMark_fibreIso]
  exact scalar_one_coordinate L _ hc

include hc in
/-- A genuine automorphism over Spec L fixing the three original labelled marks is identity. -/
theorem nonzero_three_marks_rigidity
    (e : GeneralFieldFibre.Fibre K L ρ ≅ GeneralFieldFibre.Fibre K L ρ)
    (hL : e.hom ≫ GeneralFieldFibre.structureMorphism K L ρ =
      GeneralFieldFibre.structureMorphism K L ρ)
    (h0 : GeneralMarkedFibre.fieldMark K L ρ 0 ≫ e.hom = GeneralMarkedFibre.fieldMark K L ρ 0)
    (h1 : GeneralMarkedFibre.fieldMark K L ρ 1 ≫ e.hom = GeneralMarkedFibre.fieldMark K L ρ 1)
    (h3 : GeneralMarkedFibre.fieldMark K L ρ 3 ≫ e.hom = GeneralMarkedFibre.fieldMark K L ρ 3) :
    e = Iso.refl _ := by
  let I := GeneralFibreGlobal.nonzeroFibreIso K L ρ hc
  have hg : I.inv ≫ GeneralFieldFibre.structureMorphism K L ρ = lineStructureMorphism L :=
    GeneralFibreGlobal.nonzeroFibreIso_inv_ground K L ρ hc
  have hg' : I.hom ≫ lineStructureMorphism L = GeneralFieldFibre.structureMorphism K L ρ := by
    rw [← hg, Iso.hom_inv_id_assoc]
  have hf (p : Spec (CommRingCat.of L) ⟶ projectiveLine L)
      (m : Spec (CommRingCat.of L) ⟶ GeneralFieldFibre.Fibre K L ρ)
      (hp : p ≫ I.inv = m) (hm : m ≫ e.hom = m) : p ≫ (I.symm ≪≫ e ≪≫ I).hom = p := by
    change p ≫ I.inv ≫ e.hom ≫ I.hom = p
    rw [← Category.assoc, hp, ← Category.assoc, hm, ← hp]
    simp
  have he := ProjectiveLineRigidity.three_point_rigidity L (I.symm ≪≫ e ≪≫ I)
    (by
      change (I.inv ≫ e.hom ≫ I.hom) ≫ lineStructureMorphism L = _
      simp only [Category.assoc]
      rw [hg', hL, hg])
    (hf _ _ (zero_coordinate K L ρ hc) h0)
    (hf _ _ (one_coordinate K L ρ hc) h3)
    (hf _ _ (infinity_coordinate K L ρ hc) h1)
  have hh := congrArg (fun a : projectiveLine L ≅ projectiveLine L => I.hom ≫ a.hom ≫ I.inv) he
  apply Iso.ext
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Iso.refl_hom, Category.id_comp, Category.comp_id] using hh

include hc in
theorem nonzero_four_marks_rigidity
    (e : GeneralFieldFibre.Fibre K L ρ ≅ GeneralFieldFibre.Fibre K L ρ)
    (hL : e.hom ≫ GeneralFieldFibre.structureMorphism K L ρ =
      GeneralFieldFibre.structureMorphism K L ρ)
    (h : ∀ i : Fin 4, GeneralMarkedFibre.fieldMark K L ρ i ≫ e.hom =
      GeneralMarkedFibre.fieldMark K L ρ i) : e = Iso.refl _ :=
  nonzero_three_marks_rigidity K L ρ hc e hL (h 0) (h 1) (h 3)

/-- This assumes an actual branch automorphism, not a lift of an arbitrary nodal automorphism. -/
theorem given_branch_three_points_rigidity (b : Bool)
    (e : projectiveLine L ≅ projectiveLine L)
    (hL : e.hom ≫ lineStructureMorphism L = lineStructureMorphism L)
    (h : ∀ j : Fin 3, specialPoint L j ≫ e.hom ≫
      ProjectiveNormalizationMarkedPoints.branchIntoNormalization L b =
        ProjectiveNormalizationMarkedPoints.normalizationPoint L b j) : e = Iso.refl _ := by
  have hf (j : Fin 3) : specialPoint L j ≫ e.hom = specialPoint L j := by
    apply (cancel_mono (ProjectiveNormalizationMarkedPoints.branchIntoNormalization L b)).mp
    exact h j
  exact ProjectiveLineRigidity.three_point_rigidity L e hL (hf 0) (hf 1) (hf 2)
end WP.Geometry.MarkedFibreRigidity
