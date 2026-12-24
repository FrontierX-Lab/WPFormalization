import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeNodalRingCoefficientModel
import Papers.WP.Proof.AlgebraicGeometry.ActualProperFiniteCoefficientRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageNodalChartCover
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalProjectionEtaleBase
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeChartGeometricFibres

/-! The genuine étale–node–étale affine coefficient tower is flat over the
finite base and recovers the complete original affine scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage ActualFiniteCoefficientTensor
open WP.Geometry.Prestable
open WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor

private abbrev ringMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :=
  CommRingCat.ofHom f

private def tensorScalarMap {P A B C : Type} [CommRing P] [CommRing A] [CommRing B]
    [CommRing C] [Algebra P A] [Algebra P B] [Algebra A C] (e : A ⊗[P] B ≃ₐ[A] C) :
    B →+* C :=
  e.toRingEquiv.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom

private theorem tensorScalar_isPushout {P A B C : Type} [CommRing P] [CommRing A]
    [CommRing B] [CommRing C] [Algebra P A] [Algebra P B] [Algebra A C]
    (e : A ⊗[P] B ≃ₐ[A] C) :
    IsPushout (ringMap (algebraMap P B)) (ringMap (algebraMap P A))
      (ringMap (tensorScalarMap e)) (ringMap (algebraMap A C)) := by
  refine (CommRingCat.isPushout_tensorProduct P A B).flip.of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) e.toRingEquiv.toCommRingCatIso ?_ ?_ ?_ ?_
  · simp
  · simp
  · ext b
    rfl
  · ext a
    exact e.commutes a

variable (K R B : Type) [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra R B]
  [DecidableEq R] (a : B) (E : Type) [CommRing E] [Algebra (CoordinateRing B a) E]

set_option maxHeartbeats 1600000 in
-- All three actual affine tensor comparisons are checked before pasting their squares.
/-- A modeled actual relative nodal chart admits an affine flat and
finitely presented scheme model at its finite coefficient stage, with
the precise original projection under the scalar isomorphism. -/
theorem exists_actualNodalFlatRelativeAffineCoefficientSchemeModel
    (M : ActualEtaleRelativeNodalAffineRingModel K R B a E) :
    ∃ (w : Finset R) (Z : Scheme.{0}) (p : Z ⟶ stageSpec K R w)
      (e : Spec (CommRingCat.of E) ≅ pullback (baseMap K R w) p),
      IsAffine Z ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ HasActualNodalFieldFibres p ∧
        e.hom ≫ pullback.fst (baseMap K R w) p =
          Spec.map (ringMap ((algebraMap (CoordinateRing B a) E).comp
            ((algebraMap B (CoordinateRing B a)).comp (algebraMap R B)))) := by
  let _ : CommRing M.ground := M.groundRing
  let _ : Algebra (base K R M.start) M.ground := M.groundAlgebra
  let _ : Algebra.Etale (base K R M.start) M.ground := M.groundEtale
  let _ : CommRing M.chart := M.chartRing
  let R₀ := base K R M.start
  let R₁ := next K R M.start M.stage.1
  let C₁ := R₁ ⊗[R₀] M.ground
  let A (s : Finset R) := actualRelativeNodalGroundCoefficientStage K R B M.start
    M.ground M.groundIso s
  let B₁ := A M.stage.1
  let a₁ : B₁ := ⟨a, M.stage.2⟩
  let N₁ := actualRelativeNodalNodeCoefficientStage K R B M.start M.ground M.groundIso a M.stage
  let _ : Algebra N₁ M.chart := M.chartAlgebra
  let _ : Algebra.Etale N₁ M.chart := M.chartEtale
  let eB := M.groundRangeIso
  let eN := actualNodalChartCoefficientRangeIso A a M.stage
  let vB := eB.toRingEquiv.toRingHom.comp (algebraMap R₁ C₁)
  let vN := eN.toRingEquiv.toRingHom.comp (coefficientHom a₁)
  let vE := algebraMap N₁ M.chart
  let f := vE.comp (vN.comp vB)
  let _ : Algebra R₀ R₁ := inferInstanceAs (Algebra R₀ (next K R M.start M.stage.1))
  let _ : IsScalarTower R₀ R₁ R := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra.Etale R₁ C₁ := inferInstance
  have hB : vB.Flat := (RingHom.flat_algebraMap_iff.mpr
    (inferInstance : Module.Flat R₁ C₁)).comp (RingHom.Flat.of_bijective eB.bijective)
  let _ : Module.Free B₁ (CoordinateRing B₁ a₁) := Module.Free.of_basis
    (WP.AlgebraicGeometry.UniversalSmoothing.NodeLaurent.nodeBasis B₁ a₁)
  have hN : vN.Flat := (RingHom.flat_algebraMap_iff.mpr
    (inferInstance : Module.Flat B₁ (CoordinateRing B₁ a₁))).comp
      (RingHom.Flat.of_bijective eN.bijective)
  have hE : vE.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have hFlat : f.Flat := (hB.comp hN).comp hE
  have hBft : vB.FiniteType := RingHom.finiteType_stableUnderComposition _ _
    (RingHom.finiteType_algebraMap.mpr inferInstance) (RingHom.FiniteType.of_surjective
      _ eB.surjective)
  have hNft : vN.FiniteType := RingHom.finiteType_stableUnderComposition _ _
    (RingHom.finiteType_algebraMap.mpr inferInstance) (RingHom.FiniteType.of_surjective
      _ eN.surjective)
  have hEft : vE.FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have hFT : f.FiniteType := RingHom.finiteType_stableUnderComposition _ _
    (RingHom.finiteType_stableUnderComposition _ _ hBft hNft) hEft
  let eGround := (Algebra.TensorProduct.cancelBaseChange R₀ R₁ R R M.ground).trans M.groundIso
  have hGround : tensorScalarMap eGround =
      (actualRelativeNodalGroundCoefficientMap K R B
        M.start M.ground M.groundIso M.stage.1).toRingHom := by
    apply RingHom.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul d b =>
      change M.groundIso (Algebra.TensorProduct.cancelBaseChange R₀ R₁ R R M.ground
        ((1 : R) ⊗ₜ[R₁] (d ⊗ₜ[R₀] b))) = _
      rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hSquareB : IsPushout (ringMap vB) (ringMap (algebraMap R₁ R))
      (ringMap B₁.val.toRingHom) (ringMap (algebraMap R B)) := by
    apply (tensorScalar_isPushout eGround).of_iso (Iso.refl _) eB.toRingEquiv.toCommRingCatIso
      (Iso.refl _) (Iso.refl _)
    · apply CommRingCat.hom_ext
      exact RingHom.ext (fun _ ↦ rfl)
    · simp
    · simp only [Iso.refl_hom, Category.comp_id]
      exact (congrArg CommRingCat.ofHom hGround).trans
        (CommRingCat.hom_ext (RingHom.ext (fun _ ↦ rfl))).symm
    · simp
  have hSquareN : IsPushout (ringMap vN) (ringMap B₁.val.toRingHom)
      (ringMap N₁.val.toRingHom) (ringMap (algebraMap B (CoordinateRing B a))) := by
    apply (coefficientChange_isPushout B₁.val.toRingHom a₁).of_iso
      (Iso.refl _) eN.toRingEquiv.toCommRingCatIso (Iso.refl _) (Iso.refl _)
    · simp [vN]
    · simp
    · exact CommRingCat.hom_ext (RingHom.ext (fun _ ↦ rfl))
    · exact CommRingCat.hom_ext (RingHom.ext (fun _ ↦ rfl))
  have hSquareE := tensorScalar_isPushout M.chartIso
  have H := (hSquareB.paste_horiz hSquareN).paste_horiz hSquareE
  let w := M.start ∪ M.stage.1
  let p := Spec.map (ringMap f)
  have hPull : IsPullback
      (Spec.map (ringMap ((algebraMap (CoordinateRing B a) E).comp
        ((algebraMap B (CoordinateRing B a)).comp (algebraMap R B)))))
      (Spec.map (ringMap (tensorScalarMap M.chartIso)))
      (baseMap K R w) p :=
    isPullback_SpecMap_of_isPushout _ _ _ _ H.flip
  let _ : LocallyOfFiniteType p := (HasRingHomProperty.Spec_iff
    (P := @LocallyOfFiniteType)).mpr hFT
  let _ : IsLocallyNoetherian (stageSpec K R w) := inferInstance
  let qB := Spec.map (ringMap vB)
  let qE := Spec.map (ringMap vE) ≫ Spec.map eN.toRingEquiv.toCommRingCatIso.hom
  let qN := Spec.map (ringMap (coefficientHom a₁))
  let _ : Etale qB := by
    have H : qB = Spec.map eB.toRingEquiv.toCommRingCatIso.hom ≫
        Spec.map (ringMap (algebraMap R₁ C₁)) := by
      change Spec.map (ringMap (algebraMap R₁ C₁) ≫ eB.toRingEquiv.toCommRingCatIso.hom) = _
      exact Spec.map_comp _ _
    rw [H]
    let _ : Etale (Spec.map (ringMap (algebraMap R₁ C₁))) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
    infer_instance
  let _ : Etale qE := by
    let _ : Etale (Spec.map (ringMap vE)) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
    change Etale (Spec.map (ringMap vE) ≫ Spec.map eN.toRingEquiv.toCommRingCatIso.hom)
    infer_instance
  have hCore : HasActualNodalFieldFibres qN := by
    intro L _ y
    rw [← Spec.map_preimage y]
    exact chartGround_fieldFibre_atWorstNodal a₁ (Spec.preimage y).hom
  have hRead : p = (qE ≫ qN) ≫ qB := by
    change Spec.map (ringMap f) =
      (Spec.map (ringMap vE) ≫ Spec.map eN.toRingEquiv.toCommRingCatIso.hom) ≫
        Spec.map (ringMap (coefficientHom a₁)) ≫ Spec.map (ringMap vB)
    simp only [Category.assoc, ← Spec.map_comp]
    rfl
  have hNodal : HasActualNodalFieldFibres p := by
    rw [hRead]
    intro L _ y
    exact actualNodalProjection_compEtaleBase (qE ≫ qN) qB
      (fun M _ z ↦ actualNodalFieldFibres_precompEtale qN qE hCore z) y
  exact ⟨w, _, p, hPull.isoPullback, inferInstance, Flat.SpecMap_iff.mpr hFlat, inferInstance,
    hNodal, hPull.isoPullback_hom_fst⟩

/-- A modeled actual relative nodal chart admits an affine flat and
finitely presented scheme model at its finite coefficient stage, with
the precise original projection under the scalar isomorphism. -/
theorem exists_actualFlatRelativeNodalAffineCoefficientSchemeModel
    (M : ActualEtaleRelativeNodalAffineRingModel K R B a E) :
    ∃ (w : Finset R) (Z : Scheme.{0}) (p : Z ⟶ stageSpec K R w)
      (e : Spec (CommRingCat.of E) ≅ pullback (baseMap K R w) p),
      IsAffine Z ∧ Flat p ∧ LocallyOfFinitePresentation p ∧
        e.hom ≫ pullback.fst (baseMap K R w) p =
          Spec.map (ringMap ((algebraMap (CoordinateRing B a) E).comp
            ((algebraMap B (CoordinateRing B a)).comp (algebraMap R B)))) := by
  obtain ⟨w, Z, p, e, hAff, hFlat, hFP, _, hOrig⟩ :=
    exists_actualNodalFlatRelativeAffineCoefficientSchemeModel K R B a E M
  exact ⟨w, Z, p, e, hAff, hFlat, hFP, hOrig⟩

end WP.AlgebraicGeometry.MarkedCurves
