import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassScalarAlgebra
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveMarkNaturality
import Papers.WP.Proof.AlgebraicGeometry.GradedProjAlgebraEquiv

/-! Arbitrary affine base change of the original marked projective Weierstrass family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization MvPolynomial
open WP.AlgebraicGeometry
open scoped TensorProduct WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (A B : R)

private abbrev G := grading R A B
private abbrev H := fun i => (G R A B i).baseChange S
private abbrev A' := algebraMap R S A
private abbrev B' := algebraMap R S B
private abbrev f := Spec.map (CommRingCat.ofHom (algebraMap R S))

private def projectiveScalarIsomorphism :
    Proj (H R S A B) ≅ projectiveCurve S (A' R S A) (B' R S B) :=
  projectiveIsoOfDegreeAgreement (coordinateRingScalarEquiv R S A B).toRingEquiv
    (coordinateRingScalarEquiv_mem_grade R S A B)

private def projectiveRingScalarForward : H R S A B →+*ᵍ grading S (A' R S A) (B' R S B) where
  toRingHom := (coordinateRingScalarEquiv R S A B).toRingHom
  map_mem := fun hx => (coordinateRingScalarEquiv_mem_grade R S A B _ _).mpr hx

/-- Coefficient extension on the original homogeneous coordinate ring. -/
def projectiveRingScalarMap : G R A B →+*ᵍ grading S (A' R S A) (B' R S B) :=
  (projectiveRingScalarForward R S A B).comp (gradedProjScalarMap (S := S) (G R A B))

theorem projectiveRingScalarMap_mk (p : Ambient R) :
    projectiveRingScalarMap R S A B (Ideal.Quotient.mk (equationIdeal R A B) p) =
      Ideal.Quotient.mk (equationIdeal S (A' R S A) (B' R S B))
        (MvPolynomial.map (algebraMap R S) p) := by
  change coordinateRingScalarEquiv R S A B
    ((1 : S) ⊗ₜ[R] Ideal.Quotient.mk (equationIdeal R A B) p) = _
  rw [coordinateRingScalarEquiv_tmul, one_smul]

/-- The original projective short cubic commutes with arbitrary affine base change. -/
def projectiveCurveBaseChange :
    projectiveCurve S (A' R S A) (B' R S B) ≅ pullback (toBase R A B) (f R S) :=
  (projectiveScalarIsomorphism R S A B).symm ≪≫
    (gradedProjScalarChange_isPullback_allDegrees (S := S) (G R A B)).isoPullback

/-- The Cartesian isomorphism retains the original map to the new coefficient scheme. -/
theorem projectiveCurveBaseChange_toBase :
    (projectiveCurveBaseChange R S A B).hom ≫ pullback.snd _ _ =
      toBase S (A' R S A) (B' R S B) := by
  let Hpb := gradedProjScalarChange_isPullback_allDegrees (S := S) (G R A B)
  change (projectiveScalarIsomorphism R S A B).inv ≫ Hpb.isoPullback.hom ≫
      pullback.snd (gradedProjToCoefficients (G R A B)) (f R S) = toBase S (A' R S A) (B' R S B)
  rw [IsPullback.isoPullback_hom_snd Hpb]
  have h := gradedProjAlgebraEquiv_over (coordinateRingScalarEquiv R S A B)
    (coordinateRingScalarEquiv_mem_grade R S A B)
  change (projectiveScalarIsomorphism R S A B).hom ≫ toBase S (A' R S A) (B' R S B) =
    gradedProjToCoefficients (H R S A B) at h
  rw [← h, Iso.inv_hom_id_assoc]

/-- The other projection is the graded map on the original homogeneous coordinates. -/
theorem projectiveCurveBaseChange_toSource :
    ∃ (hf : HomogeneousIdeal.irrelevant (grading S (A' R S A) (B' R S B)) ≤
        (HomogeneousIdeal.irrelevant (G R A B)).map (projectiveRingScalarMap R S A B)),
      (projectiveCurveBaseChange R S A B).hom ≫ pullback.fst _ _ =
        Proj.map (projectiveRingScalarMap R S A B) hf := by
  let Hpb := gradedProjScalarChange_isPullback_allDegrees (S := S) (G R A B)
  change ∃ hf, (projectiveScalarIsomorphism R S A B).inv ≫ Hpb.isoPullback.hom ≫
      pullback.fst (gradedProjToCoefficients (G R A B)) (f R S) =
        Proj.map (projectiveRingScalarMap R S A B) hf
  rw [IsPullback.isoPullback_hom_fst Hpb]
  let e := projectiveRingScalarForward R S A B
  have he : Function.Surjective e := (coordinateRingScalarEquiv R S A B).surjective
  let ha := WP.Geometry.SurjectiveGradedProj.relevant e he
  change ∃ hf, Proj.map e ha ≫ gradedProjScalarChange (S := S) (G R A B) =
    Proj.map (projectiveRingScalarMap R S A B) hf
  unfold gradedProjScalarChange
  rw [← Proj.map_comp]
  generalize_proofs
  exact ⟨by assumption, rfl⟩

private theorem evalMark_mapPolynomial (p : Ambient R) :
    eval₂Hom (RingHom.id S) (![0, 1, 0] : Fin 3 → S) (MvPolynomial.map (algebraMap R S) p) =
      algebraMap R S (eval₂Hom (RingHom.id R) (![0, 1, 0] : Fin 3 → R) p) := by
  let h := algebraMap R S
  let evR := eval₂Hom (RingHom.id R) (![0, 1, 0] : Fin 3 → R)
  let evS := eval₂Hom (RingHom.id S) (![0, 1, 0] : Fin 3 → S)
  have he : evS.comp (MvPolynomial.map h) = h.comp evR := by
    apply MvPolynomial.ringHom_ext
    · intro t
      simp [evS, evR]
    · intro i
      fin_cases i <;> simp [evS, evR]
  exact RingHom.congr_fun he p

/-- Under the affine base change isomorphism, the original mark is the genuine pullback section. -/
theorem projectiveCurveBaseChange_mark :
    mark S (A' R S A) (B' R S B) ≫ (projectiveCurveBaseChange R S A B).hom =
      pullback.lift (f R S ≫ mark R A B) (𝟙 _) (by simp [Category.assoc, mark_section]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    obtain ⟨hf, hfst⟩ := projectiveCurveBaseChange_toSource R S A B
    rw [hfst]
    apply mark_comp_gradedMap A B (A' R S A) (B' R S B)
      (algebraMap R S) (projectiveRingScalarMap R S A B) hf
    · simp only [variableClass, projectiveRingScalarMap_mk, MvPolynomial.map_X]
    · intro q
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [projectiveRingScalarMap_mk]
      exact evalMark_mapPolynomial R S p
  · rw [Category.assoc, pullback.lift_snd, projectiveCurveBaseChange_toBase, mark_section]

/-- Every actual standard chart pulls back to the corresponding standard chart
under the same marked projective base change. -/
theorem projectiveCurveBaseChange_preimage_chart (i : Fin 3) :
    ((projectiveCurveBaseChange R S A B).hom ≫ pullback.fst _ _) ⁻¹ᵁ chartOpen R A B i =
      chartOpen S (A' R S A) (B' R S B) i := by
  obtain ⟨hf, hfst⟩ := projectiveCurveBaseChange_toSource R S A B
  rw [hfst]
  change Proj.map (projectiveRingScalarMap R S A B) hf ⁻¹ᵁ
      Proj.basicOpen (grading R A B) (variableClass R A B i) =
    Proj.basicOpen (grading S (A' R S A) (B' R S B))
      (variableClass S (A' R S A) (B' R S B) i)
  rw [Proj.map_preimage_basicOpen]
  simp only [variableClass, projectiveRingScalarMap_mk, MvPolynomial.map_X]

/-- The standard affine chart complementary to the original section is preserved. -/
theorem projectiveCurveBaseChange_preimage_affineChart :
    ((projectiveCurveBaseChange R S A B).hom ≫ pullback.fst _ _) ⁻¹ᵁ chartOpen R A B 2 =
      chartOpen S (A' R S A) (B' R S B) 2 :=
  projectiveCurveBaseChange_preimage_chart R S A B 2

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
