import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkExceptionalRationalAttachments
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedConductorPinchCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalConductorResidueCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalTwoAttachmentProjChartPinchOver

/-! The actual exceptional chart on the canonical image is the spectrum of the
equalizer of the evaluations at the two original retained attachments. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem fourBranchCoordinates_congr {K : Type} [Field K] [IsAlgClosed K]
    {Z : Scheme.{0}} [Finite ↥Z] [IsReduced Z]
    (p q : Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] [LocallyOfFiniteType q]
    (h : p = q) (U : Z.Opens) (e : Fin 2 × Fin 2 ≃ U.toScheme) :
    actualFiniteReducedOpenFourBranches p U e = actualFiniteReducedOpenFourBranches q U e := by
  subst q
  rfl

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev J := cartesianStableFamily F y
private abbrev X := (J F y).prestable.curve
private abbrev q := (J F y).prestable.projection
private abbrev t := pullback.fst F.prestable.projection y

variable [IsReduced (X F y)] [IsNoetherian (X F y)] [IsProper (q F y)]
    {m n : ℕ} (O : Fin m → F.prestable.curve.Opens)
    (A : ∀ i, (actualStableCanonicalModuleLine_arbitraryBase F).over (O i) ≅
      SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over (O i)))
    (e : Fin (n + 1) ≃ IrreducibleComponent (X F y)) (j : Fin (n + 1))
    (D : ActualForgetOnlyMarkExceptionalChartData F y O A e j)

private abbrev N := (actualGenericStalkCoproductMap (X F y)).normalization
private abbrev ν := (actualGenericStalkCoproductMap (X F y)).fromNormalization
private abbrev s := actualNodalSingularι (q F y)
private abbrev a := pullback.fst (ν F y) (s F y)
private abbrev π := actualNormalizationComponentι (q F y) e j
private abbrev hc := actualNormalizationComponentι_isClosed_range (q F y) e j
private abbrev W (i : Fin m) := t F y ⁻¹ᵁ O i
private abbrev u := actualZariskiGluedLine_restrictTransition O
  (fun i j => (actualOpenFrameTransition O A i j).val) (t F y)
private abbrev U := actualZariskiLinePowerSections_nonvanishing (W F y O) (u F y O A) D.sectionPower
private abbrev Uₙ := (ν F y) ⁻¹ᵁ U F y O A e j D
private abbrev V := (a F y ≫ ν F y) ⁻¹ᵁ U F y O A e j D
private abbrev U₀ := (π F y e j) ⁻¹ᵁ Uₙ F y O A e j D
private abbrev r := ν F y ≫ q F y
private abbrev G := actualZariskiLineSectionRing_grade (W F y O) (u F y O A)
private abbrev chart := Proj.basicOpen (G F y O A)
  (actualZariskiLineSectionRing_gradeInclusion (W F y O) (u F y O A) D.degree D.sectionPower)
private abbrev targetGround := gradedProjToCoefficients (G F y O A) ≫
  Spec.map (affineGroundConstantsTop (q F y))

private abbrev C := actualForgetOnlyMarkExceptionalChartRetainedOpen F y O A e j D
private abbrev π₀ := (π F y e j).resLE (Uₙ F y O A e j D) (U₀ F y O A e j D) le_rfl
private abbrev eB := actualForgetOnlyMarkExceptionalBranchCoordinates F y O A e j D

set_option maxRecDepth 5200 in
set_option maxHeartbeats 9500000 in
-- The two normalization restrictions and the singular restriction are the actual point evaluations.
/-- A genuine exceptional standard open of the canonical image is the spectrum of the equality
of the evaluations at its two original retained attachment points. -/
theorem actualForgetOnlyMarkExceptionalProjChartPinch
    (hAff : ∀ i, IsAffineOpen ((⊤ : (X F y).Opens) ⊓ W F y O i))
    (hOverlap : ∀ i k, IsAffineOpen ((⊤ : (X F y).Opens) ⊓ (W F y O i ⊓ W F y O k))) :
    let _ : Algebra K Γ(N F y, C F y O A e j D) :=
      (openGroundConstants (r F y) (C F y O A e j D)).hom.toAlgebra
    ∃ (p : Fin 2 → (Spec (CommRingCat.of K) ⟶ (C F y O A e j D).toScheme))
      (hp : ∀ i, p i ≫ (C F y O A e j D).ι ≫ r F y = 𝟙 _),
      (∀ i, (p i ≫ (C F y O A e j D).ι) (IsLocalRing.closedPoint K) =
        a F y (eB F y O A e j D (i, 1)).val) ∧
      let f := actualRationalOpenSectionEvaluationAlg (r F y) (C F y O A e j D) (p 0) (hp 0)
      let g := actualRationalOpenSectionEvaluationAlg (r F y) (C F y O A e j D) (p 1) (hp 1)
      let B := f.equalizer g
      ∃ E : (chart F y O A e j D).toScheme ≅ Spec (CommRingCat.of B),
        E.hom ≫ Spec.algebraMap K B = (chart F y O A e j D).ι ≫ targetGround F y O A ∧
        ∃ x : Spec (CommRingCat.of K) ⟶ (U F y O A e j D).toScheme,
          (x (IsLocalRing.closedPoint K)).val = ν F y (a F y (eB F y O A e j D (0, 0)).val) ∧
          x ≫ actualZariskiLineSectionProj_nonvanishingMap (W F y O) (u F y O A)
              D.sectionPower D.positive =
            Spec.map (CommRingCat.ofHom (f.comp B.val).toRingHom) ≫ E.inv ≫
              (chart F y O A e j D).ι := by
  intro _
  let T := F.prestable.geometricFibres K y
  let _ : IsFinite (ν F y) := actualGenericStalkNormalization_isFinite (q F y) e
  let _ : Finite ↥(actualNodalSingularScheme (q F y)) :=
    actualNodalSingularScheme_finite (q F y) T.nodal T.dimension.le
  let _ : Finite ↥(actualNodalNormalizedConductor (q F y)) :=
    actualNodalNormalizedConductor_finite (q F y) e T.nodal T.dimension.le
  let _ : IsReduced (actualNodalNormalizedConductor (q F y)) :=
    actualNodalNormalizedConductor_isReduced (q F y) T.nodal
  let _ : LocallyOfFiniteType ((a F y ≫ ν F y) ≫ q F y) := inferInstance
  let Z := actualReducedCurveComponent (e j)
  let v := actualIntegralSchemeNormalizationMap Z
  let _ : IsFinite v :=
    actualIntegralSchemeNormalizationMap_finite (actualReducedCurveComponentι (e j) ≫ q F y)
  let _ : IsProper (π F y e j ≫ r F y) := by
    rw [← Category.assoc, actualNormalizationComponentι_comp_normalization]
    infer_instance
  let Uₙ := Uₙ F y O A e j D
  let C := C F y O A e j D
  choose p₀ p₀eq using actualForgetOnlyMarkExceptionalRationalBranch_liftExceptional F y O A e j D
  choose p₁ p₁eq using actualForgetOnlyMarkExceptionalRationalBranch_liftRetained F y O A e j D
  have hp₀ (i : Fin 2) : p₀ i ≫ (U₀ F y O A e j D).ι ≫ π F y e j ≫ r F y = 𝟙 _ := by
    have h := actualForgetOnlyMarkExceptionalRationalBranch_ground F y O A e j D i 0
    rw [← p₀eq i, Category.assoc, Scheme.Hom.resLE_comp_ι_assoc] at h
    exact h
  have hp₁ (i : Fin 2) : p₁ i ≫ C.ι ≫ r F y = 𝟙 _ := by
    have h := actualForgetOnlyMarkExceptionalRationalBranch_ground F y O A e j D i 1
    rw [← p₁eq i, Category.assoc, Scheme.homOfLE_ι_assoc] at h
    exact h
  refine ⟨p₁, hp₁, ?_, ?_⟩
  · intro i
    let b := actualForgetOnlyMarkExceptionalRationalBranch F y O A e j D i 1
    let i₁ := (N F y).homOfLE (inf_le_right : C ≤ Uₙ)
    have hb : p₁ i ≫ i₁ = b := p₁eq i
    have h : p₁ i ≫ C.ι = b ≫ Uₙ.ι := by
      rw [← hb, Category.assoc, show i₁ ≫ Uₙ.ι = C.ι from Scheme.homOfLE_ι _ _]
    rw [h, Scheme.Hom.comp_apply]
    exact actualForgetOnlyMarkExceptionalRationalBranch_closedPoint F y O A e j D i 1
  · let qD := s F y ≫ q F y
    let qB := (a F y ≫ ν F y) ≫ q F y
    let S := (s F y) ⁻¹ᵁ U F y O A e j D
    let V := V F y O A e j D
    have hFull : (π F y e j) ⁻¹ᵁ Uₙ = ⊤ := by
      change (π F y e j) ⁻¹ᵁ ((ν F y) ⁻¹ᵁ U F y O A e j D) = ⊤
      rw [← Scheme.Hom.comp_preimage]
      exact D.exceptional_full
    let Rₙ := actualNormalizedConductorPinchCoordinates (r F y) (π F y e j) (hc F y e j)
      Uₙ hFull
    let Rₛ := actualFiniteReducedOpenTwoPoints qD S
      (actualForgetOnlyMarkExceptionalSingularCoordinates F y O A e j D)
    let Rᵦ := actualFiniteReducedOpenFourBranches qB V (eB F y O A e j D)
    let f := actualRationalOpenSectionEvaluationAlg (r F y) C (p₁ 0) (hp₁ 0)
    let g := actualRationalOpenSectionEvaluationAlg (r F y) C (p₁ 1) (hp₁ 1)
    let qB' := a F y ≫ r F y
    let _ : LocallyOfFiniteType qB' := by
      change LocallyOfFiniteType (a F y ≫ ν F y ≫ q F y)
      rw [← Category.assoc]
      infer_instance
    let Rᵦ' := actualFiniteReducedOpenFourBranches qB' V (eB F y O A e j D)
    have heB : Rᵦ' = Rᵦ := fourBranchCoordinates_congr qB' qB (Category.assoc _ _ _).symm V _
    have hN (w : Γ(N F y, Uₙ)) : Rᵦ ((a F y).appLE Uₙ V le_rfl w) =
        (((Rₙ w).1, f (Rₙ w).2), ((Rₙ w).1, g (Rₙ w).2)) := by
      have ha : (a F y).appLE Uₙ V le_rfl = (a F y).app Uₙ :=
        (a F y).appLE_eq_app (U := Uₙ)
      rw [← heB, ha]
      exact actualNormalizedConductorPinchCoordinates_restrict (r F y) (π F y e j) (hc F y e j)
        Uₙ hFull (a F y) (eB F y O A e j D) p₀ p₁ hp₀ hp₁
        (fun i => (p₀eq i).symm) (fun i => (p₁eq i).symm) w
    have hD := actualNodalConductorResidueCoordinates_diagonal (q F y) (U F y O A e j D)
      (actualForgetOnlyMarkExceptionalSingularCoordinates F y O A e j D) (eB F y O A e j D)
      (actualForgetOnlyMarkExceptionalBranchCoordinates_over F y O A e j D)
    have hu (i k : Fin m) : IsUnit (u F y O A i k) :=
      (actualOpenFrameTransition O A i k).isUnit.map ((t F y).app (O i ⊓ O k)).hom
    have hGround (k : K) : (Rₙ ((ν F y).app (U F y O A e j D)
        (openGroundConstants (q F y) (U F y O A e j D) k))).2 = algebraMap K Γ(N F y, C) k := by
      let fₙ := (ν F y).app (U F y O A e j D)
      let hle : C ≤ Uₙ := inf_le_right
      let res := (N F y).presheaf.map (homOfLE hle).op
      have h₀ :
          openGroundConstants (q F y) (U F y O A e j D) ≫ fₙ = openGroundConstants (r F y) Uₙ := by
        simp only [fₙ, openGroundConstants, affineGroundConstants, Category.assoc,
          (ν F y).app_eq_appLE, Scheme.Hom.appLE_comp_appLE, r]
        rfl
      have h₁ : openGroundConstants (r F y) Uₙ ≫ res = openGroundConstants (r F y) C :=
        affineGroundConstants_restrict (r F y) hle
      change res (fₙ (openGroundConstants (q F y) (U F y O A e j D) k)) =
        openGroundConstants (r F y) C k
      have hComp : (openGroundConstants (q F y) (U F y O A e j D) ≫ fₙ) ≫ res =
          openGroundConstants (r F y) C := (congrArg (· ≫ res) h₀).trans h₁
      exact ConcreteCategory.congr_hom hComp k
    let E := actualNodalTwoAttachmentProjChartPinch (q F y) (W F y O) (u F y O A)
      D.sectionPower f g Rₙ Rₛ Rᵦ hN hD T.nodal D.positive hAff hOverlap hu
    refine ⟨E, actualNodalTwoAttachmentProjChartPinch_over (q F y) (W F y O) (u F y O A)
      D.sectionPower f g Rₙ Rₛ Rᵦ hN hD T.nodal D.positive hAff hOverlap hu hGround, ?_⟩
    let z := p₀ 0 ≫ π₀ F y O A e j D
    let ν₀ := (ν F y).resLE (U F y O A e j D) Uₙ le_rfl
    let x := z ≫ ν₀
    refine ⟨x, ?_, ?_⟩
    · change ((z ≫ ν₀) (IsLocalRing.closedPoint K)).val = _
      rw [Scheme.Hom.comp_apply, Scheme.Hom.coe_resLE_apply,
        show z = actualForgetOnlyMarkExceptionalRationalBranch F y O A e j D 0 0 from p₀eq 0]
      exact congrArg (ν F y)
        (actualForgetOnlyMarkExceptionalRationalBranch_closedPoint F y O A e j D 0 0)
    · apply actualNodalTwoAttachmentProjChartPinch_rationalPoint (q F y) (W F y O) (u F y O A)
        D.sectionPower f g Rₙ Rₛ Rᵦ hN hD T.nodal D.positive hAff hOverlap hu x
      intro w
      have hw := actualRationalOpenSectionEvaluation_appLE (ν F y) le_rfl z w
      rw [(ν F y).appLE_eq_app] at hw
      let wₙ := (ν F y).app (U F y O A e j D) w
      have hw₀ := actualClopenRationalSectionReadout_left (π F y e j) (hc F y e j) Uₙ (p₀ 0) wₙ
      exact hw.symm.trans (hw₀.trans (actualProperConnectedOpenConstantsIso_apply
        (π F y e j ≫ r F y) (U₀ F y O A e j D) hFull (p₀ 0) (hp₀ 0) _))

end WP.AlgebraicGeometry.MarkedCurves
