import Papers.WP.Proof.Geometry.Node.ActualFieldModuleEvaluationKernel

/-! One canonical comparison from the actual original marked kernel to its field kernel. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.MarkedKernelBaseChange
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OriginalMarkedCartier ProjectiveMarkedSmoothing
open scoped WP.Geometry.GeneralFieldFibre

universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)
  (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)

abbrev actualFieldMap : Fibre K L ρ ⟶ Family K :=
  GeneralMarkedFibre.toMarkedFamily K L ρ hc

/-- The true structure-sheaf map after the original ideal inclusion. -/
def canonicalZeta : markedIdealSheaf K ⟶
    (Scheme.Modules.pushforward (actualFieldMap K L ρ hc)).obj (fieldUnit K L ρ) :=
  markedIdealInclusion K ≫ SheafOfModules.unitToPushforwardObjUnit
    (actualFieldMap K L ρ hc).toRingCatSheafHom

@[simp] theorem canonicalZeta_app (U : (Family K).Opens) (s : Γ(markedIdealSheaf K, U)) :
    (canonicalZeta K L ρ hc).app U s =
      (actualFieldMap K L ρ hc).app U ((markedIdealInclusion K).app U s) := rfl

/-- The original mark PB triangle supplies vanishing; no kernel base-change input is used. -/
theorem canonicalZeta_mark_zero (U : (Family K).Opens) (s : Γ(markedIdealSheaf K, U))
    (i : Fin 4) :
    (GeneralMarkedFibre.fieldMark K L ρ i).app (actualFieldMap K L ρ hc ⁻¹ᵁ U)
      ((actualFieldMap K L ρ hc).app U ((markedIdealInclusion K).app U s)) = 0 := by
  have hz := congrArg (fun g : markedIdealSheaf K ⟶ markedPushforward K i => g.app U s)
    (markedIdealInclusion_mark K i)
  change (mark K i).app U ((markedIdealInclusion K).app U s) = 0 at hz
  have he := ConcreteCategory.congr_hom (Scheme.Hom.congr_app
    (GeneralMarkedFibre.fieldMark_toMarkedFamily K L ρ hc i) U)
      ((markedIdealInclusion K).app U s)
  simp only [Scheme.Hom.comp_app, CommRingCat.comp_apply] at he
  rw [hz, map_zero, map_zero] at he
  exact he

theorem canonicalZeta_evaluation_zero : canonicalZeta K L ρ hc ≫
    (Scheme.Modules.pushforward (actualFieldMap K L ρ hc)).map (fieldEvaluation K L ρ) = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  change (fieldEvaluation K L ρ).app (actualFieldMap K L ρ hc ⁻¹ᵁ U)
    ((actualFieldMap K L ρ hc).app U ((markedIdealInclusion K).app U s)) = 0
  apply (fieldEvaluation_zero_iff K L ρ _ _).mpr
  intro i
  exact canonicalZeta_mark_zero K L ρ hc U s i

/-- Pushforward is a right adjoint, so it genuinely preserves this independently defined kernel. -/
def pushedFieldKernelIso :
    (Scheme.Modules.pushforward (actualFieldMap K L ρ hc)).obj (fieldModuleKernel K L ρ) ≅
      kernel ((Scheme.Modules.pushforward (actualFieldMap K L ρ hc)).map
        (fieldEvaluation K L ρ)) :=
  PreservesKernel.iso (Scheme.Modules.pushforward (actualFieldMap K L ρ hc))
    (fieldEvaluation K L ρ)

/-- The coefficient morphism factors through the actual field evaluation kernel. -/
def canonicalTheta : markedIdealSheaf K ⟶
    (Scheme.Modules.pushforward (actualFieldMap K L ρ hc)).obj (fieldModuleKernel K L ρ) :=
  kernel.lift _ (canonicalZeta K L ρ hc) (canonicalZeta_evaluation_zero K L ρ hc) ≫
    (pushedFieldKernelIso K L ρ hc).inv

@[reassoc] theorem canonicalTheta_inclusion : canonicalTheta K L ρ hc ≫
    (Scheme.Modules.pushforward (actualFieldMap K L ρ hc)).map (fieldKernelInclusion K L ρ) =
      canonicalZeta K L ρ hc := by
  rw [canonicalTheta, Category.assoc, pushedFieldKernelIso,
    PreservesKernel.iso_inv_ι, kernel.lift_ι]

theorem canonicalTheta_app_inclusion (U : (Family K).Opens)
    (s : Γ(markedIdealSheaf K, U)) :
    (fieldKernelInclusion K L ρ).app (actualFieldMap K L ρ hc ⁻¹ᵁ U)
        ((canonicalTheta K L ρ hc).app U s) =
      (actualFieldMap K L ρ hc).app U ((markedIdealInclusion K).app U s) :=
  congrArg (fun g : markedIdealSheaf K ⟶
    (Scheme.Modules.pushforward (actualFieldMap K L ρ hc)).obj (fieldUnit K L ρ) => g.app U s)
      (canonicalTheta_inclusion K L ρ hc)

theorem canonicalTheta_unique (g : markedIdealSheaf K ⟶
    (Scheme.Modules.pushforward (actualFieldMap K L ρ hc)).obj (fieldModuleKernel K L ρ))
    (hg : g ≫ (Scheme.Modules.pushforward (actualFieldMap K L ρ hc)).map
      (fieldKernelInclusion K L ρ) = canonicalZeta K L ρ hc) : g = canonicalTheta K L ρ hc := by
  apply (cancel_mono ((Scheme.Modules.pushforward (actualFieldMap K L ρ hc)).map
    (fieldKernelInclusion K L ρ))).mp
  rw [hg, canonicalTheta_inclusion]

/-- The single comparison under the real pullback/pushforward adjunction. -/
def canonicalBeta : (Scheme.Modules.pullback (actualFieldMap K L ρ hc)).obj
    (markedIdealSheaf K) ⟶ fieldModuleKernel K L ρ :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (actualFieldMap K L ρ hc)).homEquiv _ _).symm
    (canonicalTheta K L ρ hc)

@[simp] theorem canonicalBeta_adjunction :
    (Scheme.Modules.pullbackPushforwardAdjunction (actualFieldMap K L ρ hc)).homEquiv _ _
      (canonicalBeta K L ρ hc) = canonicalTheta K L ρ hc := Equiv.apply_symm_apply _ _

def canonicalUnitPullback :
    (Scheme.Modules.pullback (actualFieldMap K L ρ hc)).obj (familyUnit K) ⟶ fieldUnit K L ρ :=
  SheafOfModules.pullbackObjUnitToUnit (actualFieldMap K L ρ hc).toRingCatSheafHom

/-- The SAME canonical beta commutes with both actual ideal inclusions. -/
@[reassoc] theorem canonicalBeta_inclusion : canonicalBeta K L ρ hc ≫
    fieldKernelInclusion K L ρ =
      (Scheme.Modules.pullback (actualFieldMap K L ρ hc)).map (markedIdealInclusion K) ≫
        canonicalUnitPullback K L ρ hc := by
  rw [canonicalBeta, ← Adjunction.homEquiv_naturality_right_symm,
    canonicalTheta_inclusion, canonicalZeta, Adjunction.homEquiv_naturality_left_symm]
  rfl

theorem canonicalBeta_unique (g : (Scheme.Modules.pullback (actualFieldMap K L ρ hc)).obj
    (markedIdealSheaf K) ⟶ fieldModuleKernel K L ρ)
    (hg : g ≫ fieldKernelInclusion K L ρ =
      (Scheme.Modules.pullback (actualFieldMap K L ρ hc)).map (markedIdealInclusion K) ≫
        canonicalUnitPullback K L ρ hc) : g = canonicalBeta K L ρ hc := by
  apply (cancel_mono (fieldKernelInclusion K L ρ)).mp
  rw [hg, canonicalBeta_inclusion]

/-- The coefficient of each original homogeneous generator has the original field image. -/
theorem canonicalTheta_familyGenerator_inclusion (i : Fin 3) :
    (fieldKernelInclusion K L ρ).app (actualFieldMap K L ρ hc ⁻¹ᵁ familyChart K i)
        ((canonicalTheta K L ρ hc).app (familyChart K i) (familyKernelGenerator K i)) =
      (actualFieldMap K L ρ hc).app (familyChart K i) (familyQuadraticSection K i) := by
  rw [canonicalTheta_app_inclusion, familyKernelGenerator_inclusion]

/-- The literal preimages are the original three fibre opens, with the original labels. -/
theorem fieldFamilyChart_eq (i : Fin 3) :
    actualFieldMap K L ρ hc ⁻¹ᵁ familyChart K i = GeneralFieldFibre.chartOpen K L ρ i := by
  change actualFieldMap K L ρ hc ⁻¹ᵁ (toTotal K ⁻¹ᵁ wholeChart K i) = _
  rw [← Scheme.Hom.comp_preimage]
  change (GeneralMarkedFibre.toMarkedFamily K L ρ hc ≫ toTotal K) ⁻¹ᵁ wholeChart K i = _
  rw [toMarkedFamily_total]
  rfl

theorem fieldNativeChart_range (i : Fin 3) :
    (GeneralFieldFibre.chartMap K L ρ i).opensRange =
      actualFieldMap K L ρ hc ⁻¹ᵁ familyChart K i := by
  rw [fieldFamilyChart_eq]
  exact GeneralFieldFibre.chartMap_range K L ρ i

theorem fieldNativeChart_full (i : Fin 3) :
    ⊤ ≤ GeneralFieldFibre.chartMap K L ρ i ⁻¹ᵁ
      (actualFieldMap K L ρ hc ⁻¹ᵁ familyChart K i) := by
  intro x _
  have h : GeneralFieldFibre.chartMap K L ρ i x ∈
      (GeneralFieldFibre.chartMap K L ρ i).opensRange := ⟨x, rfl⟩
  rw [fieldNativeChart_range K L ρ hc i] at h
  exact h

theorem fieldInfinityChart_full (b : Bool) :
    ⊤ ≤ GeneralFieldFibre.polynomialChart K L ρ b ⁻¹ᵁ
      (actualFieldMap K L ρ hc ⁻¹ᵁ familyChart K (ProjectiveNodeComponents.activeIndex b)) := by
  cases b
  · exact fieldNativeChart_full K L ρ hc 0
  · exact fieldNativeChart_full K L ρ hc 1

/-- A section computed through the actual affine coefficient square. -/
theorem fieldSection_through_spec {A B : CommRingCat.{u}}
    (j : Spec A ⟶ Family K) (k : Spec B ⟶ Fibre K L ρ) (a : A ⟶ B)
    (he : k ≫ actualFieldMap K L ρ hc = Spec.map a ≫ j)
    (U : (Family K).Opens) (hj : ⊤ ≤ j ⁻¹ᵁ U)
    (hk : ⊤ ≤ k ⁻¹ᵁ (actualFieldMap K L ρ hc ⁻¹ᵁ U)) (r : Γ(Family K, U)) :
    k.appLE (actualFieldMap K L ρ hc ⁻¹ᵁ U) ⊤ hk
        ((actualFieldMap K L ρ hc).app U r) =
      (Spec.map a).appTop (j.appLE U ⊤ hj r) := by
  have hleft := Scheme.Hom.appLE_comp_appLE k (actualFieldMap K L ρ hc)
    U (actualFieldMap K L ρ hc ⁻¹ᵁ U) ⊤ le_rfl hk
  rw [scheme_appLE_preimage] at hleft
  have hright := Scheme.Hom.appLE_comp_appLE (Spec.map a) j U ⊤ ⊤ hj le_top
  rw [scheme_appLE_top] at hright
  calc
    _ = (k ≫ actualFieldMap K L ρ hc).appLE U ⊤ _ r :=
      ConcreteCategory.congr_hom hleft r
    _ = (Spec.map a ≫ j).appLE U ⊤ _ r :=
      ConcreteCategory.congr_hom (scheme_appLE_congr _ _ he _ _ _ _) r
    _ = _ := (ConcreteCategory.congr_hom hright r).symm

theorem fieldInfinityQuadratic_pull (b : Bool) :
    (GeneralFieldFibre.polynomialChart K L ρ b).appLE
      (actualFieldMap K L ρ hc ⁻¹ᵁ familyChart K (ProjectiveNodeComponents.activeIndex b)) ⊤
      (fieldInfinityChart_full K L ρ hc b)
      ((actualFieldMap K L ρ hc).app (familyChart K (ProjectiveNodeComponents.activeIndex b))
        (familyQuadraticSection K (ProjectiveNodeComponents.activeIndex b))) =
      fieldInfinityEquation K L ρ := by
  have h := fieldSection_through_spec K L ρ hc (markedPolynomialChart K b)
    (GeneralFieldFibre.polynomialChart K L ρ b)
    (CommRingCat.ofHom (Polynomial.mapRingHom (markedFieldMap K L ρ hc)))
    (markedFieldInfinityMap_original K L ρ hc b)
    (familyChart K (ProjectiveNodeComponents.activeIndex b))
    (markedInfinityChart_full K b)
    (fieldInfinityChart_full K L ρ hc b)
    (familyQuadraticSection K (ProjectiveNodeComponents.activeIndex b))
  rw [familyQuadraticSection_infinity] at h
  calc
    _ = _ := h
    _ = _ := by
      change (Spec.map (CommRingCat.ofHom
        (Polynomial.mapRingHom (markedFieldMap K L ρ hc)))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial (markedBaseRing K)))).inv
            (infinityNumerator (markedParameter K))) = _
      have hn := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (Polynomial.mapRingHom (markedFieldMap K L ρ hc))))
          (infinityNumerator (markedParameter K))
      change (Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).inv
          (Polynomial.mapRingHom (markedFieldMap K L ρ hc)
            (infinityNumerator (markedParameter K))) =
        (Spec.map (CommRingCat.ofHom
          (Polynomial.mapRingHom (markedFieldMap K L ρ hc)))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial (markedBaseRing K)))).inv
              (infinityNumerator (markedParameter K))) at hn
      rw [markedFieldInfinityMap_numerator] at hn
      exact hn.symm

theorem fieldZQuadratic_pull :
    (GeneralFieldFibre.quotientChart K L ρ).appLE
      (actualFieldMap K L ρ hc ⁻¹ᵁ familyChart K 2) ⊤ (fieldNativeChart_full K L ρ hc 2)
      ((actualFieldMap K L ρ hc).app (familyChart K 2) (familyQuadraticSection K 2)) =
      fieldZEquation K L ρ := by
  have h := fieldSection_through_spec K L ρ hc (markedZChart K)
    (GeneralFieldFibre.quotientChart K L ρ)
    (CommRingCat.ofHom (markedFieldZMap K L ρ hc))
    (markedFieldZMap_original K L ρ hc) (familyChart K 2) (markedZChart_full K)
    (fieldNativeChart_full K L ρ hc 2) (familyQuadraticSection K 2)
  rw [familyQuadraticSection_Z] at h
  calc
    _ = _ := h
    _ = _ := by
      change (Spec.map (CommRingCat.ofHom (markedFieldZMap K L ρ hc))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (markedZRing K))).inv
          (algebraMap _ (markedZRing K) (zNumerator K))) = _
      have hn := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (markedFieldZMap K L ρ hc)))
          (algebraMap _ (markedZRing K) (zNumerator K))
      change (Scheme.ΓSpecIso
          (CommRingCat.of (GeneralFieldFibre.AffineQuotient K L ρ))).inv
          (markedFieldZMap K L ρ hc (algebraMap _ (markedZRing K) (zNumerator K))) =
        (Spec.map (CommRingCat.ofHom (markedFieldZMap K L ρ hc))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (markedZRing K))).inv
            (algebraMap _ (markedZRing K) (zNumerator K))) at hn
      rw [markedFieldZMap_numerator] at hn
      exact hn.symm

/-- Every native frame specializes the same original homogeneous Q, including the nodal fibre. -/
theorem fieldNativeQuadratic_pull (i : Fin 3) :
    (GeneralFieldFibre.chartMap K L ρ i).appLE
      (actualFieldMap K L ρ hc ⁻¹ᵁ familyChart K i) ⊤ (fieldNativeChart_full K L ρ hc i)
      ((actualFieldMap K L ρ hc).app (familyChart K i) (familyQuadraticSection K i)) =
      fieldNativeEquation K L ρ i := by
  fin_cases i
  · exact fieldInfinityQuadratic_pull K L ρ hc false
  · exact fieldInfinityQuadratic_pull K L ρ hc true
  · exact fieldZQuadratic_pull K L ρ hc

end WP.Geometry.MarkedKernelBaseChange
