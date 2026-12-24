import Papers.WP.Proof.Geometry.Node.MarkedKernelPullbackRestriction

/-! The same canonical beta is the global base-change isomorphism of the original marked ideal. -/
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

abbrev markedOpenMap (i : Fin 3) :=
  ThreeChartLineSheaf.openChartMap (actualFieldMap K L ρ hc) (familyChart K i)

theorem section_restrict_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) (W : Y.Opens)
    (r : Γ(Y, ⊤)) :
    f.app W (Y.presheaf.map (homOfLE le_top).op r) =
      X.presheaf.map (homOfLE le_top).op (f.appTop r) := by
  have h := f.map_appLE (show f ⁻¹ᵁ W ≤ f ⁻¹ᵁ W from le_rfl)
    (homOfLE (show W ≤ ⊤ from le_top)).op
  rw [Scheme.Hom.appLE_eq_app] at h
  have h' := f.appLE_map (show (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤ from le_top)
    (homOfLE (show f ⁻¹ᵁ W ≤ ⊤ from le_top)).op
  rw [scheme_appLE_top] at h'
  exact ConcreteCategory.congr_hom (h.trans h'.symm) r

/-- In the genuine unit frames, the actual coefficient is the ordinary structure-sheaf map. -/
theorem actualRestrictedCoefficient_frame (i : Fin 3) :
    (familyOpenKernelFrame K i).hom ≫ actualRestrictedCoefficient K L ρ hc i =
      SheafOfModules.unitToPushforwardObjUnit (markedOpenMap K L ρ hc i).toRingCatSheafHom ≫
        (Scheme.Modules.pushforward (markedOpenMap K L ρ hc i)).map
          (fieldOpenKernelFrame K L ρ hc i).hom := by
  apply Scheme.Modules.hom_ext
  intro W
  ext r
  apply fieldChartInclusion_injective K L ρ (fieldOpen K L ρ hc i).ι
    (markedOpenMap K L ρ hc i ⁻¹ᵁ W)
  have h := congrArg
    (fun t : (markedIdealSheaf K).restrict (familyChart K i).ι ⟶
        (Scheme.Modules.pushforward (markedOpenMap K L ρ hc i)).obj
          (SheafOfModules.unit (fieldOpen K L ρ hc i).toScheme.ringCatSheaf) =>
      t.val.app (op W) ((familyOpenKernelFrame K i).hom.val.app (op W) r))
    (actualRestrictedCoefficient_inclusion K L ρ hc i)
  change (fieldChartInclusion K L ρ (fieldOpen K L ρ hc i).ι).app _
      ((actualRestrictedCoefficient K L ρ hc i).val.app (op W)
        ((familyOpenKernelFrame K i).hom.val.app (op W) r)) =
    (markedOpenMap K L ρ hc i).app W
      ((chartMarkedInclusion K (familyChart K i).ι).app W
        ((familyOpenKernelFrame K i).hom.val.app (op W) r)) at h
  change (fieldChartInclusion K L ρ (fieldOpen K L ρ hc i).ι).app _
      ((actualRestrictedCoefficient K L ρ hc i).val.app (op W)
        ((familyOpenKernelFrame K i).hom.val.app (op W) r)) =
    (fieldChartInclusion K L ρ (fieldOpen K L ρ hc i).ι).app _
      ((fieldOpenKernelFrame K L ρ hc i).hom.val.app
        (op (markedOpenMap K L ρ hc i ⁻¹ᵁ W)) ((markedOpenMap K L ρ hc i).app W r))
  rw [h, familyOpenKernelFrame_inclusion, fieldOpenKernelFrame_inclusion, map_mul,
    section_restrict_appTop, fieldOpenEquation_pull]

def markedKernelChartIso (i : Fin 3) :
    (Scheme.Modules.pullback (markedOpenMap K L ρ hc i)).obj
        ((markedIdealSheaf K).restrict (familyChart K i).ι) ≅
      (fieldModuleKernel K L ρ).restrict (fieldOpen K L ρ hc i).ι := by
  letI : IsIso (SheafOfModules.pullbackObjUnitToUnit
      (markedOpenMap K L ρ hc i).toRingCatSheafHom) := inferInstance
  exact (Scheme.Modules.pullback (markedOpenMap K L ρ hc i)).mapIso
      (familyOpenKernelFrame K i).symm ≪≫
    asIso (SheafOfModules.pullbackObjUnitToUnit
      (markedOpenMap K L ρ hc i).toRingCatSheafHom) ≪≫
        fieldOpenKernelFrame K L ρ hc i

theorem markedKernelChartIso_adjunction (i : Fin 3) :
    (Scheme.Modules.pullbackPushforwardAdjunction (markedOpenMap K L ρ hc i)).homEquiv _ _
      (markedKernelChartIso K L ρ hc i).hom = actualRestrictedCoefficient K L ρ hc i := by
  have h : actualRestrictedCoefficient K L ρ hc i =
      (familyOpenKernelFrame K i).inv ≫
        SheafOfModules.unitToPushforwardObjUnit
          (markedOpenMap K L ρ hc i).toRingCatSheafHom ≫
            (Scheme.Modules.pushforward (markedOpenMap K L ρ hc i)).map
              (fieldOpenKernelFrame K L ρ hc i).hom := by
    rw [← actualRestrictedCoefficient_frame K L ρ hc i, Iso.inv_hom_id_assoc]
  rw [h]
  change (Scheme.Modules.pullbackPushforwardAdjunction (markedOpenMap K L ρ hc i)).homEquiv _ _
    ((Scheme.Modules.pullback (markedOpenMap K L ρ hc i)).map
        (familyOpenKernelFrame K i).inv ≫
      SheafOfModules.pullbackObjUnitToUnit (markedOpenMap K L ρ hc i).toRingCatSheafHom ≫
        (fieldOpenKernelFrame K L ρ hc i).hom) = _
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_left]
  have hu : (Scheme.Modules.pullbackPushforwardAdjunction
      (markedOpenMap K L ρ hc i)).homEquiv _ _
        (SheafOfModules.pullbackObjUnitToUnit (markedOpenMap K L ρ hc i).toRingCatSheafHom) =
      SheafOfModules.unitToPushforwardObjUnit
        (markedOpenMap K L ρ hc i).toRingCatSheafHom := Equiv.apply_symm_apply _ _
  rw [hu, Category.assoc]

/-- The chart isomorphism is the actual restriction of the single canonical beta. -/
theorem canonicalBeta_restrict (i : Fin 3) :
    (ThreeChartLineSheaf.restrictPullbackIso (actualFieldMap K L ρ hc)
        (familyChart K i)).inv.app (markedIdealSheaf K) ≫
      (Scheme.Modules.restrictFunctor (fieldOpen K L ρ hc i).ι).map
        (canonicalBeta K L ρ hc) = (markedKernelChartIso K L ρ hc i).hom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction
    (markedOpenMap K L ρ hc i)).homEquiv _ _).injective
  rw [markedKernelChartIso_adjunction]
  exact ThreeChartLineSheaf.restrictPullbackIso_adjunction
    (actualFieldMap K L ρ hc) (familyChart K i) _ _ (canonicalTheta K L ρ hc)

theorem canonicalBeta_restrict_isIso (i : Fin 3) :
    IsIso ((Scheme.Modules.restrictFunctor (fieldOpen K L ρ hc i).ι).map
      (canonicalBeta K L ρ hc)) := by
  have : IsIso ((ThreeChartLineSheaf.restrictPullbackIso (actualFieldMap K L ρ hc)
      (familyChart K i)).inv.app (markedIdealSheaf K) ≫
        (Scheme.Modules.restrictFunctor (fieldOpen K L ρ hc i).ι).map
          (canonicalBeta K L ρ hc)) := by
    rw [canonicalBeta_restrict]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((ThreeChartLineSheaf.restrictPullbackIso (actualFieldMap K L ρ hc)
      (familyChart K i)).inv.app _) _

/-- All actual field evaluation kernels commute with this original marked-family pullback. -/
theorem canonicalBeta_isIso : IsIso (canonicalBeta K L ρ hc) :=
  ThreeChartLineSheaf.isIso_of_scheme_restrictions _ _ (fieldOpens_cover K L ρ hc)
    (canonicalBeta_restrict_isIso K L ρ hc)

def actualMarkedKernelGlobalIso :
    (Scheme.Modules.pullback (actualFieldMap K L ρ hc)).obj (markedIdealSheaf K) ≅
      fieldModuleKernel K L ρ := by
  letI := canonicalBeta_isIso K L ρ hc
  exact asIso (canonicalBeta K L ρ hc)

@[simp] theorem actualMarkedKernelGlobalIso_hom :
    (actualMarkedKernelGlobalIso K L ρ hc).hom = canonicalBeta K L ρ hc := rfl

@[reassoc] theorem actualMarkedKernelGlobalIso_inclusion :
    (actualMarkedKernelGlobalIso K L ρ hc).hom ≫ fieldKernelInclusion K L ρ =
      (Scheme.Modules.pullback (actualFieldMap K L ρ hc)).map (markedIdealInclusion K) ≫
        canonicalUnitPullback K L ρ hc := canonicalBeta_inclusion K L ρ hc

/-- Only the already identified negative quadratic twist is transported here. -/
def actualFieldNegativeQuadraticIso :
    (Scheme.Modules.pullback (actualFieldMap K L ρ hc)).obj (negativeQuadraticTwist K) ≅
      fieldModuleKernel K L ρ :=
  (Scheme.Modules.pullback (actualFieldMap K L ρ hc)).mapIso
    (markedIdealNegativeQuadraticIso K).symm ≪≫ actualMarkedKernelGlobalIso K L ρ hc

end WP.Geometry.MarkedKernelBaseChange
