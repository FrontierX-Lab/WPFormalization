import Papers.WP.Proof.Geometry.OriginalMarkedLogExtPullback

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt
open WP.Geometry.OriginalExtAmbientTwist WP.Geometry.OriginalMarkedLogExt
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.LineFrame WP.Geometry.ModuleHomSheaf.Gluing
namespace WP.Geometry.OriginalMarkedNativeWhole
universe u

/-- Transporting the inverse unit frame uses the actual inverse over-map component. -/
theorem unitFrameToScheme_inv_app (X : Scheme.{u}) (M : X.Modules) (U : X.Opens)
    (e : M.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U)
    (V : U.toScheme.Opens) (r : Γ(U.toScheme, V)) :
    Scheme.Modules.Hom.app (unitFrameToScheme X M U e).inv V r =
      e.inv.val.app (op (Over.mk (homOfLE (U.ι_image_le V)))) r := by
  calc
    _ = Scheme.Modules.Hom.app
        (schemeOverIso X M (SheafOfModules.unit X.ringCatSheaf) U e).inv V
        (Scheme.Modules.Hom.app (Scheme.Modules.restrictUnitIso U.ι).inv V r) :=
      schemeHom_comp_apply (Scheme.Modules.restrictUnitIso U.ι).inv
        (schemeOverIso X M (SheafOfModules.unit X.ringCatSheaf) U e).inv V r
    _ = Scheme.Modules.Hom.app
        (schemeOverIso X (SheafOfModules.unit X.ringCatSheaf) M U e.symm).hom V r :=
      congrArg (fun t => Scheme.Modules.Hom.app
        (schemeOverIso X M (SheafOfModules.unit X.ringCatSheaf) U e).inv V t)
          (WP.Geometry.ModuleHomSheaf.UnitPullback.unitRestriction_inv_app X U V r)
    _ = _ := schemeOverIso_app X (SheafOfModules.unit X.ringCatSheaf) M U e.symm V r

/-- Restricting an original section through the actual open-scheme top iso is ordinary res. -/
theorem openSection_restrict (X : Scheme.{u}) (U : X.Opens) (V : U.toScheme.Opens)
    (r : Γ(X, U)) :
    U.toScheme.presheaf.map (homOfLE le_top).op (U.topIso.inv r) =
      X.presheaf.map (homOfLE (U.ι_image_le V)).op r := by
  rw [Scheme.Opens.topIso_inv]
  change (X.presheaf.map _ ≫ X.presheaf.map _) r = _
  rw [← CategoryTheory.Functor.map_comp]
  rfl

/-- A produced over-site pulled frame is the ORIGINAL scheme kappa/pull/unit composite. -/
theorem pulledFrame_scheme_hom {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (U : Y.Opens) (e : M.over U ≅ (SheafOfModules.unit Y.ringCatSheaf).over U) :
    (unitFrameToScheme X ((Scheme.Modules.pullback f).obj M) (f ⁻¹ᵁ U)
      (pulledFrame Y M e f)).hom =
    (ThreeChartLineSheaf.restrictPullbackIso f U).hom.app M ≫
      (Scheme.Modules.pullback (ThreeChartLineSheaf.openChartMap f U)).map
        (unitFrameToScheme Y M U e).hom ≫
          (WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso
            (ThreeChartLineSheaf.openChartMap f U)).hom := by
  let T : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let V := f ⁻¹ᵁ U
  let F := Scheme.Modules.pullback (ThreeChartLineSheaf.openChartMap f U)
  let κ := ThreeChartLineSheaf.restrictPullbackIso f U
  let t := WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso f
  calc
    _ = homSectionSchemeEquiv X ((Scheme.Modules.pullback f).obj M)
        (SheafOfModules.unit X.ringCatSheaf) V
        (localPullSection f M T U e.hom ≫ t.hom.over V) ≫
          (Scheme.Modules.restrictUnitIso V.ι).hom := rfl
    _ = localPullSchemeMap f M T U (homSectionSchemeEquiv Y M T U e.hom) ≫
        (Scheme.Modules.restrictFunctor V.ι).map t.hom ≫
          (Scheme.Modules.restrictUnitIso V.ι).hom := by
      rw [WP.Geometry.ModuleHomSheaf.UnitPullback.homSectionSchemeEquiv_comp,
        localPullSection_whole, WP.Geometry.ModuleHomSheaf.UnitPullback.homSectionSchemeEquiv_over]
      simp only [Category.assoc]
    _ = κ.hom.app M ≫ F.map (schemeOverIso Y M T U e).hom ≫
        (κ.inv.app T ≫ (Scheme.Modules.restrictFunctor V.ι).map t.hom ≫
          (Scheme.Modules.restrictUnitIso V.ι).hom) := by
      rw [homSectionSchemeEquiv_iso_hom, localPullSchemeMap]
      simp only [κ, F, Category.assoc]
    _ = κ.hom.app M ≫ F.map (schemeOverIso Y M T U e).hom ≫
        (F.map (Scheme.Modules.restrictUnitIso U.ι).hom ≫
          (WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso
            (ThreeChartLineSheaf.openChartMap f U)).hom) := by
      exact congrArg (fun z => κ.hom.app M ≫ F.map (schemeOverIso Y M T U e).hom ≫ z)
        (restrictionPullback_unit f U)
    _ = _ := by
      rw [← CategoryTheory.Functor.map_comp_assoc]
      rfl

/-- Transport through an actual global isomorphism retains the entire local frame square. -/
theorem transportedFrame_whole (X : Scheme.{u}) (A B : X.Modules) (e : A ≅ B)
    (U : X.Opens) (a : A.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U) :
    e.hom.over U ≫ (FrameTransport.transportUnitFrame X A B e U a).hom = a.hom := by
  change (SheafOfModules.overFunctor X.ringCatSheaf U).map e.hom ≫
    ((SheafOfModules.overFunctor X.ringCatSheaf U).map e.inv ≫ a.hom) = _
  rw [← CategoryTheory.Functor.map_comp_assoc, e.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

variable (K : Type) [Field K]

/-- The genuine over-site ideal frame on the unchanged actual open subscheme. -/
def idealSchemeFrame (i : Fin 3) :
    (markedIdealSheaf K).restrict (familyChart K i).ι ≅
      SheafOfModules.unit (familyChart K i).toScheme.ringCatSheaf :=
  unitFrameToScheme (ProjectiveMarkedSmoothing.Family K) (originalIdeal K)
    (familyChart K i) (idealOverFrame K i)

/-- Its whole inverse is the ORIGINAL principal-kernel frame, not merely a scalar match. -/
theorem idealSchemeFrame_inv_eq_original (i : Fin 3) :
    (idealSchemeFrame K i).inv = (MarkedKernelBaseChange.familyOpenKernelFrame K i).hom := by
  apply schemeHom_ext_apply
  intro V x
  let r : Γ((familyChart K i).toScheme, V) := x
  change Scheme.Modules.Hom.app (idealSchemeFrame K i).inv V r =
    Scheme.Modules.Hom.app (MarkedKernelBaseChange.familyOpenKernelFrame K i).hom V r
  let r₀ : cartierSections K ((familyChart K i).ι ''ᵁ V) := r
  let q₀ : cartierSections K ((familyChart K i).ι ''ᵁ V) :=
    (familyChart K i).toScheme.presheaf.map (homOfLE le_top).op
      (MarkedKernelBaseChange.familyOpenEquation K i)
  apply markedInclusion_injective K ((familyChart K i).ι ''ᵁ V)
  calc
    _ = r₀ * cartierRes K ((familyChart K i).ι_image_le V) (familyQuadraticSection K i) :=
      (congrArg ((markedIdealInclusion K).app ((familyChart K i).ι ''ᵁ V))
        (unitFrameToScheme_inv_app (ProjectiveMarkedSmoothing.Family K) (originalIdeal K)
          (familyChart K i) (idealOverFrame K i) V r)).trans
          (idealOverFrame_inv_inclusion K i _ _ r)
    _ = r₀ * q₀ :=
      congrArg (fun t : cartierSections K ((familyChart K i).ι ''ᵁ V) => r₀ * t)
        (openSection_restrict (ProjectiveMarkedSmoothing.Family K) (familyChart K i) V
          (familyQuadraticSection K i)).symm
    _ = _ := (MarkedKernelBaseChange.familyOpenKernelFrame_inclusion K i V r).symm.trans
      (MarkedKernelBaseChange.familyOpenInclusion_app K i V _)

/-- Both entire ideal isomorphisms have the identical original source/target and arrows. -/
theorem idealSchemeFrame_eq_original (i : Fin 3) :
    idealSchemeFrame K i = (MarkedKernelBaseChange.familyOpenKernelFrame K i).symm := by
  apply Iso.ext_inv
  exact idealSchemeFrame_inv_eq_original K i

variable (L : Type) [Field L] (ρ : Polynomial K →+* L)
    (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)

/-- The actual field ideal gets its frame from the canonical old marked-kernel map. -/
def fieldIdealOverFrame (i : Fin 3) :
    (MarkedKernelBaseChange.fieldModuleKernel K L ρ).over
      (MarkedKernelBaseChange.fieldOpen K L ρ hc i) ≅
      (SheafOfModules.unit (MarkedKernelBaseChange.Fibre K L ρ).ringCatSheaf).over
        (MarkedKernelBaseChange.fieldOpen K L ρ hc i) :=
  FrameTransport.transportUnitFrame (MarkedKernelBaseChange.Fibre K L ρ)
    ((Scheme.Modules.pullback (MarkedKernelBaseChange.actualFieldMap K L ρ hc)).obj
      (originalIdeal K)) (MarkedKernelBaseChange.fieldModuleKernel K L ρ)
    (MarkedKernelBaseChange.actualMarkedKernelGlobalIso K L ρ hc)
    (MarkedKernelBaseChange.fieldOpen K L ρ hc i)
    (pulledFrame (ProjectiveMarkedSmoothing.Family K) (originalIdeal K)
      (idealOverFrame K i) (MarkedKernelBaseChange.actualFieldMap K L ρ hc))

/-- Whole actual field ideal frames on the unchanged field open subscheme. -/
def fieldIdealSchemeFrame (i : Fin 3) :
    (MarkedKernelBaseChange.fieldModuleKernel K L ρ).restrict
      (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι ≅
      SheafOfModules.unit (MarkedKernelBaseChange.fieldOpen K L ρ hc i).toScheme.ringCatSheaf :=
  unitFrameToScheme (MarkedKernelBaseChange.Fibre K L ρ)
    (MarkedKernelBaseChange.fieldModuleKernel K L ρ)
    (MarkedKernelBaseChange.fieldOpen K L ρ hc i) (fieldIdealOverFrame K L ρ hc i)

/-- The field ideal frame is exactly the OLD independently constructed principal frame. -/
theorem fieldIdealSchemeFrame_eq_original (i : Fin 3) :
    fieldIdealSchemeFrame K L ρ hc i =
      (MarkedKernelBaseChange.fieldOpenKernelFrame K L ρ hc i).symm := by
  let Y := ProjectiveMarkedSmoothing.Family K
  let X := MarkedKernelBaseChange.Fibre K L ρ
  let I : Y.Modules := originalIdeal K
  let J : X.Modules := MarkedKernelBaseChange.fieldModuleKernel K L ρ
  let f := MarkedKernelBaseChange.actualFieldMap K L ρ hc
  let U := familyChart K i
  let V := MarkedKernelBaseChange.fieldOpen K L ρ hc i
  let A : X.Modules := (Scheme.Modules.pullback f).obj I
  let χ : A ≅ J := MarkedKernelBaseChange.actualMarkedKernelGlobalIso K L ρ hc
  let R := Scheme.Modules.restrictFunctor V.ι
  let F := Scheme.Modules.pullback (ThreeChartLineSheaf.openChartMap f U)
  let κ := ThreeChartLineSheaf.restrictPullbackIso f U
  let a := pulledFrame Y I (idealOverFrame K i) f
  have hχ : R.map χ.hom ≫ (fieldIdealSchemeFrame K L ρ hc i).hom =
      (unitFrameToScheme X A V a).hom :=
    unitFrameToScheme_naturality X A J V χ.hom a (fieldIdealOverFrame K L ρ hc i)
      (transportedFrame_whole X A J χ V a)
  have hp := pulledFrame_scheme_hom f I U (idealOverFrame K i)
  have hC : κ.inv.app I ≫ R.map χ.hom =
      (MarkedKernelBaseChange.markedKernelChartIso K L ρ hc i).hom :=
    MarkedKernelBaseChange.canonicalBeta_restrict K L ρ hc i
  apply Iso.ext
  apply (cancel_epi (κ.inv.app I ≫ R.map χ.hom)).mp
  calc
    _ = κ.inv.app I ≫ (R.map χ.hom ≫ (fieldIdealSchemeFrame K L ρ hc i).hom) :=
      Category.assoc _ _ _
    _ = κ.inv.app I ≫ (unitFrameToScheme X A V a).hom :=
      congrArg (fun t => κ.inv.app I ≫ t) hχ
    _ = F.map (idealSchemeFrame K i).hom ≫
        (WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso
          (ThreeChartLineSheaf.openChartMap f U)).hom := by
      rw [hp]
      change (κ.app I).inv ≫ ((κ.app I).hom ≫ F.map (idealSchemeFrame K i).hom ≫
        (WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso
          (ThreeChartLineSheaf.openChartMap f U)).hom) = _
      exact (κ.app I).inv_hom_id_assoc _
    _ = F.map (MarkedKernelBaseChange.familyOpenKernelFrame K i).inv ≫
        (WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso
          (ThreeChartLineSheaf.openChartMap f U)).hom := by
      rw [idealSchemeFrame_eq_original]
      rfl
    _ = (MarkedKernelBaseChange.markedKernelChartIso K L ρ hc i).hom ≫
        (MarkedKernelBaseChange.fieldOpenKernelFrame K L ρ hc i).inv := by
      simp only [MarkedKernelBaseChange.markedKernelChartIso, Iso.trans_hom,
        Iso.symm_hom, CategoryTheory.Functor.mapIso_hom, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
      rfl
    _ = _ := congrArg (fun t => t ≫
      (MarkedKernelBaseChange.fieldOpenKernelFrame K L ρ hc i).inv) hC.symm

end WP.Geometry.OriginalMarkedNativeWhole
