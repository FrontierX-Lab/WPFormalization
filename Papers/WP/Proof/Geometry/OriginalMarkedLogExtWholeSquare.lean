import Papers.WP.Proof.Geometry.OriginalMarkedIdealFrameCoherence

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt
open WP.Geometry.OriginalExtAmbientTwist WP.Geometry.OriginalMarkedLogExt
open WP.Geometry.OriginalMarkedNativeWhole
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.LineFrame WP.Geometry.ModuleHomSheaf.Gluing
namespace WP.Geometry.OriginalMarkedNativeWhole.HomFrameTransport
universe u

/-- Precomposition by an actual global inverse iso cancels its produced source-frame transport. -/
theorem mapHom_overFrame (X : Scheme.{u}) (A J B : X.Modules) (e : A ≅ J)
    (U : X.Opens) (a : A.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U) :
    (mapHom X A B e.inv (𝟙 B)).over U ≫
      (overHomFrameIso X J B (FrameTransport.transportUnitFrame X A J e U a)).hom =
      (overHomFrameIso X A B a).hom := by
  ext V φ
  let ψ : HomSection X A B V.unop.left := φ
  let h := V.unop.hom.le
  let b := FrameTransport.transportUnitFrame X A J e U a
  have he : (restrictedFrame X J b h).inv ≫ e.inv.over V.unop.left =
      (restrictedFrame X A a h).inv := by
    calc
      _ = ((restrictedFrame X A a h).inv ≫ e.hom.over V.unop.left) ≫
          e.inv.over V.unop.left :=
        congrArg (fun t => t ≫ e.inv.over V.unop.left)
          (FrameTransport.transport_restrict_inv X A J e a h)
      _ = (restrictedFrame X A a h).inv ≫
          ((SheafOfModules.overFunctor X.ringCatSheaf V.unop.left).map e.hom ≫
            (SheafOfModules.overFunctor X.ringCatSheaf V.unop.left).map e.inv) :=
        Category.assoc _ _ _
      _ = _ := by
        rw [← CategoryTheory.Functor.map_comp, e.hom_inv_id,
          CategoryTheory.Functor.map_id, Category.comp_id]
  change frameCoefficientEquiv X J B b h (e.inv.over V.unop.left ≫ ψ ≫
      (SheafOfModules.overFunctor X.ringCatSheaf V.unop.left).map (𝟙 B)) =
    frameCoefficientEquiv X A B a h ψ
  rw [frameCoefficientEquiv_apply, frameCoefficientEquiv_apply]
  apply congrArg (unitSectionEquiv X B V.unop.left)
  change (restrictedFrame X J b h).inv ≫
      (e.inv.over V.unop.left ≫ ψ ≫
        (SheafOfModules.overFunctor X.ringCatSheaf V.unop.left).map (𝟙 B)) =
    (restrictedFrame X A a h).inv ≫ ψ
  calc
    _ = ((restrictedFrame X J b h).inv ≫ e.inv.over V.unop.left) ≫
        ψ ≫ (SheafOfModules.overFunctor X.ringCatSheaf V.unop.left).map (𝟙 B) := by
      simp only [Category.assoc]
    _ = (restrictedFrame X A a h).inv ≫ ψ ≫
        (SheafOfModules.overFunctor X.ringCatSheaf V.unop.left).map (𝟙 B) :=
      congrArg (fun t => t ≫ ψ ≫
        (SheafOfModules.overFunctor X.ringCatSheaf V.unop.left).map (𝟙 B)) he
    _ = _ := by
      rw [CategoryTheory.Functor.map_id]
      exact congrArg (fun t => (restrictedFrame X A a h).inv ≫ t) (Category.comp_id ψ)

/-- The same cancellation holds for ENTIRE module maps on the actual open subscheme. -/
theorem mapHom_schemeFrame (X : Scheme.{u}) (A J B : X.Modules) (e : A ≅ J)
    (U : X.Opens) (a : A.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U) :
    (Scheme.Modules.restrictFunctor U.ι).map (mapHom X A B e.inv (𝟙 B)) ≫
      (schemeHomFrameIso X J B (FrameTransport.transportUnitFrame X A J e U a)).hom =
    (schemeHomFrameIso X A B a).hom := by
  have h := congrArg (homSectionSchemeEquiv X (homSheaf X A B) B U)
    (mapHom_overFrame X A J B e U a)
  rw [WP.Geometry.ModuleHomSheaf.UnitPullback.homSectionSchemeEquiv_comp,
    WP.Geometry.ModuleHomSheaf.UnitPullback.homSectionSchemeEquiv_over,
    homSectionSchemeEquiv_iso_hom, homSectionSchemeEquiv_iso_hom] at h
  exact h

/-- The original canonical comparison and an actual source iso have a whole kappa square. -/
theorem comparisonTransport_whole {X Y : Scheme.{u}} (f : X ⟶ Y) (M N : Y.Modules)
    (U : Y.Opens) (a : M.over U ≅ (SheafOfModules.unit Y.ringCatSheaf).over U)
    (J : X.Modules) (χ : (Scheme.Modules.pullback f).obj M ≅ J) :
    (ThreeChartLineSheaf.restrictPullbackIso f U).inv.app (homSheaf Y M N) ≫
      (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map
        (comparison f M N ≫ mapHom X ((Scheme.Modules.pullback f).obj M)
          ((Scheme.Modules.pullback f).obj N) χ.inv (𝟙 _)) ≫
      (schemeHomFrameIso X J ((Scheme.Modules.pullback f).obj N)
        (FrameTransport.transportUnitFrame X ((Scheme.Modules.pullback f).obj M) J χ
          (f ⁻¹ᵁ U) (pulledFrame Y M a f))).hom =
    (Scheme.Modules.pullback (ThreeChartLineSheaf.openChartMap f U)).map
      (schemeHomFrameIso Y M N a).hom ≫
        (ThreeChartLineSheaf.restrictPullbackIso f U).inv.app N := by
  let R := Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι
  let κ := ThreeChartLineSheaf.restrictPullbackIso f U
  let b := pulledFrame Y M a f
  let t := schemeHomFrameIso X J ((Scheme.Modules.pullback f).obj N)
    (FrameTransport.transportUnitFrame X ((Scheme.Modules.pullback f).obj M) J χ (f ⁻¹ᵁ U) b)
  have hm := mapHom_schemeFrame X ((Scheme.Modules.pullback f).obj M) J
    ((Scheme.Modules.pullback f).obj N) χ (f ⁻¹ᵁ U) b
  calc
    _ = κ.inv.app (homSheaf Y M N) ≫ R.map (comparison f M N) ≫
        (R.map (mapHom X ((Scheme.Modules.pullback f).obj M)
          ((Scheme.Modules.pullback f).obj N) χ.inv (𝟙 _)) ≫ t.hom) := by
      rw [CategoryTheory.Functor.map_comp]
      simp only [κ, R, t, b, Category.assoc]
    _ = κ.inv.app (homSheaf Y M N) ≫ R.map (comparison f M N) ≫
        (schemeHomFrameIso X ((Scheme.Modules.pullback f).obj M)
          ((Scheme.Modules.pullback f).obj N) b).hom :=
      congrArg (fun z => κ.inv.app (homSheaf Y M N) ≫ R.map (comparison f M N) ≫ z) hm
    _ = _ := comparison_frame_square Y M N a f

end WP.Geometry.OriginalMarkedNativeWhole.HomFrameTransport

namespace WP.Geometry.OriginalMarkedNativeWhole
variable (K L : Type) [Field K] [Field L] (ρ : Polynomial K →+* L)
    (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)

/-- The family Hom frame, on the literal original open, before the W coefficient frame. -/
def familyHomSchemeFrame (i : Fin 3) :
    (logExt K).restrict (familyChart K i).ι ≅
      (extMatchingKernel K).restrict (familyChart K i).ι :=
  schemeHomFrameIso (ProjectiveMarkedSmoothing.Family K) (originalIdeal K)
    (extMatchingKernel K) (idealOverFrame K i)

/-- The field Hom frame uses the actual field evaluation kernel and original actual fibre Ext. -/
def fieldHomSchemeFrame (i : Fin 3) :
    (pulledFieldLogExt K L ρ hc).restrict (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι ≅
      (actualFibreExtLine K L ρ hc).restrict (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι :=
  schemeHomFrameIso (MarkedKernelBaseChange.Fibre K L ρ)
    (MarkedKernelBaseChange.fieldModuleKernel K L ρ) (actualFibreExtLine K L ρ hc)
    (fieldIdealOverFrame K L ρ hc i)

/-- The canonical Hom map and canonical original ideal map have the ENTIRE kappa/frame square. -/
theorem fieldLogComparison_wholeSquare (i : Fin 3) :
    (ThreeChartLineSheaf.restrictPullbackIso (MarkedKernelBaseChange.actualFieldMap K L ρ hc)
      (familyChart K i)).inv.app (logExt K) ≫
    (Scheme.Modules.restrictFunctor (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι).map
      (fieldLogComparisonIso K L ρ hc).hom ≫ (fieldHomSchemeFrame K L ρ hc i).hom =
    (Scheme.Modules.pullback (MarkedKernelBaseChange.markedOpenMap K L ρ hc i)).map
      (familyHomSchemeFrame K i).hom ≫
    (ThreeChartLineSheaf.restrictPullbackIso (MarkedKernelBaseChange.actualFieldMap K L ρ hc)
      (familyChart K i)).inv.app (extMatchingKernel K) := by
  let f := MarkedKernelBaseChange.actualFieldMap K L ρ hc
  let U := familyChart K i
  let R := Scheme.Modules.restrictFunctor (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι
  let κ := ThreeChartLineSheaf.restrictPullbackIso f U
  exact (congrArg (fun t => κ.inv.app (logExt K) ≫ R.map t ≫
    (fieldHomSchemeFrame K L ρ hc i).hom) (fieldLogComparisonIso_hom K L ρ hc)).trans
      (HomFrameTransport.comparisonTransport_whole f (originalIdeal K) (extMatchingKernel K)
        U (idealOverFrame K i) (MarkedKernelBaseChange.fieldModuleKernel K L ρ)
        (MarkedKernelBaseChange.actualMarkedKernelGlobalIso K L ρ hc))

end WP.Geometry.OriginalMarkedNativeWhole
