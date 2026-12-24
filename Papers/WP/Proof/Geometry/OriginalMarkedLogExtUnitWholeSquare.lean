import Papers.WP.Proof.Geometry.OriginalMarkedLogExtWholeSquare

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt
open WP.Geometry.OriginalExtAmbientTwist WP.Geometry.OriginalMarkedLogExt
open WP.Geometry.OriginalMarkedNativeWhole
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.LineFrame WP.Geometry.ModuleHomSheaf.Gluing
namespace WP.Geometry.OriginalMarkedNativeNormalization
universe u

/-- The actual two coefficient frames give their entire open-scheme composite. -/
theorem compositeHomFrame_scheme_hom (X : Scheme.{u}) (A B : X.Modules) (U : X.Opens)
    (a : A.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U)
    (b : B.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U) :
    (unitFrameToScheme X (homSheaf X A B) U (overHomFrameIso X A B a ≪≫ b)).hom =
      (schemeHomFrameIso X A B a).hom ≫ (unitFrameToScheme X B U b).hom := by
  change homSectionSchemeEquiv X (homSheaf X A B) (SheafOfModules.unit X.ringCatSheaf) U
      ((overHomFrameIso X A B a).hom ≫ b.hom) ≫ (Scheme.Modules.restrictUnitIso U.ι).hom = _
  rw [WP.Geometry.ModuleHomSheaf.UnitPullback.homSectionSchemeEquiv_comp,
    homSectionSchemeEquiv_iso_hom, homSectionSchemeEquiv_iso_hom]
  exact Category.assoc _ _ _

variable (K : Type) [Field K]

/-- The actual log Hom unit frame on the original family open. -/
def familyLogSchemeFrame (i : Fin 3) :
    (logExt K).restrict (familyChart K i).ι ≅
      SheafOfModules.unit (familyChart K i).toScheme.ringCatSheaf :=
  unitFrameToScheme (ProjectiveMarkedSmoothing.Family K) (logExt K) (familyChart K i)
    (logOverFrame K i)

/-- This is the whole true Hom frame followed by the ORIGINAL normalized native W frame. -/
theorem familyLogSchemeFrame_hom (i : Fin 3) :
    (familyLogSchemeFrame K i).hom =
      (familyHomSchemeFrame K i).hom ≫ (nativeKernelRestrictionFrame K i).hom := by
  exact (compositeHomFrame_scheme_hom (ProjectiveMarkedSmoothing.Family K) (originalIdeal K)
    (extMatchingKernel K) (familyChart K i) (idealOverFrame K i)
    (nativeKernelOverFrame K i)).trans
      (congrArg (fun t => (familyHomSchemeFrame K i).hom ≫ t)
        (congrArg Iso.hom (nativeUnitFrameToScheme_eq K i)))

variable (L : Type) [Field L] (ρ : Polynomial K →+* L)
    (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)

/-- The actual fibre W has the genuine pullback of the original normalized W frame. -/
def fieldNativeUnitSchemeFrame (i : Fin 3) :
    (actualFibreExtLine K L ρ hc).restrict (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι ≅
      SheafOfModules.unit (MarkedKernelBaseChange.fieldOpen K L ρ hc i).toScheme.ringCatSheaf :=
  unitFrameToScheme (MarkedKernelBaseChange.Fibre K L ρ) (actualFibreExtLine K L ρ hc)
    (MarkedKernelBaseChange.fieldOpen K L ρ hc i)
    (pulledFrame (ProjectiveMarkedSmoothing.Family K) (extMatchingKernel K)
      (nativeKernelOverFrame K i) (MarkedKernelBaseChange.actualFieldMap K L ρ hc))

/-- Independent field log coefficient frame, using actual field ideal and actual pulled W.
It is NOT defined by the canonical Hom comparison or the positive-log map. -/
def fieldLogSchemeFrame (i : Fin 3) :
    (pulledFieldLogExt K L ρ hc).restrict (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι ≅
      SheafOfModules.unit (MarkedKernelBaseChange.fieldOpen K L ρ hc i).toScheme.ringCatSheaf :=
  fieldHomSchemeFrame K L ρ hc i ≪≫ fieldNativeUnitSchemeFrame K L ρ hc i

/-- Pullback of the ORIGINAL W frame is the whole canonical kappa/unit composite. -/
theorem fieldNativeUnitSchemeFrame_hom (i : Fin 3) :
    (fieldNativeUnitSchemeFrame K L ρ hc i).hom =
      (ThreeChartLineSheaf.restrictPullbackIso (MarkedKernelBaseChange.actualFieldMap K L ρ hc)
        (familyChart K i)).hom.app (extMatchingKernel K) ≫
      (Scheme.Modules.pullback (MarkedKernelBaseChange.markedOpenMap K L ρ hc i)).map
        (nativeKernelRestrictionFrame K i).hom ≫
      (WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso
        (MarkedKernelBaseChange.markedOpenMap K L ρ hc i)).hom := by
  exact (pulledFrame_scheme_hom (MarkedKernelBaseChange.actualFieldMap K L ρ hc)
    (extMatchingKernel K) (familyChart K i) (nativeKernelOverFrame K i)).trans
      (congrArg (fun t =>
        (ThreeChartLineSheaf.restrictPullbackIso (MarkedKernelBaseChange.actualFieldMap K L ρ hc)
          (familyChart K i)).hom.app (extMatchingKernel K) ≫
        (Scheme.Modules.pullback (MarkedKernelBaseChange.markedOpenMap K L ρ hc i)).map t ≫
        (WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso
          (MarkedKernelBaseChange.markedOpenMap K L ρ hc i)).hom)
        (congrArg Iso.hom (nativeUnitFrameToScheme_eq K i)))

/-- The SAME original canonical Hom/ideal map has the whole actual normalized unit square. -/
theorem fieldLogComparison_unitWhole (i : Fin 3) :
    (ThreeChartLineSheaf.restrictPullbackIso (MarkedKernelBaseChange.actualFieldMap K L ρ hc)
      (familyChart K i)).inv.app (logExt K) ≫
    (Scheme.Modules.restrictFunctor (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι).map
      (fieldLogComparisonIso K L ρ hc).hom ≫ (fieldLogSchemeFrame K L ρ hc i).hom =
    (Scheme.Modules.pullback (MarkedKernelBaseChange.markedOpenMap K L ρ hc i)).map
      (familyLogSchemeFrame K i).hom ≫
    (WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso
      (MarkedKernelBaseChange.markedOpenMap K L ρ hc i)).hom := by
  let f := MarkedKernelBaseChange.actualFieldMap K L ρ hc
  let U := familyChart K i
  let W : (ProjectiveMarkedSmoothing.Family K).Modules := extMatchingKernel K
  let R := Scheme.Modules.restrictFunctor (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι
  let F := Scheme.Modules.pullback (MarkedKernelBaseChange.markedOpenMap K L ρ hc i)
  let κ := ThreeChartLineSheaf.restrictPullbackIso f U
  let γ := WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso
    (MarkedKernelBaseChange.markedOpenMap K L ρ hc i)
  let a := familyHomSchemeFrame K i
  let w := nativeKernelRestrictionFrame K i
  let b := fieldHomSchemeFrame K L ρ hc i
  let v := fieldNativeUnitSchemeFrame K L ρ hc i
  have hC : κ.inv.app W ≫ v.hom = F.map w.hom ≫ γ.hom := by
    calc
      _ = κ.inv.app W ≫ (κ.hom.app W ≫ F.map w.hom ≫ γ.hom) :=
        congrArg (fun t => κ.inv.app W ≫ t) (fieldNativeUnitSchemeFrame_hom K L ρ hc i)
      _ = _ := (κ.app W).inv_hom_id_assoc _
  change κ.inv.app (logExt K) ≫ R.map (fieldLogComparisonIso K L ρ hc).hom ≫
    (b.hom ≫ v.hom) = _
  calc
    _ = (κ.inv.app (logExt K) ≫ R.map (fieldLogComparisonIso K L ρ hc).hom ≫ b.hom) ≫
        v.hom := by simp only [Category.assoc]
    _ = (F.map a.hom ≫ κ.inv.app W) ≫ v.hom :=
      congrArg (fun t => t ≫ v.hom) (fieldLogComparison_wholeSquare K L ρ hc i)
    _ = F.map a.hom ≫ (κ.inv.app W ≫ v.hom) := Category.assoc _ _ _
    _ = F.map a.hom ≫ (F.map w.hom ≫ γ.hom) :=
      congrArg (fun t => F.map a.hom ≫ t) hC
    _ = F.map (a.hom ≫ w.hom) ≫ γ.hom := by
      rw [CategoryTheory.Functor.map_comp]
      exact (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun t => F.map t ≫ γ.hom) (familyLogSchemeFrame_hom K i).symm

/-- The independently normalized actual positive frame on the unchanged family open. -/
def familyPositiveSchemeFrame (i : Fin 3) :
    (positiveLine K).restrict (familyChart K i).ι ≅
      SheafOfModules.unit (familyChart K i).toScheme.ringCatSheaf :=
  unitFrameToScheme (ProjectiveMarkedSmoothing.Family K) (positiveLine K) (familyChart K i)
    (positiveOriginalOverFrame K i)

/-- The global positive-to-log Hom identification retains its entire original scheme frame. -/
theorem familyPositiveLog_whole (i : Fin 3) :
    (Scheme.Modules.restrictFunctor (familyChart K i).ι).map (positiveLogIso K).hom ≫
      (familyLogSchemeFrame K i).hom = (familyPositiveSchemeFrame K i).hom :=
  unitFrameToScheme_naturality (ProjectiveMarkedSmoothing.Family K) (positiveLine K)
    (logExt K) (familyChart K i) (positiveLogIso K).hom (positiveOriginalOverFrame K i)
    (logOverFrame K i) (positiveLogIso_over_frame K i)

/-- The pulled positive-to-actual-log map has the original WHOLE kappa/unit normalization. -/
theorem fieldPositiveLog_unitWhole (i : Fin 3) :
    (ThreeChartLineSheaf.restrictPullbackIso (MarkedKernelBaseChange.actualFieldMap K L ρ hc)
      (familyChart K i)).inv.app (positiveLine K) ≫
    (Scheme.Modules.restrictFunctor (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι).map
      (fieldPositiveLogIso K L ρ hc).hom ≫ (fieldLogSchemeFrame K L ρ hc i).hom =
    (Scheme.Modules.pullback (MarkedKernelBaseChange.markedOpenMap K L ρ hc i)).map
      (familyPositiveSchemeFrame K i).hom ≫
    (WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso
      (MarkedKernelBaseChange.markedOpenMap K L ρ hc i)).hom := by
  let f := MarkedKernelBaseChange.actualFieldMap K L ρ hc
  let U := familyChart K i
  let R := Scheme.Modules.restrictFunctor (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι
  let S := Scheme.Modules.restrictFunctor U.ι
  let F := Scheme.Modules.pullback (MarkedKernelBaseChange.markedOpenMap K L ρ hc i)
  let κ := ThreeChartLineSheaf.restrictPullbackIso f U
  let γ := WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso
    (MarkedKernelBaseChange.markedOpenMap K L ρ hc i)
  let φ := (positiveLogIso K).hom
  let Φ := (fieldLogComparisonIso K L ρ hc).hom
  let b := fieldLogSchemeFrame K L ρ hc i
  have hκ : κ.inv.app (positiveLine K) ≫ R.map ((Scheme.Modules.pullback f).map φ) =
      F.map (S.map φ) ≫ κ.inv.app (logExt K) := (κ.inv.naturality φ).symm
  have hpos : (fieldPositiveLogIso K L ρ hc).hom =
      (Scheme.Modules.pullback f).map φ ≫ Φ := rfl
  calc
    _ = κ.inv.app (positiveLine K) ≫ R.map ((Scheme.Modules.pullback f).map φ ≫ Φ) ≫
        b.hom := congrArg (fun t => κ.inv.app (positiveLine K) ≫ R.map t ≫ b.hom) hpos
    _ = (κ.inv.app (positiveLine K) ≫ R.map ((Scheme.Modules.pullback f).map φ)) ≫
        R.map Φ ≫ b.hom := by
      rw [CategoryTheory.Functor.map_comp]
      simp only [Category.assoc]
    _ = (F.map (S.map φ) ≫ κ.inv.app (logExt K)) ≫ R.map Φ ≫ b.hom :=
      congrArg (fun t => t ≫ R.map Φ ≫ b.hom) hκ
    _ = F.map (S.map φ) ≫ (κ.inv.app (logExt K) ≫ R.map Φ ≫ b.hom) := by
      simp only [Category.assoc]
    _ = F.map (S.map φ) ≫ (F.map (familyLogSchemeFrame K i).hom ≫ γ.hom) :=
      congrArg (fun t => F.map (S.map φ) ≫ t) (fieldLogComparison_unitWhole K L ρ hc i)
    _ = F.map (S.map φ ≫ (familyLogSchemeFrame K i).hom) ≫ γ.hom := by
      rw [CategoryTheory.Functor.map_comp]
      exact (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun t => F.map t ≫ γ.hom) (familyPositiveLog_whole K i)

end WP.Geometry.OriginalMarkedNativeNormalization
