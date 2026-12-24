import Papers.WP.Proof.Geometry.Node.CanonicalMarkedKernelBaseChange
import Papers.WP.Proof.Geometry.Node.ThreeChartLineSheafPullbackIsomorphism

/-! Actual unit frames on the literal three open squares of the canonical marked-kernel map. -/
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

abbrev fieldOpen (i : Fin 3) : (Fibre K L ρ).Opens :=
  actualFieldMap K L ρ hc ⁻¹ᵁ familyChart K i

theorem fieldOpens_cover : (⨆ i : Fin 3, fieldOpen K L ρ hc i) = ⊤ :=
  Scheme.Hom.iSup_preimage_eq_top _ (familyCharts_cover K)

def fieldAffineOpen (i : Fin 3) : (Fibre K L ρ).affineOpens :=
  ⟨fieldOpen K L ρ hc i, by
    change IsAffineOpen (actualFieldMap K L ρ hc ⁻¹ᵁ familyChart K i)
    rw [← fieldNativeChart_range K L ρ hc i]
    exact isAffineOpen_opensRange (GeneralFieldFibre.chartMap K L ρ i)⟩

def fieldOpenQuadratic (i : Fin 3) : Γ(Fibre K L ρ, fieldOpen K L ρ hc i) :=
  (actualFieldMap K L ρ hc).app (familyChart K i) (familyQuadraticSection K i)

def fieldNativeSectionsIso (i : Fin 3) :
    Γ(Fibre K L ρ, fieldOpen K L ρ hc i) ≅
      Γ(GeneralFieldFibre.chartModel K L ρ i, ⊤) :=
  (Fibre K L ρ).presheaf.mapIso
    (eqToIso ((GeneralFieldFibre.chartMap K L ρ i).image_top_eq_opensRange.trans
      (fieldNativeChart_range K L ρ hc i))).op ≪≫
        (GeneralFieldFibre.chartMap K L ρ i).appIso ⊤

theorem fieldNativeSectionsIso_hom (i : Fin 3) :
    (fieldNativeSectionsIso K L ρ hc i).hom =
      (GeneralFieldFibre.chartMap K L ρ i).appLE (fieldOpen K L ρ hc i) ⊤
        (fieldNativeChart_full K L ρ hc i) := by
  rw [fieldNativeSectionsIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    Iso.op_hom, eqToIso.hom, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]

theorem fieldNativeSectionsIso_equation (i : Fin 3) :
    (fieldNativeSectionsIso K L ρ hc i).hom (fieldOpenQuadratic K L ρ hc i) =
      fieldNativeEquation K L ρ i := by
  rw [fieldNativeSectionsIso_hom]
  exact fieldNativeQuadratic_pull K L ρ hc i

theorem fieldIdeal_transport_comap (U V : (Fibre K L ρ).affineOpens) (e : U.1 = V.1) :
    ((fieldMarkedIdealData K L ρ).ideal V).comap
      ((Fibre K L ρ).presheaf.map (eqToHom e.symm).op).hom =
        (fieldMarkedIdealData K L ρ).ideal U := by
  have h : U = V := Subtype.ext e
  subst V
  change ((fieldMarkedIdealData K L ρ).ideal U).comap
    ((Fibre K L ρ).presheaf.map (𝟙 (op U.1))).hom = _
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem fieldNativeIdeal_comap (i : Fin 3) :
    ((fieldMarkedIdealData K L ρ).ideal (fieldAffineOpen K L ρ hc i)).comap
      (fieldNativeSectionsIso K L ρ hc i).inv.hom =
        ((fieldMarkedIdealData K L ρ).comap (GeneralFieldFibre.chartMap K L ρ i)).ideal
          ⟨⊤, isAffineOpen_top _⟩ := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, fieldNativeSectionsIso,
    Iso.trans_inv, CategoryTheory.Functor.mapIso_inv, Iso.op_inv, eqToIso.inv]
  change ((fieldMarkedIdealData K L ρ).ideal (fieldAffineOpen K L ρ hc i)).comap
    (((Fibre K L ρ).presheaf.map (eqToHom
      (((GeneralFieldFibre.chartMap K L ρ i).image_top_eq_opensRange.trans
        (fieldNativeChart_range K L ρ hc i)).symm)).op).hom.comp
          ((GeneralFieldFibre.chartMap K L ρ i).appIso ⊤).inv.hom) = _
  rw [← Ideal.comap_comap]
  exact congrArg (fun J => J.comap ((GeneralFieldFibre.chartMap K L ρ i).appIso ⊤).inv.hom)
    (fieldIdeal_transport_comap K L ρ
      ⟨GeneralFieldFibre.chartMap K L ρ i ''ᵁ ⊤,
        (isAffineOpen_top _).image_of_isOpenImmersion (GeneralFieldFibre.chartMap K L ρ i)⟩
      (fieldAffineOpen K L ρ hc i)
      ((GeneralFieldFibre.chartMap K L ρ i).image_top_eq_opensRange.trans
        (fieldNativeChart_range K L ρ hc i)))

theorem fieldOpenQuadratic_regular (i : Fin 3) : IsRegular (fieldOpenQuadratic K L ρ hc i) := by
  apply regular_of_injective (fieldNativeSectionsIso K L ρ hc i).hom.hom
    (ConcreteCategory.bijective_of_isIso _).1
  rw [fieldNativeSectionsIso_equation]
  exact fieldNativeEquation_regular K L ρ i

theorem fieldOpenQuadratic_principal (i : Fin 3) :
    (fieldMarkedIdealData K L ρ).ideal (fieldAffineOpen K L ρ hc i) =
      Ideal.span {fieldOpenQuadratic K L ρ hc i} := by
  apply Ideal.comap_injective_of_surjective (fieldNativeSectionsIso K L ρ hc i).inv.hom
    (ConcreteCategory.bijective_of_isIso _).2
  rw [fieldNativeIdeal_comap, fieldNativeEquation_principal K L ρ hc i]
  have h := span_comap_equiv
    (fieldNativeSectionsIso K L ρ hc i).symm.commRingCatIsoToRingEquiv
      (fieldOpenQuadratic K L ρ hc i)
  change (Ideal.span {fieldOpenQuadratic K L ρ hc i}).comap
      (fieldNativeSectionsIso K L ρ hc i).inv.hom =
    Ideal.span {(fieldNativeSectionsIso K L ρ hc i).hom (fieldOpenQuadratic K L ρ hc i)} at h
  rw [fieldNativeSectionsIso_equation] at h
  exact h.symm

theorem ideal_transport_comap {X : Scheme.{u}} (J : X.IdealSheafData)
    (U V : X.affineOpens) (e : U.1 = V.1) :
    (J.ideal V).comap (X.presheaf.map (eqToHom e.symm).op).hom = J.ideal U := by
  have h : U = V := Subtype.ext e
  subst V
  change (J.ideal U).comap (X.presheaf.map (𝟙 (op U.1))).hom = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The scheme restriction uses the actual original ideal and the canonical section-ring iso. -/
theorem openIdeal_top {X : Scheme.{u}} (J : X.IdealSheafData) (U : X.affineOpens) :
    (J.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top U⟩ =
      (J.ideal U).comap U.1.topIso.hom.hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.Opens.ι_appIso,
    Iso.refl_inv]
  change (J.ideal ⟨U.1.ι ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion U.1.ι⟩).comap
    (RingHom.id _) = _
  rw [Ideal.comap_id]
  exact (ideal_transport_comap J
    ⟨U.1.ι ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion U.1.ι⟩ U
      U.1.ι_image_top).symm

theorem openEquation_regular {X : Scheme.{u}} (U : X.affineOpens) (q : Γ(X, U.1))
    (hq : IsRegular q) : IsRegular (U.1.topIso.inv q) := by
  apply regular_of_injective U.1.topIso.hom.hom (ConcreteCategory.bijective_of_isIso _).1
  rw [Iso.inv_hom_id_apply]
  exact hq

theorem openEquation_principal {X : Scheme.{u}} (J : X.IdealSheafData) (U : X.affineOpens)
    (q : Γ(X, U.1)) (hq : J.ideal U = Ideal.span {q}) :
    (J.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top U⟩ = Ideal.span {U.1.topIso.inv q} := by
  rw [openIdeal_top, hq]
  exact span_comap_equiv U.1.topIso.commRingCatIsoToRingEquiv q

def familyOpenEquation (i : Fin 3) : Γ((familyChart K i).toScheme, ⊤) :=
  (familyChart K i).topIso.inv (familyQuadraticSection K i)

def fieldOpenEquation (i : Fin 3) : Γ((fieldOpen K L ρ hc i).toScheme, ⊤) :=
  (fieldOpen K L ρ hc i).topIso.inv (fieldOpenQuadratic K L ρ hc i)

def familyOpenKernelFrame (i : Fin 3) :
    SheafOfModules.unit (familyChart K i).toScheme.ringCatSheaf ≅
      (markedIdealSheaf K).restrict (familyChart K i).ι := by
  let : IsAffine (familyChart K i).toScheme := (familyAffineChart K i).property
  exact principalChartKernelIso K (familyChart K i).ι (familyOpenEquation K i)
    (openEquation_principal (markedIdealData K) (familyAffineChart K i)
      (familyQuadraticSection K i) (familyQuadraticSection_principal K i))
    (openEquation_regular (familyAffineChart K i) (familyQuadraticSection K i)
      (familyQuadraticSection_regular K i))

def fieldOpenKernelFrame (i : Fin 3) :
    SheafOfModules.unit (fieldOpen K L ρ hc i).toScheme.ringCatSheaf ≅
      (fieldModuleKernel K L ρ).restrict (fieldOpen K L ρ hc i).ι := by
  let : IsAffine (fieldOpen K L ρ hc i).toScheme := (fieldAffineOpen K L ρ hc i).property
  exact fieldPrincipalKernelIso K L ρ (fieldOpen K L ρ hc i).ι
    (fieldOpenEquation K L ρ hc i)
    (openEquation_principal (fieldMarkedIdealData K L ρ) (fieldAffineOpen K L ρ hc i)
      (fieldOpenQuadratic K L ρ hc i) (fieldOpenQuadratic_principal K L ρ hc i))
    (openEquation_regular (fieldAffineOpen K L ρ hc i) (fieldOpenQuadratic K L ρ hc i)
      (fieldOpenQuadratic_regular K L ρ hc i))

theorem familyOpenKernelFrame_inclusion (i : Fin 3) (W : (familyChart K i).toScheme.Opens)
    (r : Γ((familyChart K i).toScheme, W)) :
    (chartMarkedInclusion K (familyChart K i).ι).app W
        ((familyOpenKernelFrame K i).hom.val.app (op W) r) =
      r * (familyChart K i).toScheme.presheaf.map (homOfLE le_top).op
        (familyOpenEquation K i) := by
  let : IsAffine (familyChart K i).toScheme := (familyAffineChart K i).property
  exact principalChartKernelMap_inclusion K _ _ _ W r

theorem fieldOpenKernelFrame_inclusion (i : Fin 3)
    (W : (fieldOpen K L ρ hc i).toScheme.Opens)
    (r : Γ((fieldOpen K L ρ hc i).toScheme, W)) :
    (fieldChartInclusion K L ρ (fieldOpen K L ρ hc i).ι).app W
        ((fieldOpenKernelFrame K L ρ hc i).hom.val.app (op W) r) =
      r * (fieldOpen K L ρ hc i).toScheme.presheaf.map (homOfLE le_top).op
        (fieldOpenEquation K L ρ hc i) := by
  let : IsAffine (fieldOpen K L ρ hc i).toScheme := (fieldAffineOpen K L ρ hc i).property
  exact fieldPrincipalKernelMap_inclusion K L ρ _ _ _ W r

theorem openChartMap_section {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (r : Γ(Y, U)) :
    (ThreeChartLineSheaf.openChartMap f U).appTop (U.topIso.inv r) =
      (f ⁻¹ᵁ U).topIso.inv (f.app U r) := by
  have hy : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have hx : (f ⁻¹ᵁ U).ι.appLE (f ⁻¹ᵁ U) ⊤ (f ⁻¹ᵁ U).ι_preimage_self.ge =
      (f ⁻¹ᵁ U).topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have hl := Scheme.Hom.appLE_comp_appLE (ThreeChartLineSheaf.openChartMap f U) U.ι
    U ⊤ ⊤ U.ι_preimage_self.ge le_top
  rw [scheme_appLE_top, hy] at hl
  have hr := Scheme.Hom.appLE_comp_appLE (f ⁻¹ᵁ U).ι f U (f ⁻¹ᵁ U) ⊤
    le_rfl (f ⁻¹ᵁ U).ι_preimage_self.ge
  rw [scheme_appLE_preimage, hx] at hr
  calc
    _ = (ThreeChartLineSheaf.openChartMap f U ≫ U.ι).appLE U ⊤ _ r :=
      ConcreteCategory.congr_hom hl r
    _ = ((f ⁻¹ᵁ U).ι ≫ f).appLE U ⊤ _ r :=
      ConcreteCategory.congr_hom (scheme_appLE_congr _ _
        (ThreeChartLineSheaf.openChartMap_triangle f U) _ _ _ _) r
    _ = _ := (ConcreteCategory.congr_hom hr r).symm

theorem fieldOpenEquation_pull (i : Fin 3) :
    (ThreeChartLineSheaf.openChartMap (actualFieldMap K L ρ hc) (familyChart K i)).appTop
      (familyOpenEquation K i) = fieldOpenEquation K L ρ hc i :=
  openChartMap_section (actualFieldMap K L ρ hc) (familyChart K i) (familyQuadraticSection K i)

abbrev actualRestrictedCoefficient (i : Fin 3) :=
  ThreeChartLineSheaf.restrictedCoefficient (actualFieldMap K L ρ hc) (familyChart K i)
    (markedIdealSheaf K) (fieldModuleKernel K L ρ) (canonicalTheta K L ρ hc)

theorem familyOpenInclusion_app (i : Fin 3) (W : (familyChart K i).toScheme.Opens)
    (s : Γ((markedIdealSheaf K).restrict (familyChart K i).ι, W)) :
    (chartMarkedInclusion K (familyChart K i).ι).app W s =
      (markedIdealInclusion K).app ((familyChart K i).ι ''ᵁ W) s := by
  rw [chartMarkedInclusion_app, Scheme.Opens.ι_appIso]
  rfl

theorem fieldOpenInclusion_app (i : Fin 3) (W : (fieldOpen K L ρ hc i).toScheme.Opens)
    (s : Γ((fieldModuleKernel K L ρ).restrict (fieldOpen K L ρ hc i).ι, W)) :
    (fieldChartInclusion K L ρ (fieldOpen K L ρ hc i).ι).app W s =
      (fieldKernelInclusion K L ρ).app ((fieldOpen K L ρ hc i).ι ''ᵁ W) s := by
  rw [fieldChartInclusion_app, Scheme.Opens.ι_appIso]
  rfl

set_option maxHeartbeats 1000000 in
-- Reduce the actual composite open-square adjunction and the three restriction section maps.
/-- Restricting the canonical coefficient retains the same actual inclusion square. -/
theorem actualRestrictedCoefficient_inclusion (i : Fin 3) :
    actualRestrictedCoefficient K L ρ hc i ≫
      (Scheme.Modules.pushforward
        (ThreeChartLineSheaf.openChartMap (actualFieldMap K L ρ hc) (familyChart K i))).map
          (fieldChartInclusion K L ρ (fieldOpen K L ρ hc i).ι) =
      chartMarkedInclusion K (familyChart K i).ι ≫
        SheafOfModules.unitToPushforwardObjUnit
          (ThreeChartLineSheaf.openChartMap (actualFieldMap K L ρ hc)
            (familyChart K i)).toRingCatSheafHom := by
  dsimp only [actualRestrictedCoefficient]
  apply ((Scheme.Modules.restrictAdjunction (familyChart K i).ι).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, ThreeChartLineSheaf.restrictedCoefficient,
    Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  ext W a
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.restrictAdjunction_unit_app_app, ThreeChartLineSheaf.openPushforwardIso,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardComp_inv_app_app,
    Scheme.Modules.pushforwardCongr_hom_app_app, ConcreteCategory.comp_apply,
    Category.comp_id, Scheme.Modules.restrict_map]
  let f := actualFieldMap K L ρ hc
  let U := familyChart K i
  let V := fieldOpen K L ρ hc i
  let q := ThreeChartLineSheaf.openChartMap f U
  let WY := U.ι ''ᵁ (U.ι ⁻¹ᵁ W)
  let WX := V.ι ''ᵁ (q ⁻¹ᵁ (U.ι ⁻¹ᵁ W))
  let BX := V.ι ''ᵁ ((V.ι ≫ f) ⁻¹ᵁ W)
  have hYW : WY ≤ W := U.ι.image_preimage_le W
  have hXB : WX ≤ BX := by
    dsimp only [WX, BX]
    rw [← Scheme.Hom.comp_preimage, ThreeChartLineSheaf.openChartMap_triangle]
  have hBW : BX ≤ f ⁻¹ᵁ W := V.ι.image_preimage_le (f ⁻¹ᵁ W)
  have hXW : WX ≤ f ⁻¹ᵁ W := hXB.trans hBW
  have hXY : WX ≤ f ⁻¹ᵁ WY :=
    (f.le_resLE_preimage_iff (U := U) (V := V) le_rfl
      (U.ι ⁻¹ᵁ W) (q ⁻¹ᵁ (U.ι ⁻¹ᵁ W))).mp le_rfl
  have ef : q.app (U.ι ⁻¹ᵁ W) = f.appLE WY WX hXY := by
    have e := f.resLE_appLE (U := U) (V := V) le_rfl
      (U.ι ⁻¹ᵁ W) (q ⁻¹ᵁ (U.ι ⁻¹ᵁ W)) le_rfl
    change q.appLE (U.ι ⁻¹ᵁ W) (q ⁻¹ᵁ (U.ι ⁻¹ᵁ W)) le_rfl =
      f.appLE WY WX hXY at e
    simpa only [Scheme.Hom.appLE_eq_app] using e
  erw [fieldOpenInclusion_app K L ρ hc i (q ⁻¹ᵁ (U.ι ⁻¹ᵁ W)) _,
    familyOpenInclusion_app K i (U.ι ⁻¹ᵁ W) _]
  change (fieldKernelInclusion K L ρ).app WX
      ((fieldModuleKernel K L ρ).presheaf.map (homOfLE hXB).op
        ((fieldModuleKernel K L ρ).presheaf.map (homOfLE hBW).op
          ((canonicalTheta K L ρ hc).app W a))) =
    q.app (U.ι ⁻¹ᵁ W)
      ((markedIdealInclusion K).app WY
        ((markedIdealSheaf K).presheaf.map (homOfLE hYW).op a))
  have hl : (fieldKernelInclusion K L ρ).app WX
      ((fieldModuleKernel K L ρ).presheaf.map (homOfLE hXB).op
        ((fieldModuleKernel K L ρ).presheaf.map (homOfLE hBW).op
          ((canonicalTheta K L ρ hc).app W a))) =
      (Fibre K L ρ).presheaf.map (homOfLE hXW).op
        (f.app W ((markedIdealInclusion K).app W a)) := by
    have hm : (fieldModuleKernel K L ρ).presheaf.map (homOfLE hXB).op
        ((fieldModuleKernel K L ρ).presheaf.map (homOfLE hBW).op
          ((canonicalTheta K L ρ hc).app W a)) =
      (fieldModuleKernel K L ρ).presheaf.map (homOfLE hXW).op
        ((canonicalTheta K L ρ hc).app W a) := by
      have he := ConcreteCategory.congr_hom ((fieldModuleKernel K L ρ).presheaf.map_comp
        (homOfLE hBW).op (homOfLE hXB).op) ((canonicalTheta K L ρ hc).app W a)
      exact he.symm
    have h := ConcreteCategory.congr_hom (fieldKernelInclusion_restrict K L ρ hXW)
      ((canonicalTheta K L ρ hc).app W a)
    change (fieldKernelInclusion K L ρ).app WX
        ((fieldModuleKernel K L ρ).presheaf.map (homOfLE hXW).op
          ((canonicalTheta K L ρ hc).app W a)) =
      (Fibre K L ρ).presheaf.map (homOfLE hXW).op
        ((fieldKernelInclusion K L ρ).app (f ⁻¹ᵁ W)
          ((canonicalTheta K L ρ hc).app W a)) at h
    exact (congrArg ((fieldKernelInclusion K L ρ).app WX) hm).trans
      (h.trans (congrArg ((Fibre K L ρ).presheaf.map (homOfLE hXW).op)
        (canonicalTheta_app_inclusion K L ρ hc W a)))
  rw [hl, markedInclusion_res, ef]
  exact (ConcreteCategory.congr_hom
    (f.map_appLE hXY (homOfLE hYW).op) ((markedIdealInclusion K).app W a)).symm

end WP.Geometry.MarkedKernelBaseChange
