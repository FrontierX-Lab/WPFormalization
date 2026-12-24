import Papers.WP.Proof.Geometry.Node.ThreeChartLineSheafPullbackRestriction
import Mathlib.CategoryTheory.Sites.LocalProperties

/-! Actual local coordinates of the one global pullback comparison. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ThreeChartLineSheaf
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

variable (X : Scheme.{0}) (U : Fin 3 → X.Opens)
variable (g : ∀ i j, Γ(X, U i ⊓ U j)ˣ) (cg : Cocycle X U g)

/-- The actual scheme-restriction frame, using the already proved over-site frame. -/
def restrictFrame (i : Fin 3) :
    (lineSheaf X U g).restrict (U i).ι ≅ SheafOfModules.unit (U i).toScheme.ringCatSheaf :=
  ((Scheme.Modules.overFunctorEquiv (U i)).app _).symm ≪≫
    (Scheme.Modules.overEquiv (U i)).functor.mapIso (localSheafIso X U g cg i) ≪≫
      TopologicalSpace.Opens.sheafOfModulesEquivOverUnit _ _

lemma restrictFrame_hom_app (i : Fin 3) (W : (U i).toScheme.Opens)
    (a : Γ((lineSheaf X U g).restrict (U i).ι, W)) :
    (ConcreteCategory.hom ((restrictFrame X U g cg i).hom.app W)) a =
      localFrame X U g cg i ((U i).ι ''ᵁ W) ((U i).ι_image_le W) a := rfl

variable {Y : Scheme.{0}} {X}
variable (f : X ⟶ Y) (V : Fin 3 → Y.Opens)
variable (gY : ∀ i j, Γ(Y, V i ⊓ V j)ˣ)
variable (gX : ∀ i j, Γ(X, pulledOpen f V i ⊓ pulledOpen f V j)ˣ)
variable (hc : TransitionCompatible f V gY gX)
variable (cY : Cocycle Y V gY) (cX : Cocycle X (pulledOpen f V) gX)

lemma coefficientPull_frame (i : Fin 3) (W : Y.Opens) (hi : W ≤ V i)
    (a : sections Y V gY W) :
    localFrame X (pulledOpen f V) gX cX i (f ⁻¹ᵁ W)
        ((Opens.map f.base).map (homOfLE hi)).le (coefficientPull f V gY gX hc W a) =
      (f.app W) (localFrame Y V gY cY i W hi a) := by
  exact app_res f (le_inf le_rfl hi) (a.val i)

lemma unitToPushforward_app {A B : Scheme.{0}} (q : A ⟶ B) (W : B.Opens)
    (a : Γ(B, W)) :
    (ConcreteCategory.hom (Scheme.Modules.Hom.app
      (SheafOfModules.unitToPushforwardObjUnit q.toRingCatSheafHom) W)) a = (q.app W) a := rfl

lemma lineSheaf_map {W Z : X.Opens} (e : W ⟶ Z)
    (a : Γ(lineSheaf X (pulledOpen f V) gX, Z)) :
    (ConcreteCategory.hom ((lineSheaf X (pulledOpen f V) gX).presheaf.map e.op)) a =
      restrict X (pulledOpen f V) gX e.le a := rfl

lemma additive_id_apply (A : AddCommGrpCat) (a : A) :
    (ConcreteCategory.hom (𝟙 A)) a = a := rfl

set_option maxHeartbeats 600000 in
-- The actual open-site frame and adjunction components require additional elaboration reduction.
theorem restrictedCoefficient_frame (i : Fin 3) :
    restrictedCoefficient f (V i) (lineSheaf Y V gY) (lineSheaf X (pulledOpen f V) gX)
        (coefficientPushforward f V gY gX hc) ≫
      (Scheme.Modules.pushforward (openChartMap f (V i))).map
        (restrictFrame X (pulledOpen f V) gX cX i).hom =
    (restrictFrame Y V gY cY i).hom ≫
      SheafOfModules.unitToPushforwardObjUnit (openChartMap f (V i)).toRingCatSheafHom := by
  apply ((Scheme.Modules.restrictAdjunction (V i).ι).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, restrictedCoefficient, Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_unit]
  ext W a
  simp only [Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforward_map_app, Scheme.Modules.restrictAdjunction_unit_app_app,
    openPushforwardIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardComp_inv_app_app,
    Scheme.Modules.pushforwardCongr_hom_app_app, ConcreteCategory.comp_apply,
    Category.comp_id, Scheme.Modules.restrict_map]
  let WY := (V i).ι ''ᵁ ((V i).ι ⁻¹ᵁ W)
  let WX := (sourceOpen f (V i)).ι ''ᵁ
    (openChartMap f (V i) ⁻¹ᵁ ((V i).ι ⁻¹ᵁ W))
  let BX := (sourceOpen f (V i)).ι ''ᵁ
    (((sourceOpen f (V i)).ι ≫ f) ⁻¹ᵁ W)
  have hiY : WY ≤ V i := (V i).ι_image_le _
  have hYW : WY ≤ W := (V i).ι.image_preimage_le W
  have hiX : WX ≤ pulledOpen f V i := (sourceOpen f (V i)).ι_image_le _
  have hXB : WX ≤ BX := by
    dsimp only [WX, BX]
    rw [← Scheme.Hom.comp_preimage, openChartMap_triangle]
  have hBW : BX ≤ f ⁻¹ᵁ W := by
    change (sourceOpen f (V i)).ι ''ᵁ
      ((sourceOpen f (V i)).ι ⁻¹ᵁ (f ⁻¹ᵁ W)) ≤ f ⁻¹ᵁ W
    exact (sourceOpen f (V i)).ι.image_preimage_le _
  change localFrame X (pulledOpen f V) gX cX i WX hiX
      (restrict X (pulledOpen f V) gX hXB
        (restrict X (pulledOpen f V) gX hBW (coefficientPull f V gY gX hc W a))) =
    (openChartMap f (V i)).app ((V i).ι ⁻¹ᵁ W)
      (localFrame Y V gY cY i WY hiY (restrict Y V gY hYW a))
  have hXY : WX ≤ f ⁻¹ᵁ WY :=
    (f.le_resLE_preimage_iff (U := V i) (V := sourceOpen f (V i)) le_rfl
      ((V i).ι ⁻¹ᵁ W) (openChartMap f (V i) ⁻¹ᵁ ((V i).ι ⁻¹ᵁ W))).mp le_rfl
  have ef : (openChartMap f (V i)).app ((V i).ι ⁻¹ᵁ W) =
      f.appLE WY WX hXY := by
    have e := f.resLE_appLE (U := V i) (V := sourceOpen f (V i)) le_rfl
        ((V i).ι ⁻¹ᵁ W) (openChartMap f (V i) ⁻¹ᵁ ((V i).ι ⁻¹ᵁ W)) le_rfl
    change (openChartMap f (V i)).appLE ((V i).ι ⁻¹ᵁ W)
      (openChartMap f (V i) ⁻¹ᵁ ((V i).ι ⁻¹ᵁ W)) le_rfl = f.appLE WY WX hXY at e
    simpa only [Scheme.Hom.appLE_eq_app] using e
  rw [ef]
  change res X _ (res X _ (res X _ ((f.app (W ⊓ V i)) (a.val i)))) =
    res X hXY ((f.app WY) (res Y _ (res Y _ (a.val i))))
  have e := congrArg (res X hXY) (app_res f (le_inf hYW hiY) (a.val i))
  simpa only [res_res] using e

/-- Unit frames give the actual chart pullback isomorphism. -/
def chartFramePullbackIso (i : Fin 3) :
    (Scheme.Modules.pullback (openChartMap f (V i))).obj
      ((lineSheaf Y V gY).restrict (V i).ι) ≅
        (lineSheaf X (pulledOpen f V) gX).restrict (sourceOpen f (V i)).ι := by
  letI : (Opens.map (openChartMap f (V i)).base).Final := inferInstance
  letI : IsIso (SheafOfModules.pullbackObjUnitToUnit
      (openChartMap f (V i)).toRingCatSheafHom) := inferInstance
  exact (Scheme.Modules.pullback (openChartMap f (V i))).mapIso
      (restrictFrame Y V gY cY i) ≪≫
    asIso (SheafOfModules.pullbackObjUnitToUnit
      (openChartMap f (V i)).toRingCatSheafHom) ≪≫
    (restrictFrame X (pulledOpen f V) gX cX i).symm

theorem restrictedCoefficient_eq (i : Fin 3) :
    restrictedCoefficient f (V i) (lineSheaf Y V gY) (lineSheaf X (pulledOpen f V) gX)
      (coefficientPushforward f V gY gX hc) =
    (restrictFrame Y V gY cY i).hom ≫
      SheafOfModules.unitToPushforwardObjUnit (openChartMap f (V i)).toRingCatSheafHom ≫
      (Scheme.Modules.pushforward (openChartMap f (V i))).map
        (restrictFrame X (pulledOpen f V) gX cX i).inv := by
  simpa only [Functor.mapIso_inv, Category.assoc] using
    (((Scheme.Modules.pushforward (openChartMap f (V i))).mapIso
      (restrictFrame X (pulledOpen f V) gX cX i)).eq_comp_inv).mpr
      (restrictedCoefficient_frame f V gY gX hc cY cX i)

theorem chartFramePullbackIso_adjunction (i : Fin 3) :
    (Scheme.Modules.pullbackPushforwardAdjunction (openChartMap f (V i))).homEquiv _ _
      (chartFramePullbackIso f V gY gX cY cX i).hom =
    restrictedCoefficient f (V i) (lineSheaf Y V gY) (lineSheaf X (pulledOpen f V) gX)
      (coefficientPushforward f V gY gX hc) := by
  rw [restrictedCoefficient_eq f V gY gX hc cY cX i]
  change (Scheme.Modules.pullbackPushforwardAdjunction (openChartMap f (V i))).homEquiv _ _
    ((Scheme.Modules.pullback (openChartMap f (V i))).map (restrictFrame Y V gY cY i).hom ≫
      SheafOfModules.pullbackObjUnitToUnit (openChartMap f (V i)).toRingCatSheafHom ≫
      (restrictFrame X (pulledOpen f V) gX cX i).inv) = _
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_left]
  have hu : (Scheme.Modules.pullbackPushforwardAdjunction
      (openChartMap f (V i))).homEquiv _ _
        (SheafOfModules.pullbackObjUnitToUnit (openChartMap f (V i)).toRingCatSheafHom) =
      SheafOfModules.unitToPushforwardObjUnit (openChartMap f (V i)).toRingCatSheafHom :=
    Equiv.apply_symm_apply _ _
  rw [hu, Category.assoc]

/-- The chart isomorphism is the restriction of the one global adjoint comparison. -/
theorem pullbackComparison_restrict (i : Fin 3) :
    (restrictPullbackIso f (V i)).inv.app (lineSheaf Y V gY) ≫
      (Scheme.Modules.restrictFunctor (sourceOpen f (V i)).ι).map
        (pullbackComparison f V gY gX hc) =
      (chartFramePullbackIso f V gY gX cY cX i).hom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction
    (openChartMap f (V i))).homEquiv _ _).injective
  rw [chartFramePullbackIso_adjunction f V gY gX hc cY cX i]
  exact restrictPullbackIso_adjunction f (V i) _ _ _

include cY cX in
/-- In particular each actual restriction of the common comparison is invertible. -/
theorem pullbackComparison_restrict_isIso (i : Fin 3) :
    IsIso ((Scheme.Modules.restrictFunctor (sourceOpen f (V i)).ι).map
      (pullbackComparison f V gY gX hc)) := by
  have h := pullbackComparison_restrict f V gY gX hc cY cX i
  have : IsIso ((restrictPullbackIso f (V i)).inv.app (lineSheaf Y V gY) ≫
      (Scheme.Modules.restrictFunctor (sourceOpen f (V i)).ι).map
        (pullbackComparison f V gY gX hc)) := by rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left ((restrictPullbackIso f (V i)).inv.app _) _

/-- Isomorphy of module-sheaf maps is local on an actual open cover of the scheme. -/
theorem isIso_of_scheme_restrictions.{u} {X : Scheme.{u}} {ι : Type*} {M N : X.Modules} (t : M ⟶ N)
    (U : ι → X.Opens) (hU : iSup U = ⊤)
    (ht : ∀ i, IsIso ((Scheme.Modules.restrictFunctor (U i).ι).map t)) : IsIso t := by
  have hOver (i : ι) : IsIso ((SheafOfModules.overFunctor X.ringCatSheaf (U i)).map t) := by
    have := ht i
    have e := (Scheme.Modules.overFunctorEquiv (U i)).hom.naturality t
    have hComp : IsIso ((Scheme.Modules.overEquiv (U i)).functor.map
        ((SheafOfModules.overFunctor X.ringCatSheaf (U i)).map t) ≫
          (Scheme.Modules.overFunctorEquiv (U i)).hom.app N) := by
      change IsIso (((SheafOfModules.overFunctor X.ringCatSheaf (U i) ⋙
        (Scheme.Modules.overEquiv (U i)).functor).map t) ≫
          (Scheme.Modules.overFunctorEquiv (U i)).hom.app N)
      rw [e]
      infer_instance
    have : IsIso ((Scheme.Modules.overEquiv (U i)).functor.map
        ((SheafOfModules.overFunctor X.ringCatSheaf (U i)).map t)) :=
      IsIso.of_isIso_comp_right _ ((Scheme.Modules.overFunctorEquiv (U i)).hom.app N)
    exact isIso_of_reflects_iso _ (Scheme.Modules.overEquiv (U i)).functor
  have hSheaf : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map t) := by
    apply Sheaf.isIso_of_coversTop ((Opens.coversTop_iff X U).mpr hU)
    intro i
    have := hOver i
    change IsIso ((SheafOfModules.toSheaf (X.ringCatSheaf.over (U i))).map
      ((SheafOfModules.overFunctor X.ringCatSheaf (U i)).map t))
    infer_instance
  have : IsIso ((Scheme.Modules.toPresheaf X).map t) := by
    change IsIso ((sheafToPresheaf _ AddCommGrpCat.{u}).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map t))
    infer_instance
  exact isIso_of_reflects_iso t (Scheme.Modules.toPresheaf X)

include cY cX in
/-- The one adjunction comparison is globally invertible, with no chart iso supplied as input. -/
theorem pullbackComparison_isIso (hV : iSup (pulledOpen f V) = ⊤) :
    IsIso (pullbackComparison f V gY gX hc) :=
  isIso_of_scheme_restrictions _ _ hV
    (pullbackComparison_restrict_isIso f V gY gX hc cY cX)

end WP.Geometry.ThreeChartLineSheaf
