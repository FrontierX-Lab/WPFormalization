import Papers.WP.Proof.Geometry.ModuleHomSheafPullback

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
universe u
namespace WP.Geometry.ModuleHomSheaf.UnitPullback
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The actual stock unit pullback iso, with the original inverse-image functor explicit. -/
def unitPullbackIso :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf := by
  let e : (SheafOfModules.pullback (F := Opens.map f.base) f.toRingCatSheafHom).obj
      (SheafOfModules.unit Y.ringCatSheaf) ≅ SheafOfModules.unit X.ringCatSheaf :=
    asIso (SheafOfModules.pullbackObjUnitToUnit (F := Opens.map f.base) f.toRingCatSheafHom)
  exact { hom := e.hom, inv := e.inv, hom_inv_id := e.hom_inv_id, inv_hom_id := e.inv_hom_id }

@[simp] theorem unitPullbackIso_hom : (unitPullbackIso f).hom =
    SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom := rfl

/-- Evaluation after the independently proved genuine pullback of the structure module. -/
def unitEvaluationIso (N : Y.Modules) :
    homSheaf X ((Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf))
      ((Scheme.Modules.pullback f).obj N) ≅ (Scheme.Modules.pullback f).obj N :=
  unitSourceIso X (unitPullbackIso f) ((Scheme.Modules.pullback f).obj N)

/-- Unit evaluation gives this independently constructed isomorphism.
Its equality with the canonical Hom comparison is proved separately. -/
def unitTransportIso (N : Y.Modules) :
    (Scheme.Modules.pullback f).obj (homSheaf Y (SheafOfModules.unit Y.ringCatSheaf) N) ≅
      homSheaf X ((Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf))
        ((Scheme.Modules.pullback f).obj N) :=
  (Scheme.Modules.pullback f).mapIso (homUnitIso Y N) ≪≫ (unitEvaluationIso f N).symm

/-- The ACTUAL adjunction sends a unit-source arrow to the same whole unit coefficient map. -/
theorem unitAdjunction_coefficient (P : X.Modules)
    (a : SheafOfModules.unit Y.ringCatSheaf ⟶ (Scheme.Modules.pushforward f).obj P) :
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward f).map
        ((unitPullbackIso f).inv ≫
          ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm a) = a := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction f
  let t := (unitPullbackIso f).inv ≫ (A.homEquiv _ _).symm a
  have hu : A.homEquiv _ _ (unitPullbackIso f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := Equiv.apply_symm_apply _ _
  calc
    _ = A.homEquiv _ _ (unitPullbackIso f).hom ≫ (Scheme.Modules.pushforward f).map t :=
      congrArg (fun z => z ≫ (Scheme.Modules.pushforward f).map t) hu.symm
    _ = A.homEquiv _ _ ((unitPullbackIso f).hom ≫ t) :=
      (A.homEquiv_naturality_right _ _).symm
    _ = a := by simp only [t, Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]

/-- The original unit/kappa square also fixes its entire inverse composite. -/
theorem restrictionPullback_unit_inverse (U : Y.Opens) :
    (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι).inv ≫
      (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map (unitPullbackIso f).inv ≫
        (WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).hom.app
          (SheafOfModules.unit Y.ringCatSheaf) =
    (unitPullbackIso (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).inv ≫
      (Scheme.Modules.pullback (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map
        (Scheme.Modules.restrictUnitIso U.ι).inv := by
  let a := (WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).symm.app
      (SheafOfModules.unit Y.ringCatSheaf) ≪≫
    (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).mapIso (unitPullbackIso f) ≪≫
      Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι
  let b := (Scheme.Modules.pullback (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).mapIso
      (Scheme.Modules.restrictUnitIso U.ι) ≪≫
    unitPullbackIso (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)
  have h : a = b := Iso.ext (restrictionPullback_unit f U)
  exact congrArg Iso.inv h

/-- The actual over-site equivalence preserves composition. -/
theorem homSectionSchemeEquiv_comp (Z : Scheme.{u}) (A B C : Z.Modules)
    (U : Z.Opens) (a : HomSection Z A B U) (b : HomSection Z B C U) :
    homSectionSchemeEquiv Z A C U (a ≫ b) =
      homSectionSchemeEquiv Z A B U a ≫ homSectionSchemeEquiv Z B C U b := by
  ext V x
  rfl

theorem homSectionSchemeEquiv_id (Z : Scheme.{u}) (A : Z.Modules) (U : Z.Opens) :
    homSectionSchemeEquiv Z A A U (𝟙 _) = 𝟙 _ := by
  ext V x
  rfl

/-- Genuine local pullback preserves the entire composition of O-linear maps. -/
theorem localPullSection_comp {M N P : Y.Modules} (U : Y.Opens)
    (a : HomSection Y M N U) (b : HomSection Y N P U) :
    localPullSection f M P U (a ≫ b) =
      localPullSection f M N U a ≫ localPullSection f N P U b := by
  apply (homSectionSchemeEquiv X _ _ (f ⁻¹ᵁ U)).injective
  rw [localPullSection_whole, homSectionSchemeEquiv_comp, localPullSchemeMap_comp,
    homSectionSchemeEquiv_comp, localPullSection_whole, localPullSection_whole]

theorem localPullSection_id (M : Y.Modules) (U : Y.Opens) :
    localPullSection f M M U (𝟙 _) = 𝟙 _ := by
  apply (homSectionSchemeEquiv X _ _ (f ⁻¹ᵁ U)).injective
  rw [localPullSection_whole, homSectionSchemeEquiv_id,
    localPullSchemeMap_id, homSectionSchemeEquiv_id]

/-- A genuine local module iso pulls back to a genuine local iso, without an IsIso field input. -/
def localPullOverIso {M N : Y.Modules} (U : Y.Opens) (e : M.over U ≅ N.over U) :
    ((Scheme.Modules.pullback f).obj M).over (f ⁻¹ᵁ U) ≅
      ((Scheme.Modules.pullback f).obj N).over (f ⁻¹ᵁ U) where
  hom := localPullSection f M N U e.hom
  inv := localPullSection f N M U e.inv
  hom_inv_id := by rw [← localPullSection_comp, Iso.hom_inv_id, localPullSection_id]
  inv_hom_id := by rw [← localPullSection_comp, Iso.inv_hom_id, localPullSection_id]

/-- The actual sections on an open subscheme, compared with the original physical open. -/
def moduleTopIso (Z : Scheme.{u}) (P : Z.Modules) (U : Z.Opens) :
    Γ(P.restrict U.ι, ⊤) ≅ Γ(P, U) :=
  P.presheaf.mapIso (eqToIso U.ι_image_top.symm).op

/-- The inverse unit restriction is the original inverse appIso on iota images. -/
theorem unitRestriction_inv_app (Z : Scheme.{u}) (U : Z.Opens) (V : U.toScheme.Opens)
    (r : Γ(U.toScheme, V)) :
    Scheme.Modules.Hom.app (Scheme.Modules.restrictUnitIso U.ι).inv V r = r := by
  calc
    _ = (U.ι.appIso V).inv r := WP.Geometry.NativeExtWhole.restrictUnit_inv_app U.ι V r
    _ = r := by rw [Scheme.Opens.ι_appIso]; rfl

/-- Scheme-top evaluation of a true unit-source local map is its original over-site coefficient. -/
theorem unitSection_scheme_top (Z : Scheme.{u}) (P : Z.Modules) (U : Z.Opens)
    (a : HomSection Z (SheafOfModules.unit Z.ringCatSheaf) P U) :
    (moduleTopIso Z P U).hom
      (Scheme.Modules.Hom.app
        ((Scheme.Modules.restrictUnitIso U.ι).inv ≫ homSectionSchemeEquiv Z _ P U a)
        ⊤ (1 : Γ(U.toScheme, ⊤))) = unitSectionEquiv Z P U a := by
  rw [schemeHom_comp_apply, unitRestriction_inv_app, homSectionSchemeEquiv_scheme_app]
  let A := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
  let α : A ⟶ U := homOfLE (U.ι_image_le ⊤)
  let β : U ⟶ A := eqToHom U.ι_image_top.symm
  let A' : Over U := Over.mk α
  let k : A' ⟶ Over.mk (𝟙 U) := Over.homMk α
  have hn := PresheafOfModules.naturality_apply a.val k.op (1 : Γ(Z, U))
  change a.val.app (op A') (Z.presheaf.map α.op 1) =
    P.presheaf.map α.op (a.val.app (op (Over.mk (𝟙 U))) (1 : Γ(Z, U))) at hn
  rw [map_one] at hn
  change P.presheaf.map β.op (a.val.app (op A') (1 : Γ(Z, A))) =
    a.val.app (op (Over.mk (𝟙 U))) (1 : Γ(Z, U))
  rw [hn, ← P.presheaf.map_comp_apply]
  have he : α.op ≫ β.op = 𝟙 (op U) := Subsingleton.elim _ _
  rw [he, CategoryTheory.Functor.map_id]
  rfl

/-- The top normalization for ANY original coefficient map, with both physical endpoints fixed. -/
theorem restrictedCoefficient_top (M : Y.Modules) (P : X.Modules)
    (θ : M ⟶ (Scheme.Modules.pushforward f).obj P) (U : Y.Opens)
    (x : Γ(M.restrict U.ι, ⊤)) :
    (moduleTopIso X P (f ⁻¹ᵁ U)).hom
      ((WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U M P θ).app ⊤ x) =
    θ.app U ((moduleTopIso Y M U).hom x) := by
  let A := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
  let B := (f ⁻¹ᵁ U).ι ''ᵁ (⊤ : (f ⁻¹ᵁ U).toScheme.Opens)
  let βY : U ⟶ A := eqToHom U.ι_image_top.symm
  let βX : (f ⁻¹ᵁ U) ⟶ B := eqToHom (f ⁻¹ᵁ U).ι_image_top.symm
  let ε : B ⟶ (f ⁻¹ᵁ A) := eqToHom (chartPreimageImage_eq f U ⊤)
  change P.presheaf.map βX.op
      ((WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U M P θ).app ⊤ x) =
    θ.app U (M.presheaf.map βY.op x)
  rw [restrictedCoefficient_app]
  have hn := PresheafOfModules.naturality_apply θ.val βY.op x
  change θ.app U (M.presheaf.map βY.op x) =
    P.presheaf.map ((Opens.map f.base).map βY).op (θ.app A x) at hn
  change P.presheaf.map βX.op (P.presheaf.map ε.op (θ.app A x)) = _
  rw [hn, ← P.presheaf.map_comp_apply]
  have he : ε.op ≫ βX.op = ((Opens.map f.base).map βY).op := Subsingleton.elim _ _
  exact congrArg (fun m => P.presheaf.map m (θ.app A x)) he

/-- Restriction of the ORIGINAL pullback adjunction unit has the original chart adjoint. -/
theorem restriction_unit_adjunction (N : Y.Modules) (U : Y.Opens) :
    (Scheme.Modules.pullbackPushforwardAdjunction
        (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).homEquiv _ _
      ((WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).inv.app N) =
    WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U N
      ((Scheme.Modules.pullback f).obj N)
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N) := by
  have h := WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso_adjunction f U N
    ((Scheme.Modules.pullback f).obj N)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N)
  rw [Adjunction.homEquiv_symm_unit, CategoryTheory.Functor.map_id] at h
  change ((Scheme.Modules.pullbackPushforwardAdjunction
      (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).homEquiv _ _)
    ((WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).inv.app N ≫ 𝟙 _) = _ at h
  rw [Category.comp_id] at h
  exact h

/-- Whole-point top evaluation of the original unit adjunction. -/
theorem unitAdjunction_top (P : X.Modules)
    (a : SheafOfModules.unit Y.ringCatSheaf ⟶ (Scheme.Modules.pushforward f).obj P) :
    Scheme.Modules.Hom.app
        ((unitPullbackIso f).inv ≫
          ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm a)
        ⊤ (1 : Γ(X, ⊤)) = Scheme.Modules.Hom.app a ⊤ (1 : Γ(Y, ⊤)) := by
  have h := congrArg (fun b : SheafOfModules.unit Y.ringCatSheaf ⟶
      (Scheme.Modules.pushforward f).obj P =>
    Scheme.Modules.Hom.app b ⊤ (1 : Γ(Y, ⊤)))
    (unitAdjunction_coefficient f P a)
  change Scheme.Modules.Hom.app
      ((unitPullbackIso f).inv ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm a)
      ⊤ (f.app ⊤ 1) = Scheme.Modules.Hom.app a ⊤ (1 : Γ(Y, ⊤)) at h
  simpa only [map_one] using h

/-- Global maps and genuine over-site maps have the same original restriction. -/
theorem homSectionSchemeEquiv_over (Z : Scheme.{u}) {A B : Z.Modules}
    (a : A ⟶ B) (U : Z.Opens) :
    homSectionSchemeEquiv Z A B U (a.over U) =
      (Scheme.Modules.restrictFunctor U.ι).map a := by
  ext V x
  rfl

/-- The unit-source local pullback uses exactly the original inverse unit/kappa square. -/
theorem unitLocalSchemeMap (N : Y.Modules) (U : Y.Opens)
    (φ : HomSection Y (SheafOfModules.unit Y.ringCatSheaf) N U) :
    (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι).inv ≫
      homSectionSchemeEquiv X _ _ (f ⁻¹ᵁ U)
        ((unitPullbackIso f).inv.over (f ⁻¹ᵁ U) ≫ localPullSection f _ N U φ) =
    (unitPullbackIso (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).inv ≫
      (Scheme.Modules.pullback (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map
        ((Scheme.Modules.restrictUnitIso U.ι).inv ≫
          homSectionSchemeEquiv Y _ N U φ) ≫
      (WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).inv.app N := by
  rw [homSectionSchemeEquiv_comp, homSectionSchemeEquiv_over, localPullSection_whole]
  have h := congrArg (fun z => z ≫
      (Scheme.Modules.pullback (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map
        (homSectionSchemeEquiv Y _ N U φ) ≫
      (WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).inv.app N)
    (restrictionPullback_unit_inverse f U)
  simpa only [localPullSchemeMap, Category.assoc, CategoryTheory.Functor.map_comp] using h

/-- Original unit-source local evaluation pulls back by the original adjunction coefficient. -/
theorem localPullSection_unit_value (N : Y.Modules) (U : Y.Opens)
    (φ : HomSection Y (SheafOfModules.unit Y.ringCatSheaf) N U) :
    unitSectionEquiv X ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U)
      ((unitPullbackIso f).inv.over (f ⁻¹ᵁ U) ≫ localPullSection f _ N U φ) =
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U
      (unitSectionEquiv Y N U φ) := by
  let g := WP.Geometry.ThreeChartLineSheaf.openChartMap f U
  let φn := (Scheme.Modules.restrictUnitIso U.ι).inv ≫
    homSectionSchemeEquiv Y _ N U φ
  let θ := WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U N
    ((Scheme.Modules.pullback f).obj N)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N)
  have ht : (Scheme.Modules.pullback g).map φn ≫
      (WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).inv.app N =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm (φn ≫ θ) := by
    rw [Adjunction.homEquiv_naturality_left_symm]
    congr 1
    exact (Equiv.eq_symm_apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv
      (N.restrict U.ι) (((Scheme.Modules.pullback f).obj N).restrict (f ⁻¹ᵁ U).ι))).mpr
        (restriction_unit_adjunction f N U)
  rw [← unitSection_scheme_top, unitLocalSchemeMap]
  change (moduleTopIso X ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U)).hom
    (Scheme.Modules.Hom.app ((unitPullbackIso g).inv ≫
      ((Scheme.Modules.pullback g).map φn ≫
        (WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).inv.app N)) ⊤
      (1 : Γ((f ⁻¹ᵁ U).toScheme, ⊤))) = _
  rw [ht]
  refine (congrArg (fun x =>
    (moduleTopIso X ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U)).hom x)
      (unitAdjunction_top g _ (φn ≫ θ))).trans ?_
  rw [schemeHom_comp_apply]
  change (moduleTopIso X ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U)).hom
    (θ.app ⊤ (Scheme.Modules.Hom.app φn ⊤ (1 : Γ(U.toScheme, ⊤)))) = _
  rw [restrictedCoefficient_top, unitSection_scheme_top]
  rfl

@[simp] theorem homUnitIso_app (Z : Scheme.{u}) (P : Z.Modules) (U : Z.Opens)
    (a : HomSection Z (SheafOfModules.unit Z.ringCatSheaf) P U) :
    Scheme.Modules.Hom.app (homUnitIso Z P).hom U a = unitSectionEquiv Z P U a := rfl

/-- The independently constructed evaluation is evaluated on the original inverse unit map. -/
theorem unitEvaluationIso_app (N : Y.Modules) (U : X.Opens)
    (a : HomSection X ((Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf))
      ((Scheme.Modules.pullback f).obj N) U) :
    Scheme.Modules.Hom.app (unitEvaluationIso f N).hom U a =
      unitSectionEquiv X ((Scheme.Modules.pullback f).obj N) U
        ((unitPullbackIso f).inv.over U ≫ a) := by
  change unitSectionEquiv X ((Scheme.Modules.pullback f).obj N) U
    ((unitPullbackIso f).inv.over U ≫ a ≫
      (SheafOfModules.overFunctor X.ringCatSheaf U).map (𝟙 _)) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Entire sheaf coefficient identity for the ORIGINAL canonical comparison at the unit source. -/
theorem coefficientMap_unit_evaluation (N : Y.Modules) :
    coefficientMap f (SheafOfModules.unit Y.ringCatSheaf) N ≫
      (Scheme.Modules.pushforward f).map (unitEvaluationIso f N).hom =
    (homUnitIso Y N).hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N := by
  apply schemeHom_ext_apply
  intro U φ
  rw [schemeHom_comp_apply, schemeHom_pushforward_apply, unitEvaluationIso_app,
    schemeHom_comp_apply, homUnitIso_app]
  exact localPullSection_unit_value f N U φ

/-- Whole normalized evaluation square for the ACTUAL canonical Hom comparison. -/
theorem comparison_unit_evaluation (N : Y.Modules) :
    comparison f (SheafOfModules.unit Y.ringCatSheaf) N ≫ (unitEvaluationIso f N).hom =
      (Scheme.Modules.pullback f).map (homUnitIso Y N).hom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, comparison_adjunction]
  rw [Adjunction.homEquiv_unit]
  exact (coefficientMap_unit_evaluation f N).trans
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality
      (homUnitIso Y N).hom)

/-- Unit-source isomorphy concerns the independently defined CANONICAL comparison itself. -/
theorem comparison_unit_eq (N : Y.Modules) :
    comparison f (SheafOfModules.unit Y.ringCatSheaf) N = (unitTransportIso f N).hom := by
  apply (cancel_mono (unitEvaluationIso f N).hom).mp
  rw [comparison_unit_evaluation]
  simp only [unitTransportIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem comparison_unit_isIso (N : Y.Modules) :
    IsIso (comparison f (SheafOfModules.unit Y.ringCatSheaf) N) := by
  rw [comparison_unit_eq]
  infer_instance

end WP.Geometry.ModuleHomSheaf.UnitPullback
