import Papers.WP.Proof.Geometry.Node.OriginalMarkedQuadraticTransitions

/-! The genuine module-sheaf evaluation kernel of the independently defined original field marks. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.MarkedKernelBaseChange
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OriginalMarkedCartier
open scoped WP.Geometry.GeneralFieldFibre

universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)

abbrev Fibre := GeneralFieldFibre.Fibre K L ρ
abbrev fieldUnit : (Fibre K L ρ).Modules :=
  SheafOfModules.unit (Fibre K L ρ).ringCatSheaf
abbrev pointUnit : (Spec (CommRingCat.of L)).Modules :=
  SheafOfModules.unit (Spec (CommRingCat.of L)).ringCatSheaf

def fieldMarkPushforward (i : Fin 4) : (Fibre K L ρ).Modules :=
  (Scheme.Modules.pushforward (GeneralMarkedFibre.fieldMark K L ρ i)).obj (pointUnit L)

def fieldMarkEvaluation (i : Fin 4) : fieldUnit K L ρ ⟶ fieldMarkPushforward K L ρ i :=
  SheafOfModules.unitToPushforwardObjUnit
    (GeneralMarkedFibre.fieldMark K L ρ i).toRingCatSheafHom

@[simp] theorem fieldMarkEvaluation_app (i : Fin 4) (U : (Fibre K L ρ).Opens)
    (r : Γ(Fibre K L ρ, U)) :
    (fieldMarkEvaluation K L ρ i).app U r = (GeneralMarkedFibre.fieldMark K L ρ i).app U r :=
  rfl

abbrev fieldEvaluationTarget : (Fibre K L ρ).Modules := ∏ᶜ fieldMarkPushforward K L ρ

def fieldEvaluation : fieldUnit K L ρ ⟶ fieldEvaluationTarget K L ρ :=
  Pi.lift (fieldMarkEvaluation K L ρ)

@[reassoc (attr := simp)] theorem fieldEvaluation_projection (i : Fin 4) :
    fieldEvaluation K L ρ ≫ Pi.π (fieldMarkPushforward K L ρ) i =
      fieldMarkEvaluation K L ρ i := Pi.lift_comp_π _ _

/-- This is the actual categorical kernel; it is not defined as a pullback or as a twist. -/
def fieldModuleKernel : (Fibre K L ρ).Modules := kernel (fieldEvaluation K L ρ)

abbrev fieldKernelInclusion : fieldModuleKernel K L ρ ⟶ fieldUnit K L ρ :=
  kernel.ι (fieldEvaluation K L ρ)

@[reassoc (attr := simp)] theorem fieldKernelInclusion_evaluation :
    fieldKernelInclusion K L ρ ≫ fieldEvaluation K L ρ = 0 := kernel.condition _

@[reassoc (attr := simp)] theorem fieldKernelInclusion_mark (i : Fin 4) :
    fieldKernelInclusion K L ρ ≫ fieldMarkEvaluation K L ρ i = 0 := by
  rw [← fieldEvaluation_projection, ← Category.assoc, fieldKernelInclusion_evaluation]
  exact Limits.zero_comp

def fieldKernelLift {M : (Fibre K L ρ).Modules} (f : M ⟶ fieldUnit K L ρ)
    (hf : ∀ i, f ≫ fieldMarkEvaluation K L ρ i = 0) : M ⟶ fieldModuleKernel K L ρ :=
  kernel.lift (fieldEvaluation K L ρ) f (by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, fieldEvaluation_projection, Limits.zero_comp]
    exact hf i)

@[reassoc (attr := simp)] theorem fieldKernelLift_inclusion {M : (Fibre K L ρ).Modules}
    (f : M ⟶ fieldUnit K L ρ) (hf : ∀ i, f ≫ fieldMarkEvaluation K L ρ i = 0) :
    fieldKernelLift K L ρ f hf ≫ fieldKernelInclusion K L ρ = f := kernel.lift_ι _ _ _

theorem fieldKernelLift_unique {M : (Fibre K L ρ).Modules} (f : M ⟶ fieldUnit K L ρ)
    (hf : ∀ i, f ≫ fieldMarkEvaluation K L ρ i = 0) (g : M ⟶ fieldModuleKernel K L ρ)
    (hg : g ≫ fieldKernelInclusion K L ρ = f) : g = fieldKernelLift K L ρ f hf := by
  apply (cancel_mono (fieldKernelInclusion K L ρ)).mp
  rw [hg, fieldKernelLift_inclusion]

abbrev fieldSections (U : (Fibre K L ρ).Opens) :
    (Fibre K L ρ).Modules ⥤ ModuleCat Γ(Fibre K L ρ, U) :=
  SheafOfModules.evaluation (R := (Fibre K L ρ).ringCatSheaf) (op U)

instance fieldSections_additive (U : (Fibre K L ρ).Opens) : (fieldSections K L ρ U).Additive := by
  change (SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ _).Additive
  infer_instance

instance fieldSections_preservesLimits (U : (Fibre K L ρ).Opens) :
    PreservesFiniteLimits (fieldSections K L ρ U) := by
  change PreservesFiniteLimits
    (SheafOfModules.evaluation (R := (Fibre K L ρ).ringCatSheaf) (op U))
  infer_instance

def fieldKernelSectionsIso (U : (Fibre K L ρ).Opens) :
    (fieldSections K L ρ U).obj (fieldModuleKernel K L ρ) ≅
      ModuleCat.of Γ(Fibre K L ρ, U)
        (LinearMap.ker ((fieldSections K L ρ U).map (fieldEvaluation K L ρ)).hom) :=
  PreservesKernel.iso (fieldSections K L ρ U) (fieldEvaluation K L ρ) ≪≫
    ModuleCat.kernelIsoKer ((fieldSections K L ρ U).map (fieldEvaluation K L ρ))

@[reassoc] theorem fieldKernelSectionsIso_inv_inclusion (U : (Fibre K L ρ).Opens) :
    (fieldKernelSectionsIso K L ρ U).inv ≫
      (fieldSections K L ρ U).map (fieldKernelInclusion K L ρ) =
        ModuleCat.ofHom (LinearMap.ker
          ((fieldSections K L ρ U).map (fieldEvaluation K L ρ)).hom).subtype := by
  rw [fieldKernelSectionsIso, Iso.trans_inv, Category.assoc, fieldKernelInclusion,
    PreservesKernel.iso_inv_ι, ModuleCat.kernelIsoKer_inv_kernel_ι]

theorem fieldKernelInclusion_restrict {U V : (Fibre K L ρ).Opens} (h : V ≤ U) :
    (fieldModuleKernel K L ρ).presheaf.map (homOfLE h).op ≫ (fieldKernelInclusion K L ρ).app V =
      (fieldKernelInclusion K L ρ).app U ≫ (fieldUnit K L ρ).presheaf.map (homOfLE h).op :=
  (fieldKernelInclusion K L ρ).mapPresheaf.naturality (homOfLE h).op

def fieldEvaluationSectionsIso (U : (Fibre K L ρ).Opens) :
    (fieldSections K L ρ U).obj (fieldEvaluationTarget K L ρ) ≅
      ModuleCat.of Γ(Fibre K L ρ, U) (∀ i : Fin 4,
        (fieldSections K L ρ U).obj (fieldMarkPushforward K L ρ i)) :=
  PreservesProduct.iso (fieldSections K L ρ U) (fieldMarkPushforward K L ρ) ≪≫
    ModuleCat.piIsoPi (fun i => (fieldSections K L ρ U).obj (fieldMarkPushforward K L ρ i))

theorem fieldEvaluationSectionsIso_coordinate (U : (Fibre K L ρ).Opens)
    (r : Γ(Fibre K L ρ, U)) (i : Fin 4) :
    (fieldEvaluationSectionsIso K L ρ U).hom ((fieldEvaluation K L ρ).app U r) i =
      (GeneralMarkedFibre.fieldMark K L ρ i).app U r := by
  have h : (fieldSections K L ρ U).map (fieldEvaluation K L ρ) ≫
      (fieldEvaluationSectionsIso K L ρ U).hom ≫ ModuleCat.ofHom (LinearMap.proj i) =
        (fieldSections K L ρ U).map (fieldMarkEvaluation K L ρ i) := by
    rw [fieldEvaluationSectionsIso, Iso.trans_hom, Category.assoc,
      ModuleCat.piIsoPi_hom_ker_subtype, PreservesProduct.iso_hom,
      piComparison_comp_π, ← Functor.map_comp, fieldEvaluation_projection]
  exact ConcreteCategory.congr_hom h r

theorem fieldEvaluation_zero_iff (U : (Fibre K L ρ).Opens) (r : Γ(Fibre K L ρ, U)) :
    (fieldEvaluation K L ρ).app U r = 0 ↔
      ∀ i : Fin 4, (GeneralMarkedFibre.fieldMark K L ρ i).app U r = 0 := by
  constructor
  · intro h i
    rw [← fieldEvaluationSectionsIso_coordinate, h, map_zero]
    rfl
  · intro h
    apply (fieldEvaluationSectionsIso K L ρ U).toLinearEquiv.injective
    change (fieldEvaluationSectionsIso K L ρ U).hom ((fieldEvaluation K L ρ).app U r) =
      (fieldEvaluationSectionsIso K L ρ U).hom 0
    rw [map_zero]
    funext i
    exact (fieldEvaluationSectionsIso_coordinate K L ρ U r i).trans (h i)

theorem fieldIdealData_mem (U : (Fibre K L ρ).affineOpens) (r : Γ(Fibre K L ρ, U.1)) :
    r ∈ (fieldMarkedIdealData K L ρ).ideal U ↔
      ∀ i : Fin 4, (GeneralMarkedFibre.fieldMark K L ρ i).app U.1 r = 0 := by
  simp [fieldMarkedIdealData, Scheme.IdealSheafData.ideal_iInf, Scheme.Hom.ker_apply,
    RingHom.mem_ker]

/-- The genuine module-kernel inclusion has exactly the original four-mark ideal on every affine. -/
theorem fieldKernelInclusion_range (U : (Fibre K L ρ).affineOpens) :
    Set.range ((fieldKernelInclusion K L ρ).app U.1) =
      {r : Γ(Fibre K L ρ, U.1) | r ∈ (fieldMarkedIdealData K L ρ).ideal U} := by
  ext r
  constructor
  · rintro ⟨s, rfl⟩
    apply (fieldIdealData_mem K L ρ U _).mpr
    apply (fieldEvaluation_zero_iff K L ρ U.1 _).mp
    have h := congrArg (fun f : fieldModuleKernel K L ρ ⟶ fieldEvaluationTarget K L ρ =>
      f.app U.1 s) (fieldKernelInclusion_evaluation K L ρ)
    exact h
  · intro hr
    have hz : (fieldEvaluation K L ρ).app U.1 r = 0 :=
      (fieldEvaluation_zero_iff K L ρ U.1 r).mpr ((fieldIdealData_mem K L ρ U r).mp hr)
    let v : LinearMap.ker ((fieldSections K L ρ U.1).map (fieldEvaluation K L ρ)).hom := ⟨r, hz⟩
    refine ⟨(fieldKernelSectionsIso K L ρ U.1).inv v, ?_⟩
    exact ConcreteCategory.congr_hom (fieldKernelSectionsIso_inv_inclusion K L ρ U.1) v

theorem fieldKernelInclusion_injective (U : (Fibre K L ρ).Opens) :
    Function.Injective ((fieldKernelInclusion K L ρ).app U) :=
  (ModuleCat.mono_iff_injective
    ((fieldSections K L ρ U).map (fieldKernelInclusion K L ρ))).mp inferInstance

abbrev fieldChartKernel {S : Scheme} (j : S ⟶ Fibre K L ρ) [IsOpenImmersion j] :=
  (fieldModuleKernel K L ρ).restrict j

def fieldChartInclusion {S : Scheme} (j : S ⟶ Fibre K L ρ) [IsOpenImmersion j] :
    fieldChartKernel K L ρ j ⟶ SheafOfModules.unit S.ringCatSheaf :=
  (Scheme.Modules.restrictFunctor j).map (fieldKernelInclusion K L ρ) ≫
    (Scheme.Modules.restrictUnitIso j).hom

theorem fieldChartInclusion_app {S : Scheme} (j : S ⟶ Fibre K L ρ) [IsOpenImmersion j]
    (U : S.Opens) (s : Γ(fieldChartKernel K L ρ j, U)) :
    (fieldChartInclusion K L ρ j).app U s =
      (j.appIso U).hom ((fieldKernelInclusion K L ρ).app (j ''ᵁ U) s) := rfl

theorem fieldChartInclusion_injective {S : Scheme} (j : S ⟶ Fibre K L ρ)
    [IsOpenImmersion j] (U : S.Opens) :
    Function.Injective ((fieldChartInclusion K L ρ j).app U) := by
  intro a b h
  rw [fieldChartInclusion_app, fieldChartInclusion_app] at h
  have h' := (ConcreteCategory.bijective_of_isIso (j.appIso U).hom).1 h
  exact ((ModuleCat.mono_iff_injective
    ((fieldSections K L ρ (j ''ᵁ U)).map (fieldKernelInclusion K L ρ))).mp inferInstance) h'

/-- Restriction of the actual categorical kernel agrees with the actual pulled-back ideal. -/
theorem fieldChartInclusion_range {S : Scheme} (j : S ⟶ Fibre K L ρ) [IsOpenImmersion j]
    (U : S.affineOpens) :
    Set.range ((fieldChartInclusion K L ρ j).app U.1) =
      {r : Γ(S, U.1) | r ∈ ((fieldMarkedIdealData K L ρ).comap j).ideal U} := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  ext r
  constructor
  · rintro ⟨s, rfl⟩
    change (j.appIso U.1).inv ((fieldChartInclusion K L ρ j).app U.1 s) ∈
      (fieldMarkedIdealData K L ρ).ideal ⟨j ''ᵁ U.1, U.2.image_of_isOpenImmersion j⟩
    rw [fieldChartInclusion_app, Iso.hom_inv_id_apply]
    have h : (fieldKernelInclusion K L ρ).app (j ''ᵁ U.1) s ∈
        Set.range ((fieldKernelInclusion K L ρ).app (j ''ᵁ U.1)) := ⟨s, rfl⟩
    rw [fieldKernelInclusion_range K L ρ ⟨_, U.2.image_of_isOpenImmersion j⟩] at h
    exact h
  · intro h
    change (j.appIso U.1).inv r ∈
      (fieldMarkedIdealData K L ρ).ideal ⟨j ''ᵁ U.1, U.2.image_of_isOpenImmersion j⟩ at h
    have h' : (j.appIso U.1).inv r ∈
        Set.range ((fieldKernelInclusion K L ρ).app (j ''ᵁ U.1)) := by
      rw [fieldKernelInclusion_range K L ρ ⟨_, U.2.image_of_isOpenImmersion j⟩]
      exact h
    obtain ⟨s, hs⟩ := h'
    refine ⟨s, ?_⟩
    rw [fieldChartInclusion_app, hs, Iso.inv_hom_id_apply]


section FieldPrincipalChart
variable {S : Scheme.{u}} [IsAffine S] (j : S ⟶ Fibre K L ρ) [IsOpenImmersion j]
  (q : Γ(S, ⊤))
  (hq : ((fieldMarkedIdealData K L ρ).comap j).ideal ⟨⊤, isAffineOpen_top S⟩ = Ideal.span {q})
  (hr : IsRegular q)

include hq in
theorem fieldPrincipalGenerator_exists : ∃ s : Γ(fieldChartKernel K L ρ j, ⊤),
    (fieldChartInclusion K L ρ j).app ⊤ s = q := by
  change q ∈ Set.range ((fieldChartInclusion K L ρ j).app ⊤)
  rw [fieldChartInclusion_range K L ρ j
    ⟨⊤, isAffineOpen_top (S)⟩, hq]
  exact Ideal.subset_span (Set.mem_singleton _)

def fieldPrincipalGenerator : Γ(fieldChartKernel K L ρ j, ⊤) :=
  (fieldPrincipalGenerator_exists K L ρ j q hq).choose

@[simp] theorem fieldPrincipalGenerator_inclusion :
    (fieldChartInclusion K L ρ j).app ⊤ (fieldPrincipalGenerator K L ρ j q hq) =
      q := (fieldPrincipalGenerator_exists K L ρ j q hq).choose_spec

def fieldPrincipalGeneratorSections : (fieldChartKernel K L ρ j).sections :=
  (fieldChartKernel K L ρ j).val.sectionsMk (fun U =>
    (fieldChartKernel K L ρ j).presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
      (fieldPrincipalGenerator K L ρ j q hq)) (by
      intro U V f
      change (fieldChartKernel K L ρ j).presheaf.map f
        ((fieldChartKernel K L ρ j).presheaf.map (homOfLE le_top).op _) = _
      rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp]
      rfl)

/-- The actual multiplication map into the original kernel, with no local-free input. -/
def fieldPrincipalKernelMap : SheafOfModules.unit S.ringCatSheaf ⟶ fieldChartKernel K L ρ j :=
  (fieldChartKernel K L ρ j).unitHomEquiv.symm (fieldPrincipalGeneratorSections K L ρ j q hq)

theorem fieldPrincipalKernelMap_inclusion (U : S.Opens)
    (r : Γ(S, U)) :
    (fieldChartInclusion K L ρ j).app U
        ((fieldPrincipalKernelMap K L ρ j q hq).val.app (op U) r) =
      r * S.presheaf.map (homOfLE le_top).op q := by
  change (fieldChartInclusion K L ρ j).app U
    (r • (fieldChartKernel K L ρ j).presheaf.map (homOfLE le_top).op
      (fieldPrincipalGenerator K L ρ j q hq)) = _
  rw [Scheme.Modules.Hom.app_smul]
  have h := ConcreteCategory.congr_hom
    ((fieldChartInclusion K L ρ j).mapPresheaf.naturality
      (homOfLE (show U ≤ ⊤ from le_top)).op) (fieldPrincipalGenerator K L ρ j q hq)
  change r * _ = r * _
  congr 1
  exact h.trans (congrArg (S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op)
    (fieldPrincipalGenerator_inclusion K L ρ j q hq))

include hr in
theorem fieldPrincipalKernelMap_basicOpen_bijective (f : Γ(S, ⊤)) :
    Function.Bijective ((fieldPrincipalKernelMap K L ρ j q hq).val.app
      (op (S.basicOpen f))) := by
  let U := S.basicOpen f
  have hr : IsRegular (S.presheaf.map
      (homOfLE (S.basicOpen_le f)).op q) := by
    have h := (IsSMulRegular.of_isLocalization Γ(S, U)
      (Submonoid.powers f) hr.left.isSMulRegular).isLeftRegular
    exact ⟨h, h.right_of_commute (fun _ => Commute.all _ _)⟩
  constructor
  · intro a b h
    apply hr.right
    have h' := congrArg ((fieldChartInclusion K L ρ j).app U) h
    change (fieldChartInclusion K L ρ j).app U
        ((fieldPrincipalKernelMap K L ρ j q hq).val.app (op U) a) =
      (fieldChartInclusion K L ρ j).app U
        ((fieldPrincipalKernelMap K L ρ j q hq).val.app (op U) b) at h'
    rw [fieldPrincipalKernelMap_inclusion, fieldPrincipalKernelMap_inclusion] at h'
    exact h'
  · intro s
    let a : Γ(S, U) := (fieldChartInclusion K L ρ j).app U s
    have hs : a ∈
        ((fieldMarkedIdealData K L ρ).comap j).ideal
          (S.affineBasicOpen
            (U := ⟨⊤, isAffineOpen_top (S)⟩) f) := by
      have he := fieldChartInclusion_range K L ρ j
        (S.affineBasicOpen
          (U := ⟨⊤, isAffineOpen_top (S)⟩) f)
      exact (Set.ext_iff.mp he a).mp ⟨s, rfl⟩
    rw [← Scheme.IdealSheafData.map_ideal_basicOpen _
      ⟨⊤, isAffineOpen_top (S)⟩ f, hq,
      Ideal.map_span, Set.image_singleton] at hs
    obtain ⟨r, he⟩ : ∃ r : Γ(S, U), a =
        S.presheaf.map (homOfLE le_top).op q * r :=
      Ideal.mem_span_singleton.mp hs
    refine ⟨r, fieldChartInclusion_injective K L ρ j U ?_⟩
    rw [fieldPrincipalKernelMap_inclusion]
    change r * _ = a
    rw [he, mul_comm]

include hr in
theorem fieldPrincipalKernelMap_isIso : IsIso (fieldPrincipalKernelMap K L ρ j q hq) := by
  apply (isIso_iff_of_reflects_iso _ (Scheme.Modules.toPresheaf (S))).mp
  have h : IsIso ((SheafOfModules.toSheaf S.ringCatSheaf).map
      (fieldPrincipalKernelMap K L ρ j q hq)) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (isBasis_basicOpen (S))
    intro f
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (fieldPrincipalKernelMap_basicOpen_bijective K L ρ j q hq hr f)
  change IsIso ((sheafToPresheaf (Opens.grothendieckTopology
    (S)) AddCommGrpCat).map
      ((SheafOfModules.toSheaf S.ringCatSheaf).map (fieldPrincipalKernelMap K L ρ j q hq)))
  infer_instance

/-- Actual local trivialization of the original kernel on a proved principal affine chart. -/
def fieldPrincipalKernelIso : SheafOfModules.unit S.ringCatSheaf ≅ fieldChartKernel K L ρ j := by
  let := fieldPrincipalKernelMap_isIso K L ρ j q hq hr
  exact asIso (fieldPrincipalKernelMap K L ρ j q hq)

end FieldPrincipalChart


abbrev fieldZScheme := Spec (CommRingCat.of (GeneralFieldFibre.AffineQuotient K L ρ))
abbrev fieldInfinityScheme := Spec (CommRingCat.of (Polynomial L))

def fieldZEquation : Γ(fieldZScheme K L ρ, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (GeneralFieldFibre.AffineQuotient K L ρ))).inv
    (scalarZNumerator L (GeneralFieldFibre.scalarValue K L ρ))

def fieldInfinityEquation : Γ(fieldInfinityScheme L, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).inv
    (infinityNumerator (GeneralFieldFibre.scalarValue K L ρ))

theorem fieldZEquation_regular : IsRegular (fieldZEquation K L ρ) := by
  apply regular_of_injective
    (Scheme.ΓSpecIso (CommRingCat.of (GeneralFieldFibre.AffineQuotient K L ρ))).hom.hom
    (ConcreteCategory.bijective_of_isIso _).1
  change IsRegular ((Scheme.ΓSpecIso
    (CommRingCat.of (GeneralFieldFibre.AffineQuotient K L ρ))).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (GeneralFieldFibre.AffineQuotient K L ρ))).inv _))
  rw [Iso.inv_hom_id_apply]
  exact scalarZNumerator_regular L _

theorem fieldInfinityEquation_regular : IsRegular (fieldInfinityEquation K L ρ) := by
  apply regular_of_injective (Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).hom.hom
    (ConcreteCategory.bijective_of_isIso _).1
  change IsRegular ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).hom
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).inv _))
  rw [Iso.inv_hom_id_apply]
  exact infinityNumerator_regular _

/-- Actual field-kernel frame on the Z chart; c=0 is included. -/
def fieldZKernelIso (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) :
    SheafOfModules.unit (fieldZScheme K L ρ).ringCatSheaf ≅
      fieldChartKernel K L ρ (GeneralFieldFibre.quotientChart K L ρ) :=
  fieldPrincipalKernelIso K L ρ (GeneralFieldFibre.quotientChart K L ρ)
    (fieldZEquation K L ρ) (fieldMarkedIdealData_Z_top K L ρ hc) (fieldZEquation_regular K L ρ)

/-- Both actual polynomial-chart frames of the independent original field module-kernel. -/
def fieldInfinityKernelIso (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) (b : Bool) :
    SheafOfModules.unit (fieldInfinityScheme L).ringCatSheaf ≅
      fieldChartKernel K L ρ (GeneralFieldFibre.polynomialChart K L ρ b) :=
  fieldPrincipalKernelIso K L ρ (GeneralFieldFibre.polynomialChart K L ρ b)
    (fieldInfinityEquation K L ρ) (fieldMarkedIdealData_infinity_top K L ρ hc b)
      (fieldInfinityEquation_regular K L ρ)

theorem fieldZKernelIso_inclusion (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)
    (U : (fieldZScheme K L ρ).Opens) (r : Γ(fieldZScheme K L ρ, U)) :
    (fieldChartInclusion K L ρ (GeneralFieldFibre.quotientChart K L ρ)).app U
        ((fieldZKernelIso K L ρ hc).hom.val.app (op U) r) =
      r * (fieldZScheme K L ρ).presheaf.map (homOfLE le_top).op (fieldZEquation K L ρ) :=
  fieldPrincipalKernelMap_inclusion K L ρ _ _ _ U r

theorem fieldInfinityKernelIso_inclusion (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)
    (b : Bool) (U : (fieldInfinityScheme L).Opens) (r : Γ(fieldInfinityScheme L, U)) :
    (fieldChartInclusion K L ρ (GeneralFieldFibre.polynomialChart K L ρ b)).app U
        ((fieldInfinityKernelIso K L ρ hc b).hom.val.app (op U) r) =
      r * (fieldInfinityScheme L).presheaf.map (homOfLE le_top).op (fieldInfinityEquation K L ρ) :=
  fieldPrincipalKernelMap_inclusion K L ρ _ _ _ U r

/-- The three original native chart equations, without choosing a new fibre model. -/
def fieldNativeEquation (i : Fin 3) : Γ(GeneralFieldFibre.chartModel K L ρ i, ⊤) := by
  refine Fin.cases ?_ ?_ i
  · exact fieldInfinityEquation K L ρ
  · intro j
    refine Fin.cases ?_ ?_ j
    · exact fieldInfinityEquation K L ρ
    · intro k
      refine Fin.cases ?_ ?_ k
      · exact fieldZEquation K L ρ
      · intro n
        exact n.elim0

instance fieldNativeAffine (i : Fin 3) : IsAffine (GeneralFieldFibre.chartModel K L ρ i) := by
  fin_cases i <;> dsimp [GeneralFieldFibre.chartModel] <;> infer_instance

theorem fieldNativeEquation_regular (i : Fin 3) : IsRegular (fieldNativeEquation K L ρ i) := by
  fin_cases i
  · exact fieldInfinityEquation_regular K L ρ
  · exact fieldInfinityEquation_regular K L ρ
  · exact fieldZEquation_regular K L ρ

theorem fieldNativeEquation_principal (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)
    (i : Fin 3) :
    ((fieldMarkedIdealData K L ρ).comap (GeneralFieldFibre.chartMap K L ρ i)).ideal
      ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {fieldNativeEquation K L ρ i} := by
  fin_cases i
  · exact fieldMarkedIdealData_infinity_top K L ρ hc false
  · exact fieldMarkedIdealData_infinity_top K L ρ hc true
  · exact fieldMarkedIdealData_Z_top K L ρ hc

/-- These are frames of the same independently defined kernel on the original three charts. -/
def fieldNativeKernelIso (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1) (i : Fin 3) :
    SheafOfModules.unit (GeneralFieldFibre.chartModel K L ρ i).ringCatSheaf ≅
      fieldChartKernel K L ρ (GeneralFieldFibre.chartMap K L ρ i) :=
  fieldPrincipalKernelIso K L ρ (GeneralFieldFibre.chartMap K L ρ i)
    (fieldNativeEquation K L ρ i) (fieldNativeEquation_principal K L ρ hc i)
      (fieldNativeEquation_regular K L ρ i)

theorem fieldNativeKernelIso_inclusion (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)
    (i : Fin 3) (U : (GeneralFieldFibre.chartModel K L ρ i).Opens)
    (r : Γ(GeneralFieldFibre.chartModel K L ρ i, U)) :
    (fieldChartInclusion K L ρ (GeneralFieldFibre.chartMap K L ρ i)).app U
      ((fieldNativeKernelIso K L ρ hc i).hom.val.app (op U) r) =
        r * (GeneralFieldFibre.chartModel K L ρ i).presheaf.map (homOfLE le_top).op
          (fieldNativeEquation K L ρ i) :=
  fieldPrincipalKernelMap_inclusion K L ρ _ _ _ U r

end WP.Geometry.MarkedKernelBaseChange
