import Papers.WP.Proof.Geometry.ActualGlobalPointedStableBaseChange
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.LinearAlgebra.TensorProduct.Quotient

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct
namespace WP.Geometry.SectionConormal
universe u
variable {B C : Scheme.{u}} (σ : B ⟶ C)
abbrev unit (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf

def evaluation : unit C ⟶ (Scheme.Modules.pushforward σ).obj (unit B) :=
  SheafOfModules.unitToPushforwardObjUnit σ.toRingCatSheafHom

/-- The ideal of ONE specified actual section. -/
def ideal : C.Modules := kernel (evaluation σ)
abbrev inclusion : ideal σ ⟶ unit C := kernel.ι (evaluation σ)

@[reassoc (attr := simp)] theorem inclusion_evaluation :
    inclusion σ ≫ evaluation σ = 0 := kernel.condition _

/-- Intrinsic pullback of that single kernel; no cocycle is used in this definition. -/
def conormal : B.Modules := (Scheme.Modules.pullback σ).obj (ideal σ)

abbrev sections (U : C.Opens) : C.Modules ⥤ ModuleCat Γ(C, U) :=
  SheafOfModules.evaluation (R := C.ringCatSheaf) (op U)
instance sections_additive (U : C.Opens) : (sections U).Additive := by
  change (SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ _).Additive
  infer_instance
instance sections_preservesLimits (U : C.Opens) : PreservesFiniteLimits (sections U) := by
  change PreservesFiniteLimits (SheafOfModules.evaluation (R := C.ringCatSheaf) (op U))
  infer_instance

def idealSectionsIso (U : C.Opens) :
    (sections U).obj (ideal σ) ≅
      ModuleCat.of Γ(C, U) (LinearMap.ker ((sections U).map (evaluation σ)).hom) :=
  PreservesKernel.iso (sections U) (evaluation σ) ≪≫
    ModuleCat.kernelIsoKer ((sections U).map (evaluation σ))

@[reassoc] theorem idealSectionsIso_inv_inclusion (U : C.Opens) :
    (idealSectionsIso σ U).inv ≫ (sections U).map (inclusion σ) =
      ModuleCat.ofHom (LinearMap.ker ((sections U).map (evaluation σ)).hom).subtype := by
  rw [idealSectionsIso, Iso.trans_inv, Category.assoc, inclusion,
    PreservesKernel.iso_inv_ι, ModuleCat.kernelIsoKer_inv_kernel_ι]

variable [QuasiCompact σ]

theorem inclusion_range (U : C.affineOpens) :
    Set.range ((inclusion σ).app U.1) = {r : Γ(C, U.1) | r ∈ σ.ker.ideal U} := by
  ext r
  rw [Scheme.Hom.ker_apply]
  constructor
  · rintro ⟨a, rfl⟩
    exact congrArg (fun f : ideal σ ⟶ (Scheme.Modules.pushforward σ).obj (unit B) =>
      f.app U.1 a) (inclusion_evaluation σ)
  · intro hr
    let v : LinearMap.ker ((sections U.1).map (evaluation σ)).hom := ⟨r, hr⟩
    exact ⟨(idealSectionsIso σ U.1).inv v,
      ConcreteCategory.congr_hom (idealSectionsIso_inv_inclusion σ U.1) v⟩

abbrev chartIdeal {S : Scheme.{u}} (j : S ⟶ C) [IsOpenImmersion j] := (ideal σ).restrict j

def chartInclusion {S : Scheme.{u}} (j : S ⟶ C) [IsOpenImmersion j] :
    chartIdeal σ j ⟶ unit S :=
  (Scheme.Modules.restrictFunctor j).map (inclusion σ) ≫ (Scheme.Modules.restrictUnitIso j).hom

omit [QuasiCompact σ] in
theorem chartInclusion_app {S : Scheme.{u}} (j : S ⟶ C) [IsOpenImmersion j]
    (U : S.Opens) (a : Γ(chartIdeal σ j, U)) :
    (chartInclusion σ j).app U a = (j.appIso U).hom ((inclusion σ).app (j ''ᵁ U) a) := rfl

omit [QuasiCompact σ] in
theorem chartInclusion_injective {S : Scheme.{u}} (j : S ⟶ C) [IsOpenImmersion j]
    (U : S.Opens) : Function.Injective ((chartInclusion σ j).app U) := by
  intro a b h
  rw [chartInclusion_app, chartInclusion_app] at h
  have h' := (ConcreteCategory.bijective_of_isIso (j.appIso U).hom).1 h
  exact ((ModuleCat.mono_iff_injective
    ((sections (j ''ᵁ U)).map (inclusion σ))).mp inferInstance) h'

theorem chartInclusion_range {S : Scheme.{u}} (j : S ⟶ C) [IsOpenImmersion j]
    (U : S.affineOpens) : Set.range ((chartInclusion σ j).app U.1) =
      {r : Γ(S, U.1) | r ∈ (σ.ker.comap j).ideal U} := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  ext r
  constructor
  · rintro ⟨a, rfl⟩
    change (j.appIso U.1).inv ((chartInclusion σ j).app U.1 a) ∈
      σ.ker.ideal ⟨j ''ᵁ U.1, U.2.image_of_isOpenImmersion j⟩
    rw [chartInclusion_app, Iso.hom_inv_id_apply]
    have h : (inclusion σ).app (j ''ᵁ U.1) a ∈ Set.range ((inclusion σ).app (j ''ᵁ U.1)) :=
      ⟨a, rfl⟩
    rwa [inclusion_range σ ⟨_, U.2.image_of_isOpenImmersion j⟩] at h
  · intro h
    change (j.appIso U.1).inv r ∈ σ.ker.ideal ⟨j ''ᵁ U.1, U.2.image_of_isOpenImmersion j⟩ at h
    have h' : (j.appIso U.1).inv r ∈ Set.range ((inclusion σ).app (j ''ᵁ U.1)) := by
      rwa [inclusion_range σ ⟨_, U.2.image_of_isOpenImmersion j⟩]
    obtain ⟨a, ha⟩ := h'
    exact ⟨a, by rw [chartInclusion_app, ha, Iso.inv_hom_id_apply]⟩

section PrincipalChart
variable {S : Scheme.{u}} [IsAffine S] (j : S ⟶ C) [IsOpenImmersion j]
  (q : Γ(S, ⊤))
  (hq : (σ.ker.comap j).ideal ⟨⊤, isAffineOpen_top S⟩ = Ideal.span {q})
  (hr : IsRegular q)

include hq in
theorem principalChartGenerator_exists : ∃ s : Γ(chartIdeal σ j, ⊤),
    (chartInclusion σ j).app ⊤ s = q := by
  change q ∈ Set.range ((chartInclusion σ j).app ⊤)
  rw [chartInclusion_range σ j
    ⟨⊤, isAffineOpen_top (S)⟩, hq]
  exact Ideal.subset_span (Set.mem_singleton _)

def principalChartGenerator : Γ(chartIdeal σ j, ⊤) :=
  (principalChartGenerator_exists σ j q hq).choose

@[simp] theorem principalChartGenerator_inclusion :
    (chartInclusion σ j).app ⊤ (principalChartGenerator σ j q hq) =
      q := (principalChartGenerator_exists σ j q hq).choose_spec

def principalChartGeneratorSections : (chartIdeal σ j).sections :=
  (chartIdeal σ j).val.sectionsMk (fun U =>
    (chartIdeal σ j).presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
      (principalChartGenerator σ j q hq)) (by
      intro U V f
      change (chartIdeal σ j).presheaf.map f
        ((chartIdeal σ j).presheaf.map (homOfLE le_top).op _) = _
      rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp]
      rfl)

/-- The actual multiplication map into the original kernel, with no local-free input. -/
def principalChartKernelMap : SheafOfModules.unit S.ringCatSheaf ⟶ chartIdeal σ j :=
  (chartIdeal σ j).unitHomEquiv.symm (principalChartGeneratorSections σ j q hq)

theorem principalChartKernelMap_inclusion (U : S.Opens)
    (r : Γ(S, U)) :
    (chartInclusion σ j).app U
        ((principalChartKernelMap σ j q hq).val.app (op U) r) =
      r * S.presheaf.map (homOfLE le_top).op q := by
  change (chartInclusion σ j).app U
    (r • (chartIdeal σ j).presheaf.map (homOfLE le_top).op
      (principalChartGenerator σ j q hq)) = _
  rw [Scheme.Modules.Hom.app_smul]
  have h := ConcreteCategory.congr_hom
    ((chartInclusion σ j).mapPresheaf.naturality
      (homOfLE (show U ≤ ⊤ from le_top)).op) (principalChartGenerator σ j q hq)
  change r * _ = r * _
  congr 1
  exact h.trans (congrArg (S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op)
    (principalChartGenerator_inclusion σ j q hq))

include hr in
theorem principalChartKernelMap_basicOpen_bijective (f : Γ(S, ⊤)) :
    Function.Bijective ((principalChartKernelMap σ j q hq).val.app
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
    have h' := congrArg ((chartInclusion σ j).app U) h
    change (chartInclusion σ j).app U
        ((principalChartKernelMap σ j q hq).val.app (op U) a) =
      (chartInclusion σ j).app U
        ((principalChartKernelMap σ j q hq).val.app (op U) b) at h'
    rw [principalChartKernelMap_inclusion, principalChartKernelMap_inclusion] at h'
    exact h'
  · intro s
    let a : Γ(S, U) := (chartInclusion σ j).app U s
    have hs : a ∈
        (σ.ker.comap j).ideal
          (S.affineBasicOpen
            (U := ⟨⊤, isAffineOpen_top (S)⟩) f) := by
      have he := chartInclusion_range σ j
        (S.affineBasicOpen
          (U := ⟨⊤, isAffineOpen_top (S)⟩) f)
      exact (Set.ext_iff.mp he a).mp ⟨s, rfl⟩
    rw [← Scheme.IdealSheafData.map_ideal_basicOpen _
      ⟨⊤, isAffineOpen_top (S)⟩ f, hq,
      Ideal.map_span, Set.image_singleton] at hs
    obtain ⟨r, he⟩ : ∃ r : Γ(S, U), a =
        S.presheaf.map (homOfLE le_top).op q * r :=
      Ideal.mem_span_singleton.mp hs
    refine ⟨r, chartInclusion_injective σ j U ?_⟩
    rw [principalChartKernelMap_inclusion]
    change r * _ = a
    rw [he, mul_comm]

include hr in
theorem principalChartKernelMap_isIso : IsIso (principalChartKernelMap σ j q hq) := by
  apply (isIso_iff_of_reflects_iso _ (Scheme.Modules.toPresheaf (S))).mp
  have h : IsIso ((SheafOfModules.toSheaf S.ringCatSheaf).map
      (principalChartKernelMap σ j q hq)) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (isBasis_basicOpen (S))
    intro f
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (principalChartKernelMap_basicOpen_bijective σ j q hq hr f)
  change IsIso ((sheafToPresheaf (Opens.grothendieckTopology
    (S)) AddCommGrpCat).map
      ((SheafOfModules.toSheaf S.ringCatSheaf).map (principalChartKernelMap σ j q hq)))
  infer_instance

/-- Actual local trivialization of the original kernel on a proved principal affine chart. -/
def principalChartKernelIso : SheafOfModules.unit S.ringCatSheaf ≅ chartIdeal σ j := by
  let := principalChartKernelMap_isIso σ j q hq hr
  exact asIso (principalChartKernelMap σ j q hq)

end PrincipalChart

/-- The actual ring-theoretic I/I² is exactly the canonical quotient tensor of the ideal. -/
def quotientTensorCotangent (R : Type u) [CommRing R] (I : Ideal R) :
    ((R ⧸ I) ⊗[R] I) ≃ₗ[R] I.Cotangent := TensorProduct.quotTensorEquivQuotSMul I I

@[simp] theorem quotientTensorCotangent_generator (R : Type u) [CommRing R]
    (I : Ideal R) (a : I) :
    quotientTensorCotangent R I (1 ⊗ₜ[R] a) = I.toCotangent a :=
  TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I a

end WP.Geometry.SectionConormal

namespace WP.Geometry.GlobalConormal
open GlobalFourMarked SectionConormal ProjectiveNodeComponents
variable (K : Type) [Field K]

instance sectionMap_closed (j : Fin 4) : IsClosedImmersion (sectionMap K j) := by
  let : IsClosedImmersion (sectionMap K j ≫ projection K) := by
    rw [sectionMap_section]
    infer_instance
  exact IsClosedImmersion.of_comp (sectionMap K j) (projection K)

abbrev singleIdeal (j : Fin 4) := ideal (sectionMap K j)
abbrev singleInclusion (j : Fin 4) := inclusion (sectionMap K j)
abbrev psiCandidate (j : Fin 4) := conormal (sectionMap K j)

@[reassoc (attr := simp)] theorem singleInclusion_evaluation (j : Fin 4) :
    singleInclusion K j ≫ evaluation (sectionMap K j) = 0 := inclusion_evaluation _

theorem singleIdeal_range (j : Fin 4) (U : (Total K).affineOpens) :
    Set.range ((singleInclusion K j).app U.1) =
      {r : Γ(Total K, U.1) | r ∈ (sectionMap K j).ker.ideal U} := inclusion_range _ _

end WP.Geometry.GlobalConormal
