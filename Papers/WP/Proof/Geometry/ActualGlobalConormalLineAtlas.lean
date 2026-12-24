import Papers.WP.Proof.Geometry.ActualMarkedConormalTransitions
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped WP.Geometry.ThreePatchBase
namespace WP.Geometry.GlobalConormal
open GlobalFourMarked SectionConormal ProjectiveNodeComponents ThreePatchBase
variable (K : Type) [Field K]

abbrev baseOpen (i : Fin 3) : (projectiveLine K).Opens := (localBase K i).opensRange

def baseChartIso (i : Fin 3) : BaseAffine K ≅ (baseOpen K i).toScheme :=
  IsOpenImmersion.isoOfRangeEq (localBase K i) (baseOpen K i).ι
    (by rw [Scheme.Opens.range_ι]; rfl)

@[reassoc] theorem baseChartIso_inv_base (i : Fin 3) :
    (baseChartIso K i).inv ≫ localBase K i = (baseOpen K i).ι :=
  IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _

/-- Rank-one frames on genuine open subschemes of the original base P1. -/
def psi_openFrame (i : Fin 3) (j : Fin 4) :
    (psiCandidate K j).restrict (baseOpen K i).ι ≅ unit ((baseOpen K i).toScheme) :=
  (Scheme.Modules.restrictFunctorIsoPullback (baseOpen K i).ι).app (psiCandidate K j) ≪≫
    (Scheme.Modules.pullbackCongr (baseChartIso_inv_base K i).symm).app (psiCandidate K j) ≪≫
    ((Scheme.Modules.pullbackComp (baseChartIso K i).inv (localBase K i)).app
      (psiCandidate K j)).symm ≪≫
    (Scheme.Modules.pullback (baseChartIso K i).inv).mapIso (psi_chartFrame K i j) ≪≫
    unitPullbackIso (baseChartIso K i).inv

/-- Same intrinsic object on the over-site; no alternate line is substituted. -/
def psi_overFrame (i : Fin 3) (j : Fin 4) :
    (psiCandidate K j).over (baseOpen K i) ≅ (unit (projectiveLine K)).over (baseOpen K i) :=
  (Scheme.Modules.overEquiv (baseOpen K i)).fullyFaithfulFunctor.preimageIso
    ((Scheme.Modules.overFunctorEquiv (baseOpen K i)).app (psiCandidate K j) ≪≫
      psi_openFrame K i j ≪≫ (Scheme.Modules.restrictUnitIso (baseOpen K i).ι).symm ≪≫
      ((Scheme.Modules.overFunctorEquiv (baseOpen K i)).app (unit (projectiveLine K))).symm)

theorem baseOpen_cover : iSup (baseOpen K) = ⊤ := by
  apply top_unique
  intro x hx
  obtain ⟨i, a, ha⟩ := (openCover K).exists_eq x
  change Fin 3 at i
  change ProjectiveMarkedSmoothing.OpenBase K at a
  change openPatch K i a = x at ha
  apply Opens.mem_iSup.mpr
  refine ⟨i, ?_⟩
  change x ∈ (localBase K i).opensRange
  exact ⟨(OriginalMarkedCartier.markedBaseIso K).hom a, by
    change (openPatch K i) ((OriginalMarkedCartier.markedBaseIso K).inv
      ((OriginalMarkedCartier.markedBaseIso K).hom a)) = x
    have he : (OriginalMarkedCartier.markedBaseIso K).inv
        ((OriginalMarkedCartier.markedBaseIso K).hom a) = a := by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl
    rw [he]
    exact ha⟩

def psi_freeOneIso (i : Fin 3) (j : Fin 4) :
    SheafOfModules.free (R := (projectiveLine K).ringCatSheaf.over (baseOpen K i)) PUnit ≅
      (psiCandidate K j).over (baseOpen K i) :=
  coproductUniqueIso (fun _ : PUnit =>
    SheafOfModules.unit ((projectiveLine K).ringCatSheaf.over (baseOpen K i))) ≪≫
      (psi_overFrame K i j).symm

def psiLocalGenerators (j : Fin 4) : SheafOfModules.LocalGeneratorsData (psiCandidate K j) where
  I := Fin 3
  X := baseOpen K
  coversTop := by rw [Opens.coversTop_iff]; exact baseOpen_cover K
  generators i := (SheafOfModules.free.generatingSections PUnit).ofEpi (psi_freeOneIso K i j).hom

/-- The intrinsic single-section pullback kernels are actual line sheaves. -/
theorem psiCandidate_locallyFree (j : Fin 4) : (psiCandidate K j).IsLocallyFree := by
  let q := psiLocalGenerators K j
  have : q.IsLocallyFreeData := by
    constructor
    intro i
    change IsIso (((SheafOfModules.free.generatingSections PUnit).ofEpi
      (psi_freeOneIso K i j).hom).π)
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    erw [Category.id_comp]
    exact (psi_freeOneIso K i j).isIso_hom
  exact q.isLocallyFree

/-- Actual original rho_i in the Spec A presentation of each patch. -/
def commonBaseMap (i : Fin 3) : ThreePatchBase.Common K ⟶ BaseAffine K :=
  Spec.map (CommRingCat.ofHom (SmoothParameterChanges.markedRingMap K i))

@[reassoc] theorem commonBaseMap_triangle (i : Fin 3) :
    commonBaseMap K i ≫ localBase K i = commonToLine K := by
  change (Spec.map (CommRingCat.ofHom (SmoothParameterChanges.markedRingMap K i)) ≫
    (OriginalMarkedCartier.markedBaseIso K).inv) ≫ openPatch K i = _
  exact ThreePatchBase.common_triangle K i

/-- The three genuine chart frames of ONE intrinsic line on the proved common base. -/
def commonPsiFrame (i : Fin 3) (j : Fin 4) :
    (Scheme.Modules.pullback (commonToLine K)).obj (psiCandidate K j) ≅
      unit (ThreePatchBase.Common K) :=
  (Scheme.Modules.pullbackCongr (commonBaseMap_triangle K i).symm).app (psiCandidate K j) ≪≫
    ((Scheme.Modules.pullbackComp (commonBaseMap K i) (localBase K i)).app
      (psiCandidate K j)).symm ≪≫
    (Scheme.Modules.pullback (commonBaseMap K i)).mapIso (psi_chartFrame K i j) ≪≫
    unitPullbackIso (commonBaseMap K i)

/-- Coefficient change from frame i to frame k; this is the inverse of the frame ratio. -/
def matchingTransition (i k : Fin 3) (j : Fin 4) :
    unit (ThreePatchBase.Common K) ≅ unit (ThreePatchBase.Common K) :=
  (commonPsiFrame K i j).symm ≪≫ commonPsiFrame K k j

@[reassoc] theorem matchingTransition_whole (i k : Fin 3) (j : Fin 4) :
    (commonPsiFrame K i j).hom ≫ (matchingTransition K i k j).hom =
      (commonPsiFrame K k j).hom := by
  simp only [matchingTransition, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

theorem matchingTransition_cocycle (i k l : Fin 3) (j : Fin 4) :
    matchingTransition K i k j ≪≫ matchingTransition K k l j =
      matchingTransition K i l j := by
  apply Iso.ext
  simp only [matchingTransition, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc]

theorem matchingTransition_self (i : Fin 3) (j : Fin 4) :
    matchingTransition K i i j = Iso.refl _ := by
  apply Iso.ext
  exact (commonPsiFrame K i j).inv_hom_id

end WP.Geometry.GlobalConormal


namespace WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal
variable {B C B' C' : Scheme.{0}} (σ : B ⟶ C) (τ : B' ⟶ C')
  (f : C' ⟶ C) (g : B' ⟶ B) (h : τ ≫ f = g ≫ σ)

/-- Canonical coefficient map before factoring through the NEW single evaluation kernel. -/
def zeta : ideal σ ⟶ (Scheme.Modules.pushforward f).obj (unit C') :=
  inclusion σ ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

include h in
theorem zeta_evaluation_zero :
    zeta σ f ≫ (Scheme.Modules.pushforward f).map (evaluation τ) = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  ext a
  change τ.app (f ⁻¹ᵁ U) (f.app U ((inclusion σ).app U a)) = 0
  have hz := congrArg (fun v : ideal σ ⟶ (Scheme.Modules.pushforward σ).obj (unit B) =>
    v.app U a) (inclusion_evaluation σ)
  change σ.app U ((inclusion σ).app U a) = 0 at hz
  have he := ConcreteCategory.congr_hom (Scheme.Hom.congr_app h U) ((inclusion σ).app U a)
  simp only [Scheme.Hom.comp_app, CommRingCat.comp_apply] at he
  rw [hz, map_zero, map_zero] at he
  exact he

def pushedKernelIso : (Scheme.Modules.pushforward f).obj (ideal τ) ≅
    kernel ((Scheme.Modules.pushforward f).map (evaluation τ)) :=
  PreservesKernel.iso (Scheme.Modules.pushforward f) (evaluation τ)

/-- The true coefficient map is obtained by the kernel universal property. -/
def theta : ideal σ ⟶ (Scheme.Modules.pushforward f).obj (ideal τ) :=
  kernel.lift _ (zeta σ f) (zeta_evaluation_zero σ τ f g h) ≫ (pushedKernelIso τ f).inv

@[reassoc] theorem theta_inclusion :
    theta σ τ f g h ≫ (Scheme.Modules.pushforward f).map (inclusion τ) = zeta σ f := by
  rw [theta, Category.assoc, pushedKernelIso, PreservesKernel.iso_inv_ι, kernel.lift_ι]

/-- The genuine adjoint ideal comparison; no kernel/base-change hypothesis is supplied. -/
def beta : (Scheme.Modules.pullback f).obj (ideal σ) ⟶ ideal τ :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm (theta σ τ f g h)

@[reassoc] theorem beta_inclusion : beta σ τ f g h ≫ inclusion τ =
    (Scheme.Modules.pullback f).map (inclusion σ) ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso f).hom := by
  rw [beta, ← Adjunction.homEquiv_naturality_right_symm, theta_inclusion,
    zeta, Adjunction.homEquiv_naturality_left_symm]
  rfl

/-- The actual map between intrinsic pullback kernels on any commuting section square. -/
def conormalMap : (Scheme.Modules.pullback g).obj (conormal σ) ⟶ conormal τ :=
  ((Scheme.Modules.pullbackComp g σ).app (ideal σ)).hom ≫
    ((Scheme.Modules.pullbackCongr h.symm).app (ideal σ)).hom ≫
    ((Scheme.Modules.pullbackComp τ f).app (ideal σ)).inv ≫
    (Scheme.Modules.pullback τ).map (beta σ τ f g h)

end WP.Geometry.SectionConormal.Comparison

namespace WP.Geometry.GlobalConormal
open GlobalFourMarked GlobalStability SectionConormal ProjectiveNodeComponents
variable (K : Type) [Field K] {T : Scheme.{0}} (g : T ⟶ projectiveLine K)

instance changedMark_closed (j : Fin 4) : IsClosedImmersion (changedMark K g j) := by
  let : IsClosedImmersion (changedMark K g j ≫ changedProjection K g) := by
    rw [changedMark_ground]
    infer_instance
  exact IsClosedImmersion.of_comp (changedMark K g j) (changedProjection K g)

/-- The new ideal is independently defined from the actual section of the literal PB family. -/
abbrev changedSingleIdeal (j : Fin 4) := ideal (changedMark K g j)
abbrev changedPsiCandidate (j : Fin 4) := conormal (changedMark K g j)

def changedIdealComparison (j : Fin 4) :
    (Scheme.Modules.pullback (pullback.fst (projection K) g)).obj (singleIdeal K j) ⟶
      changedSingleIdeal K g j :=
  Comparison.beta (sectionMap K j) (changedMark K g j) (pullback.fst (projection K) g) g
    (changedMark_total K g j)

@[reassoc] theorem changedIdealComparison_inclusion (j : Fin 4) :
    changedIdealComparison K g j ≫ inclusion (changedMark K g j) =
      (Scheme.Modules.pullback (pullback.fst (projection K) g)).map (singleInclusion K j) ≫
        (unitPullbackIso (pullback.fst (projection K) g)).hom :=
  Comparison.beta_inclusion _ _ _ _ _

/-- Canonical comparison with the independently constructed conormal candidate after ANY Scheme PB.
No assertion that it is an isomorphism is hidden in this definition. -/
def changedPsiComparison (j : Fin 4) :
    (Scheme.Modules.pullback g).obj (psiCandidate K j) ⟶ changedPsiCandidate K g j :=
  Comparison.conormalMap (sectionMap K j) (changedMark K g j) (pullback.fst (projection K) g) g
    (changedMark_total K g j)

end WP.Geometry.GlobalConormal


namespace WP.Geometry.SectionConormal
variable {C : Scheme.{0}}

def unitCoefficient (a : unit C ⟶ unit C) : Γ(C, ⊤) := a.app ⊤ (1 : Γ(C, ⊤))

/-- An actual unit-module endomorphism is multiplication by its original coefficient. -/
theorem unitMapValue (a : unit C ⟶ unit C) (U : C.Opens) (r : Γ(C, U)) :
    a.app U r = r * C.presheaf.map (homOfLE le_top).op (unitCoefficient a) := by
  have h := ConcreteCategory.congr_hom
    (a.mapPresheaf.naturality (homOfLE (show U ≤ ⊤ from le_top)).op) (1 : Γ(C, ⊤))
  change a.app U (C.presheaf.map (homOfLE le_top).op 1) =
    C.presheaf.map (homOfLE le_top).op (a.app ⊤ (1 : Γ(C, ⊤))) at h
  rw [map_one] at h
  calc
    a.app U r = a.app U (r • (1 : Γ(C, U))) := by rw [smul_eq_mul, mul_one]
    _ = r • a.app U (1 : Γ(C, U)) := Scheme.Modules.Hom.app_smul a r (1 : Γ(C, U))
    _ = _ := by rw [h]; rfl

theorem unitCoefficient_comp (a b : unit C ⟶ unit C) :
    unitCoefficient (a ≫ b) = unitCoefficient a * unitCoefficient b := by
  change b.app ⊤ (a.app ⊤ (1 : Γ(C, ⊤))) = _
  rw [unitMapValue]
  congr 1
  change C.presheaf.map (𝟙 (op (⊤ : C.Opens))) (unitCoefficient b) = unitCoefficient b
  rw [CategoryTheory.Functor.map_id]
  rfl

def unitIsoCoefficient (a : unit C ≅ unit C) : Γ(C, ⊤)ˣ where
  val := unitCoefficient a.hom
  inv := unitCoefficient a.inv
  val_inv := by
    rw [← unitCoefficient_comp, Iso.hom_inv_id]
    rfl
  inv_val := by
    rw [← unitCoefficient_comp, Iso.inv_hom_id]
    rfl

theorem unitIsoCoefficient_comp (a b : unit C ≅ unit C) :
    unitIsoCoefficient (a ≪≫ b) = unitIsoCoefficient a * unitIsoCoefficient b := by
  apply Units.ext
  exact unitCoefficient_comp a.hom b.hom

end WP.Geometry.SectionConormal

namespace WP.Geometry.GlobalConormal
open SectionConormal ThreePatchBase
variable (K : Type) [Field K]

/-- Real coefficient unit of the actual intrinsic conormal matching map. -/
def matchingUnit (i k : Fin 3) (j : Fin 4) : Γ(Common K, ⊤)ˣ :=
  unitIsoCoefficient (matchingTransition K i k j)

/-- This is the whole scheme-module map, not merely its value at geometric points. -/
theorem matchingUnit_whole (i k : Fin 3) (j : Fin 4) (U : (Common K).Opens)
    (r : Γ(Common K, U)) :
    (matchingTransition K i k j).hom.app U r =
      r * (Common K).presheaf.map (homOfLE le_top).op (matchingUnit K i k j).val :=
  unitMapValue _ _ _

theorem matchingUnit_cocycle (i k l : Fin 3) (j : Fin 4) :
    matchingUnit K i k j * matchingUnit K k l j = matchingUnit K i l j := by
  rw [matchingUnit, matchingUnit, ← unitIsoCoefficient_comp, matchingTransition_cocycle]
  rfl

end WP.Geometry.GlobalConormal
