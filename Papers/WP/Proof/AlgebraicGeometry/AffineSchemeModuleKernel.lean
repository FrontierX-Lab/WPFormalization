import Papers.WP.Proof.AlgebraicGeometry.AffineSectionEvaluationKernel
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-! The associated module of the actual evaluation kernel on an affine scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.SectionConormal
open scoped ModuleCat.Algebra

namespace WP.AlgebraicGeometry.MarkedCurves

section Localization

open LinearMap

variable {A M N M' N' : Type*} [CommRing A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup M'] [Module A M'] [AddCommGroup N'] [Module A N']
  (P : Submonoid A) (r : M →ₗ[A] M') (s : N →ₗ[A] N')
  (d : M →ₗ[A] N) (d' : M' →ₗ[A] N') (h : d' ∘ₗ r = s ∘ₗ d)

private def restrictKernel : ker d →ₗ[A] ker d' :=
  r.restrict (fun x hx => by
    change (d' ∘ₗ r) x = 0
    rw [LinearMap.congr_fun h x, LinearMap.comp_apply, mem_ker.mp hx, map_zero])

private theorem localizedKernel [IsLocalizedModule P r] [IsLocalizedModule P s] :
    IsLocalizedModule P (restrictKernel r s d d' h) := by
  constructor
  · intro a
    rw [Module.End.isUnit_iff]
    have hm : Function.Bijective (fun x : M' => (a : A) • x) :=
      (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units r a)
    have hn : Function.Injective (fun x : N' => (a : A) • x) :=
      ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units s a)).1
    constructor
    · intro x y he
      exact Subtype.ext (hm.injective (congrArg Subtype.val he))
    · intro y
      obtain ⟨x, hx⟩ := hm.surjective y.1
      change (a : A) • x = y.1 at hx
      have hxK : d' x = 0 := by
        apply hn
        change (a : A) • d' x = (a : A) • 0
        rw [← map_smul, hx, mem_ker.mp y.property, smul_zero]
      exact ⟨⟨x, hxK⟩, Subtype.ext hx⟩
  · intro y
    obtain ⟨⟨x, a⟩, hx⟩ := IsLocalizedModule.surj P r y.1
    have hzero : s (d x) = 0 := by
      change (s ∘ₗ d) x = 0
      rw [← h, LinearMap.comp_apply, ← hx, Submonoid.smul_def, map_smul, mem_ker.mp y.property, smul_zero]
    obtain ⟨b, hb⟩ := (IsLocalizedModule.eq_zero_iff P s).mp hzero
    have hbK : d ((b : A) • x) = 0 := by simpa only [Submonoid.smul_def, map_smul] using hb
    refine ⟨(⟨(b : A) • x, hbK⟩, b * a), Subtype.ext ?_⟩
    change ((b : A) * (a : A)) • y.1 = r ((b : A) • x)
    rw [mul_smul, ← Submonoid.smul_def a, hx, map_smul]
  · intro x y he
    have he' : r x.1 = r y.1 := congrArg Subtype.val he
    obtain ⟨a, ha⟩ := (IsLocalizedModule.eq_iff_exists P r).mp he'
    exact ⟨a, Subtype.ext ha⟩


include h in
private theorem localizedKernel_of_equiv [IsLocalizedModule P r] [IsLocalizedModule P s]
    {K K' : Type*} [AddCommGroup K] [Module A K] [AddCommGroup K'] [Module A K']
    (φ : K →ₗ[A] K') (e₀ : K ≃ₗ[A] ker d) (e₁ : K' ≃ₗ[A] ker d')
    (hφ : ∀ c, (e₁ (φ c)).val = r (e₀ c).val) : IsLocalizedModule P φ := by
  let k := restrictKernel r s d d' h
  have hk := localizedKernel P r s d d' h
  have he : φ = e₁.symm.toLinearMap ∘ₗ k ∘ₗ e₀.toLinearMap := by
    apply LinearMap.ext
    intro c
    apply e₁.injective
    change e₁ (φ c) = e₁ (e₁.symm (k (e₀ c)))
    rw [e₁.apply_symm_apply]
    exact Subtype.ext (hφ c)
  rw [he]
  exact (IsLocalizedModule.comp_iff_of_bijective_left P _ e₁.symm.bijective).mpr
    ((IsLocalizedModule.comp_iff_of_bijective_right P _ e₀.bijective).mpr hk)


end Localization

section Affine

universe u

variable {A : CommRingCat.{u}}

private abbrev affineModuleEvaluation (U : (Spec A).Opens) :
    (Spec A).Modules ⥤ ModuleCat A :=
  sections U ⋙ ModuleCat.restrictScalars
    ((Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.map U.leTop.op).hom

private abbrev affineModuleRestriction (M : (Spec A).Modules) (U : (Spec A).Opens) :=
  ((modulesSpecToSheaf.obj M).obj.map U.leTop.op).hom

private def affineModuleKernelEvaluation {M N : (Spec A).Modules} (d : M ⟶ N)
    (U : (Spec A).Opens) :
    (affineModuleEvaluation U).obj (kernel d) ≅
      ModuleCat.of A (((affineModuleEvaluation U).map d).hom.ker) :=
  PreservesKernel.iso (affineModuleEvaluation U) d ≪≫
    ModuleCat.kernelIsoKer ((affineModuleEvaluation U).map d)

private theorem affineModuleKernelEvaluation_apply {M N : (Spec A).Modules} (d : M ⟶ N)
    (U : (Spec A).Opens) (c : (affineModuleEvaluation U).obj (kernel d)) :
    ((affineModuleKernelEvaluation d U).hom c).val =
      (affineModuleEvaluation U).map (kernel.ι d) c := by
  have h : (affineModuleKernelEvaluation d U).hom ≫
      ModuleCat.ofHom (((affineModuleEvaluation U).map d).hom.ker.subtype) =
      (affineModuleEvaluation U).map (kernel.ι d) := by
    simp only [affineModuleKernelEvaluation, Iso.trans_hom, Category.assoc,
      ModuleCat.kernelIsoKer_hom_ker_subtype, PreservesKernel.iso_hom, kernelComparison_comp_ι]
  exact ConcreteCategory.congr_hom h c

set_option maxHeartbeats 450000 in
/-- Taking the actual sheaf kernel of affine localizing modules preserves
localization on every principal open. -/
theorem affineModuleKernel_isLocalizing {M N : (Spec A).Modules} (d : M ⟶ N)
    (hM : IsLocalizing (modulesSpecToSheaf.obj M)) (hN : IsLocalizing (modulesSpecToSheaf.obj N)) :
    IsLocalizing (modulesSpecToSheaf.obj (kernel d)) := by
  intro a
  let U : (Spec A).Opens := PrimeSpectrum.basicOpen a
  let P := Submonoid.powers a
  let r := affineModuleRestriction M U
  let s := affineModuleRestriction N U
  let d₀ := ((affineModuleEvaluation (⊤ : (Spec A).Opens)).map d).hom
  let d₁ := ((affineModuleEvaluation U).map d).hom
  have h : d₁ ∘ₗ r = s ∘ₗ d₀ := by
    exact congrArg ModuleCat.Hom.hom ((modulesSpecToSheaf.map d).hom.naturality U.leTop.op)
  let e₀ := (affineModuleKernelEvaluation d (⊤ : (Spec A).Opens)).toLinearEquiv
  let e₁ := (affineModuleKernelEvaluation d U).toLinearEquiv
  have : IsLocalizedModule P r := hM a
  have : IsLocalizedModule P s := hN a
  change IsLocalizedModule P (affineModuleRestriction (kernel d) U)
  refine localizedKernel_of_equiv P r s d₀ d₁ h (affineModuleRestriction (kernel d) U) e₀ e₁ ?_
  intro c
  have hn := ConcreteCategory.congr_hom
    ((modulesSpecToSheaf.map (kernel.ι d)).hom.naturality U.leTop.op) c
  change (affineModuleEvaluation U).map (kernel.ι d) (affineModuleRestriction (kernel d) U c) =
    r ((affineModuleEvaluation (⊤ : (Spec A).Opens)).map (kernel.ι d) c) at hn
  exact (affineModuleKernelEvaluation_apply d U _).trans
    (hn.trans (congrArg r (affineModuleKernelEvaluation_apply d ⊤ c).symm))

end Affine

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (ε : S →ₐ[R] R)

/-- The original sheaf of ideals of a genuine affine marked section is the
associated module of its independently evaluated augmentation ideal. -/
def affineSectionIdealAssociatedIso :
    tilde (ModuleCat.of S (RingHom.ker ε.toRingHom)) ≅
      ideal (Spec.map (CommRingCat.ofHom ε.toRingHom)) := by
  let X := Spec (CommRingCat.of S)
  let Y := Spec (CommRingCat.of R)
  let b := CommRingCat.ofHom ε.toRingHom
  let σ : Y ⟶ X := Spec.map b
  have hu : IsLocalizing (modulesSpecToSheaf.obj (unit X)) :=
    (isIso_fromTildeΓ_iff_isLocalizing (unit X)).mp inferInstance
  have hv : IsLocalizing (modulesSpecToSheaf.obj (unit Y)) :=
    (isIso_fromTildeΓ_iff_isLocalizing (unit Y)).mp inferInstance
  have hw := isLocalizing_pushforward_of_isLocalizing b hv
  have h := affineModuleKernel_isLocalizing (evaluation σ) hu hw
  have hi : IsIso (ideal σ).fromTildeΓ :=
    (isIso_fromTildeΓ_iff_isLocalizing (ideal σ)).mpr h
  exact (tilde.functor (CommRingCat.of S)).mapIso (affineSectionIdealGlobalSections ε).symm.toModuleIso ≪≫
    @asIso _ _ _ _ (ideal σ).fromTildeΓ hi

end WP.AlgebraicGeometry.MarkedCurves
