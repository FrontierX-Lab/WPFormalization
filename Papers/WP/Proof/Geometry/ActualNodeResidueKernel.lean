import Papers.WP.Proof.Geometry.NodePoleResidueExact
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry WP.Geometry.ConicNativeExt WP.Geometry.NodeBalancedDifferentials
open WP.Geometry.NodalExtRosenlicht WP.Geometry.NodeResidueExact
namespace WP.Geometry.ActualNodeResidueKernel

/-- The actual restriction of a linear map along a given ring homomorphism. -/
def reindexedMap {A B : Type*} [CommRing A] [CommRing B]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module B M] [Module B N]
    (e : A →+* B) (f : M →ₗ[B] N) :
    letI : Module A M := Module.compHom M e
    letI : Module A N := Module.compHom N e
    M →ₗ[A] N := by
  letI : Module A M := Module.compHom M e
  letI : Module A N := Module.compHom N e
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun a m => f.map_smul (e a) m }

variable (K L : Type) [Field K] [Field L] (ρ : Polynomial K →+* L)
    (h0 : GeneralFieldFibre.scalarValue K L ρ = 0)

/-- Independent all-pole-pairs, with the SAME actual literal-fibre node ring action. -/
def fieldPoleModule : ModuleCat (fieldNativeRing K L ρ 2) :=
  letI : Module (fieldNativeRing K L ρ 2) (PolePairs L) :=
    Module.compHom (PolePairs L) (fieldNodeRingEquiv K L ρ h0).toRingHom
  ModuleCat.of (fieldNativeRing K L ρ 2) (PolePairs L)

/-- The actual residual-field module on the same node, not a cohomological trace target. -/
def fieldOriginModule : ModuleCat (fieldNativeRing K L ρ 2) :=
  letI : Module (fieldNativeRing K L ρ 2) (originModule L) :=
    Module.compHom (originModule L) (fieldNodeRingEquiv K L ρ h0).toRingHom
  ModuleCat.of (fieldNativeRing K L ρ 2) (originModule L)

def fieldInclusion : fieldBalancedModule K L ρ h0 →ₗ[fieldNativeRing K L ρ 2]
    fieldPoleModule K L ρ h0 :=
  reindexedMap (M := BalancedForms L) (N := PolePairs L)
    (fieldNodeRingEquiv K L ρ h0).toRingHom (balancedInclusion L)

/-- The sum is induced by the actual residues of both original normalization branches. -/
def fieldResidue : fieldPoleModule K L ρ h0 →ₗ[fieldNativeRing K L ρ 2]
    fieldOriginModule K L ρ h0 :=
  reindexedMap (M := PolePairs L) (N := originModule L)
    (fieldNodeRingEquiv K L ρ h0).toRingHom (sumResidue L)

theorem fieldResidue_apply (ω : fieldPoleModule K L ρ h0) :
    fieldResidue K L ρ h0 ω = laurentResidue L ω.val.1 + laurentResidue L ω.val.2 := rfl

theorem field_exact : Function.Exact (fieldInclusion K L ρ h0) (fieldResidue K L ρ h0) :=
  residue_exact L

theorem fieldInclusion_injective : Function.Injective (fieldInclusion K L ρ h0) :=
  balancedInclusion_injective L

theorem fieldResidue_surjective : Function.Surjective (fieldResidue K L ρ h0) :=
  sumResidue_surjective L

theorem field_comp_zero : (fieldResidue K L ρ h0).comp (fieldInclusion K L ρ h0) = 0 := by
  ext ω
  exact residue_balance L ω

def fieldInclusionHom : fieldBalancedModule K L ρ h0 ⟶ fieldPoleModule K L ρ h0 :=
  { hom' := fieldInclusion K L ρ h0 }

def fieldResidueHom : fieldPoleModule K L ρ h0 ⟶ fieldOriginModule K L ρ h0 :=
  { hom' := fieldResidue K L ρ h0 }

theorem field_hom_comp_zero : fieldInclusionHom K L ρ h0 ≫ fieldResidueHom K L ρ h0 = 0 :=
  ModuleCat.hom_ext (field_comp_zero K L ρ h0)

def fieldComplex : ShortComplex (ModuleCat (fieldNativeRing K L ρ 2)) :=
  ShortComplex.mk (fieldInclusionHom K L ρ h0) (fieldResidueHom K L ρ h0)
    (field_hom_comp_zero K L ρ h0)

theorem field_shortExact : (fieldComplex K L ρ h0).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
      (field_exact K L ρ h0)
  · exact (ModuleCat.mono_iff_injective _).mpr (fieldInclusion_injective K L ρ h0)
  · exact (ModuleCat.epi_iff_surjective _).mpr (fieldResidue_surjective K L ρ h0)

def fieldPoleSheaf : (Spec (fieldNativeRing K L ρ 2)).Modules :=
  (tilde.functor (fieldNativeRing K L ρ 2)).obj (fieldPoleModule K L ρ h0)

def fieldOriginSheaf : (Spec (fieldNativeRing K L ρ 2)).Modules :=
  (tilde.functor (fieldNativeRing K L ρ 2)).obj (fieldOriginModule K L ρ h0)

/-- Map the already constructed REAL module short complex; no exactness is assumed here. -/
def fieldSheafComplex : ShortComplex (Spec (fieldNativeRing K L ρ 2)).Modules :=
  (fieldComplex K L ρ h0).map (tilde.functor (fieldNativeRing K L ρ 2))

def fieldInclusionSheaf : fieldBalancedSheaf K L ρ h0 ⟶ fieldPoleSheaf K L ρ h0 :=
  (fieldSheafComplex K L ρ h0).f

def fieldResidueSheaf : fieldPoleSheaf K L ρ h0 ⟶ fieldOriginSheaf K L ρ h0 :=
  (fieldSheafComplex K L ρ h0).g

theorem field_sheaf_comp_zero :
    fieldInclusionSheaf K L ρ h0 ≫ fieldResidueSheaf K L ρ h0 = 0 :=
  (fieldSheafComplex K L ρ h0).zero

/-- The independent kernel of the true pole-pair residue map on the SAME actual node Spec. -/
def fieldResidueKernel : (Spec (fieldNativeRing K L ρ 2)).Modules :=
  kernel (fieldResidueSheaf K L ρ h0)

/-- The canonical comparison is a genuine kernel lift of the actual balanced inclusion. -/
def balancedToKernel : fieldBalancedSheaf K L ρ h0 ⟶ fieldResidueKernel K L ρ h0 :=
  kernel.lift (fieldResidueSheaf K L ρ h0) (fieldInclusionSheaf K L ρ h0)
    (field_sheaf_comp_zero K L ρ h0)

theorem balancedToKernel_inclusion :
    balancedToKernel K L ρ h0 ≫ kernel.ι (fieldResidueSheaf K L ρ h0) =
      fieldInclusionSheaf K L ρ h0 := kernel.lift_ι _ _ _

/-- Affine sections, carrying the true action of the original affine coordinate ring. -/
def affineSections (R : CommRingCat) (U : (Spec R).Opens) :
    (Spec R).Modules ⥤ ModuleCat R :=
  modulesSpecToSheaf ⋙ TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (op U)

instance affineSections_preservesFiniteLimits (R : CommRingCat) (U : (Spec R).Opens) :
    PreservesFiniteLimits (affineSections R U) := by
  have : PreservesLimits (Scheme.Modules.toPresheaf (Spec R)) := inferInstance
  have : PreservesLimits ((evaluation (Spec R).Opensᵒᵖ Ab).obj (op U)) := inferInstance
  have : PreservesFiniteLimits (affineSections R U ⋙ forget₂ (ModuleCat R) Ab) := by
    change PreservesFiniteLimits
      (Scheme.Modules.toPresheaf (Spec R) ⋙ (evaluation _ Ab).obj (op U))
    have : PreservesLimits
        (Scheme.Modules.toPresheaf (Spec R) ⋙ (evaluation _ Ab).obj (op U)) :=
      comp_preservesLimits _ _
    exact PreservesLimits.preservesFiniteLimits _
  exact preservesFiniteLimits_of_reflects_of_preserves
    (affineSections R U) (forget₂ (ModuleCat R) Ab)

instance affineSections_additive (R : CommRingCat) (U : (Spec R).Opens) :
    (affineSections R U).Additive where
  map_add := by intros; rfl

/-- The actual tilde arrow on D(r) is the canonical localization of the original module map. -/
theorem tilde_basicOpen_map {R : CommRingCat} {M N : ModuleCat R} (f : M ⟶ N) (r : R) :
    ((affineSections R (PrimeSpectrum.basicOpen r)).map ((tilde.functor R).map f)).hom =
      IsLocalizedModule.map (Submonoid.powers r) (tilde.toOpen M (PrimeSpectrum.basicOpen r)).hom
        (tilde.toOpen N (PrimeSpectrum.basicOpen r)).hom f.hom := by
  apply IsLocalizedModule.ext (Submonoid.powers r)
    (tilde.toOpen M (PrimeSpectrum.basicOpen r)).hom
    (IsLocalizedModule.map_units (tilde.toOpen N (PrimeSpectrum.basicOpen r)).hom)
  ext m
  exact (ConcreteCategory.congr_hom (tilde.toOpen_map_app f (PrimeSpectrum.basicOpen r)) m).trans
    (IsLocalizedModule.map_apply (Submonoid.powers r)
      (tilde.toOpen M (PrimeSpectrum.basicOpen r)).hom
      (tilde.toOpen N (PrimeSpectrum.basicOpen r)).hom f.hom m).symm

/-- Exactness on every genuine basic open, with the ORIGINAL tilde arrows. -/
theorem field_basicOpen_exact (r : fieldNativeRing K L ρ 2) :
    Function.Exact
      (((affineSections (fieldNativeRing K L ρ 2)
        (PrimeSpectrum.basicOpen r)).map (fieldInclusionSheaf K L ρ h0)).hom)
      (((affineSections (fieldNativeRing K L ρ 2)
        (PrimeSpectrum.basicOpen r)).map (fieldResidueSheaf K L ρ h0)).hom) := by
  change Function.Exact
    (((affineSections _ (PrimeSpectrum.basicOpen r)).map
      ((tilde.functor (fieldNativeRing K L ρ 2)).map (fieldInclusionHom K L ρ h0))).hom)
    (((affineSections _ (PrimeSpectrum.basicOpen r)).map
      ((tilde.functor (fieldNativeRing K L ρ 2)).map (fieldResidueHom K L ρ h0))).hom)
  rw [tilde_basicOpen_map, tilde_basicOpen_map]
  exact IsLocalizedModule.map_exact (Submonoid.powers r)
    (tilde.toOpen (fieldBalancedModule K L ρ h0) (PrimeSpectrum.basicOpen r)).hom
    (tilde.toOpen (fieldPoleModule K L ρ h0) (PrimeSpectrum.basicOpen r)).hom
    (tilde.toOpen (fieldOriginModule K L ρ h0) (PrimeSpectrum.basicOpen r)).hom
    (fieldInclusion K L ρ h0) (fieldResidue K L ρ h0) (field_exact K L ρ h0)

theorem field_basicOpen_inclusion_injective (r : fieldNativeRing K L ρ 2) :
    Function.Injective
      (((affineSections (fieldNativeRing K L ρ 2)
        (PrimeSpectrum.basicOpen r)).map (fieldInclusionSheaf K L ρ h0)).hom) := by
  change Function.Injective
    (((affineSections _ (PrimeSpectrum.basicOpen r)).map
      ((tilde.functor (fieldNativeRing K L ρ 2)).map (fieldInclusionHom K L ρ h0))).hom)
  rw [tilde_basicOpen_map]
  exact IsLocalizedModule.map_injective (Submonoid.powers r)
    (tilde.toOpen (fieldBalancedModule K L ρ h0) (PrimeSpectrum.basicOpen r)).hom
    (tilde.toOpen (fieldPoleModule K L ρ h0) (PrimeSpectrum.basicOpen r)).hom
    (fieldInclusion K L ρ h0) (fieldInclusion_injective K L ρ h0)

/-- The comparison is an isomorphism on every actual D(r), using TRUE localization exactness. -/
theorem balancedToKernel_basicOpen_isIso (r : fieldNativeRing K L ρ 2) :
    IsIso ((affineSections (fieldNativeRing K L ρ 2) (PrimeSpectrum.basicOpen r)).map
      (balancedToKernel K L ρ h0)) := by
  let F := affineSections (fieldNativeRing K L ρ 2) (PrimeSpectrum.basicOpen r)
  let i := fieldInclusionSheaf K L ρ h0
  let g := fieldResidueSheaf K L ρ h0
  let hs := ModuleCat.isLimitKernelFork (F.map i) (F.map g)
    (field_basicOpen_exact K L ρ h0 r) (field_basicOpen_inclusion_injective K L ρ h0 r)
  let ht := KernelFork.mapIsLimit _ (kernelIsKernel g) F
  let e := hs.conePointUniqueUpToIso ht
  have he : e.hom = F.map (balancedToKernel K L ρ h0) := by
    apply Fork.IsLimit.hom_ext ht
    change e.hom ≫ F.map (kernel.ι g) =
      F.map (balancedToKernel K L ρ h0) ≫ F.map (kernel.ι g)
    calc
      _ = F.map i := hs.conePointUniqueUpToIso_hom_comp ht WalkingParallelPair.zero
      _ = _ := by rw [← Functor.map_comp, balancedToKernel_inclusion]
  rw [← he]
  infer_instance

/-- Basic-open comparison upgrades to the SAME independent kernel sheaf on all opens. -/
instance balancedToKernel_isIso : IsIso (balancedToKernel K L ρ h0) := by
  have : (modulesSpecToSheaf (R := fieldNativeRing K L ρ 2)).ReflectsIsomorphisms :=
    SpecModulesToSheafFullyFaithful.reflectsIsomorphisms
  have : IsIso (modulesSpecToSheaf.map (balancedToKernel K L ρ h0)) := by
    refine TopCat.Sheaf.isIso_iff_isIso_basis PrimeSpectrum.isBasis_basic_opens (fun r => ?_)
    exact balancedToKernel_basicOpen_isIso K L ρ h0 r
  exact isIso_of_reflects_iso (balancedToKernel K L ρ h0) modulesSpecToSheaf

def fieldBalancedKernelIso : fieldBalancedSheaf K L ρ h0 ≅ fieldResidueKernel K L ρ h0 :=
  asIso (balancedToKernel K L ρ h0)

/-- Actual W on the same native node chart is the INDEPENDENT all-open residue kernel. -/
def actualWNodeKernelIso :
    (actualFibreExtLine K L ρ (nodeAwayOne K L ρ h0)).restrict (fieldNativeChart K L ρ 2) ≅
      fieldResidueKernel K L ρ h0 :=
  actualWNodeRosenlichtIso K L ρ h0 ≪≫ fieldBalancedKernelIso K L ρ h0

theorem actualWNodeKernelIso_triangle :
    (actualWNodeKernelIso K L ρ h0).hom ≫ kernel.ι (fieldResidueSheaf K L ρ h0) =
      (actualWNodeRosenlichtIso K L ρ h0).hom ≫ fieldInclusionSheaf K L ρ h0 := by
  rw [show (actualWNodeKernelIso K L ρ h0).hom =
    (actualWNodeRosenlichtIso K L ρ h0).hom ≫ balancedToKernel K L ρ h0 from rfl,
    Category.assoc, balancedToKernel_inclusion]

/-- The new independent-kernel identification retains the SAME original beta/kappa/stock chi. -/
theorem actualWNodeKernelIso_resolution :
    (actualWNodeKernelIso K L ρ h0).hom ≫ kernel.ι (fieldResidueSheaf K L ρ h0) =
      (NativeExtWhole.actualFibreChartKappa K L ρ (nodeAwayOne K L ρ h0) 2).hom ≫
      (Scheme.Modules.pullback (Spec.map (fieldNativeBaseMap K L ρ (nodeAwayOne K L ρ h0) 2))).map
        (nativeAtlasExtIso K 2).hom ≫
      NativeExtWhole.actualFieldExtSheafHom K L ρ (nodeAwayOne K L ρ h0) 2 ≫
      (stockExtRosenlichtSheafIso K L ρ h0).hom ≫ fieldInclusionSheaf K L ρ h0 := by
  calc
    _ = (actualWNodeRosenlichtIso K L ρ h0).hom ≫ fieldInclusionSheaf K L ρ h0 :=
      actualWNodeKernelIso_triangle K L ρ h0
    _ = _ := by
      rw [actualWNodeRosenlichtIso_hom_eq_resolution]
      simp only [Category.assoc]

end WP.Geometry.ActualNodeResidueKernel
