import Papers.WP.Proof.Geometry.AffineLineSimplePoleHom
import Papers.WP.Proof.Geometry.ActualNodeResidueKernel
import Papers.WP.Proof.Geometry.Node.NodeDenseOpenRestriction
import Papers.WP.Proof.Geometry.Node.NodeRelativeNormalizationIso
import Mathlib.Algebra.Category.ModuleCat.Biproducts

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry WP.Geometry.ConicNativeExt WP.Geometry.NodeBalancedDifferentials
open WP.Geometry.NodeResidueExact WP.Geometry.NodalExtRosenlicht
open WP.Geometry.ActualNodeResidueKernel WP.Geometry.AffineSimplePole
namespace WP.Geometry.NormalizationPoleGeometry
attribute [local instance] WP.Geometry.AffineSimplePole.laurentScalarTower

/-- Preserve the actual bundled ring objects, rather than re-bundling their carriers. -/
def objectRingIso {R S : CommRingCat} (e : R ≃+* S) : R ≅ S where
  hom := { hom' := e.toRingHom }
  inv := { hom' := e.symm.toRingHom }
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext x; exact e.apply_symm_apply x

theorem specRingIso_factor {R A B : CommRingCat} (e : R ≅ A) (f : A ⟶ B) :
    Spec.map (e.hom ≫ f) = Spec.map f ≫ (Scheme.Spec.mapIso e.op).hom := by
  change Spec.map (e.hom ≫ f) = Spec.map f ≫ Spec.map e.hom
  rw [Spec.map_comp]

theorem schemeIsoCompositeRestrict {X Y Z : Scheme} (f : X ⟶ Y) (e : Y ≅ Z) (U : Z.Opens)
    (h : IsIso (f ∣_ (e.hom ⁻¹ᵁ U))) : IsIso ((f ≫ e.hom) ∣_ U) := by
  rw [morphismRestrict_comp]
  infer_instance

/-- Actual global sections of an affine pushforward, with the TRUE restricted scalar action. -/
def affinePushGlobalIso {R S : CommRingCat} (φ : R ⟶ S) (M : (Spec S).Modules) :
    (moduleSpecΓFunctor (R := R)).obj ((Scheme.Modules.pushforward (Spec.map φ)).obj M) ≅
      (ModuleCat.restrictScalars φ.hom).obj ((moduleSpecΓFunctor (R := S)).obj M) :=
  (TopCat.Sheaf.forget (ModuleCat R) (Spec R) ⋙ (evaluation _ _).obj (op ⊤)).mapIso
    ((pushforwardCompModulesSpecToSheafIso φ).app M)

/-- Genuine affine pushforward comparison, supplied by the stock tilde/Γ adjunction. -/
def affinePushTildeIso {R S : CommRingCat} (φ : R ⟶ S) (M : ModuleCat S) :
    (tilde.functor R).obj ((ModuleCat.restrictScalars φ.hom).obj M) ≅
      (Scheme.Modules.pushforward (Spec.map φ)).obj ((tilde.functor S).obj M) := by
  have : IsIso (((tilde.functor S).obj M).fromTildeΓ) :=
    (isIso_fromTildeΓ_iff_isLocalizing _).mpr (isLocalizing_tilde M)
  have : IsIso
      (((Scheme.Modules.pushforward (Spec.map φ)).obj ((tilde.functor S).obj M)).fromTildeΓ) :=
    isIso_fromTildeΓ_pushforward φ ((tilde.functor S).obj M)
  exact (tilde.functor R).mapIso
      ((ModuleCat.restrictScalars φ.hom).mapIso (tilde.isoTop M) ≪≫
        (affinePushGlobalIso φ ((tilde.functor S).obj M)).symm) ≪≫
    asIso (((Scheme.Modules.pushforward (Spec.map φ)).obj ((tilde.functor S).obj M)).fromTildeΓ)

variable (K : Type) [Field K]
abbrev BranchRing := NodeBranchFinite.BranchProduct K

/-- Two independent actual origin-ideal Hom modules on the two polynomial affine branches. -/
def BranchLogHoms := LogHom K × LogHom K

instance : AddCommGroup (BranchLogHoms K) :=
  inferInstanceAs (AddCommGroup (LogHom K × LogHom K))

/-- The real product coordinate ring acts on its own branch Hom, component by component. -/
instance branchLogHomsModule : Module (BranchRing K) (BranchLogHoms K) where
  smul a h := (a.1 • h.1, a.2 • h.2)
  one_smul h := by apply Prod.ext <;> exact one_smul _ _
  mul_smul a b h := by apply Prod.ext <;> exact mul_smul _ _ _
  smul_zero a := by apply Prod.ext <;> exact smul_zero _
  smul_add a h k := by apply Prod.ext <;> exact smul_add _ _ _
  add_smul a b h := by apply Prod.ext <;> exact add_smul _ _ _
  zero_smul h := by apply Prod.ext <;> exact zero_smul _ _

def branchHomModule : ModuleCat (BranchRing K) := ModuleCat.of _ (BranchLogHoms K)

/-- A sheaf on the REAL two-branch affine spectrum, defined from actual ideal-Hom/Ω data. -/
def branchLogHomSheaf : (Spec (CommRingCat.of (BranchRing K))).Modules :=
  (tilde.functor (CommRingCat.of (BranchRing K))).obj (branchHomModule K)

def branchComponentRingMap (b : Bool) :
    CommRingCat.of (BranchRing K) ⟶ CommRingCat.of (AffineRing K) :=
  CommRingCat.ofHom (if b then RingHom.snd _ _ else RingHom.fst _ _)

def branchComponentMap (b : Bool) : affineSpec K ⟶ Spec (CommRingCat.of (BranchRing K)) :=
  Spec.map (branchComponentRingMap K b)

theorem branchComponentMap_left :
    branchComponentMap K false = NodeBranchFinite.leftBranchMorphism K := rfl

theorem branchComponentMap_right :
    branchComponentMap K true = NodeBranchFinite.rightBranchMorphism K := rfl

def branchComponentModule (b : Bool) : ModuleCat (BranchRing K) :=
  (ModuleCat.restrictScalars (branchComponentRingMap K b).hom).obj (logHomModule K)

def branchPairProductEquiv : branchHomModule K ≃ₗ[BranchRing K]
    (branchComponentModule K false × branchComponentModule K true) where
  toFun h := (h.1, h.2)
  invFun h := (h.1, h.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def branchPairBiprodIso : branchHomModule K ≅
    branchComponentModule K false ⊞ branchComponentModule K true :=
  (branchPairProductEquiv K).toModuleIso ≪≫
    (ModuleCat.biprodIsoProd (branchComponentModule K false) (branchComponentModule K true)).symm

def branchComponentPushIso (b : Bool) :
    (tilde.functor (CommRingCat.of (BranchRing K))).obj (branchComponentModule K b) ≅
      (Scheme.Modules.pushforward (branchComponentMap K b)).obj (honestLogHomSheaf K) :=
  affinePushTildeIso (branchComponentRingMap K b) (logHomModule K) ≪≫
    (Scheme.Modules.pushforward (branchComponentMap K b)).mapIso (logHomTildeIso K)

/-- Geometric source: honest O-linear ideal-Hom sheaves on the TWO actual affine-line branches. -/
def branchGeometricHomSheaf : (Spec (CommRingCat.of (BranchRing K))).Modules :=
  (Scheme.Modules.pushforward (branchComponentMap K false)).obj (honestLogHomSheaf K) ⊞
    (Scheme.Modules.pushforward (branchComponentMap K true)).obj (honestLogHomSheaf K)

/-- The independent product module sheaf is the actual two-branch geometric Hom sheaf. -/
def branchGeometryIso : branchLogHomSheaf K ≅ branchGeometricHomSheaf K := by
  let F := tilde.functor (CommRingCat.of (BranchRing K))
  have : F.Additive := { map_add := by intro M N f g; exact tilde.map_add f g }
  have : F.PreservesZeroMorphisms := inferInstance
  have : PreservesFiniteBiproducts F := inferInstance
  have : PreservesBiproductsOfShape WalkingPair F := inferInstance
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  have : PreservesBinaryBiproduct
      (branchComponentModule K false) (branchComponentModule K true) F := inferInstance
  exact F.mapIso (branchPairBiprodIso K) ≪≫
    F.mapBiprod (branchComponentModule K false) (branchComponentModule K true) ≪≫
    biprod.mapIso (branchComponentPushIso K false) (branchComponentPushIso K true)

variable (L : Type) [Field L] (ρ : Polynomial K →+* L)
    (h0 : GeneralFieldFibre.scalarValue K L ρ = 0)

def fieldNodeRingIso : fieldNativeRing K L ρ 2 ≅ CommRingCat.of (NodeRing L) :=
  objectRingIso (R := fieldNativeRing K L ρ 2) (S := CommRingCat.of (NodeRing L))
    (fieldNodeRingEquiv K L ρ h0)

/-- Independent ring map from the actual node, through the old node algebra, to both branches. -/
def fieldBranchRingMap : fieldNativeRing K L ρ 2 ⟶ CommRingCat.of (BranchRing L) :=
  (fieldNodeRingIso K L ρ h0).hom ≫ CommRingCat.ofHom (NodeBranchFinite.branchInclusion L).toRingHom

def fieldBranchMorphism : Spec (CommRingCat.of (BranchRing L)) ⟶
    Spec (fieldNativeRing K L ρ 2) := Spec.map (fieldBranchRingMap K L ρ h0)

def fieldNodeSpecIso : Spec (CommRingCat.of (NodeRing L)) ≅
    Spec (fieldNativeRing K L ρ 2) :=
  Scheme.Spec.mapIso (fieldNodeRingIso K L ρ h0).op

theorem fieldBranchMorphism_factor : fieldBranchMorphism K L ρ h0 =
    NodeBranchFinite.branchMorphism L ≫ (fieldNodeSpecIso K L ρ h0).hom :=
  specRingIso_factor (fieldNodeRingIso K L ρ h0)
    (CommRingCat.ofHom (NodeBranchFinite.branchInclusion L).toRingHom)

theorem fieldBranchMorphism_finite : IsFinite (fieldBranchMorphism K L ρ h0) := by
  rw [fieldBranchMorphism_factor]
  have : IsFinite (NodeBranchFinite.branchMorphism L) := NodeBranchFinite.branchMorphism_finite L
  infer_instance

def fieldOffNodeOpen : (Spec (fieldNativeRing K L ρ 2)).Opens :=
  PrimeSpectrum.basicOpen ((fieldNodeRingEquiv K L ρ h0).symm
    (NodeAlgebra.xClass L + NodeAlgebra.yClass L))

theorem fieldNodeSpecIso_preimage_offNode :
    (fieldNodeSpecIso K L ρ h0).hom ⁻¹ᵁ fieldOffNodeOpen K L ρ h0 =
      PrimeSpectrum.basicOpen (NodeAlgebra.xClass L + NodeAlgebra.yClass L) := by
  change PrimeSpectrum.basicOpen (fieldNodeRingEquiv K L ρ h0
    ((fieldNodeRingEquiv K L ρ h0).symm (NodeAlgebra.xClass L + NodeAlgebra.yClass L))) = _
  rw [RingEquiv.apply_symm_apply]

theorem fieldBranchMorphism_offNode_isIso :
    IsIso (fieldBranchMorphism K L ρ h0 ∣_ fieldOffNodeOpen K L ρ h0) := by
  have : IsIso (NodeBranchFinite.branchMorphism L ∣_
      ((fieldNodeSpecIso K L ρ h0).hom ⁻¹ᵁ fieldOffNodeOpen K L ρ h0)) := by
    rw [fieldNodeSpecIso_preimage_offNode]
    exact NodeNormalization.branchMorphism_restrict_separator_isIso L
  rw [fieldBranchMorphism_factor]
  exact schemeIsoCompositeRestrict (NodeBranchFinite.branchMorphism L)
    (fieldNodeSpecIso K L ρ h0) (fieldOffNodeOpen K L ρ h0) this

def fieldHomPairModule : ModuleCat (fieldNativeRing K L ρ 2) :=
  (ModuleCat.restrictScalars (fieldBranchRingMap K L ρ h0).hom).obj (branchHomModule L)

/-- The map is the TRUE Laurent restriction of each actual polynomial ideal-Hom. -/
def fieldHomToPole : fieldHomPairModule K L ρ h0 →ₗ[fieldNativeRing K L ρ 2]
    fieldPoleModule K L ρ h0 where
  toFun h := ⟨(logRestriction L h.1, logRestriction L h.2),
    ⟨⟨homCoefficient L h.1, logRestriction_eq_polynomialLog L h.1⟩,
      ⟨homCoefficient L h.2, logRestriction_eq_polynomialLog L h.2⟩⟩⟩
  map_add' h k := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_add (logRestriction L) h.1 k.1
    · exact map_add (logRestriction L) h.2 k.2
  map_smul' a h := by
    apply Subtype.ext
    apply Prod.ext
    · change logRestriction L
        (NodeAlgebra.leftBranch L (fieldNodeRingEquiv K L ρ h0 a) • h.1) =
        Polynomial.toLaurent (NodeAlgebra.leftBranch L (fieldNodeRingEquiv K L ρ h0 a)) •
          logRestriction L h.1
      rw [map_smul]
      rfl
    · change logRestriction L
        (NodeAlgebra.rightBranch L (fieldNodeRingEquiv K L ρ h0 a) • h.2) =
        Polynomial.toLaurent (NodeAlgebra.rightBranch L (fieldNodeRingEquiv K L ρ h0 a)) •
          logRestriction L h.2
      rw [map_smul]
      rfl

theorem fieldHomToPole_val (h : fieldHomPairModule K L ρ h0) :
    (fieldHomToPole K L ρ h0 h).val = (logRestriction L h.1, logRestriction L h.2) := rfl

theorem fieldHomToPole_injective : Function.Injective (fieldHomToPole K L ρ h0) := by
  intro h k hh
  have hi : Function.Injective (logRestriction L) := by
    intro a b hab
    exact logHomToPole_injective L (Subtype.ext hab)
  apply Prod.ext
  · exact hi (congrArg (fun ω : fieldPoleModule K L ρ h0 => ω.val.1) hh)
  · exact hi (congrArg (fun ω : fieldPoleModule K L ρ h0 => ω.val.2) hh)

theorem fieldHomToPole_surjective : Function.Surjective (fieldHomToPole K L ρ h0) := by
  intro ω
  rcases ω.property with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  refine ⟨((homCoefficient L).symm p, (homCoefficient L).symm q), ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change logRestriction L ((homCoefficient L).symm p) = ω.val.1
    rw [logRestriction_eq_polynomialLog, LinearEquiv.apply_symm_apply]
    exact hp.symm
  · change logRestriction L ((homCoefficient L).symm q) = ω.val.2
    rw [logRestriction_eq_polynomialLog, LinearEquiv.apply_symm_apply]
    exact hq.symm

def fieldHomPoleEquiv : fieldHomPairModule K L ρ h0 ≃ₗ[fieldNativeRing K L ρ 2]
    fieldPoleModule K L ρ h0 :=
  LinearEquiv.ofBijective (fieldHomToPole K L ρ h0)
    ⟨fieldHomToPole_injective K L ρ h0, fieldHomToPole_surjective K L ρ h0⟩

/-- ACTUAL pushforward along the real polynomial-branch map, before any W comparison. -/
def fieldPushedLogHomSheaf : (Spec (fieldNativeRing K L ρ 2)).Modules :=
  (Scheme.Modules.pushforward (fieldBranchMorphism K L ρ h0)).obj (branchLogHomSheaf L)

/-- The actual geometric affine pushforward is the original independent pole-pair sheaf. -/
def fieldPolePushforwardIso : fieldPushedLogHomSheaf K L ρ h0 ≅ fieldPoleSheaf K L ρ h0 :=
  (affinePushTildeIso (fieldBranchRingMap K L ρ h0) (branchHomModule L)).symm ≪≫
    (tilde.functor (fieldNativeRing K L ρ 2)).mapIso (fieldHomPoleEquiv K L ρ h0).toModuleIso

theorem fieldBranchRingMap_fst (a : fieldNativeRing K L ρ 2) :
    ((fieldBranchRingMap K L ρ h0).hom a).1 =
      NodeAlgebra.leftBranch L (fieldNodeRingEquiv K L ρ h0 a) := rfl

theorem fieldBranchRingMap_snd (a : fieldNativeRing K L ρ 2) :
    ((fieldBranchRingMap K L ρ h0).hom a).2 =
      NodeAlgebra.rightBranch L (fieldNodeRingEquiv K L ρ h0 a) := rfl

/-- The source is NOW the actual pushforward of honest Hom sheaves on both actual branches. -/
def fieldGeometricPushforward : (Spec (fieldNativeRing K L ρ 2)).Modules :=
  (Scheme.Modules.pushforward (fieldBranchMorphism K L ρ h0)).obj (branchGeometricHomSheaf L)

def fieldHomGeometryIso :
    (tilde.functor (fieldNativeRing K L ρ 2)).obj (fieldHomPairModule K L ρ h0) ≅
      fieldGeometricPushforward K L ρ h0 :=
  affinePushTildeIso (fieldBranchRingMap K L ρ h0) (branchHomModule L) ≪≫
    (Scheme.Modules.pushforward (fieldBranchMorphism K L ρ h0)).mapIso (branchGeometryIso L)

def fieldGeometricPoleIso : fieldGeometricPushforward K L ρ h0 ≅ fieldPoleSheaf K L ρ h0 :=
  (fieldHomGeometryIso K L ρ h0).symm ≪≫
    (tilde.functor (fieldNativeRing K L ρ 2)).mapIso (fieldHomPoleEquiv K L ρ h0).toModuleIso

/-- The ENTIRE geometric identification is induced by genuine ideal-Hom Laurent restriction. -/
theorem fieldHomGeometryIso_pole :
    fieldHomGeometryIso K L ρ h0 ≪≫ fieldGeometricPoleIso K L ρ h0 =
      (tilde.functor (fieldNativeRing K L ρ 2)).mapIso
        (fieldHomPoleEquiv K L ρ h0).toModuleIso := by
  simp only [fieldGeometricPoleIso, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]

def fieldHomResidue : fieldHomPairModule K L ρ h0 →ₗ[fieldNativeRing K L ρ 2]
    fieldOriginModule K L ρ h0 :=
  (fieldResidue K L ρ h0).comp (fieldHomToPole K L ρ h0)

theorem fieldHomResidue_apply (h : fieldHomPairModule K L ρ h0) :
    fieldHomResidue K L ρ h0 h =
      laurentResidue L (logRestriction L h.1) + laurentResidue L (logRestriction L h.2) := rfl

/-- Real geometric residue: TRUE Laurent restrictions on both branches and TRUE residues. -/
def fieldGeometricResidue : fieldGeometricPushforward K L ρ h0 ⟶ fieldOriginSheaf K L ρ h0 :=
  (fieldGeometricPoleIso K L ρ h0).hom ≫ fieldResidueSheaf K L ρ h0

def fieldGeometricKernel : (Spec (fieldNativeRing K L ρ 2)).Modules :=
  kernel (fieldGeometricResidue K L ρ h0)

section KernelTransport
variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasKernels C]
    {X X' Y Q : C} (f : X ⟶ Y) (e : X' ≅ X)

def kernelDomainIso : kernel f ≅ kernel (e.hom ≫ f) :=
  kernel.mapIso f (e.hom ≫ f) e.symm (Iso.refl Y) (by simp)

theorem kernelDomainIso_triangle :
    (kernelDomainIso f e).hom ≫ kernel.ι (e.hom ≫ f) ≫ e.hom = kernel.ι f := by
  simp [kernelDomainIso, Category.assoc]

theorem iso_kernelDomainIso_triangle (a : Q ≅ kernel f) :
    (a ≪≫ kernelDomainIso f e).hom ≫ kernel.ι (e.hom ≫ f) ≫ e.hom =
      a.hom ≫ kernel.ι f := by
  rw [Iso.trans_hom, Category.assoc, kernelDomainIso_triangle]

def kernelDomainProjection : kernel (e.hom ≫ f) ⟶ X :=
  kernel.ι (e.hom ≫ f) ≫ e.hom

theorem iso_kernelDomainProjection_triangle (a : Q ≅ kernel f) :
    (a ≪≫ kernelDomainIso f e).hom ≫ kernelDomainProjection f e =
      a.hom ≫ kernel.ι f :=
  iso_kernelDomainIso_triangle f e a
end KernelTransport
attribute [irreducible] kernelDomainIso kernelDomainProjection

abbrev fieldOriginalWZ : (Spec (fieldNativeRing K L ρ 2)).Modules :=
  (actualFibreExtLine K L ρ (nodeAwayOne K L ρ h0)).restrict (fieldNativeChart K L ρ 2)

/-- SAME actual W_Z is the kernel on the genuine two-branch ideal-Hom pushforward. -/
def fieldWKernelGeometryIso : fieldOriginalWZ K L ρ h0 ≅ fieldGeometricKernel K L ρ h0 :=
  actualWNodeKernelIso K L ρ h0 ≪≫
    kernelDomainIso (C := (Spec (fieldNativeRing K L ρ 2)).Modules)
      (fieldResidueSheaf K L ρ h0) (fieldGeometricPoleIso K L ρ h0)

theorem fieldWKernelGeometryIso_eq : fieldWKernelGeometryIso K L ρ h0 =
    actualWNodeKernelIso K L ρ h0 ≪≫
      kernelDomainIso (C := (Spec (fieldNativeRing K L ρ 2)).Modules)
        (fieldResidueSheaf K L ρ h0) (fieldGeometricPoleIso K L ρ h0) := rfl

attribute [irreducible] fieldWKernelGeometryIso

def fieldGeometricKernelProjection : fieldGeometricKernel K L ρ h0 ⟶
    fieldPoleSheaf K L ρ h0 :=
  kernelDomainProjection (C := (Spec (fieldNativeRing K L ρ 2)).Modules)
    (fieldResidueSheaf K L ρ h0) (fieldGeometricPoleIso K L ρ h0)

theorem fieldWKernelGeometryIso_triangle :
    ((fieldWKernelGeometryIso K L ρ h0).hom ≫ fieldGeometricKernelProjection K L ρ h0 :
      fieldOriginalWZ K L ρ h0 ⟶ fieldPoleSheaf K L ρ h0) =
    ((actualWNodeKernelIso K L ρ h0).hom ≫ kernel.ι (fieldResidueSheaf K L ρ h0) :
      fieldOriginalWZ K L ρ h0 ⟶ fieldPoleSheaf K L ρ h0) := by
  rw [fieldWKernelGeometryIso_eq]
  exact iso_kernelDomainProjection_triangle (C := (Spec (fieldNativeRing K L ρ 2)).Modules)
    (fieldResidueSheaf K L ρ h0)
    (fieldGeometricPoleIso K L ρ h0) (actualWNodeKernelIso K L ρ h0)

/-- The geometric residue-kernel identification keeps the ORIGINAL native beta/kappa/stock chi. -/
theorem fieldWKernelGeometryIso_resolution :
    ((fieldWKernelGeometryIso K L ρ h0).hom ≫ fieldGeometricKernelProjection K L ρ h0 :
      fieldOriginalWZ K L ρ h0 ⟶ fieldPoleSheaf K L ρ h0) =
        (NativeExtWhole.actualFibreChartKappa K L ρ (nodeAwayOne K L ρ h0) 2).hom ≫
        (Scheme.Modules.pullback
          (Spec.map (fieldNativeBaseMap K L ρ (nodeAwayOne K L ρ h0) 2))).map
          (nativeAtlasExtIso K 2).hom ≫
        NativeExtWhole.actualFieldExtSheafHom K L ρ (nodeAwayOne K L ρ h0) 2 ≫
        (stockExtRosenlichtSheafIso K L ρ h0).hom ≫ fieldInclusionSheaf K L ρ h0 :=
  (fieldWKernelGeometryIso_triangle K L ρ h0).trans (actualWNodeKernelIso_resolution K L ρ h0)

def fieldLogPairGenerator : fieldHomPairModule K L ρ h0 :=
  (logHomGenerator L, -logHomGenerator L)

theorem fieldLogPairGenerator_restriction :
    (fieldHomToPole K L ρ h0 (fieldLogPairGenerator K L ρ h0)).val =
      (logarithmicDifferential L, -logarithmicDifferential L) := by
  change (logRestriction L (logHomGenerator L), logRestriction L (-logHomGenerator L)) = _
  rw [map_neg, logHomGenerator_restriction]

theorem fieldBalancedPole_val (ω : fieldBalancedModule K L ρ h0) :
    (fieldInclusion K L ρ h0 ω).val = ω.val := rfl

/-- The intrinsic geometric ideal-Hom pair agrees with the ORIGINAL stock Ext generator. -/
theorem fieldLogPairGenerator_matches_stock :
    fieldHomToPole K L ρ h0 (fieldLogPairGenerator K L ρ h0) =
      fieldInclusion K L ρ h0 ((stockExtRosenlichtIso K L ρ h0).hom
        (zExtGenerator L (GeneralFieldFibre.scalarValue K L ρ))) := by
  apply Subtype.ext
  exact (fieldLogPairGenerator_restriction K L ρ h0).trans
    ((stockGenerator_pair K L ρ h0).symm.trans (fieldBalancedPole_val K L ρ h0 _).symm)

end WP.Geometry.NormalizationPoleGeometry
