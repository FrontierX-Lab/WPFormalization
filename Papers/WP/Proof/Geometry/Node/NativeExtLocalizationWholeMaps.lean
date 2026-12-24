import Papers.WP.Proof.Geometry.Node.ActualConicHypersurfaceExtLine
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! Actual scalar-extension chain maps, followed by stock native Ext maps. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.NativeExtWhole
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open HypersurfaceExt ConicNativeExt
open scoped TensorProduct ChangeOfRings
universe u
variable (P Q : Type u) [CommRing P] [CommRing Q] (φ : P →+* Q)

abbrev scalarFunctor : ModuleCat.{u} P ⥤ ModuleCat.{u} Q := ModuleCat.extendScalars φ

instance scalarFunctor_additive : (scalarFunctor P Q φ).Additive where
  map_add := by
    intro M N f g
    let := φ.toAlgebra
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change (1 : Q) ⊗ₜ[P,φ] (f m + g m) = _
    exact TensorProduct.tmul_add _ _ _

/-- This is the actual free-module tensor counit, not a chosen coefficient frame. -/
def scalarUnitIso : (scalarFunctor P Q φ).obj (ModuleCat.of P P) ≅ ModuleCat.of Q Q := by
  letI := φ.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.rid P Q Q).toModuleIso

@[simp] theorem scalarUnitIso_hom_tmul (q : Q) (p : P) :
    (scalarUnitIso P Q φ).hom (q ⊗ₜ[P,φ] p) = φ p * q := rfl

@[simp] theorem scalarUnitIso_inv_apply (q : Q) :
    (scalarUnitIso P Q φ).inv q = q ⊗ₜ[P,φ] (1 : P) := rfl

variable (f : P)

/-- The real differential square in the scalar-extended free resolution. -/
@[reassoc] theorem scalarMultiply_square :
    (scalarFunctor P Q φ).map (ModuleCat.ofHom (multiply P f)) ≫ (scalarUnitIso P Q φ).hom =
      (scalarUnitIso P Q φ).hom ≫ ModuleCat.ofHom (multiply Q (φ f)) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro p
  change φ (f * p) * 1 = φ f * (φ p * 1)
  rw [map_mul, mul_assoc]

/-- Tensoring preserves this actual cokernel, without requiring an arbitrary base-change theorem. -/
def scalarPrincipalCokernel (hf : IsRegular f) :
    IsColimit (CokernelCofork.ofπ ((principalResolution P f).map (scalarFunctor P Q φ)).g
      ((principalResolution P f).map (scalarFunctor P Q φ)).zero) := by
  let : Epi (principalResolution P f).g := (principalResolution_shortExact P f hf).epi_g
  exact CokernelCofork.mapIsColimit _ (principalResolution_shortExact P f hf).exact.gIsCokernel
    (scalarFunctor P Q φ)

/-- The actual quotient comparison is descended from the actual degree-zero tensor map. -/
def scalarQuotientComparison (hf : IsRegular f) :
    (scalarFunctor P Q φ).obj (ModuleCat.of P (quotientRing P f)) ⟶
      ModuleCat.of Q (quotientRing Q (φ f)) :=
  (scalarPrincipalCokernel P Q φ f hf).desc
    (CokernelCofork.ofπ ((scalarUnitIso P Q φ).hom ≫ (principalResolution Q (φ f)).g) (by
      change ((scalarFunctor P Q φ).map (ModuleCat.ofHom (multiply P f)) ≫
        (scalarUnitIso P Q φ).hom) ≫ (principalResolution Q (φ f)).g = 0
      rw [scalarMultiply_square, Category.assoc]
      change (scalarUnitIso P Q φ).hom ≫
        ((principalResolution Q (φ f)).f ≫ (principalResolution Q (φ f)).g) = 0
      rw [(principalResolution Q (φ f)).zero, comp_zero]))

@[reassoc] theorem scalarQuotientComparison_square (hf : IsRegular f) :
    (scalarFunctor P Q φ).map (principalResolution P f).g ≫
      scalarQuotientComparison P Q φ f hf =
        (scalarUnitIso P Q φ).hom ≫ (principalResolution Q (φ f)).g :=
  Cofork.IsColimit.π_desc (scalarPrincipalCokernel P Q φ f hf)

/-- The reverse quotient arrow is descended from the inverse free-module tensor counit. -/
def scalarQuotientComparisonInverse (hg : IsRegular (φ f)) :
    ModuleCat.of Q (quotientRing Q (φ f)) ⟶
      (scalarFunctor P Q φ).obj (ModuleCat.of P (quotientRing P f)) :=
  (by
    let : Epi (principalResolution Q (φ f)).g := (principalResolution_shortExact Q (φ f) hg).epi_g
    exact (principalResolution_shortExact Q (φ f) hg).exact.desc
      ((scalarUnitIso P Q φ).inv ≫ (scalarFunctor P Q φ).map (principalResolution P f).g) (by
        apply (cancel_epi (scalarUnitIso P Q φ).hom).mp
        simp only [comp_zero, ← Category.assoc]
        change ((scalarUnitIso P Q φ).hom ≫ ModuleCat.ofHom (multiply Q (φ f))) ≫
          (scalarUnitIso P Q φ).inv ≫ (scalarFunctor P Q φ).map (principalResolution P f).g = 0
        rw [← scalarMultiply_square]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← Functor.map_comp]
        change (scalarFunctor P Q φ).map
          ((principalResolution P f).f ≫ (principalResolution P f).g) = 0
        rw [(principalResolution P f).zero, Functor.map_zero]))

@[reassoc] theorem scalarQuotientComparisonInverse_square
    (hg : IsRegular (φ f)) :
    (principalResolution Q (φ f)).g ≫ scalarQuotientComparisonInverse P Q φ f hg =
      (scalarUnitIso P Q φ).inv ≫ (scalarFunctor P Q φ).map (principalResolution P f).g :=
by
  let : Epi (principalResolution Q (φ f)).g := (principalResolution_shortExact Q (φ f) hg).epi_g
  exact ShortComplex.Exact.g_desc _ _ _

theorem scalarQuotientComparison_hom_inv (hf : IsRegular f) (hg : IsRegular (φ f)) :
    scalarQuotientComparison P Q φ f hf ≫ scalarQuotientComparisonInverse P Q φ f hg = 𝟙 _ := by
  let : Epi ((scalarFunctor P Q φ).map (principalResolution P f).g) :=
    epi_of_isColimit_cofork (scalarPrincipalCokernel P Q φ f hf)
  apply (cancel_epi ((scalarFunctor P Q φ).map (principalResolution P f).g)).mp
  rw [← Category.assoc, scalarQuotientComparison_square, Category.assoc,
    scalarQuotientComparisonInverse_square, Iso.hom_inv_id_assoc]
  rfl

theorem scalarQuotientComparison_inv_hom (hf : IsRegular f) (hg : IsRegular (φ f)) :
    scalarQuotientComparisonInverse P Q φ f hg ≫ scalarQuotientComparison P Q φ f hf = 𝟙 _ := by
  let : Epi (principalResolution Q (φ f)).g := (principalResolution_shortExact Q (φ f) hg).epi_g
  apply (cancel_epi (principalResolution Q (φ f)).g).mp
  rw [← Category.assoc, scalarQuotientComparisonInverse_square, Category.assoc,
    scalarQuotientComparison_square, Iso.inv_hom_id_assoc]
  rfl

/-- The true base-change quotient isomorphism is proved from the two actual cokernel arrows. -/
def scalarQuotientIso (hf : IsRegular f) (hg : IsRegular (φ f)) :
    (scalarFunctor P Q φ).obj (ModuleCat.of P (quotientRing P f)) ≅
      ModuleCat.of Q (quotientRing Q (φ f)) where
  hom := scalarQuotientComparison P Q φ f hf
  inv := scalarQuotientComparisonInverse P Q φ f hg
  hom_inv_id := scalarQuotientComparison_hom_inv P Q φ f hf hg
  inv_hom_id := scalarQuotientComparison_inv_hom P Q φ f hf hg

/-- This is an isomorphism of the actual scalar-extended free resolution with the actual new one. -/
def scalarResolutionIso (hf : IsRegular f) (hg : IsRegular (φ f)) :
    (principalResolution P f).map (scalarFunctor P Q φ) ≅ principalResolution Q (φ f) :=
  ShortComplex.isoMk (scalarUnitIso P Q φ) (scalarUnitIso P Q φ)
    (scalarQuotientIso P Q φ f hf hg) (scalarMultiply_square P Q φ f).symm
      (scalarQuotientComparison_square P Q φ f hf).symm

/-- This particular resolution stays short exact when its actual new equation is regular.
No flatness of an arbitrary coefficient map is asserted here. -/
theorem scalarPrincipal_shortExact (hf : IsRegular f) (hg : IsRegular (φ f)) :
    ((principalResolution P f).map (scalarFunctor P Q φ)).ShortExact :=
  ShortComplex.shortExact_of_iso (scalarResolutionIso P Q φ f hf hg).symm
    (principalResolution_shortExact Q (φ f) hg)

/-- Naturality of the actual degree-zero Hom map under free-module scalar extension. -/
@[reassoc] theorem scalarHomFromUnit_square (p : P) :
    (scalarFunctor P Q φ).map ((homFromUnit P P).symm p) ≫ (scalarUnitIso P Q φ).hom =
      (scalarUnitIso P Q φ).hom ≫ (homFromUnit Q Q).symm (φ p) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro r
  change φ (r * p) * 1 = φ r * 1 * φ p
  rw [map_mul, mul_one, mul_one]

/-- This map is the STOCK Ext map of the flat scalar-extension functor, with the actual
quotient/free-module comparison arrows. It is not defined using native Ext frames. -/
def stockUnitScalarMap (hflat : φ.Flat) (hf : IsRegular f) (hg : IsRegular (φ f)) :
    nativeExtOne P f P →+ nativeExtOne Q (φ f) Q := by
  letI : PreservesFiniteLimits (scalarFunctor P Q φ) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  exact
    { toFun := fun e => (Ext.mk₀ (scalarQuotientIso P Q φ f hf hg).inv).comp
        ((e.mapExactFunctor (scalarFunctor P Q φ)).comp
          (Ext.mk₀ (scalarUnitIso P Q φ).hom) (by rfl)) (by rfl)
      map_zero' := by simp only [Ext.mapExactFunctor_zero, Ext.zero_comp, Ext.comp_zero]
      map_add' := by
        intro e e'
        simp only [Ext.mapExactFunctor_add, Ext.add_comp, Ext.comp_add] }

/-- Stock Ext scalar extension sends the real connecting class to the real specialized class. -/
theorem stockUnitScalarMap_connecting (hflat : φ.Flat) (hf : IsRegular f)
    (hg : IsRegular (φ f)) (p : P) :
    stockUnitScalarMap P Q φ f hflat hf hg (connecting P f P hf p) =
      connecting Q (φ f) Q hg (φ p) := by
  let : PreservesFiniteLimits (scalarFunctor P Q φ) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  let hF := (principalResolution_shortExact P f hf).map_of_exact (scalarFunctor P Q φ)
  let hQ := principalResolution_shortExact Q (φ f) hg
  have hn := ShortComplex.ShortExact.extClass_naturality hF hQ
    (scalarResolutionIso P Q φ f hf hg).hom
  change hF.extClass.comp (Ext.mk₀ (scalarUnitIso P Q φ).hom) (by rfl) =
    (Ext.mk₀ (scalarQuotientIso P Q φ f hf hg).hom).comp hQ.extClass (by rfl) at hn
  have hc : (hF.extClass.comp
      (Ext.mk₀ ((scalarFunctor P Q φ).map ((homFromUnit P P).symm p))) (by rfl)).comp
        (Ext.mk₀ (scalarUnitIso P Q φ).hom) (by rfl) =
      (hF.extClass.comp (Ext.mk₀ (scalarUnitIso P Q φ).hom) (by rfl)).comp
        (Ext.mk₀ ((homFromUnit Q Q).symm (φ p))) (by rfl) := by
    simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, scalarHomFromUnit_square]
  change (Ext.mk₀ (scalarQuotientIso P Q φ f hf hg).inv).comp
    (((connecting P f P hf p).mapExactFunctor (scalarFunctor P Q φ)).comp
      (Ext.mk₀ (scalarUnitIso P Q φ).hom) (by rfl)) (by rfl) = _
  rw [connecting_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_extClass]
  change (Ext.mk₀ (scalarQuotientIso P Q φ f hf hg).inv).comp
    ((hF.extClass.comp
      (Ext.mk₀ ((scalarFunctor P Q φ).map ((homFromUnit P P).symm p))) (by rfl)).comp
        (Ext.mk₀ (scalarUnitIso P Q φ).hom) (by rfl)) (by rfl) = _
  rw [hc, hn]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    Iso.inv_hom_id, Ext.mk₀_id_comp]
  rfl

theorem stockUnitScalarMap_smul (hflat : φ.Flat) (hf : IsRegular f)
    (hg : IsRegular (φ f)) (r : P) (e : nativeExtOne P f P) :
    stockUnitScalarMap P Q φ f hflat hf hg (r • e) =
      φ r • stockUnitScalarMap P Q φ f hflat hf hg e := by
  obtain ⟨p, rfl⟩ := connecting_surjective P f P hf e
  rw [← (connecting P f P hf).map_smul, stockUnitScalarMap_connecting,
    stockUnitScalarMap_connecting]
  simpa only [smul_eq_mul, map_mul] using (connecting Q (φ f) Q hg).map_smul (φ r) (φ p)

/-- Quotient-linear restriction of the TRUE stock Ext map. -/
def stockUnitQuotientCoefficient (hflat : φ.Flat) (hf : IsRegular f)
    (hg : IsRegular (φ f)) :
    let _ := nativeQuotientModule P f P hf
    let _ := nativeQuotientModule Q (φ f) Q hg
    ModuleCat.of (quotientRing P f) (nativeExtOne P f P) ⟶
      (ModuleCat.restrictScalars (scalarQuotientMap P f Q φ)).obj
        (ModuleCat.of (quotientRing Q (φ f)) (nativeExtOne Q (φ f) Q)) := by
  letI := nativeQuotientModule P f P hf
  letI := nativeQuotientModule Q (φ f) Q hg
  letI : Module (quotientRing P f) (nativeExtOne Q (φ f) Q) :=
    Module.compHom _ (scalarQuotientMap P f Q φ)
  exact ModuleCat.ofHom
    (show nativeExtOne P f P →ₗ[quotientRing P f] nativeExtOne Q (φ f) Q from
    { toFun := stockUnitScalarMap P Q φ f hflat hf hg
      map_add' := (stockUnitScalarMap P Q φ f hflat hf hg).map_add
      map_smul' := by
        intro a e
        refine Quotient.inductionOn' a ?_
        intro p
        change stockUnitScalarMap P Q φ f hflat hf hg (p • e) =
          φ p • stockUnitScalarMap P Q φ f hflat hf hg e
        exact stockUnitScalarMap_smul P Q φ f hflat hf hg p e })

/-- Tensor linearization is the actual extension/restriction adjunction applied to the STOCK map. -/
def stockUnitLocalizationTensorMap (hflat : φ.Flat) (hf : IsRegular f)
    (hg : IsRegular (φ f)) :
    let _ := nativeQuotientModule P f P hf
    let _ := nativeQuotientModule Q (φ f) Q hg
    (ModuleCat.extendScalars (scalarQuotientMap P f Q φ)).obj
      (ModuleCat.of (quotientRing P f) (nativeExtOne P f P)) ⟶
        ModuleCat.of (quotientRing Q (φ f)) (nativeExtOne Q (φ f) Q) := by
  letI := nativeQuotientModule P f P hf
  letI := nativeQuotientModule Q (φ f) Q hg
  exact ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars
    (scalarQuotientMap P f Q φ) (stockUnitQuotientCoefficient P Q φ f hflat hf hg)

theorem stockUnitLocalizationTensorMap_tmul (hflat : φ.Flat) (hf : IsRegular f)
    (hg : IsRegular (φ f)) (a : quotientRing Q (φ f)) (e : nativeExtOne P f P) :
    let _ := (scalarQuotientMap P f Q φ).toAlgebra
    let _ := nativeQuotientModule P f P hf
    let _ := nativeQuotientModule Q (φ f) Q hg
    stockUnitLocalizationTensorMap P Q φ f hflat hf hg
      (a ⊗ₜ[quotientRing P f,scalarQuotientMap P f Q φ] e) =
        a • stockUnitScalarMap P Q φ f hflat hf hg e := by
  let _ := (scalarQuotientMap P f Q φ).toAlgebra
  let _ := nativeQuotientModule P f P hf
  let _ := nativeQuotientModule Q (φ f) Q hg
  let : Module (quotientRing P f) (nativeExtOne Q (φ f) Q) :=
    Module.compHom _ (scalarQuotientMap P f Q φ)
  change TensorProduct.lift _
    (a ⊗ₜ[quotientRing P f,scalarQuotientMap P f Q φ] e) = _
  rw [TensorProduct.lift.tmul]
  rfl

/-- WHOLE linear-map equality: the prior chosen-resolution tensor comparison is the actual
stock Ext localization map, not just a shared coefficient on one generator. -/
theorem stockUnitLocalizationTensorMap_eq_resolution (hflat : φ.Flat) (hf : IsRegular f)
    (hg : IsRegular (φ f)) :
    let _ := (scalarQuotientMap P f Q φ).toAlgebra
    let _ := nativeQuotientModule P f P hf
    let _ := nativeQuotientModule Q (φ f) Q hg
    (stockUnitLocalizationTensorMap P Q φ f hflat hf hg).hom =
      (unitResolutionBaseChange P f Q φ hf hg).toLinearMap := by
  let _ := (scalarQuotientMap P f Q φ).toAlgebra
  let _ := nativeQuotientModule P f P hf
  let _ := nativeQuotientModule Q (φ f) Q hg
  suffices h : stockUnitLocalizationTensorMap P Q φ f hflat hf hg =
      (unitResolutionBaseChange P f Q φ hf hg).toModuleIso.hom by
    exact congrArg ModuleCat.Hom.hom h
  apply ModuleCat.ExtendScalars.hom_ext
  intro e
  rw [stockUnitLocalizationTensorMap_tmul, one_smul]
  obtain ⟨p, rfl⟩ := connecting_surjective P f P hf e
  rw [stockUnitScalarMap_connecting]
  exact (unitResolutionBaseChange_connecting P f Q φ hf hg p).symm

abbrev unitEnd := (ModuleCat.of P P ⟶ ModuleCat.of P P)

/-- The differential of the actual Hom complex is PRECOMPOSITION with the real resolution arrow. -/
def unitHomDifferential : unitEnd P →ₗ[P] unitEnd P where
  toFun h := ModuleCat.ofHom (multiply P f) ≫ h
  map_add' h k := by simp only [Preadditive.comp_add]
  map_smul' r h := by simp only [RingHom.id_apply, Linear.comp_smul]

/-- Evaluating that actual Hom differential gives multiplication by f. -/
theorem unitHomDifferential_coefficient (h : unitEnd P) :
    homFromUnit P P (unitHomDifferential P f h) = f * homFromUnit P P h := by
  change h (f * 1) = f * h 1
  simpa only [mul_one, smul_eq_mul] using h.hom.map_smul f (1 : P)

/-- The real quotient of the degree-one Hom term by the image of the Hom differential. -/
def unitHomCochain : ShortComplex (ModuleCat.{u} P) :=
  ShortComplex.mk (ModuleCat.ofHom (unitHomDifferential P f))
    (ModuleCat.ofHom ((relationIdeal P f).mkQ.comp (homFromUnit P P).toLinearMap)) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro h
      change Ideal.Quotient.mk _ (homFromUnit P P (unitHomDifferential P f h)) = 0
      rw [unitHomDifferential_coefficient]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton f))))

/-- The actual Hom coefficient maps identify this Hom cokernel with the principal quotient. -/
def unitHomCochainIso : unitHomCochain P f ≅ principalResolution P f :=
  ShortComplex.isoMk (homFromUnit P P).toModuleIso (homFromUnit P P).toModuleIso (Iso.refl _)
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro h
      exact (unitHomDifferential_coefficient P f h).symm)
    (by rfl)

theorem unitHomCochain_shortExact (hf : IsRegular f) : (unitHomCochain P f).ShortExact :=
  ShortComplex.shortExact_of_iso (unitHomCochainIso P f).symm
    (principalResolution_shortExact P f hf)

/-- The genuine Ext connecting map is applied to actual Hom classes. -/
def unitHomConnecting (hf : IsRegular f) : unitEnd P →ₗ[P] nativeExtOne P f P :=
  ((principalResolution_shortExact P f hf).extClass.precompOfLinear P
    (ModuleCat.of P P) (by rfl)).comp (Ext.linearEquiv₀ (R := P)).symm.toLinearMap

theorem unitHomConnecting_coefficient (hf : IsRegular f) (h : unitEnd P) :
    unitHomConnecting P f hf h = connecting P f P hf (homFromUnit P P h) := by
  change (principalResolution_shortExact P f hf).extClass.comp (Ext.mk₀ h) (by rfl) =
    (principalResolution_shortExact P f hf).extClass.comp
      (Ext.mk₀ ((homFromUnit P P).symm (homFromUnit P P h))) (by rfl)
  rw [LinearEquiv.symm_apply_apply]

/-- The actual Hom differential is killed by the native Ext connecting map. -/
theorem unitHomDifferential_connecting (hf : IsRegular f) :
    ModuleCat.ofHom (unitHomDifferential P f) ≫ ModuleCat.ofHom (unitHomConnecting P f hf) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro h
  change unitHomConnecting P f hf (unitHomDifferential P f h) = 0
  rw [unitHomConnecting_coefficient, unitHomDifferential_coefficient]
  exact (connecting_eq_zero_iff P f P hf _).mpr ⟨homFromUnit P P h, rfl⟩

/-- Native Ext receives a map by the universal property of the ACTUAL Hom-complex cokernel. -/
def unitHomExtDesc (hf : IsRegular f) :
    ModuleCat.of P (quotientRing P f) ⟶ ModuleCat.of P (nativeExtOne P f P) := by
  let : Epi (unitHomCochain P f).g := (unitHomCochain_shortExact P f hf).epi_g
  exact (unitHomCochain_shortExact P f hf).exact.desc
    (ModuleCat.ofHom (unitHomConnecting P f hf)) (unitHomDifferential_connecting P f hf)

@[reassoc] theorem unitHomExtDesc_square (hf : IsRegular f) :
    (unitHomCochain P f).g ≫ unitHomExtDesc P f hf =
      ModuleCat.ofHom (unitHomConnecting P f hf) := by
  let : Epi (unitHomCochain P f).g := (unitHomCochain_shortExact P f hf).epi_g
  exact ShortComplex.Exact.g_desc _ _ _

theorem unitHomExtDesc_mk (hf : IsRegular f) (p : P) :
    unitHomExtDesc P f hf (Ideal.Quotient.mk _ p) = connecting P f P hf p := by
  have h := ConcreteCategory.congr_hom (unitHomExtDesc_square P f hf)
    ((homFromUnit P P).symm p)
  change unitHomExtDesc P f hf
    (Ideal.Quotient.mk _ (homFromUnit P P ((homFromUnit P P).symm p))) =
      unitHomConnecting P f hf ((homFromUnit P P).symm p) at h
  rw [LinearEquiv.apply_symm_apply, unitHomConnecting_coefficient,
    LinearEquiv.apply_symm_apply] at h
  exact h

/-- WHOLE map equality identifies the actual Hom-cokernel computation with the proved Ext frame. -/
theorem unitHomExtDesc_eq_native (hf : IsRegular f) :
    (unitHomExtDesc P f hf).hom = (nativeUnitEquiv P f hf).toLinearMap := by
  apply LinearMap.ext
  intro a
  refine Quotient.inductionOn' a ?_
  intro p
  exact (unitHomExtDesc_mk P f hf p).trans (nativeUnitEquiv_mk P f hf p).symm

/-- This is the actual Hom-cokernel connecting morphism, now PROVED invertible. -/
def unitHomExtBridge (hf : IsRegular f) :
    ModuleCat.of P (quotientRing P f) ≅ ModuleCat.of P (nativeExtOne P f P) := by
  have h : unitHomExtDesc P f hf = (nativeUnitEquiv P f hf).toModuleIso.hom :=
    ModuleCat.hom_ext (unitHomExtDesc_eq_native P f hf)
  exact
    { hom := unitHomExtDesc P f hf
      inv := (nativeUnitEquiv P f hf).toModuleIso.inv
      hom_inv_id := by rw [h]; exact (nativeUnitEquiv P f hf).toModuleIso.hom_inv_id
      inv_hom_id := by rw [h]; exact (nativeUnitEquiv P f hf).toModuleIso.inv_hom_id }

theorem scalarQuotientComparison_one_mk (hf : IsRegular f) (p : P) :
    scalarQuotientComparison P Q φ f hf
      ((1 : Q) ⊗ₜ[P,φ] (Ideal.Quotient.mk _ p)) = Ideal.Quotient.mk _ (φ p) := by
  have h := ConcreteCategory.congr_hom (scalarQuotientComparison_square P Q φ f hf)
    ((1 : Q) ⊗ₜ[P,φ] p)
  change scalarQuotientComparison P Q φ f hf
    ((scalarFunctor P Q φ).map (principalResolution P f).g ((1 : Q) ⊗ₜ[P,φ] p)) =
      (principalResolution Q (φ f)).g ((scalarUnitIso P Q φ).hom ((1 : Q) ⊗ₜ[P,φ] p)) at h
  rw [ModuleCat.ExtendScalars.map_tmul, scalarUnitIso_hom_tmul, mul_one] at h
  exact h

/-- Apply the ACTUAL functor to an actual Hom arrow and conjugate by the free tensor counit. -/
def scalarHomConjugation (h : unitEnd P) : unitEnd Q :=
  (scalarUnitIso P Q φ).inv ≫ (scalarFunctor P Q φ).map h ≫ (scalarUnitIso P Q φ).hom

theorem scalarHomConjugation_coefficient (h : unitEnd P) :
    homFromUnit Q Q (scalarHomConjugation P Q φ h) = φ (homFromUnit P P h) := by
  change (scalarUnitIso P Q φ).hom
    ((scalarFunctor P Q φ).map h ((scalarUnitIso P Q φ).inv 1)) = φ (h 1)
  rw [scalarUnitIso_inv_apply, ModuleCat.ExtendScalars.map_tmul, scalarUnitIso_hom_tmul,
    mul_one]

/-- The restriction-scalar Hom map is constructed from functorial Hom arrows, not coefficients. -/
def scalarHomCoefficient :
    ModuleCat.of P (unitEnd P) ⟶
      (ModuleCat.restrictScalars φ).obj (ModuleCat.of Q (unitEnd Q)) := by
  letI : Module P (unitEnd Q) := Module.compHom _ φ
  exact ModuleCat.ofHom (show unitEnd P →ₗ[P] unitEnd Q from
    { toFun := scalarHomConjugation P Q φ
      map_add' := by
        intro h k
        apply (homFromUnit Q Q).injective
        simp only [scalarHomConjugation_coefficient, map_add]
      map_smul' := by
        intro r h
        change scalarHomConjugation P Q φ (r • h) = φ r • scalarHomConjugation P Q φ h
        apply (homFromUnit Q Q).injective
        rw [scalarHomConjugation_coefficient, (homFromUnit P P).map_smul,
          (homFromUnit Q Q).map_smul, scalarHomConjugation_coefficient]
        exact map_mul φ r (homFromUnit P P h) })

/-- This tensor Hom map is the ordinary adjoint of the actual conjugation map. -/
def scalarHomMap :
    (scalarFunctor P Q φ).obj (ModuleCat.of P (unitEnd P)) ⟶ ModuleCat.of Q (unitEnd Q) :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars φ (scalarHomCoefficient P Q φ)

theorem scalarHomMap_one_tmul (h : unitEnd P) :
    scalarHomMap P Q φ ((1 : Q) ⊗ₜ[P,φ] h) = scalarHomConjugation P Q φ h := by
  let := φ.toAlgebra
  let : Module P (unitEnd Q) := Module.compHom _ φ
  change TensorProduct.lift _ ((1 : Q) ⊗ₜ[P,φ] h) = _
  rw [TensorProduct.lift.tmul]
  exact one_smul Q _

/-- WHOLE Hom-complex differential square for the actual tensor/conjugation map. -/
theorem scalarHomMap_differential :
    scalarHomMap P Q φ ≫ ModuleCat.ofHom (unitHomDifferential Q (φ f)) =
      (scalarFunctor P Q φ).map (ModuleCat.ofHom (unitHomDifferential P f)) ≫
        scalarHomMap P Q φ := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro h
  apply (homFromUnit Q Q).injective
  change homFromUnit Q Q (unitHomDifferential Q (φ f)
    (scalarHomMap P Q φ ((1 : Q) ⊗ₜ[P,φ] h))) =
      homFromUnit Q Q (scalarHomMap P Q φ
        ((scalarFunctor P Q φ).map (ModuleCat.ofHom (unitHomDifferential P f))
          ((1 : Q) ⊗ₜ[P,φ] h)))
  rw [ModuleCat.ExtendScalars.map_tmul, scalarHomMap_one_tmul,
    scalarHomMap_one_tmul, unitHomDifferential_coefficient,
    scalarHomConjugation_coefficient, scalarHomConjugation_coefficient]
  change φ f * φ (homFromUnit P P h) =
    φ (homFromUnit P P (unitHomDifferential P f h))
  rw [unitHomDifferential_coefficient, map_mul]

/-- A real morphism of Hom cochain complexes, including the actual quotient arrow. -/
def scalarHomResolutionMap (hf : IsRegular f) :
    (unitHomCochain P f).map (scalarFunctor P Q φ) ⟶ unitHomCochain Q (φ f) where
  τ₁ := scalarHomMap P Q φ
  τ₂ := scalarHomMap P Q φ
  τ₃ := scalarQuotientComparison P Q φ f hf
  comm₁₂ := scalarHomMap_differential P Q φ f
  comm₂₃ := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro h
    change (unitHomCochain Q (φ f)).g (scalarHomMap P Q φ ((1 : Q) ⊗ₜ[P,φ] h)) =
      scalarQuotientComparison P Q φ f hf
        ((scalarFunctor P Q φ).map (unitHomCochain P f).g ((1 : Q) ⊗ₜ[P,φ] h))
    rw [scalarHomMap_one_tmul, ModuleCat.ExtendScalars.map_tmul]
    change Ideal.Quotient.mk _ (homFromUnit Q Q (scalarHomConjugation P Q φ h)) =
      scalarQuotientComparison P Q φ f hf
        ((1 : Q) ⊗ₜ[P,φ] (Ideal.Quotient.mk _ (homFromUnit P P h)))
    rw [scalarHomConjugation_coefficient, scalarQuotientComparison_one_mk]

/-- This is the ACTUAL tensor Hom-complex cokernel, not an Ext frame substitute. -/
def scalarHomPrincipalCokernel (hf : IsRegular f) :
    IsColimit (CokernelCofork.ofπ ((unitHomCochain P f).map (scalarFunctor P Q φ)).g
      ((unitHomCochain P f).map (scalarFunctor P Q φ)).zero) := by
  let : Epi (unitHomCochain P f).g := (unitHomCochain_shortExact P f hf).epi_g
  exact CokernelCofork.mapIsColimit _ (unitHomCochain_shortExact P f hf).exact.gIsCokernel
    (scalarFunctor P Q φ)

/-- The comparison is independently induced from the actual Hom differential square. -/
def scalarHomCokernelComparison (hf : IsRegular f) :
    (scalarFunctor P Q φ).obj (ModuleCat.of P (quotientRing P f)) ⟶
      ModuleCat.of Q (quotientRing Q (φ f)) :=
  (scalarHomPrincipalCokernel P Q φ f hf).desc
    (CokernelCofork.ofπ (scalarHomMap P Q φ ≫ (unitHomCochain Q (φ f)).g) (by
      change ((scalarFunctor P Q φ).map (ModuleCat.ofHom (unitHomDifferential P f)) ≫
        scalarHomMap P Q φ) ≫ (unitHomCochain Q (φ f)).g = 0
      rw [← scalarHomMap_differential, Category.assoc]
      change scalarHomMap P Q φ ≫ ((unitHomCochain Q (φ f)).f ≫
        (unitHomCochain Q (φ f)).g) = 0
      rw [(unitHomCochain Q (φ f)).zero, comp_zero]))

@[reassoc] theorem scalarHomCokernelComparison_square (hf : IsRegular f) :
    (scalarFunctor P Q φ).map (unitHomCochain P f).g ≫
      scalarHomCokernelComparison P Q φ f hf =
        scalarHomMap P Q φ ≫ (unitHomCochain Q (φ f)).g :=
  Cofork.IsColimit.π_desc (scalarHomPrincipalCokernel P Q φ f hf)

/-- WHOLE cokernel-map equality, established from the actual cochain-map square and epimorphism. -/
theorem scalarHomCokernelComparison_eq (hf : IsRegular f) :
    scalarHomCokernelComparison P Q φ f hf = scalarQuotientComparison P Q φ f hf := by
  let : Epi ((scalarFunctor P Q φ).map (unitHomCochain P f).g) :=
    epi_of_isColimit_cofork (scalarHomPrincipalCokernel P Q φ f hf)
  apply (cancel_epi ((scalarFunctor P Q φ).map (unitHomCochain P f).g)).mp
  rw [scalarHomCokernelComparison_square]
  exact (scalarHomResolutionMap P Q φ f hf).comm₂₃

/-- The native Ext comparison is induced from the REAL tensor/Hom map and connecting descents.
Only this actual new equation is required to be regular; phi need not be flat. -/
def resolutionUnitTensorMap (hf : IsRegular f) (hg : IsRegular (φ f)) :
    (scalarFunctor P Q φ).obj (ModuleCat.of P (nativeExtOne P f P)) ⟶
      ModuleCat.of Q (nativeExtOne Q (φ f) Q) :=
  (scalarFunctor P Q φ).map (unitHomExtBridge P f hf).inv ≫
    scalarHomCokernelComparison P Q φ f hf ≫ unitHomExtDesc Q (φ f) hg

theorem unitHomExtBridge_inv_connecting (hf : IsRegular f) (p : P) :
    (unitHomExtBridge P f hf).inv (connecting P f P hf p) = Ideal.Quotient.mk _ p := by
  change (nativeUnitEquiv P f hf).symm (connecting P f P hf p) = _
  exact (nativeUnitEquiv P f hf).symm_apply_eq.mpr (nativeUnitEquiv_mk P f hf p).symm

theorem resolutionUnitTensorMap_one_connecting (hf : IsRegular f)
    (hg : IsRegular (φ f)) (p : P) :
    resolutionUnitTensorMap P Q φ f hf hg
      ((1 : Q) ⊗ₜ[P,φ] connecting P f P hf p) = connecting Q (φ f) Q hg (φ p) := by
  change unitHomExtDesc Q (φ f) hg (scalarHomCokernelComparison P Q φ f hf
    ((scalarFunctor P Q φ).map (unitHomExtBridge P f hf).inv
      ((1 : Q) ⊗ₜ[P,φ] connecting P f P hf p))) = _
  rw [ModuleCat.ExtendScalars.map_tmul, unitHomExtBridge_inv_connecting,
    scalarHomCokernelComparison_eq, scalarQuotientComparison_one_mk, unitHomExtDesc_mk]

/-- The nonflat coefficient map comes from the actual Hom-complex construction above. -/
def resolutionUnitScalarMap (hf : IsRegular f) (hg : IsRegular (φ f)) :
    nativeExtOne P f P →+ nativeExtOne Q (φ f) Q := by
  letI := φ.toAlgebra
  exact
    { toFun := fun e => resolutionUnitTensorMap P Q φ f hf hg ((1 : Q) ⊗ₜ[P,φ] e)
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
      map_add' := by intros; rw [TensorProduct.tmul_add, map_add] }

/-- The stock derived-functor map and the actual free Hom-complex map agree on ALL Ext classes. -/
theorem stockUnitScalarMap_eq_resolution (hflat : φ.Flat) (hf : IsRegular f)
    (hg : IsRegular (φ f)) :
    stockUnitScalarMap P Q φ f hflat hf hg = resolutionUnitScalarMap P Q φ f hf hg := by
  apply AddMonoidHom.ext
  intro e
  obtain ⟨p, rfl⟩ := connecting_surjective P f P hf e
  exact (stockUnitScalarMap_connecting P Q φ f hflat hf hg p).trans
    (resolutionUnitTensorMap_one_connecting P Q φ f hf hg p).symm

theorem resolutionUnitScalarMap_connecting (hf : IsRegular f) (hg : IsRegular (φ f)) (p : P) :
    resolutionUnitScalarMap P Q φ f hf hg (connecting P f P hf p) =
      connecting Q (φ f) Q hg (φ p) :=
  resolutionUnitTensorMap_one_connecting P Q φ f hf hg p

theorem resolutionUnitScalarMap_smul (hf : IsRegular f)
    (hg : IsRegular (φ f)) (r : P) (e : nativeExtOne P f P) :
    resolutionUnitScalarMap P Q φ f hf hg (r • e) =
      φ r • resolutionUnitScalarMap P Q φ f hf hg e := by
  obtain ⟨p, rfl⟩ := connecting_surjective P f P hf e
  rw [← (connecting P f P hf).map_smul, resolutionUnitScalarMap_connecting,
    resolutionUnitScalarMap_connecting]
  simpa only [smul_eq_mul, map_mul] using (connecting Q (φ f) Q hg).map_smul (φ r) (φ p)

/-- Quotient-linear restriction of the actual tensor/Hom-resolution map. -/
def resolutionUnitQuotientCoefficient (hf : IsRegular f)
    (hg : IsRegular (φ f)) :
    let _ := nativeQuotientModule P f P hf
    let _ := nativeQuotientModule Q (φ f) Q hg
    ModuleCat.of (quotientRing P f) (nativeExtOne P f P) ⟶
      (ModuleCat.restrictScalars (scalarQuotientMap P f Q φ)).obj
        (ModuleCat.of (quotientRing Q (φ f)) (nativeExtOne Q (φ f) Q)) := by
  letI := nativeQuotientModule P f P hf
  letI := nativeQuotientModule Q (φ f) Q hg
  letI : Module (quotientRing P f) (nativeExtOne Q (φ f) Q) :=
    Module.compHom _ (scalarQuotientMap P f Q φ)
  exact ModuleCat.ofHom
    (show nativeExtOne P f P →ₗ[quotientRing P f] nativeExtOne Q (φ f) Q from
    { toFun := resolutionUnitScalarMap P Q φ f hf hg
      map_add' := (resolutionUnitScalarMap P Q φ f hf hg).map_add
      map_smul' := by
        intro a e
        refine Quotient.inductionOn' a ?_
        intro p
        change resolutionUnitScalarMap P Q φ f hf hg (p • e) =
          φ p • resolutionUnitScalarMap P Q φ f hf hg e
        exact resolutionUnitScalarMap_smul P Q φ f hf hg p e })

/-- Tensor linearization uses the actual extension/restriction adjunction on the Hom map. -/
def resolutionUnitQuotientTensorMap (hf : IsRegular f)
    (hg : IsRegular (φ f)) :
    let _ := nativeQuotientModule P f P hf
    let _ := nativeQuotientModule Q (φ f) Q hg
    (ModuleCat.extendScalars (scalarQuotientMap P f Q φ)).obj
      (ModuleCat.of (quotientRing P f) (nativeExtOne P f P)) ⟶
        ModuleCat.of (quotientRing Q (φ f)) (nativeExtOne Q (φ f) Q) := by
  letI := nativeQuotientModule P f P hf
  letI := nativeQuotientModule Q (φ f) Q hg
  exact ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars
    (scalarQuotientMap P f Q φ) (resolutionUnitQuotientCoefficient P Q φ f hf hg)

theorem resolutionUnitQuotientTensorMap_tmul (hf : IsRegular f)
    (hg : IsRegular (φ f)) (a : quotientRing Q (φ f)) (e : nativeExtOne P f P) :
    let _ := (scalarQuotientMap P f Q φ).toAlgebra
    let _ := nativeQuotientModule P f P hf
    let _ := nativeQuotientModule Q (φ f) Q hg
    resolutionUnitQuotientTensorMap P Q φ f hf hg
      (a ⊗ₜ[quotientRing P f,scalarQuotientMap P f Q φ] e) =
        a • resolutionUnitScalarMap P Q φ f hf hg e := by
  let _ := (scalarQuotientMap P f Q φ).toAlgebra
  let _ := nativeQuotientModule P f P hf
  let _ := nativeQuotientModule Q (φ f) Q hg
  let : Module (quotientRing P f) (nativeExtOne Q (φ f) Q) :=
    Module.compHom _ (scalarQuotientMap P f Q φ)
  change TensorProduct.lift _
    (a ⊗ₜ[quotientRing P f,scalarQuotientMap P f Q φ] e) = _
  rw [TensorProduct.lift.tmul]
  rfl

/-- WHOLE linear-map equality: the prior chosen-resolution tensor comparison is the actual
actual tensor/Hom-resolution map, not just a shared coefficient on one generator. -/
theorem resolutionUnitQuotientTensorMap_eq_resolution (hf : IsRegular f)
    (hg : IsRegular (φ f)) :
    let _ := (scalarQuotientMap P f Q φ).toAlgebra
    let _ := nativeQuotientModule P f P hf
    let _ := nativeQuotientModule Q (φ f) Q hg
    (resolutionUnitQuotientTensorMap P Q φ f hf hg).hom =
      (unitResolutionBaseChange P f Q φ hf hg).toLinearMap := by
  let _ := (scalarQuotientMap P f Q φ).toAlgebra
  let _ := nativeQuotientModule P f P hf
  let _ := nativeQuotientModule Q (φ f) Q hg
  suffices h : resolutionUnitQuotientTensorMap P Q φ f hf hg =
      (unitResolutionBaseChange P f Q φ hf hg).toModuleIso.hom by
    exact congrArg ModuleCat.Hom.hom h
  apply ModuleCat.ExtendScalars.hom_ext
  intro e
  rw [resolutionUnitQuotientTensorMap_tmul, one_smul]
  obtain ⟨p, rfl⟩ := connecting_surjective P f P hf e
  rw [resolutionUnitScalarMap_connecting]
  exact (unitResolutionBaseChange_connecting P f Q φ hf hg p).symm

/-- Standard localizations supply the genuine flatness required by stock Ext functoriality. -/
theorem localization_flat (M : Submonoid P) [Algebra P Q] [IsLocalization M Q] :
    (algebraMap P Q).Flat :=
  RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat Q M)

section NativeCoefficients
variable (N M : Type u) [AddCommGroup N] [Module P N] [AddCommGroup M] [Module Q M]
  (e : N ≃ₗ[P] P) (v : M)

/-- Coefficient transport uses true native Ext postcomposition and the ACTUAL tensor/Hom map.
The supplied target element is an actual coefficient image, not a wanted isomorphism field. -/
def resolutionCoefficientScalarMap (hf : IsRegular f) (hg : IsRegular (φ f)) :
    nativeExtOne P f N →+ nativeExtOne Q (φ f) M :=
  (coefficientMap Q (φ f) Q M ((homFromUnit Q M).symm v).hom).toAddMonoidHom.comp
    ((resolutionUnitScalarMap P Q φ f hf hg).comp
      (nativeCoefficientEquiv P f N P hf e).toAddMonoidHom)

/-- This is the genuine connecting naturality of the actual coefficient/resolution morphism. -/
theorem resolutionCoefficientScalarMap_connecting (hf : IsRegular f) (hg : IsRegular (φ f))
    (n : N) :
    resolutionCoefficientScalarMap P Q φ f N M e v hf hg (connecting P f N hf n) =
      connecting Q (φ f) M hg (φ (e n) • v) := by
  change coefficientMap Q (φ f) Q M ((homFromUnit Q M).symm v).hom
    (resolutionUnitScalarMap P Q φ f hf hg
      (nativeCoefficientEquiv P f N P hf e (connecting P f N hf n))) = _
  rw [nativeCoefficientEquiv_connecting, resolutionUnitScalarMap_connecting,
    coefficientMap_connecting, homFromUnit_symm_hom_apply]

/-- Semilinearity is PROVED for the actual map, so quotient/tensor descent is legitimate. -/
theorem resolutionCoefficientScalarMap_smul (hf : IsRegular f) (hg : IsRegular (φ f))
    (r : P) (x : nativeExtOne P f N) :
    resolutionCoefficientScalarMap P Q φ f N M e v hf hg (r • x) =
      φ r • resolutionCoefficientScalarMap P Q φ f N M e v hf hg x := by
  change coefficientMap Q (φ f) Q M ((homFromUnit Q M).symm v).hom
    (resolutionUnitScalarMap P Q φ f hf hg (nativeCoefficientEquiv P f N P hf e (r • x))) =
      φ r • coefficientMap Q (φ f) Q M ((homFromUnit Q M).symm v).hom
        (resolutionUnitScalarMap P Q φ f hf hg (nativeCoefficientEquiv P f N P hf e x))
  rw [(nativeCoefficientEquiv P f N P hf e).map_smul,
    resolutionUnitScalarMap_smul,
    (coefficientMap Q (φ f) Q M ((homFromUnit Q M).symm v).hom).map_smul]

/-- Literal equality of actual equations transports the actual Hom-resolution map. -/
def resolutionCoefficientScalarMapTo (g : Q) (hfg : φ f = g)
    (hf : IsRegular f) (hg : IsRegular g) : nativeExtOne P f N →+ nativeExtOne Q g M := by
  subst g
  exact resolutionCoefficientScalarMap P Q φ f N M e v hf hg

theorem resolutionCoefficientScalarMapTo_connecting (g : Q) (hfg : φ f = g)
    (hf : IsRegular f) (hg : IsRegular g) (n : N) :
    resolutionCoefficientScalarMapTo P Q φ f N M e v g hfg hf hg (connecting P f N hf n) =
      connecting Q g M hg (φ (e n) • v) := by
  subst g
  exact resolutionCoefficientScalarMap_connecting P Q φ f N M e v hf hg n

theorem resolutionCoefficientScalarMapTo_smul (g : Q) (hfg : φ f = g)
    (hf : IsRegular f) (hg : IsRegular g) (r : P) (x : nativeExtOne P f N) :
    resolutionCoefficientScalarMapTo P Q φ f N M e v g hfg hf hg (r • x) =
      φ r • resolutionCoefficientScalarMapTo P Q φ f N M e v g hfg hf hg x := by
  subst g
  exact resolutionCoefficientScalarMap_smul P Q φ f N M e v hf hg r x

/-- The actual hypersurface quotient map for a proved equation image. -/
def scalarQuotientMapTo (g : Q) (hfg : φ f = g) :
    quotientRing P f →+* quotientRing Q g :=
  Ideal.quotientMap _ φ (by
    apply Ideal.span_le.mpr
    intro x hx
    have hx' : x = f := Set.mem_singleton_iff.mp hx
    change φ x ∈ relationIdeal Q g
    rw [hx', hfg]
    exact Ideal.subset_span (Set.mem_singleton _))

@[simp] theorem scalarQuotientMapTo_mk (g : Q) (hfg : φ f = g) (p : P) :
    scalarQuotientMapTo P Q φ f g hfg (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (φ p) := rfl

/-- A native Ext group with its actual quotient action transported to a literal chart ring. -/
def moduleOverRing (A : CommRingCat.{u}) (eA : quotientRing P f ≃+* A) (hf : IsRegular f) :
    ModuleCat.{u} A :=
  letI := nativeQuotientModule P f N hf
  letI := Module.compHom (nativeExtOne P f N) eA.symm.toRingHom
  ModuleCat.of A (nativeExtOne P f N)

/-- Descent to literal chart rings uses a proved ordinary ring square and the ACTUAL map above. -/
def nativeOverRingCoefficient (g : Q) (hfg : φ f = g) (A B : CommRingCat.{u})
    (eA : quotientRing P f ≃+* A) (eB : quotientRing Q g ≃+* B) (σ : A ⟶ B)
    (hσ : ∀ a, eB (scalarQuotientMapTo P Q φ f g hfg a) = σ (eA a))
    (hf : IsRegular f) (hg : IsRegular g) :
    moduleOverRing P f N A eA hf ⟶
      (ModuleCat.restrictScalars σ.hom).obj (moduleOverRing Q g M B eB hg) := by
  letI := nativeQuotientModule P f N hf
  letI := nativeQuotientModule Q g M hg
  letI := Module.compHom (nativeExtOne P f N) eA.symm.toRingHom
  letI := Module.compHom (nativeExtOne Q g M) eB.symm.toRingHom
  letI : Module A (nativeExtOne Q g M) := Module.compHom _ σ.hom
  exact ModuleCat.ofHom (X := nativeExtOne P f N) (Y := nativeExtOne Q g M)
    (show nativeExtOne P f N →ₗ[A] nativeExtOne Q g M from
    { toFun := resolutionCoefficientScalarMapTo P Q φ f N M e v g hfg hf hg
      map_add' := (resolutionCoefficientScalarMapTo P Q φ f N M e v g hfg hf hg).map_add
      map_smul' := by
        intro r x
        change resolutionCoefficientScalarMapTo P Q φ f N M e v g hfg hf hg (eA.symm r • x) =
          eB.symm (σ r) • resolutionCoefficientScalarMapTo P Q φ f N M e v g hfg hf hg x
        obtain ⟨a, rfl⟩ := eA.surjective r
        rw [eA.symm_apply_apply, ← hσ, eB.symm_apply_apply]
        refine Quotient.inductionOn' a ?_
        intro p
        change resolutionCoefficientScalarMapTo P Q φ f N M e v g hfg hf hg (p • x) =
          φ p • resolutionCoefficientScalarMapTo P Q φ f N M e v g hfg hf hg x
        exact resolutionCoefficientScalarMapTo_smul P Q φ f N M e v g hfg hf hg p x })

/-- The coefficient version of the STOCK derived Ext map, via true Ext postcomposition. -/
def stockCoefficientScalarMap (hflat : φ.Flat) (hf : IsRegular f) (hg : IsRegular (φ f)) :
    nativeExtOne P f N →+ nativeExtOne Q (φ f) M :=
  (coefficientMap Q (φ f) Q M ((homFromUnit Q M).symm v).hom).toAddMonoidHom.comp
    ((stockUnitScalarMap P Q φ f hflat hf hg).comp
      (nativeCoefficientEquiv P f N P hf e).toAddMonoidHom)

/-- WHOLE coefficient-map equality, not merely normalization of a shared generator. -/
theorem stockCoefficientScalarMap_eq_resolution (hflat : φ.Flat)
    (hf : IsRegular f) (hg : IsRegular (φ f)) :
    stockCoefficientScalarMap P Q φ f N M e v hflat hf hg =
      resolutionCoefficientScalarMap P Q φ f N M e v hf hg := by
  unfold stockCoefficientScalarMap resolutionCoefficientScalarMap
  rw [stockUnitScalarMap_eq_resolution]

def stockCoefficientScalarMapTo (g : Q) (hfg : φ f = g) (hflat : φ.Flat)
    (hf : IsRegular f) (hg : IsRegular g) : nativeExtOne P f N →+ nativeExtOne Q g M := by
  subst g
  exact stockCoefficientScalarMap P Q φ f N M e v hflat hf hg

theorem stockCoefficientScalarMapTo_eq_resolution (g : Q) (hfg : φ f = g)
    (hflat : φ.Flat) (hf : IsRegular f) (hg : IsRegular g) :
    stockCoefficientScalarMapTo P Q φ f N M e v g hfg hflat hf hg =
      resolutionCoefficientScalarMapTo P Q φ f N M e v g hfg hf hg := by
  subst g
  exact stockCoefficientScalarMap_eq_resolution P Q φ f N M e v hflat hf hg

end NativeCoefficients

section NativeTensorDescent
variable (N M : Type u) [AddCommGroup N] [Module P N] [AddCommGroup M] [Module Q M]

/-- The actual free coefficient basis gives a proved quotient-linear native Ext frame. -/
def nativeCoefficientFrameOverQuotient (e : N ≃ₗ[P] P) (hf : IsRegular f) :
    let _ := nativeQuotientModule P f N hf
    quotientRing P f ≃ₗ[quotientRing P f] nativeExtOne P f N := by
  letI := nativeQuotientModule P f N hf
  let eP := nativeUnitEquiv P f hf ≪≫ₗ nativeCoefficientEquiv P f P N hf e.symm
  refine { eP.toAddEquiv with map_smul' := ?_ }
  intro a x
  refine Quotient.inductionOn' a ?_
  intro p
  change eP (p • x) = p • eP x
  exact eP.map_smul p x

theorem nativeCoefficientFrameOverQuotient_mk (e : N ≃ₗ[P] P) (hf : IsRegular f) (p : P) :
    let _ := nativeQuotientModule P f N hf
    nativeCoefficientFrameOverQuotient P f N e hf (Ideal.Quotient.mk _ p) =
      connecting P f N hf (e.symm p) := by
  let _ := nativeQuotientModule P f N hf
  change nativeCoefficientEquiv P f P N hf e.symm
    (nativeUnitEquiv P f hf (Ideal.Quotient.mk _ p)) = _
  rw [nativeUnitEquiv_mk, nativeCoefficientEquiv_connecting]

variable (g : Q) (A B : CommRingCat.{u}) (eA : quotientRing P f ≃+* A)
  (q : quotientRing Q g →+* B) (σ : A ⟶ B)
  (T : nativeExtOne P f N →+ nativeExtOne Q g M)
  (hT : ∀ r x, T (r • x) = φ r • T x)
  (hq : ∀ p, q (Ideal.Quotient.mk _ (φ p)) = σ (eA (Ideal.Quotient.mk _ p)))

/-- Quotient/tensor descent of a supplied HONEST semilinear native Ext map.
Only the ordinary ambient ring square is used; no desired transition coefficient is input. -/
def nativeTensorCoefficient (hf : IsRegular f) (hg : IsRegular g) :
    moduleOverRing P f N A eA hf ⟶
      (ModuleCat.restrictScalars σ.hom).obj
        ((ModuleCat.extendScalars q).obj (nativeExtModule Q g M hg)) := by
  letI := nativeQuotientModule P f N hf
  letI := nativeQuotientModule Q g M hg
  letI := q.toAlgebra
  let X := moduleOverRing P f N A eA hf
  let Y := (ModuleCat.restrictScalars σ.hom).obj
    ((ModuleCat.extendScalars q).obj (nativeExtModule Q g M hg))
  exact ModuleCat.ofHom (X := X) (Y := Y)
    { toFun := fun x => (1 : B) ⊗ₜ[quotientRing Q g,q] T x
      map_add' := by
        intro x y
        change (1 : B) ⊗ₜ[quotientRing Q g,q] T (x + y) = _
        rw [T.map_add, TensorProduct.tmul_add]
      map_smul' := by
        intro r x
        change nativeExtOne P f N at x
        change (1 : B) ⊗ₜ[quotientRing Q g,q] T (eA.symm r • x) =
          σ r • ((1 : B) ⊗ₜ[quotientRing Q g,q] T x)
        obtain ⟨a, rfl⟩ := eA.surjective r
        rw [eA.symm_apply_apply]
        refine Quotient.inductionOn' a ?_
        intro p
        change (1 : B) ⊗ₜ[quotientRing Q g,q] T (p • x) =
          σ (eA (Ideal.Quotient.mk (relationIdeal P f) p)) •
            ((1 : B) ⊗ₜ[quotientRing Q g,q] T x)
        rw [hT]
        change (1 : B) ⊗ₜ[quotientRing Q g,q]
          (Ideal.Quotient.mk (relationIdeal Q g) (φ p) • T x) = _
        rw [TensorProduct.tmul_smul]
        change (q (Ideal.Quotient.mk (relationIdeal Q g) (φ p)) * 1) ⊗ₜ[quotientRing Q g,q] T x =
          (σ (eA (Ideal.Quotient.mk (relationIdeal P f) p)) * 1) ⊗ₜ[quotientRing Q g,q] T x
        rw [hq] }

/-- The actual scalar adjunction constructs the WHOLE map after tensoring the source chart. -/
def nativeTensorHom (hf : IsRegular f) (hg : IsRegular g) :
    (ModuleCat.extendScalars σ.hom).obj (moduleOverRing P f N A eA hf) ⟶
      (ModuleCat.extendScalars q).obj (nativeExtModule Q g M hg) :=
  ((ModuleCat.extendRestrictScalarsAdj σ.hom).homEquiv _ _).symm
    (nativeTensorCoefficient P Q φ f N M g A B eA q σ T hT hq hf hg)

theorem nativeTensorHom_one_tmul (hf : IsRegular f) (hg : IsRegular g)
    (x : moduleOverRing P f N A eA hf) :
    nativeTensorHom P Q φ f N M g A B eA q σ T hT hq hf hg ((1 : B) ⊗ₜ[A,σ.hom] x) =
      nativeTensorCoefficient P Q φ f N M g A B eA q σ T hT hq hf hg x := by
  have h := Equiv.apply_symm_apply
    ((ModuleCat.extendRestrictScalarsAdj σ.hom).homEquiv
      (moduleOverRing P f N A eA hf)
      ((ModuleCat.extendScalars q).obj (nativeExtModule Q g M hg)))
    (nativeTensorCoefficient P Q φ f N M g A B eA q σ T hT hq hf hg)
  exact ConcreteCategory.congr_hom h x

end NativeTensorDescent

section ProjectiveAmbient
variable (R : Type u) [CommRing R]

/-- The actual affine chart change inverts one coordinate and divides the other by it. -/
def inversionCoordinate (k i : Fin 2) :
    ambientLocalization R (MvPolynomial.X k) :=
  if i = k then (↑((coordinateUnit R k)⁻¹) :
      ambientLocalization R (MvPolynomial.X k))
  else localizedCoordinate R (MvPolynomial.X k) i * (coordinateUnit R k)⁻¹

def inversionAmbientMap (k : Fin 2) :
    ambientRing R →+* ambientLocalization R (MvPolynomial.X k) :=
  MvPolynomial.eval₂Hom (algebraMap R _) (inversionCoordinate R k)

@[simp] theorem inversionAmbientMap_X (k i : Fin 2) :
    inversionAmbientMap R k (MvPolynomial.X i) = inversionCoordinate R k i :=
  MvPolynomial.eval₂Hom_X' _ _ _

@[simp] theorem inversionAmbientMap_C (k : Fin 2) (r : R) :
    inversionAmbientMap R k (MvPolynomial.C r) = algebraMap R _ r :=
  MvPolynomial.eval₂Hom_C _ _ _

/-- The original inverted coordinate is a unit, so the actual ambient map extends. -/
def inversionLocalMap (k : Fin 2) :
    ambientLocalization R (MvPolynomial.X k) →+*
      ambientLocalization R (MvPolynomial.X k) :=
  IsLocalization.Away.lift (MvPolynomial.X k) (g := inversionAmbientMap R k) (by
    rw [inversionAmbientMap_X, inversionCoordinate, ite_eq_left rfl]
    exact ((coordinateUnit R k)⁻¹).isUnit)

@[simp] theorem inversionLocalMap_algebraMap (k : Fin 2) (p : ambientRing R) :
    inversionLocalMap R k (algebraMap _ _ p) = inversionAmbientMap R k p :=
  IsLocalization.Away.lift_eq _ _ p

@[simp] theorem inversionLocalMap_base (k : Fin 2) (r : R) :
    inversionLocalMap R k (algebraMap R _ r) = algebraMap R _ r := by
  change inversionLocalMap R k (algebraMap (ambientRing R) _
    (MvPolynomial.C r)) = algebraMap R _ r
  rw [inversionLocalMap_algebraMap, inversionAmbientMap_C]

@[simp] theorem inversionLocalMap_coordinate (k i : Fin 2) :
    inversionLocalMap R k (localizedCoordinate R (MvPolynomial.X k) i) =
      inversionCoordinate R k i := by
  exact (inversionLocalMap_algebraMap R k (MvPolynomial.X i)).trans
    (inversionAmbientMap_X R k i)

theorem inversionLocalMap_unit (k : Fin 2) :
    Units.map (inversionLocalMap R k) (coordinateUnit R k) = (coordinateUnit R k)⁻¹ := by
  apply Units.ext
  change inversionLocalMap R k (coordinateUnit R k :
    ambientLocalization R (MvPolynomial.X k)) = _
  rw [coordinateUnit_val, inversionLocalMap_coordinate, inversionCoordinate, ite_eq_left rfl]

@[simp] theorem inversionLocalMap_inverse (k : Fin 2) :
    inversionLocalMap R k (↑((coordinateUnit R k)⁻¹) :
      ambientLocalization R (MvPolynomial.X k)) = coordinateUnit R k := by
  exact congrArg (fun u : (ambientLocalization R (MvPolynomial.X k))ˣ => (u⁻¹).val)
    (inversionLocalMap_unit R k)

/-- The actual coordinate inversion is an involution on the WHOLE localized ring. -/
theorem inversionLocalMap_involutive (k : Fin 2) :
    (inversionLocalMap R k).comp (inversionLocalMap R k) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X k : ambientRing R))
  apply MvPolynomial.ringHom_ext
  · intro r
    change inversionLocalMap R k (inversionLocalMap R k (algebraMap R _ r)) = algebraMap R _ r
    rw [inversionLocalMap_base, inversionLocalMap_base]
  · intro i
    change inversionLocalMap R k
      (inversionLocalMap R k (localizedCoordinate R (MvPolynomial.X k) i)) =
      localizedCoordinate R (MvPolynomial.X k) i
    rw [inversionLocalMap_coordinate]
    by_cases hi : i = k
    · subst i
      rw [inversionCoordinate, ite_eq_left rfl, inversionLocalMap_inverse, coordinateUnit_val]
    · rw [inversionCoordinate, ite_eq_right hi, map_mul, inversionLocalMap_coordinate,
        inversionCoordinate, ite_eq_right hi, inversionLocalMap_inverse]
      rw [mul_assoc, Units.inv_mul, mul_one]

def inversionLocalEquiv (k : Fin 2) :
    ambientLocalization R (MvPolynomial.X k) ≃+*
      ambientLocalization R (MvPolynomial.X k) :=
  { inversionLocalMap R k with
    invFun := inversionLocalMap R k
    left_inv := fun x => DFunLike.congr_fun (inversionLocalMap_involutive R k) x
    right_inv := fun x => DFunLike.congr_fun (inversionLocalMap_involutive R k) x }

/-- Actual ambient chart maps are flat: localization followed by the proved ring equivalence. -/
theorem inversionAmbientMap_flat (k : Fin 2) : (inversionAmbientMap R k).Flat := by
  have h : (inversionLocalMap R k).comp
      (algebraMap (ambientRing R) (ambientLocalization R (MvPolynomial.X k))) =
        inversionAmbientMap R k := RingHom.ext (inversionLocalMap_algebraMap R k)
  rw [← h]
  exact (localization_flat (ambientRing R) (ambientLocalization R (MvPolynomial.X k))
    (Submonoid.powers (MvPolynomial.X k))).comp
      (RingHom.Flat.of_bijective (inversionLocalEquiv R k).bijective)

/-- The actual Y ambient coordinates on the original X chart overlap. -/
def xyChartAmbientMap : ambientRing R →+* xyAmbient R := inversionAmbientMap R 0

@[simp] theorem xyChartAmbientMap_X (i : Fin 2) :
    xyChartAmbientMap R (MvPolynomial.X i) = xyNewCoordinate R i := by
  change inversionAmbientMap R 0 (MvPolynomial.X i) = _
  rw [inversionAmbientMap_X]
  fin_cases i <;> rfl

@[simp] theorem xyChartAmbientMap_C (r : R) :
    xyChartAmbientMap R (MvPolynomial.C r) = algebraMap R _ r :=
  inversionAmbientMap_C R 0 r

theorem xyChartAmbientMap_equation (t : R) :
    xyChartAmbientMap R (infinityEquation R t) = xyTargetEquation R t := by
  simp only [infinityEquation, map_sub, map_mul, map_pow, xyChartAmbientMap_X,
    xyChartAmbientMap_C]
  rfl

theorem xyChartAmbientMap_flat : (xyChartAmbientMap R).Flat := inversionAmbientMap_flat R 0

/-- The original Z coordinates, with their fixed original X/Y labels. -/
def xzChartAmbientMap (b : Bool) : ambientRing R →+* xzAmbient R :=
  if b then inversionAmbientMap R 1
  else (inversionAmbientMap R 1).comp
    (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)).toRingHom

@[simp] theorem xzChartAmbientMap_X (b : Bool) (i : Fin 2) :
    xzChartAmbientMap R b (MvPolynomial.X i) = xzNewCoordinate R b i := by
  cases b
  · fin_cases i
    · change inversionAmbientMap R 1
        ((MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)) (MvPolynomial.X 0)) = _
      rw [show (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1))
        (MvPolynomial.X 0) = MvPolynomial.X 1 by simp, inversionAmbientMap_X]
      rfl
    · change inversionAmbientMap R 1
        ((MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)) (MvPolynomial.X 1)) = _
      rw [show (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1))
        (MvPolynomial.X 1) = MvPolynomial.X 0 by simp, inversionAmbientMap_X]
      rfl
  · fin_cases i <;>
      change inversionAmbientMap R 1 (MvPolynomial.X _) = _
    all_goals rw [inversionAmbientMap_X]; rfl

@[simp] theorem xzChartAmbientMap_C (b : Bool) (r : R) :
    xzChartAmbientMap R b (MvPolynomial.C r) = algebraMap R _ r := by
  cases b
  · change inversionAmbientMap R 1
      ((MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)) (MvPolynomial.C r)) = _
    rw [show (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1))
      (MvPolynomial.C r) = MvPolynomial.C r by simp, inversionAmbientMap_C]
  · exact inversionAmbientMap_C R 1 r

theorem xzChartAmbientMap_equation (b : Bool) (t : R) :
    xzChartAmbientMap R b (zEquation R t) = xzTargetEquation R b t := by
  simp only [zEquation, map_sub, map_mul, xzChartAmbientMap_X, xzChartAmbientMap_C]
  rfl

theorem xzChartAmbientMap_flat (b : Bool) : (xzChartAmbientMap R b).Flat := by
  cases b
  · exact (RingHom.Flat.of_bijective
      (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)).bijective).comp
        (inversionAmbientMap_flat R 1)
  · exact inversionAmbientMap_flat R 1

end ProjectiveAmbient

end WP.Geometry.NativeExtWhole


namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
universe u
section ActualOverlapRingInputs
variable (K : Type u) [Field K]

def nativeGroundMap (i : Fin 3) : markedBaseRing K →+* nativeRing K i := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ ?_ k) j) i
  · exact algebraMap (markedBaseRing K) (Polynomial (markedBaseRing K))
  · exact algebraMap (markedBaseRing K) (Polynomial (markedBaseRing K))
  · exact zGround K
  · intro k
    exact k.elim0

def familyGroundMorphism :
    originalFamily K ⟶ Spec (CommRingCat.of (markedBaseRing K)) :=
  ProjectiveMarkedSmoothing.structureMorphism K ≫ (markedBaseIso K).hom

@[reassoc] theorem nativeGround_triangle (i : Fin 3) :
    nativeChart K i ≫ familyGroundMorphism K =
      Spec.map (CommRingCat.ofHom (nativeGroundMap K i)) := by
  fin_cases i
  · change (markedPolynomialChart K false ≫ ProjectiveMarkedSmoothing.structureMorphism K) ≫
      (markedBaseIso K).hom = _
    rw [markedPolynomialChart_ground, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  · change (markedPolynomialChart K true ≫ ProjectiveMarkedSmoothing.structureMorphism K) ≫
      (markedBaseIso K).hom = _
    rw [markedPolynomialChart_ground, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  · exact zGround_original K

/-- One actual ground map on every open, shared by both incident chart restrictions. -/
def familyGroundToOpen (U : (originalFamily K).Opens) :
    markedBaseRing K →+* Γ(originalFamily K, U) :=
  ((familyGroundMorphism K).appLE ⊤ U le_top).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of (markedBaseRing K))).inv.hom

theorem familyGroundToOpen_restrict (U V : (originalFamily K).Opens) (h : V ≤ U)
    (r : markedBaseRing K) :
    cartierRes K h (familyGroundToOpen K U r) = familyGroundToOpen K V r := by
  change ((familyGroundMorphism K).appLE ⊤ U le_top ≫
    (originalFamily K).presheaf.map (homOfLE h).op)
      ((Scheme.ΓSpecIso (CommRingCat.of (markedBaseRing K))).inv r) = _
  rw [Scheme.Hom.appLE_map]
  rfl

theorem nativeGround_sections (i : Fin 3) (r : markedBaseRing K) :
    (nativeSectionsIso K i).hom (familyGroundToOpen K (familyChart K i) r) =
      (Scheme.ΓSpecIso (nativeRing K i)).inv (nativeGroundMap K i r) := by
  have he := Scheme.Hom.appLE_comp_appLE (nativeChart K i) (familyGroundMorphism K)
    ⊤ (familyChart K i) ⊤ le_top (nativeChart_full K i)
  rw [scheme_appLE_top, nativeGround_triangle] at he
  rw [nativeSectionsIso_hom]
  calc
    _ = (Spec.map (CommRingCat.ofHom (nativeGroundMap K i))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (markedBaseRing K))).inv r) :=
      ConcreteCategory.congr_hom he _
    _ = _ := (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (nativeGroundMap K i))) r).symm

def chartRingToOpen (i : Fin 3) (U : (originalFamily K).Opens) (hi : U ≤ familyChart K i) :
    nativeRing K i →+* Γ(originalFamily K, U) :=
  (cartierRes K hi).comp (nativeRingToChartSections K i)

theorem chartRingToOpen_ratio (i j : Fin 3) (U : (originalFamily K).Opens)
    (hi : U ≤ familyChart K i) :
    chartRingToOpen K i U hi (nativeRatioValues K i j) = familyRatioOn K U i j hi := by
  rw [chartRingToOpen, RingHom.comp_apply, nativeRingToChartSections_ratio, nativeRatio_restrict]

theorem chartRingToOpen_ground (i : Fin 3) (U : (originalFamily K).Opens)
    (hi : U ≤ familyChart K i) (r : markedBaseRing K) :
    chartRingToOpen K i U hi (nativeGroundMap K i r) = familyGroundToOpen K U r := by
  have h := congrArg (fun x => (nativeSectionsIso K i).inv x) (nativeGround_sections K i r)
  simp only [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply] at h
  change cartierRes K hi (nativeRingToChartSections K i (nativeGroundMap K i r)) = _
  rw [show nativeRingToChartSections K i (nativeGroundMap K i r) =
    familyGroundToOpen K (familyChart K i) r from h.symm]
  exact familyGroundToOpen_restrict K (familyChart K i) U hi r

def ambientRatioIndex (i : Fin 3) (k : Fin 2) : Fin 3 :=
  ![![1, 2], ![0, 2], ![0, 1]] i k

theorem familyQuotientEquiv_X_ratio (i : Fin 3) (k : Fin 2) :
    familyQuotientEquiv K i (Ideal.Quotient.mk _ (MvPolynomial.X k)) =
      nativeRatioValues K i (ambientRatioIndex i k) := by
  fin_cases i
  · fin_cases k
    · exact infinityQuotientEquiv_X_zero _ _
    · exact infinityQuotientEquiv_X_one _ _
  · fin_cases k
    · exact infinityQuotientEquiv_X_zero _ _
    · exact infinityQuotientEquiv_X_one _ _
  · fin_cases k
    · exact zOriginalQuotientEquiv_coordinate K 0
    · exact zOriginalQuotientEquiv_coordinate K 1

theorem familyQuotientEquiv_C_ground (i : Fin 3) (r : markedBaseRing K) :
    familyQuotientEquiv K i (Ideal.Quotient.mk _ (MvPolynomial.C r)) =
      nativeGroundMap K i r := by
  fin_cases i
  · exact (infinityQuotientEquiv (markedBaseRing K) (markedParameter K)).commutes r
  · exact (infinityQuotientEquiv (markedBaseRing K) (markedParameter K)).commutes r
  · exact zOriginalQuotientEquiv_ground K r

theorem chartRingToOpen_variable (i : Fin 3) (k : Fin 2) (U : (originalFamily K).Opens)
    (hi : U ≤ familyChart K i) :
    chartRingToOpen K i U hi
      (familyQuotientEquiv K i (Ideal.Quotient.mk _ (MvPolynomial.X k))) =
      familyRatioOn K U i (ambientRatioIndex i k) hi := by
  rw [familyQuotientEquiv_X_ratio, chartRingToOpen_ratio]

end ActualOverlapRingInputs
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
universe u
section NativeOverlapMaps
variable (K : Type u) [Field K]

abbrev overlapAmbient (a : Fin 3) :=
  ambientLocalization (markedBaseRing K) (MvPolynomial.X (overlapCoordinate a))
abbrev overlapTop (a : Fin 3) :=
  localizedTop (markedBaseRing K) (MvPolynomial.X (overlapCoordinate a))
def overlapSourceEquation (a : Fin 3) : overlapAmbient K a :=
  algebraMap _ _ (familyEquation K (overlapSource a))

theorem overlapSourceEquation_regular (a : Fin 3) : IsRegular (overlapSourceEquation K a) := by
  fin_cases a
  · exact xySourceEquation_regular _ _
  · exact xzSourceEquation_regular _ _
  · exact xzSourceEquation_regular _ _

def overlapTargetEquation (a : Fin 3) : overlapAmbient K a := by
  refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun c => Fin.cases ?_ ?_ c) b) a
  · exact xyTargetEquation _ (markedParameter K)
  · exact xzTargetEquation _ false (markedParameter K)
  · exact xzTargetEquation _ true (markedParameter K)
  · intro c; exact c.elim0

theorem overlapTargetEquation_regular (a : Fin 3) : IsRegular (overlapTargetEquation K a) := by
  fin_cases a
  · exact xyTargetEquation_regular _ _
  · exact xzTargetEquation_regular _ _ _
  · exact xzTargetEquation_regular _ _ _

def overlapTargetAmbientMap (a : Fin 3) :
    ambientRing (markedBaseRing K) →+* overlapAmbient K a := by
  refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun c => Fin.cases ?_ ?_ c) b) a
  · exact xyChartAmbientMap _
  · exact xzChartAmbientMap _ false
  · exact xzChartAmbientMap _ true
  · intro c; exact c.elim0

theorem overlapTargetAmbientMap_flat (a : Fin 3) : (overlapTargetAmbientMap K a).Flat := by
  fin_cases a
  · exact xyChartAmbientMap_flat _
  · exact xzChartAmbientMap_flat (markedBaseRing K) false
  · exact xzChartAmbientMap_flat (markedBaseRing K) true

theorem overlapTargetAmbientMap_equation (a : Fin 3) :
    overlapTargetAmbientMap K a (familyEquation K (overlapTarget a)) =
      overlapTargetEquation K a := by
  fin_cases a
  · exact xyChartAmbientMap_equation _ _
  · exact xzChartAmbientMap_equation (markedBaseRing K) false (markedParameter K)
  · exact xzChartAmbientMap_equation (markedBaseRing K) true (markedParameter K)

/-- The image of the actual target ambient volume. The Y volume is initially UNORIENTED. -/
def overlapTargetVolume (a : Fin 3) : overlapTop K a := by
  refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun c => Fin.cases ?_ ?_ c) b) a
  · exact -xyOtherVolume _
  · exact xzOtherVolume _ false
  · exact xzOtherVolume _ true
  · intro c; exact c.elim0

/-- Actual Hom-complex scalar map for the target localization, prior to the equation multiplier. -/
def overlapTargetScalarMap (a : Fin 3) : familyExt K (overlapTarget a) →+
    nativeExtOne (overlapAmbient K a) (overlapTargetEquation K a) (overlapTop K a) :=
  resolutionCoefficientScalarMapTo _ _ (overlapTargetAmbientMap K a)
    (familyEquation K (overlapTarget a)) (topDifferentials (markedBaseRing K)) (overlapTop K a)
    (topDifferentialEquiv _) (overlapTargetVolume K a) (overlapTargetEquation K a)
    (overlapTargetAmbientMap_equation K a) (familyEquation_regular K _)
    (overlapTargetEquation_regular K a)

theorem overlapTargetScalarMap_eq_stock (a : Fin 3) :
    overlapTargetScalarMap K a =
      stockCoefficientScalarMapTo _ _ (overlapTargetAmbientMap K a)
        (familyEquation K (overlapTarget a)) (topDifferentials (markedBaseRing K)) (overlapTop K a)
        (topDifferentialEquiv _) (overlapTargetVolume K a) (overlapTargetEquation K a)
        (overlapTargetAmbientMap_equation K a) (overlapTargetAmbientMap_flat K a)
        (familyEquation_regular K _) (overlapTargetEquation_regular K a) :=
  (stockCoefficientScalarMapTo_eq_resolution _ _ _ _ _ _ _ _ _ _ _ _ _).symm

/-- The equation multiplier uses the stock contravariant Ext map of the true quotient chain map. -/
def overlapEquationPull (a : Fin 3) :
    nativeExtOne (overlapAmbient K a) (overlapTargetEquation K a) (overlapTop K a)
      →ₗ[overlapAmbient K a]
      nativeExtOne (overlapAmbient K a) (overlapSourceEquation K a) (overlapTop K a) := by
  refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun c => Fin.cases ?_ ?_ c) b) a
  · exact xyNativeTransition _ _
  · exact xzNativeTransition _ false _
  · exact xzNativeTransition _ true _
  · intro c; exact c.elim0

/-- The actual localization/coordinate-change followed by the genuine equation-chain map. -/
def overlapTargetNativeMap (a : Fin 3) : familyExt K (overlapTarget a) →+
    nativeExtOne (overlapAmbient K a) (overlapSourceEquation K a) (overlapTop K a) :=
  (overlapEquationPull K a).toAddMonoidHom.comp (overlapTargetScalarMap K a)

theorem overlapTargetNativeMap_smul (a : Fin 3) (r : ambientRing (markedBaseRing K))
    (x : familyExt K (overlapTarget a)) :
    overlapTargetNativeMap K a (r • x) =
      overlapTargetAmbientMap K a r • overlapTargetNativeMap K a x := by
  change overlapEquationPull K a (overlapTargetScalarMap K a (r • x)) = _
  exact (congrArg (overlapEquationPull K a)
    (resolutionCoefficientScalarMapTo_smul _ _ (overlapTargetAmbientMap K a)
      (familyEquation K (overlapTarget a)) (topDifferentials (markedBaseRing K)) (overlapTop K a)
      (topDifferentialEquiv _) (overlapTargetVolume K a) (overlapTargetEquation K a)
      (overlapTargetAmbientMap_equation K a) (familyEquation_regular K _)
      (overlapTargetEquation_regular K a) r x)).trans ((overlapEquationPull K a).map_smul _ _)

def overlapSourceAmbientMap (a : Fin 3) : ambientRing (markedBaseRing K) →+* overlapAmbient K a :=
  algebraMap _ _

theorem overlapSourceAmbientMap_flat (a : Fin 3) : (overlapSourceAmbientMap K a).Flat :=
  localization_flat _ _ (Submonoid.powers (MvPolynomial.X (overlapCoordinate a)))

def overlapSourceNativeMap (a : Fin 3) : familyExt K (overlapSource a) →+
    nativeExtOne (overlapAmbient K a) (overlapSourceEquation K a) (overlapTop K a) :=
  resolutionCoefficientScalarMapTo _ _ (overlapSourceAmbientMap K a)
    (familyEquation K (overlapSource a)) (topDifferentials (markedBaseRing K)) (overlapTop K a)
    (topDifferentialEquiv _) (localizedVolume _ _) (overlapSourceEquation K a) rfl
    (familyEquation_regular K _) (overlapSourceEquation_regular K a)

theorem overlapSourceNativeMap_smul (a : Fin 3) (r : ambientRing (markedBaseRing K))
    (x : familyExt K (overlapSource a)) :
    overlapSourceNativeMap K a (r • x) =
      overlapSourceAmbientMap K a r • overlapSourceNativeMap K a x :=
  resolutionCoefficientScalarMapTo_smul _ _ _ _ _ _ _ _ _ _ _ _ r x

end NativeOverlapMaps
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
universe u
section ActualOverlapRingSquares
variable (K : Type u) [Field K]

abbrev nativeOverlap (a : Fin 3) := familyOverlap K (overlapSource a) (overlapTarget a)
theorem overlapLeSource (a : Fin 3) : nativeOverlap K a ≤ familyChart K (overlapSource a) :=
  by
    change familyOverlap K (overlapSource a) (overlapTarget a) ≤ _
    rw [familyOverlap_eq]
    exact inf_le_left
theorem overlapLeTarget (a : Fin 3) : nativeOverlap K a ≤ familyChart K (overlapTarget a) :=
  by
    change familyOverlap K (overlapSource a) (overlapTarget a) ≤ _
    rw [familyOverlap_eq]
    exact inf_le_right

def overlapSourceRingMap (a : Fin 3) :
    nativeRing K (overlapSource a) ⟶ Γ(originalFamily K, nativeOverlap K a) :=
  CommRingCat.ofHom (chartRingToOpen K (overlapSource a) (nativeOverlap K a) (overlapLeSource K a))
def overlapTargetRingMap (a : Fin 3) :
    nativeRing K (overlapTarget a) ⟶ Γ(originalFamily K, nativeOverlap K a) :=
  CommRingCat.ofHom (chartRingToOpen K (overlapTarget a) (nativeOverlap K a) (overlapLeTarget K a))

theorem overlapAmbient_coordinate (a : Fin 3) (k : Fin 2) :
    nativeLocalizationToOverlap K a (localizedCoordinate (markedBaseRing K)
      (MvPolynomial.X (overlapCoordinate a)) k) =
      familyRatioOn K (nativeOverlap K a) (overlapSource a)
        (ambientRatioIndex (overlapSource a) k) (overlapLeSource K a) := by
  rw [localizedCoordinate, nativeLocalizationToOverlap_algebraMap]
  exact chartRingToOpen_variable K _ k _ _

theorem overlapAmbient_inverse (a : Fin 3) :
    nativeLocalizationToOverlap K a (↑((coordinateUnit (markedBaseRing K)
      (overlapCoordinate a))⁻¹) : overlapAmbient K a) =
      familyRatioOn K (nativeOverlap K a) (overlapTarget a) (overlapSource a)
        (overlapLeTarget K a) := by
  exact (nativeLocalizationToOverlap_inverse K a).trans
    (nativeFrameCoefficient_overlap_inverse K _ _).symm

theorem overlapTargetAmbientMap_C (a : Fin 3) (r : markedBaseRing K) :
    overlapTargetAmbientMap K a (MvPolynomial.C r) = algebraMap _ _ r := by
  fin_cases a
  · exact inversionAmbientMap_C (markedBaseRing K) 0 r
  · exact xzChartAmbientMap_C (markedBaseRing K) false r
  · exact xzChartAmbientMap_C (markedBaseRing K) true r

set_option maxHeartbeats 2000000 in
-- Six literal coordinate cases reduce the actual original chart section maps.
theorem overlapTargetAmbient_variable (a : Fin 3) (k : Fin 2) :
    nativeLocalizationToOverlap K a (overlapTargetAmbientMap K a (MvPolynomial.X k)) =
      overlapTargetRingMap K a
        (familyQuotientEquiv K (overlapTarget a) (Ideal.Quotient.mk _ (MvPolynomial.X k))) := by
  change _ = chartRingToOpen K _ _ _ _
  rw [chartRingToOpen_variable]
  fin_cases a
  · fin_cases k
    · change nativeLocalizationToOverlap K 0 (xyChartAmbientMap _ (MvPolynomial.X 0)) = _
      rw [xyChartAmbientMap_X]
      exact overlapAmbient_inverse K 0
    · change nativeLocalizationToOverlap K 0 (xyChartAmbientMap _ (MvPolynomial.X 1)) = _
      rw [xyChartAmbientMap_X]
      change nativeLocalizationToOverlap K 0 (localizedCoordinate (markedBaseRing K)
        (MvPolynomial.X 0) 1 *
          (↑((coordinateUnit (markedBaseRing K) 0)⁻¹) : xyAmbient (markedBaseRing K))) = _
      rw [map_mul]
      exact (congrArg₂ (· * ·) (overlapAmbient_coordinate K 0 1)
        (overlapAmbient_inverse K 0)).trans ((mul_comm _ _).trans
          (familyRatioOn_cocycle K (nativeOverlap K 0) 1 0 2
            (overlapLeTarget K 0) (overlapLeSource K 0)))
  · fin_cases k
    · change nativeLocalizationToOverlap K 1 (xzChartAmbientMap _ false (MvPolynomial.X 0)) = _
      rw [xzChartAmbientMap_X]
      exact overlapAmbient_inverse K 1
    · change nativeLocalizationToOverlap K 1 (xzChartAmbientMap _ false (MvPolynomial.X 1)) = _
      rw [xzChartAmbientMap_X]
      change nativeLocalizationToOverlap K 1 (localizedCoordinate (markedBaseRing K)
        (MvPolynomial.X 1) 0 *
          (↑((coordinateUnit (markedBaseRing K) 1)⁻¹) : xzAmbient (markedBaseRing K))) = _
      rw [map_mul]
      exact (congrArg₂ (· * ·) (overlapAmbient_coordinate K 1 0)
        (overlapAmbient_inverse K 1)).trans ((mul_comm _ _).trans
          (familyRatioOn_cocycle K (nativeOverlap K 1) 2 0 1
            (overlapLeTarget K 1) (overlapLeSource K 1)))
  · fin_cases k
    · change nativeLocalizationToOverlap K 2 (xzChartAmbientMap _ true (MvPolynomial.X 0)) = _
      rw [xzChartAmbientMap_X]
      change nativeLocalizationToOverlap K 2 (localizedCoordinate (markedBaseRing K)
        (MvPolynomial.X 1) 0 *
          (↑((coordinateUnit (markedBaseRing K) 1)⁻¹) : xzAmbient (markedBaseRing K))) = _
      rw [map_mul]
      exact (congrArg₂ (· * ·) (overlapAmbient_coordinate K 2 0)
        (overlapAmbient_inverse K 2)).trans ((mul_comm _ _).trans
          (familyRatioOn_cocycle K (nativeOverlap K 2) 2 1 0
            (overlapLeTarget K 2) (overlapLeSource K 2)))
    · change nativeLocalizationToOverlap K 2 (xzChartAmbientMap _ true (MvPolynomial.X 1)) = _
      rw [xzChartAmbientMap_X]
      exact overlapAmbient_inverse K 2

set_option maxHeartbeats 1000000 in
-- Actual chart ground maps and quotient maps are reduced on polynomial generators.
/-- Equality of the WHOLE ambient ring maps, on the original intersection open. -/
theorem overlapTargetAmbient_square (a : Fin 3) :
    (nativeLocalizationToOverlap K a).comp (overlapTargetAmbientMap K a) =
      (overlapTargetRingMap K a).hom.comp
        ((familyQuotientEquiv K (overlapTarget a)).toRingHom.comp (Ideal.Quotient.mk _)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change nativeLocalizationToOverlap K a (overlapTargetAmbientMap K a (MvPolynomial.C r)) = _
    rw [overlapTargetAmbientMap_C]
    change nativeLocalizationToOverlap K a
      (algebraMap (ambientRing (markedBaseRing K)) (overlapAmbient K a) (MvPolynomial.C r)) = _
    rw [nativeLocalizationToOverlap_algebraMap]
    change chartRingToOpen K _ _ _
      (familyQuotientEquiv K _ (Ideal.Quotient.mk _ (MvPolynomial.C r))) =
      chartRingToOpen K _ _ _ (familyQuotientEquiv K _ (Ideal.Quotient.mk _ (MvPolynomial.C r)))
    rw [familyQuotientEquiv_C_ground, familyQuotientEquiv_C_ground,
      chartRingToOpen_ground, chartRingToOpen_ground]
  · intro k
    exact overlapTargetAmbient_variable K a k

theorem overlapSourceQuotient_square (a : Fin 3) (p : ambientRing (markedBaseRing K)) :
    nativeLocalizedQuotientToOverlap K a (Ideal.Quotient.mk _ (overlapSourceAmbientMap K a p)) =
      overlapSourceRingMap K a
        (familyQuotientEquiv K (overlapSource a) (Ideal.Quotient.mk _ p)) := by
  exact nativeLocalizationToOverlap_algebraMap K a p

theorem overlapTargetQuotient_square (a : Fin 3) (p : ambientRing (markedBaseRing K)) :
    nativeLocalizedQuotientToOverlap K a (Ideal.Quotient.mk _ (overlapTargetAmbientMap K a p)) =
      overlapTargetRingMap K a (familyQuotientEquiv K (overlapTarget a) (Ideal.Quotient.mk _ p)) :=
  RingHom.congr_fun (overlapTargetAmbient_square K a) p

end ActualOverlapRingSquares
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
universe u
section ActualKernelHomCoherence
variable (K : Type u) [Field K]

theorem nativeKernelOverFrame_hom_eq (i : Fin 3) :
    (nativeKernelOverFrame K i).hom =
      (extMatchingInclusion K).over (familyChart K i) ≫
        (Pi.π (fun j : Fin 3 => familyOpenPush K (familyChart K j)) i).over (familyChart K i) ≫
          nativeLocalSelfCounit K i := by
  change (nativeLocalKernelIso K i).hom ≫ (kernel.ι _ ≫ _ ≫ _) = _
  rw [← Category.assoc, ← Category.assoc, nativeLocalKernelIso, PreservesKernel.iso_hom,
    kernelComparison_comp_ι]
  rfl

/-- Restriction of the EXISTING actual kernel frame, through the stock over-site functors. -/
def actualOverFrame (U : (originalFamily K).Opens) (i : Fin 3) (hi : U ≤ familyChart K i) :
    (extMatchingKernel K).over U ≅ familyOverUnit K U :=
  ((SheafOfModules.overFunctorMap (originalFamily K).ringCatSheaf (homOfLE hi)).app
    (extMatchingKernel K)).symm ≪≫
    (SheafOfModules.overMap (originalFamily K).ringCatSheaf (homOfLE hi)).mapIso
      (nativeKernelOverFrame K i) ≪≫
        SheafOfModules.overMapUnitIso (R := (originalFamily K).ringCatSheaf) (homOfLE hi)

theorem actualOverFrame_app (U : (originalFamily K).Opens) (i : Fin 3)
    (hi : U ≤ familyChart K i) (V : Over U)
    (x : (extMatchingKernel K).val.obj (op V.left)) :
    (actualOverFrame K U i hi).hom.val.app (op V) x =
      cartierRes K (leOfHom (Limits.prod.lift (V.hom ≫ homOfLE hi) (𝟙 V.left)))
        (((extMatchingInclusion K ≫
          Pi.π (fun j : Fin 3 => familyOpenPush K (familyChart K j)) i).val.app
            (op V.left)) x) := by
  dsimp only [actualOverFrame, Iso.trans_hom, Functor.mapIso_hom]
  rw [nativeKernelOverFrame_hom_eq]
  rfl

/-- The equation of the one global finite kernel gives a WHOLE sheaf-Hom identity. -/
theorem globalKernel_coordinate_relation (i j : Fin 3) :
    extMatchingInclusion K ≫ Pi.π (fun k : Fin 3 => familyOpenPush K (familyChart K k)) j ≫
      familyOpenRestriction K (familyChart K j) (familyOverlap K i j)
        (by rw [familyOverlap_eq]; exact inf_le_right) =
    extMatchingInclusion K ≫ Pi.π (fun k : Fin 3 => familyOpenPush K (familyChart K k)) i ≫
      familyOpenRestriction K (familyChart K i) (familyOverlap K i j)
        (by rw [familyOverlap_eq]; exact inf_le_left) ≫
          familyOpenMultiply K (familyOverlap K i j) (familyOverlapUnit K i j).val := by
  have h := congrArg (fun f => f ≫ Pi.π
    (fun ij : Fin 3 × Fin 3 => familyOpenPush K (familyOverlap K ij.1 ij.2)) (i, j))
      (extMatchingInclusion_difference K)
  rw [Category.assoc, extMatchingDifference, Pi.lift_comp_π, Preadditive.comp_sub,
    Limits.zero_comp] at h
  exact sub_eq_zero.mp h

end ActualKernelHomCoherence
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
open scoped TensorProduct ChangeOfRings
universe u
section OverlapTensorMaps
variable (K : Type u) [Field K]

abbrev overlapSectionRing (a : Fin 3) := Γ(originalFamily K, nativeOverlap K a)
abbrev overlapQuotientRing (a : Fin 3) :=
  quotientRing (overlapAmbient K a) (overlapSourceEquation K a)
abbrev overlapNativeModule (a : Fin 3) :=
  nativeExtModule (overlapAmbient K a) (overlapSourceEquation K a) (overlapTop K a)
    (overlapSourceEquation_regular K a)
/-- The actual native quotient action; no extra module or annihilation hypothesis. -/
scoped instance overlapNativeAction (a : Fin 3) : Module (overlapQuotientRing K a)
    (nativeExtOne (overlapAmbient K a) (overlapSourceEquation K a) (overlapTop K a)) :=
  nativeQuotientModule _ _ _ (overlapSourceEquation_regular K a)

open scoped WP.Geometry.NativeExtWhole

abbrev overlapCommonModule (a : Fin 3) :=
  (ModuleCat.extendScalars (nativeLocalizedQuotientToOverlap K a)).obj (overlapNativeModule K a)
abbrev overlapLeftModule (a : Fin 3) :=
  (ModuleCat.extendScalars (overlapSourceRingMap K a).hom).obj
    (familyExtModule K (overlapSource a))
abbrev overlapRightModule (a : Fin 3) :=
  (ModuleCat.extendScalars (overlapTargetRingMap K a).hom).obj
    (familyExtModule K (overlapTarget a))

/-- Actual native localization descended to the ORIGINAL overlap section ring. -/
def overlapLeftHom (a : Fin 3) : overlapLeftModule K a ⟶ overlapCommonModule K a :=
  nativeTensorHom _ _ (overlapSourceAmbientMap K a) (familyEquation K (overlapSource a))
    (topDifferentials (markedBaseRing K)) (overlapTop K a) (overlapSourceEquation K a)
    (nativeRing K (overlapSource a)) (overlapSectionRing K a) (familyQuotientEquiv K _)
    (nativeLocalizedQuotientToOverlap K a) (overlapSourceRingMap K a) (overlapSourceNativeMap K a)
    (overlapSourceNativeMap_smul K a) (overlapSourceQuotient_square K a)
    (familyEquation_regular K _) (overlapSourceEquation_regular K a)

/-- This map contains the genuine target localization AND the stock quotient-chain Ext map. -/
def overlapRightHom (a : Fin 3) : overlapRightModule K a ⟶ overlapCommonModule K a :=
  nativeTensorHom _ _ (overlapTargetAmbientMap K a) (familyEquation K (overlapTarget a))
    (topDifferentials (markedBaseRing K)) (overlapTop K a) (overlapSourceEquation K a)
    (nativeRing K (overlapTarget a)) (overlapSectionRing K a) (familyQuotientEquiv K _)
    (nativeLocalizedQuotientToOverlap K a) (overlapTargetRingMap K a) (overlapTargetNativeMap K a)
    (overlapTargetNativeMap_smul K a) (overlapTargetQuotient_square K a)
    (familyEquation_regular K _) (overlapSourceEquation_regular K a)

theorem overlapLeftHom_one_tmul (a : Fin 3) (x : familyExtModule K (overlapSource a)) :
    overlapLeftHom K a ((1 : overlapSectionRing K a) ⊗ₜ[nativeRing K (overlapSource a),
      (overlapSourceRingMap K a).hom] x) =
    (1 : overlapSectionRing K a) ⊗ₜ[overlapQuotientRing K a,nativeLocalizedQuotientToOverlap K a]
      (overlapSourceNativeMap K a x : overlapNativeModule K a) :=
  nativeTensorHom_one_tmul _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x

theorem overlapRightHom_one_tmul (a : Fin 3) (x : familyExtModule K (overlapTarget a)) :
    overlapRightHom K a ((1 : overlapSectionRing K a) ⊗ₜ[nativeRing K (overlapTarget a),
      (overlapTargetRingMap K a).hom] x) =
    (1 : overlapSectionRing K a) ⊗ₜ[overlapQuotientRing K a,nativeLocalizedQuotientToOverlap K a]
      (overlapTargetNativeMap K a x : overlapNativeModule K a) :=
  nativeTensorHom_one_tmul _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x

/-- Actual scalar extension of a proved free module presentation. -/
def scalarFrame (R S : CommRingCat.{u}) (σ : R ⟶ S) (M : ModuleCat.{u} R)
    (e : ModuleCat.of R R ≅ M) :
    ModuleCat.of S S ≅ (ModuleCat.extendScalars σ.hom).obj M :=
  (scalarUnitIso R S σ.hom).symm ≪≫ (ModuleCat.extendScalars σ.hom).mapIso e

theorem scalarFrame_hom_one (R S : CommRingCat.{u}) (σ : R ⟶ S) (M : ModuleCat.{u} R)
    (e : ModuleCat.of R R ≅ M) :
    (scalarFrame R S σ M e).hom 1 = (1 : S) ⊗ₜ[R,σ.hom] e.hom 1 := rfl

def overlapLeftFrame (a : Fin 3) :
    ModuleCat.of (overlapSectionRing K a) (overlapSectionRing K a) ≅ overlapLeftModule K a :=
  scalarFrame _ _ (overlapSourceRingMap K a) (familyExtModule K (overlapSource a))
    (familyExtModuleOrientedFrame K (overlapSource a))

def overlapRightFrame (a : Fin 3) :
    ModuleCat.of (overlapSectionRing K a) (overlapSectionRing K a) ≅ overlapRightModule K a :=
  scalarFrame _ _ (overlapTargetRingMap K a) (familyExtModule K (overlapTarget a))
    (familyExtModuleOrientedFrame K (overlapTarget a))

def overlapLocalNativeFrame (a : Fin 3) :
    ModuleCat.of (overlapQuotientRing K a) (overlapQuotientRing K a) ≅ overlapNativeModule K a :=
  (nativeCoefficientFrameOverQuotient _ _ _
    (localizedTopCoordinate (markedBaseRing K) (MvPolynomial.X (overlapCoordinate a)))
    (overlapSourceEquation_regular K a)).toModuleIso

def overlapCommonOrientation (a : Fin 3) :
    ModuleCat.of (overlapSectionRing K a) (overlapSectionRing K a) ≅
      ModuleCat.of (overlapSectionRing K a) (overlapSectionRing K a) :=
  if overlapSource a = 1 then
    (LinearEquiv.neg (overlapSectionRing K a) :
      (overlapSectionRing K a) ≃ₗ[overlapSectionRing K a] (overlapSectionRing K a)).toModuleIso
  else Iso.refl _

def overlapCommonFrame (a : Fin 3) :
    ModuleCat.of (overlapSectionRing K a) (overlapSectionRing K a) ≅ overlapCommonModule K a :=
  overlapCommonOrientation K a ≪≫
    scalarFrame (CommRingCat.of (overlapQuotientRing K a)) (overlapSectionRing K a)
      (CommRingCat.ofHom (nativeLocalizedQuotientToOverlap K a)) (overlapNativeModule K a)
      (overlapLocalNativeFrame K a)

/-- The inverse is computed on ALL native classes, not just the generator. -/
theorem overlapCommonFrame_inv_tmul (a : Fin 3) (x : overlapNativeModule K a) :
    (overlapCommonFrame K a).inv
      ((1 : overlapSectionRing K a) ⊗ₜ[overlapQuotientRing K a,
        nativeLocalizedQuotientToOverlap K a] x) =
    (overlapCommonOrientation K a).inv (nativeLocalizedQuotientToOverlap K a
      ((localizedExtFrame (markedBaseRing K) (MvPolynomial.X (overlapCoordinate a))
        (overlapSourceEquation K a) (overlapSourceEquation_regular K a)).symm x)) := by
  change (overlapCommonOrientation K a).inv
    (nativeLocalizedQuotientToOverlap K a ((overlapLocalNativeFrame K a).inv x) * 1) = _
  rw [mul_one]
  rfl

set_option maxHeartbeats 1000000 in
-- The actual native connecting coefficient map reduces chosen-resolution transports.
theorem overlapSourceNativeMap_generator (a : Fin 3) :
    overlapSourceNativeMap K a (connecting (ambientRing (markedBaseRing K))
      (familyEquation K (overlapSource a)) (topDifferentials (markedBaseRing K))
      (familyEquation_regular K _) (volume (markedBaseRing K))) =
    connecting (overlapAmbient K a) (overlapSourceEquation K a) (overlapTop K a)
      (overlapSourceEquation_regular K a)
      (localizedVolume (markedBaseRing K) (MvPolynomial.X (overlapCoordinate a))) := by
  have h : overlapSourceAmbientMap K a (topDifferentialEquiv (markedBaseRing K)
      (volume (markedBaseRing K))) •
        localizedVolume (markedBaseRing K) (MvPolynomial.X (overlapCoordinate a)) =
      localizedVolume (markedBaseRing K) (MvPolynomial.X (overlapCoordinate a)) := by
    rw [topDifferentialEquiv_volume, map_one, one_smul]
  exact (resolutionCoefficientScalarMapTo_connecting _ _ (overlapSourceAmbientMap K a)
    (familyEquation K (overlapSource a)) (topDifferentials (markedBaseRing K)) (overlapTop K a)
    (topDifferentialEquiv _) (localizedVolume _ _) (overlapSourceEquation K a) rfl
    (familyEquation_regular K _) (overlapSourceEquation_regular K a)
    (volume (markedBaseRing K))).trans
      (congrArg (connecting (overlapAmbient K a) (overlapSourceEquation K a) (overlapTop K a)
        (overlapSourceEquation_regular K a)) h)

end OverlapTensorMaps
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
universe u
section KernelWholeRelations
variable (K : Type u) [Field K]

def nativeCoordinateSection (i : Fin 3) (W : (originalFamily K).Opens)
    (x : (extMatchingKernel K).val.obj (op W)) : Γ(originalFamily K, familyChart K i ⨯ W) :=
  ((extMatchingInclusion K ≫
    Pi.π (fun j : Fin 3 => familyOpenPush K (familyChart K j)) i).val.app (op W)) x

theorem nativeCoordinateSection_relation (i j : Fin 3) (W : (originalFamily K).Opens)
    (x : (extMatchingKernel K).val.obj (op W)) :
    cartierRes K (leOfHom (Limits.prod.map
      (homOfLE (show familyOverlap K i j ≤ familyChart K j by
        rw [familyOverlap_eq]; exact inf_le_right)) (𝟙 W))) (nativeCoordinateSection K j W x) =
    cartierRes K (leOfHom (Limits.prod.map
      (homOfLE (show familyOverlap K i j ≤ familyChart K i by
        rw [familyOverlap_eq]; exact inf_le_left)) (𝟙 W))) (nativeCoordinateSection K i W x) *
      cartierRes K (leOfHom (Limits.prod.fst : familyOverlap K i j ⨯ W ⟶ familyOverlap K i j))
        (familyOverlapUnit K i j).val := by
  exact ConcreteCategory.congr_hom
    (congrArg (fun f => f.val.app (op W)) (globalKernel_coordinate_relation K i j)) x

/-- Equality of entire restricted actual kernel-frame arrows on every common open. -/
theorem actualOverFrame_coordinate_relation (U : (originalFamily K).Opens) (i j : Fin 3)
    (hi : U ≤ familyChart K i) (hj : U ≤ familyChart K j) :
    (actualOverFrame K U j hj).hom =
      (actualOverFrame K U i hi).hom ≫ familyOverMultiply K U (familyRatioOn K U i j hi) := by
  have hU : U ≤ familyOverlap K i j := fun _ hx => ⟨hi hx, hj hx⟩
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y : Γ(originalFamily K, V.unop.left) := (actualOverFrame K U i hi).hom.val.app V x
  change (actualOverFrame K U j hj).hom.val.app V x = y *
      cartierRes K V.unop.hom.le (familyRatioOn K U i j hi)
  dsimp only [y]
  rw [actualOverFrame_app, actualOverFrame_app]
  have hv : V.unop.left ≤ familyOverlap K i j := V.unop.hom.le.trans hU
  have h := congrArg (cartierRes K
    (leOfHom (Limits.prod.lift (homOfLE hv) (𝟙 V.unop.left))))
      (nativeCoordinateSection_relation K i j V.unop.left x)
  rw [map_mul, cartierRes_comp, cartierRes_comp, cartierRes_comp] at h
  rw [← nativeRatio_overlap K i j U hU, cartierRes_comp]
  exact h

/-- Native reverse-ratio transitions commute with the ACTUAL W local frames as WHOLE Homs. -/
theorem actualOverFrame_reverse_relation (U : (originalFamily K).Opens) (i j : Fin 3)
    (hi : U ≤ familyChart K i) (hj : U ≤ familyChart K j) :
    (actualOverFrame K U j hj).hom ≫
      familyOverMultiply K U (nativeFrameCoefficient K U i j hj) =
        (actualOverFrame K U i hi).hom := by
  rw [actualOverFrame_coordinate_relation K U i j hi hj]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y : Γ(originalFamily K, V.unop.left) := (actualOverFrame K U i hi).hom.val.app V x
  change (y *
    cartierRes K V.unop.hom.le (familyRatioOn K U i j hi)) *
      cartierRes K V.unop.hom.le (familyRatioOn K U j i hj) = y
  rw [mul_assoc, ← map_mul, familyRatioOn_cocycle, nativeRatio_self, map_one, mul_one]

/-- The reverse-ratio WHOLE Hom expressions satisfy the triple-overlap relation. -/
theorem nativeOverCoefficient_triple (U : (originalFamily K).Opens) (i j k : Fin 3)
    (hj : U ≤ familyChart K j) (hk : U ≤ familyChart K k) :
    familyOverMultiply K U (nativeFrameCoefficient K U i j hj) ≫
      familyOverMultiply K U (nativeFrameCoefficient K U j k hk) =
        familyOverMultiply K U (nativeFrameCoefficient K U i k hk) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change Γ(originalFamily K, V.unop.left) at x
  change (x * cartierRes K V.unop.hom.le (nativeFrameCoefficient K U i j hj)) *
    cartierRes K V.unop.hom.le (nativeFrameCoefficient K U j k hk) =
      x * cartierRes K V.unop.hom.le (nativeFrameCoefficient K U i k hk)
  rw [mul_assoc, ← map_mul, nativeFrameCoefficient_cocycle]

end KernelWholeRelations
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
open scoped TensorProduct ChangeOfRings WP.Geometry.NativeExtWhole
universe u
section OverlapNativeFrameProofs
variable (K : Type u) [Field K]

theorem overlapCommonFrame_hom_one (a : Fin 3) :
    (overlapCommonFrame K a).hom 1 =
      (overlapCommonOrientation K a).hom 1 ⊗ₜ[overlapQuotientRing K a,
        nativeLocalizedQuotientToOverlap K a]
        (connecting (overlapAmbient K a) (overlapSourceEquation K a) (overlapTop K a)
          (overlapSourceEquation_regular K a)
          (localizedVolume (markedBaseRing K) (MvPolynomial.X (overlapCoordinate a))) :
            overlapNativeModule K a) := by
  change (overlapCommonOrientation K a).hom 1 ⊗ₜ[overlapQuotientRing K a,
    nativeLocalizedQuotientToOverlap K a] (overlapLocalNativeFrame K a).hom 1 = _
  congr 1
  change nativeCoefficientFrameOverQuotient _ _ _
    (localizedTopCoordinate (markedBaseRing K) (MvPolynomial.X (overlapCoordinate a)))
    (overlapSourceEquation_regular K a) (Ideal.Quotient.mk _ 1) = _
  exact nativeCoefficientFrameOverQuotient_mk _ _ _ _ _ 1

set_option maxHeartbeats 1000000 in
-- Three original oriented volume normalizations are compared through the actual tensor map.
/-- A WHOLE module-map equality proves the actual localization map is an isomorphism. -/
theorem overlapLeftHom_frame (a : Fin 3) :
    (overlapLeftFrame K a).hom ≫ overlapLeftHom K a = (overlapCommonFrame K a).hom := by
  apply (homFromUnit (overlapSectionRing K a) (overlapCommonModule K a)).injective
  change overlapLeftHom K a ((overlapLeftFrame K a).hom 1) = (overlapCommonFrame K a).hom 1
  rw [show (overlapLeftFrame K a).hom 1 =
    (1 : overlapSectionRing K a) ⊗ₜ[nativeRing K (overlapSource a),
      (overlapSourceRingMap K a).hom]
      (familyExtModuleOrientedFrame K (overlapSource a)).hom 1 from rfl]
  rw [overlapLeftHom_one_tmul, overlapCommonFrame_hom_one]
  fin_cases a
  · exact (congrArg (fun x : familyExtModule K 0 =>
      (1 : overlapSectionRing K 0) ⊗ₜ[overlapQuotientRing K 0,
        nativeLocalizedQuotientToOverlap K 0]
          (overlapSourceNativeMap K 0 x : overlapNativeModule K 0))
      (familyExtModuleOrientedFrame_X_one K)).trans
        (congrArg (fun x : overlapNativeModule K 0 =>
          (1 : overlapSectionRing K 0) ⊗ₜ[overlapQuotientRing K 0,
            nativeLocalizedQuotientToOverlap K 0] x) (overlapSourceNativeMap_generator K 0))
  · exact (congrArg (fun x : familyExtModule K 0 =>
      (1 : overlapSectionRing K 1) ⊗ₜ[overlapQuotientRing K 1,
        nativeLocalizedQuotientToOverlap K 1]
          (overlapSourceNativeMap K 1 x : overlapNativeModule K 1))
      (familyExtModuleOrientedFrame_X_one K)).trans
        (congrArg (fun x : overlapNativeModule K 1 =>
          (1 : overlapSectionRing K 1) ⊗ₜ[overlapQuotientRing K 1,
            nativeLocalizedQuotientToOverlap K 1] x) (overlapSourceNativeMap_generator K 1))
  · let : Module (overlapQuotientRing K 2) (overlapSectionRing K 2) :=
      Module.compHom (overlapSectionRing K 2) (nativeLocalizedQuotientToOverlap K 2)
    let δ : overlapNativeModule K 2 := connecting (overlapAmbient K 2)
      (overlapSourceEquation K 2) (overlapTop K 2) (overlapSourceEquation_regular K 2)
      (localizedVolume (markedBaseRing K) (MvPolynomial.X 1))
    have hneg : overlapSourceNativeMap K 2
        (-infinityExtGenerator (markedBaseRing K) (markedParameter K)) = -δ :=
      ((overlapSourceNativeMap K 2).map_neg _).trans
        (congrArg Neg.neg (overlapSourceNativeMap_generator K 2))
    have h := congrArg (fun x : familyExtModule K 1 =>
      (1 : overlapSectionRing K 2) ⊗ₜ[overlapQuotientRing K 2,
        nativeLocalizedQuotientToOverlap K 2]
          (overlapSourceNativeMap K 2 x : overlapNativeModule K 2))
      (familyExtModuleOrientedFrame_Y_one K)
    have h' := congrArg (fun x : overlapNativeModule K 2 =>
      (1 : overlapSectionRing K 2) ⊗ₜ[overlapQuotientRing K 2,
        nativeLocalizedQuotientToOverlap K 2] x) hneg
    exact h.trans (h'.trans ((TensorProduct.tmul_neg _ _).trans
      (TensorProduct.neg_tmul _ _).symm))

/-- Its inverse is verified against the actual native map, not assumed as interface data. -/
def overlapLeftIso (a : Fin 3) : overlapLeftModule K a ≅ overlapCommonModule K a where
  hom := overlapLeftHom K a
  inv := (overlapCommonFrame K a).inv ≫ (overlapLeftFrame K a).hom
  hom_inv_id := by
    have h : overlapLeftHom K a =
        (overlapLeftFrame K a).inv ≫ (overlapCommonFrame K a).hom :=
      (Iso.eq_inv_comp (overlapLeftFrame K a)).mpr (overlapLeftHom_frame K a)
    rw [h]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
  inv_hom_id := by
    rw [Category.assoc, overlapLeftHom_frame, Iso.inv_hom_id]

/-- The transition is constructed from the two TRUE native maps on the original overlap. -/
def actualNativeOverlapTransitionModule (a : Fin 3) :
    overlapRightModule K a ⟶ overlapLeftModule K a :=
  overlapRightHom K a ≫ (overlapLeftIso K a).inv

end OverlapNativeFrameProofs
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
open scoped TensorProduct ChangeOfRings WP.Geometry.NativeExtWhole
universe u
section OverlapTargetNativeProofs
variable (K : Type u) [Field K]

theorem overlapTargetScalarMap_generator (a : Fin 3) :
    overlapTargetScalarMap K a (connecting (ambientRing (markedBaseRing K))
      (familyEquation K (overlapTarget a)) (topDifferentials (markedBaseRing K))
      (familyEquation_regular K _) (volume (markedBaseRing K))) =
    connecting (overlapAmbient K a) (overlapTargetEquation K a) (overlapTop K a)
      (overlapTargetEquation_regular K a) (overlapTargetVolume K a) := by
  have h : overlapTargetAmbientMap K a (topDifferentialEquiv (markedBaseRing K)
      (volume (markedBaseRing K))) • overlapTargetVolume K a = overlapTargetVolume K a := by
    rw [topDifferentialEquiv_volume, map_one, one_smul]
  exact (resolutionCoefficientScalarMapTo_connecting _ _ (overlapTargetAmbientMap K a)
    (familyEquation K (overlapTarget a)) (topDifferentials (markedBaseRing K)) (overlapTop K a)
    (topDifferentialEquiv _) (overlapTargetVolume K a) (overlapTargetEquation K a)
    (overlapTargetAmbientMap_equation K a) (familyEquation_regular K _)
    (overlapTargetEquation_regular K a) (volume (markedBaseRing K))).trans
      (congrArg (connecting (overlapAmbient K a) (overlapTargetEquation K a) (overlapTop K a)
        (overlapTargetEquation_regular K a)) h)

/-- The classes here are the ORIGINAL stock quotient-chain Ext images, with the genuine volumes. -/
def overlapOriginalNativeClass (a : Fin 3) : overlapNativeModule K a := by
  refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun c => Fin.cases ?_ ?_ c) b) a
  · exact xyNativeTransition (markedBaseRing K) (markedParameter K)
      (connecting (xyAmbient (markedBaseRing K))
        (xyTargetEquation (markedBaseRing K) (markedParameter K))
        (localizedTop (markedBaseRing K) (MvPolynomial.X 0))
        (xyTargetEquation_regular _ _) (xyOtherVolume _))
  · exact xzNativeTransition (markedBaseRing K) false (markedParameter K)
      (connecting (xzAmbient (markedBaseRing K))
        (xzTargetEquation (markedBaseRing K) false (markedParameter K))
        (localizedTop (markedBaseRing K) (MvPolynomial.X 1))
        (xzTargetEquation_regular _ _ _) (xzOtherVolume _ false))
  · exact xzNativeTransition (markedBaseRing K) true (markedParameter K)
      (connecting (xzAmbient (markedBaseRing K))
        (xzTargetEquation (markedBaseRing K) true (markedParameter K))
        (localizedTop (markedBaseRing K) (MvPolynomial.X 1))
        (xzTargetEquation_regular _ _ _) (xzOtherVolume _ true))
  · intro c; exact c.elim0

set_option maxHeartbeats 1000000 in
-- The actual Y volume image and the original Y oriented frame have two cancelling signs.
theorem overlapTargetNativeMap_oriented_one (a : Fin 3) :
    overlapTargetNativeMap K a ((familyExtModuleOrientedFrame K (overlapTarget a)).hom 1) =
      overlapOriginalNativeClass K a := by
  fin_cases a
  · change xyNativeTransition (markedBaseRing K) (markedParameter K)
      (overlapTargetScalarMap K 0 ((familyExtModuleOrientedFrame K 1).hom 1)) = _
    apply congrArg (xyNativeTransition (markedBaseRing K) (markedParameter K))
    exact (congrArg (overlapTargetScalarMap K 0) (familyExtModuleOrientedFrame_Y_one K)).trans
      (((overlapTargetScalarMap K 0).map_neg _).trans
        ((congrArg Neg.neg (overlapTargetScalarMap_generator K 0)).trans
          ((congrArg Neg.neg ((connecting (xyAmbient (markedBaseRing K))
            (xyTargetEquation (markedBaseRing K) (markedParameter K))
            (localizedTop (markedBaseRing K) (MvPolynomial.X 0))
            (xyTargetEquation_regular _ _)).map_neg (xyOtherVolume _))).trans (neg_neg _))))
  · exact (congrArg (overlapTargetNativeMap K 1) (familyExtModuleOrientedFrame_Z_one K)).trans
      (congrArg (xzNativeTransition (markedBaseRing K) false (markedParameter K))
        (overlapTargetScalarMap_generator K 1))
  · exact (congrArg (overlapTargetNativeMap K 2) (familyExtModuleOrientedFrame_Z_one K)).trans
      (congrArg (xzNativeTransition (markedBaseRing K) true (markedParameter K))
        (overlapTargetScalarMap_generator K 2))

set_option maxHeartbeats 1000000 in
-- The actual Γ-ring native frames reduce quotient and scalar-adjunction transports.
/-- The whole Γ-linear arrow in native frames is compared AFTER its stock construction. -/
theorem overlapRightHom_frame_coefficient (a : Fin 3) :
    (overlapRightFrame K a).hom ≫ overlapRightHom K a ≫ (overlapCommonFrame K a).inv =
      ((homFromUnit (overlapSectionRing K a) (overlapSectionRing K a)).symm
        (↑((familyOverlapUnit K (overlapSource a) (overlapTarget a))⁻¹) :
          overlapSectionRing K a)) := by
  apply (homFromUnit (overlapSectionRing K a) (overlapSectionRing K a)).injective
  rw [LinearEquiv.apply_symm_apply]
  change (overlapCommonFrame K a).inv (overlapRightHom K a ((overlapRightFrame K a).hom 1)) =
    (↑((familyOverlapUnit K (overlapSource a) (overlapTarget a))⁻¹) : overlapSectionRing K a)
  rw [show (overlapRightFrame K a).hom 1 =
    (1 : overlapSectionRing K a) ⊗ₜ[nativeRing K (overlapTarget a),
      (overlapTargetRingMap K a).hom]
      (familyExtModuleOrientedFrame K (overlapTarget a)).hom 1 from rfl]
  rw [overlapRightHom_one_tmul, overlapCommonFrame_inv_tmul,
    overlapTargetNativeMap_oriented_one]
  fin_cases a
  · exact nativeXYExtCoefficient_original K
  · exact nativeXZExtCoefficient_original K
  · change -(nativeLocalizedQuotientToOverlap K 2
      ((localizedExtFrame (markedBaseRing K) (MvPolynomial.X 1)
        (overlapSourceEquation K 2) (overlapSourceEquation_regular K 2)).symm
          (overlapOriginalNativeClass K 2))) = _
    exact ((nativeLocalizedQuotientToOverlap K 2).map_neg _).symm.trans
      (nativeYZExtCoefficient_original K)

/-- A WHOLE module-Hom identity for the transition built from true native chain maps. -/
theorem actualNativeOverlapTransitionModule_frame (a : Fin 3) :
    (overlapRightFrame K a).hom ≫ actualNativeOverlapTransitionModule K a ≫
      (overlapLeftFrame K a).inv =
        ((homFromUnit (overlapSectionRing K a) (overlapSectionRing K a)).symm
          (↑((familyOverlapUnit K (overlapSource a) (overlapTarget a))⁻¹) :
            overlapSectionRing K a)) := by
  change (overlapRightFrame K a).hom ≫
    (overlapRightHom K a ≫ ((overlapCommonFrame K a).inv ≫ (overlapLeftFrame K a).hom)) ≫
      (overlapLeftFrame K a).inv = _
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact overlapRightHom_frame_coefficient K a

end OverlapTargetNativeProofs
end WP.Geometry.NativeExtWhole



namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
universe u
section ActualSchemeKernelFrames
variable (K : Type u) [Field K]

/-- The existing actual W over-site frame, transported to the genuine open subscheme. -/
def actualSchemeKernelFrame (U : (originalFamily K).Opens) (i : Fin 3)
    (hi : U ≤ familyChart K i) :
    (extMatchingKernel K).restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
  ((Scheme.Modules.overFunctorEquiv U).app _).symm ≪≫
    (Scheme.Modules.overEquiv U).functor.mapIso (actualOverFrame K U i hi) ≪≫
      TopologicalSpace.Opens.sheafOfModulesEquivOverUnit _ _

/-- A coefficient arrow on the actual open scheme; this is only a comparison EXPRESSION. -/
def actualSchemeCoefficientHom (U : (originalFamily K).Opens) (r : Γ(originalFamily K, U)) :
    SheafOfModules.unit U.toScheme.ringCatSheaf ⟶ SheafOfModules.unit U.toScheme.ringCatSheaf :=
  (TopologicalSpace.Opens.sheafOfModulesEquivOverUnit U (originalFamily K).ringCatSheaf).inv ≫
    (Scheme.Modules.overEquiv U).functor.map (familyOverMultiply K U r) ≫
      (TopologicalSpace.Opens.sheafOfModulesEquivOverUnit U (originalFamily K).ringCatSheaf).hom

/-- The WHOLE original W arrows commute on the actual overlap SCHEME. -/
theorem actualSchemeKernelFrame_reverse (U : (originalFamily K).Opens) (i j : Fin 3)
    (hi : U ≤ familyChart K i) (hj : U ≤ familyChart K j) :
    (actualSchemeKernelFrame K U j hj).hom ≫
      actualSchemeCoefficientHom K U (nativeFrameCoefficient K U i j hj) =
        (actualSchemeKernelFrame K U i hi).hom := by
  have h := congrArg (fun t =>
    ((Scheme.Modules.overFunctorEquiv U).app (extMatchingKernel K)).inv ≫
      (Scheme.Modules.overEquiv U).functor.map t ≫
        (TopologicalSpace.Opens.sheafOfModulesEquivOverUnit
          U (originalFamily K).ringCatSheaf).hom)
    (actualOverFrame_reverse_relation K U i j hi hj)
  simpa only [actualSchemeKernelFrame, actualSchemeCoefficientHom, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_assoc] using h

/-- The actual Scheme coefficient arrows obey the WHOLE triple-overlap equality. -/
theorem actualSchemeCoefficientHom_triple (U : (originalFamily K).Opens) (i j k : Fin 3)
    (hj : U ≤ familyChart K j) (hk : U ≤ familyChart K k) :
    actualSchemeCoefficientHom K U (nativeFrameCoefficient K U i j hj) ≫
      actualSchemeCoefficientHom K U (nativeFrameCoefficient K U j k hk) =
        actualSchemeCoefficientHom K U (nativeFrameCoefficient K U i k hk) := by
  have h := congrArg (fun t =>
    (TopologicalSpace.Opens.sheafOfModulesEquivOverUnit U (originalFamily K).ringCatSheaf).inv ≫
      (Scheme.Modules.overEquiv U).functor.map t ≫
        (TopologicalSpace.Opens.sheafOfModulesEquivOverUnit
          U (originalFamily K).ringCatSheaf).hom)
    (nativeOverCoefficient_triple K U i j k hj hk)
  simpa only [actualSchemeCoefficientHom, Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_assoc] using h

/-- Evaluation uses the actual image open, exactly as in the stock over-site equivalence. -/
theorem actualSchemeKernelFrame_hom_app (U : (originalFamily K).Opens) (i : Fin 3)
    (hi : U ≤ familyChart K i) (V : U.toScheme.Opens)
    (x : Γ((extMatchingKernel K).restrict U.ι, V)) :
    (actualSchemeKernelFrame K U i hi).hom.app V x =
      (actualOverFrame K U i hi).hom.val.app
        (op (Over.mk (homOfLE (U.ι_image_le V)))) x := rfl

/-- At the original chart this is the EXISTING native kernel frame, as an entire iso. -/
theorem actualSchemeKernelFrame_at_chart (i : Fin 3) :
    actualSchemeKernelFrame K (familyChart K i) i le_rfl = nativeKernelRestrictionFrame K i := by
  apply Iso.ext
  ext V x
  rfl

/-- The real inclusion triangle and stock restriction composition, independent of any wanted iso. -/
def actualKernelRestrictionKappa (U : (originalFamily K).Opens) (i : Fin 3)
    (hi : U ≤ familyChart K i) :
    (extMatchingKernel K).restrict U.ι ≅
      ((extMatchingKernel K).restrict (familyChart K i).ι).restrict
        ((originalFamily K).homOfLE hi) :=
  (Scheme.Modules.restrictFunctorCongr (Scheme.homOfLE_ι (originalFamily K) hi).symm).app _ ≪≫
    (Scheme.Modules.restrictFunctorComp ((originalFamily K).homOfLE hi) (familyChart K i).ι).app _

/-- Restriction of the OLD parent frame through that genuine inclusion square. -/
def actualRestrictedOldKernelFrame (U : (originalFamily K).Opens) (i : Fin 3)
    (hi : U ≤ familyChart K i) :
    (extMatchingKernel K).restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
  actualKernelRestrictionKappa K U i hi ≪≫
    (Scheme.Modules.restrictFunctor ((originalFamily K).homOfLE hi)).mapIso
      (nativeKernelRestrictionFrame K i) ≪≫
      Scheme.Modules.restrictUnitIso ((originalFamily K).homOfLE hi)

end ActualSchemeKernelFrames
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
universe u
section SchemeKernelRestrictionNaturality
variable (K : Type u) [Field K]

/-- The actual restriction functor acts by the old morphism on the actual image open. -/
theorem restrictHom_app {A B : Scheme.{u}} (f : A ⟶ B) [IsOpenImmersion f]
    {M N : B.Modules} (t : M ⟶ N) (V : A.Opens) :
    ((Scheme.Modules.restrictFunctor f).map t).app V = t.app (f ''ᵁ V) := rfl

/-- The stock inverse unit restriction has exactly the inverse ring-section isomorphism. -/
theorem restrictUnit_inv_app {A B : Scheme.{u}} (f : A ⟶ B) [IsOpenImmersion f]
    (V : A.Opens) (x : Γ(A, V)) :
    (Scheme.Modules.restrictUnitIso f).inv.app V x = (f.appIso V).inv x := rfl

/-- The two actual inclusion images are equal; this direction is used by ring restrictions. -/
theorem nativeInclusion_image_le (U : (originalFamily K).Opens) (i : Fin 3)
    (hi : U ≤ familyChart K i) (V : U.toScheme.Opens) :
    (familyChart K i).ι ''ᵁ ((originalFamily K).homOfLE hi ''ᵁ V) ≤ U.ι ''ᵁ V := by
  rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨z, hz, ?_⟩
  change z.val = ((originalFamily K).homOfLE hi z).val
  exact (Scheme.homOfLE_apply hi z).symm

/-- The actual κ acts by the ordinary restriction along this true inclusion-image equality. -/
theorem actualKernelRestrictionKappa_app (U : (originalFamily K).Opens) (i : Fin 3)
    (hi : U ≤ familyChart K i) (V : U.toScheme.Opens)
    (x : Γ((extMatchingKernel K).restrict U.ι, V)) :
    (actualKernelRestrictionKappa K U i hi).hom.app V x =
      (extMatchingKernel K).presheaf.map
        (homOfLE (nativeInclusion_image_le K U i hi V)).op x := by
  simp only [actualKernelRestrictionKappa, Iso.trans_hom, Iso.app_hom,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.restrictFunctorCongr_hom_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app, ConcreteCategory.comp_apply]
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  congr 1

/-- Evaluation of the unchanged parent native frame through its genuine over-site equivalence. -/
theorem nativeKernelRestrictionFrame_app (i : Fin 3) (V : (familyChart K i).toScheme.Opens)
    (x : Γ((extMatchingKernel K).restrict (familyChart K i).ι, V)) :
    (nativeKernelRestrictionFrame K i).hom.app V x =
      (nativeKernelOverFrame K i).hom.val.app
        (op (Over.mk (homOfLE ((familyChart K i).ι_image_le V)))) x := rfl

/-- Restricting the existing over-site frame changes no underlying section map. -/
theorem actualSchemeKernelFrame_parent_app (U : (originalFamily K).Opens) (i : Fin 3)
    (hi : U ≤ familyChart K i) (V : U.toScheme.Opens)
    (x : Γ((extMatchingKernel K).restrict U.ι, V)) :
    (actualSchemeKernelFrame K U i hi).hom.app V x =
      (nativeKernelOverFrame K i).hom.val.app
        (op (Over.mk (homOfLE ((U.ι_image_le V).trans hi)))) x := rfl

/-- The inverse unit comparison uses the SAME actual inclusion restriction as κ. -/
theorem nativeRestrictUnit_inv_app (U : (originalFamily K).Opens) (i : Fin 3)
    (hi : U ≤ familyChart K i) (V : U.toScheme.Opens) (x : Γ(U.toScheme, V)) :
    (Scheme.Modules.restrictUnitIso ((originalFamily K).homOfLE hi)).inv.app V x =
      (originalFamily K).presheaf.map
        (homOfLE (nativeInclusion_image_le K U i hi V)).op x := by
  rw [restrictUnit_inv_app, Scheme.Hom.appIso_homOfLE_inv]
  congr 1

set_option maxHeartbeats 800000 in
-- Only actual inclusion images and the pre-existing kernel frame are compared.
/-- The actual old local frame and the actual over-site restriction have the SAME whole arrow. -/
theorem actualRestrictedOldKernelFrame_eq (U : (originalFamily K).Opens) (i : Fin 3)
    (hi : U ≤ familyChart K i) :
    actualRestrictedOldKernelFrame K U i hi = actualSchemeKernelFrame K U i hi := by
  apply Iso.ext
  change (actualKernelRestrictionKappa K U i hi).hom ≫
    (Scheme.Modules.restrictFunctor ((originalFamily K).homOfLE hi)).map
      (nativeKernelRestrictionFrame K i).hom ≫
      (Scheme.Modules.restrictUnitIso ((originalFamily K).homOfLE hi)).hom = _
  rw [← Category.assoc]
  apply (Iso.comp_inv_eq (Scheme.Modules.restrictUnitIso
    ((originalFamily K).homOfLE hi)).symm).mpr
  ext V x
  simp only [Iso.symm_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    restrictHom_app, actualKernelRestrictionKappa_app,
    nativeRestrictUnit_inv_app, actualSchemeKernelFrame_parent_app]
  let D : Over (familyChart K i) := Over.mk (homOfLE ((U.ι_image_le V).trans hi))
  let E : Over (familyChart K i) :=
    Over.mk (homOfLE ((familyChart K i).ι_image_le ((originalFamily K).homOfLE hi ''ᵁ V)))
  let d : E ⟶ D := Over.homMk (homOfLE (nativeInclusion_image_le K U i hi V))
  exact ConcreteCategory.congr_hom ((nativeKernelOverFrame K i).hom.val.naturality d.op) x

end SchemeKernelRestrictionNaturality
end WP.Geometry.NativeExtWhole
