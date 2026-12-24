import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Native Ext of a genuine regular principal quotient, computed by its actual free resolution. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.HypersurfaceExt
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped TensorProduct

universe u
variable (P : Type u) [CommRing P] (f : P)

abbrev relationIdeal : Ideal P := Ideal.span {f}
abbrev quotientRing := P ⧸ relationIdeal P f

def multiply : P →ₗ[P] P where
  toFun x := f * x
  map_add' x y := mul_add f x y
  map_smul' r x := by
    change f * (r * x) = r * (f * x)
    ring

@[simp] theorem multiply_apply (x : P) : multiply P f x = f * x := rfl

theorem multiply_range : LinearMap.range (multiply P f) = (relationIdeal P f : Submodule P P) := by
  ext x
  change (∃ y, f * y = x) ↔ x ∈ Ideal.span {f}
  rw [Ideal.mem_span_singleton]
  exact ⟨fun ⟨y, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, h.symm⟩⟩

/-- The original quotient map is the last arrow, not a freely chosen cokernel object. -/
def principalResolution : ShortComplex (ModuleCat.{u} P) :=
  ShortComplex.mk (ModuleCat.ofHom (multiply P f))
    (ModuleCat.ofHom (relationIdeal P f).mkQ) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (Submodule.Quotient.mk (f * x) : P ⧸ relationIdeal P f) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Ideal.mul_mem_right x _ (Ideal.subset_span (Set.mem_singleton f)))

theorem principalResolution_shortExact (hf : IsRegular f) :
    (principalResolution P f).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range (multiply P f) = LinearMap.ker (relationIdeal P f).mkQ
    rw [multiply_range, Submodule.ker_mkQ]
  · apply (ModuleCat.mono_iff_injective _).mpr
    exact hf.left
  · apply (ModuleCat.epi_iff_surjective _).mpr
    exact Submodule.mkQ_surjective _

theorem principalResolution_finite_free :
    Module.Finite P (principalResolution P f).X₁ ∧
      Module.Free P (principalResolution P f).X₁ ∧
        Module.Finite P (principalResolution P f).X₂ ∧
          Module.Free P (principalResolution P f).X₂ := by
  change Module.Finite P P ∧ Module.Free P P ∧ Module.Finite P P ∧ Module.Free P P
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

variable (N : Type u) [AddCommGroup N] [Module P N]

/-- This is stock derived Ext in ModuleCat of the literal ring quotient. -/
abbrev nativeExtOne := Ext (ModuleCat.of P (quotientRing P f)) (ModuleCat.of P N) 1

def homFromUnit : (ModuleCat.of P P ⟶ ModuleCat.of P N) ≃ₗ[P] N :=
  ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf P P N)

@[simp] theorem homFromUnit_apply (g : ModuleCat.of P P ⟶ ModuleCat.of P N) :
    homFromUnit P N g = g 1 := rfl

@[simp] theorem homFromUnit_symm_apply (n : N) (r : P) :
    (homFromUnit P N).symm n r = r • n := rfl

@[simp] theorem homFromUnit_symm_hom_apply (n : N) (r : P) :
    ((homFromUnit P N).symm n).hom r = r • n := rfl

/-- The true connecting morphism of the actual free resolution. -/
def connecting (hf : IsRegular f) : N →ₗ[P] nativeExtOne P f N :=
  ((principalResolution_shortExact P f hf).extClass.precompOfLinear P
    (ModuleCat.of P N) (by rfl)).comp
      ((Ext.linearEquiv₀ (R := P)).symm.toLinearMap.comp
        (homFromUnit P N).symm.toLinearMap)

theorem connecting_apply (hf : IsRegular f) (n : N) :
    connecting P f N hf n = (principalResolution_shortExact P f hf).extClass.comp
      (Ext.mk₀ ((homFromUnit P N).symm n)) (by rfl) := rfl

theorem connecting_surjective (hf : IsRegular f) :
    Function.Surjective (connecting P f N hf) := by
  intro e
  let : Projective (principalResolution P f).X₂ := by
    change Projective (ModuleCat.of P P)
    infer_instance
  obtain ⟨g, hg⟩ := precomp_extClass_surjective_of_projective_X₂
    (ModuleCat.of P N) (principalResolution_shortExact P f hf) 0 e
  change (principalResolution_shortExact P f hf).extClass.comp g (by rfl) = e at hg
  refine ⟨homFromUnit P N (Ext.linearEquiv₀ (R := P) g), ?_⟩
  rw [connecting_apply, LinearEquiv.symm_apply_apply]
  exact (congrArg (fun z => (principalResolution_shortExact P f hf).extClass.comp z (by rfl))
    (Ext.mk₀_linearEquiv₀_apply (R := P) g)).trans hg

theorem connecting_eq_zero_iff (hf : IsRegular f) (n : N) :
    connecting P f N hf n = 0 ↔ ∃ m : N, n = f • m := by
  constructor
  · intro hn
    obtain ⟨g, hg⟩ := Ext.contravariant_sequence_exact₁
      (principalResolution_shortExact P f hf) (ModuleCat.of P N)
      (Ext.mk₀ ((homFromUnit P N).symm n))
      (by rfl) (by simpa only [connecting_apply] using hn)
    obtain ⟨h, rfl⟩ := Ext.addEquiv₀.symm.surjective g
    change ModuleCat.of P P ⟶ ModuleCat.of P N at h
    change (Ext.mk₀ (ModuleCat.ofHom (multiply P f))).comp (Ext.mk₀ h) (zero_add 0) =
      Ext.mk₀ ((homFromUnit P N).symm n) at hg
    rw [Ext.mk₀_comp_mk₀] at hg
    have he := Ext.addEquiv₀.symm.injective hg
    have heLinear := congrArg ModuleCat.Hom.hom he
    rw [ModuleCat.hom_comp] at heLinear
    have hv := DFunLike.congr_fun heLinear (1 : P)
    rw [LinearMap.comp_apply, ModuleCat.hom_ofHom, multiply_apply,
      homFromUnit_symm_hom_apply, mul_one, one_smul] at hv
    refine ⟨h 1, hv.symm.trans ?_⟩
    simpa only [smul_eq_mul, mul_one, RingHom.id_apply] using h.hom.map_smul f (1 : P)
  · rintro ⟨m, rfl⟩
    have he : (homFromUnit P N).symm (f • m) =
        (principalResolution P f).f ≫ (homFromUnit P N).symm m := by
      change (homFromUnit P N).symm (f • m) =
        ModuleCat.ofHom (multiply P f) ≫ (homFromUnit P N).symm m
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp]
      apply LinearMap.ext
      intro r
      rw [LinearMap.comp_apply, ModuleCat.hom_ofHom, homFromUnit_symm_hom_apply,
        homFromUnit_symm_hom_apply, multiply_apply]
      rw [smul_smul, mul_comm]
    rw [connecting_apply, he, ← Ext.mk₀_comp_mk₀]
    exact (principalResolution_shortExact P f hf).extClass_comp_assoc _

theorem connecting_kernel (hf : IsRegular f) :
    LinearMap.ker (connecting P f N hf) = LinearMap.range (LinearMap.lsmul P N f) := by
  ext n
  change connecting P f N hf n = 0 ↔ ∃ m : N, f • m = n
  rw [connecting_eq_zero_iff]
  exact ⟨fun ⟨m, h⟩ => ⟨m, h.symm⟩, fun ⟨m, h⟩ => ⟨m, h.symm⟩⟩

/-- A proved computation of the stock native Ext, not its definition. -/
def nativeQuotientEquiv (hf : IsRegular f) :
    (N ⧸ LinearMap.range (LinearMap.lsmul P N f)) ≃ₗ[P] nativeExtOne P f N :=
  Submodule.quotEquivOfEq _ _ (connecting_kernel P f N hf).symm ≪≫ₗ
    (connecting P f N hf).quotKerEquivOfSurjective (connecting_surjective P f N hf)

@[simp] theorem nativeQuotientEquiv_mk (hf : IsRegular f) (n : N) :
    nativeQuotientEquiv P f N hf (Submodule.Quotient.mk n) = connecting P f N hf n := rfl

/-- The quotient-ring action is justified on the genuine Ext group itself. -/
theorem nativeExt_annihilated (hf : IsRegular f) :
    Module.IsTorsionBy P (nativeExtOne P f N) f := by
  intro e
  obtain ⟨n, rfl⟩ := connecting_surjective P f N hf e
  exact ((connecting P f N hf).map_smul f n).symm.trans
    ((connecting_eq_zero_iff P f N hf (f • n)).mpr ⟨n, rfl⟩)

@[instance_reducible] def nativeQuotientModule (hf : IsRegular f) :
    Module (quotientRing P f) (nativeExtOne P f N) :=
  (nativeExt_annihilated P f N hf).module

abbrev coefficientQuotient := N ⧸ LinearMap.range (LinearMap.lsmul P N f)

theorem coefficientQuotient_annihilated :
    Module.IsTorsionBy P (coefficientQuotient P f N) f := by
  intro q
  refine Quotient.inductionOn' q ?_
  intro n
  change f • (Submodule.Quotient.mk n : coefficientQuotient P f N) = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact ⟨n, rfl⟩

@[instance_reducible] def coefficientQuotientModule :
    Module (quotientRing P f) (coefficientQuotient P f N) :=
  (coefficientQuotient_annihilated P f N).module

theorem nativeQuotientModule_mk_smul (hf : IsRegular f) (p : P) (e : nativeExtOne P f N) :
    let _ := nativeQuotientModule P f N hf
    Ideal.Quotient.mk (relationIdeal P f) p • e = p • e := rfl

theorem coefficientQuotientModule_mk_smul (p : P) (e : coefficientQuotient P f N) :
    let _ := coefficientQuotientModule P f N
    Ideal.Quotient.mk (relationIdeal P f) p • e = p • e := rfl

/-- The computed isomorphism respects the actual quotient scalars, not just P-scalars. -/
def nativeQuotientEquivOverQuotient (hf : IsRegular f) :
    let _ := coefficientQuotientModule P f N
    let _ := nativeQuotientModule P f N hf
    coefficientQuotient P f N ≃ₗ[quotientRing P f] nativeExtOne P f N := by
  letI := coefficientQuotientModule P f N
  letI := nativeQuotientModule P f N hf
  refine { (nativeQuotientEquiv P f N hf).toAddEquiv with map_smul' := ?_ }
  intro r q
  refine Quotient.inductionOn' r ?_
  intro p
  change nativeQuotientEquiv P f N hf (p • q) = p • nativeQuotientEquiv P f N hf q
  exact (nativeQuotientEquiv P f N hf).map_smul p q

/-- A module over the actual literal quotient ring, with underlying type the stock Ext group. -/
def nativeExtModule (hf : IsRegular f) : ModuleCat.{u} (quotientRing P f) :=
  let _ := nativeQuotientModule P f N hf
  ModuleCat.of (quotientRing P f) (nativeExtOne P f N)

variable (M : Type u) [AddCommGroup M] [Module P M]

/-- The coefficient map is stock postcomposition of native Ext classes. -/
def coefficientMap (h : N →ₗ[P] M) : nativeExtOne P f N →ₗ[P] nativeExtOne P f M :=
  (Ext.mk₀ (ModuleCat.ofHom h)).postcompOfLinear P
    (ModuleCat.of P (quotientRing P f)) (by rfl)

theorem coefficientMap_connecting (hf : IsRegular f) (h : N →ₗ[P] M) (n : N) :
    coefficientMap P f N M h (connecting P f N hf n) = connecting P f M hf (h n) := by
  change ((principalResolution_shortExact P f hf).extClass.comp
      (Ext.mk₀ ((homFromUnit P N).symm n)) (by rfl)).comp
        (Ext.mk₀ (ModuleCat.ofHom h)) (by rfl) = _
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, connecting_apply]
  have he : (homFromUnit P N).symm n ≫ ModuleCat.ofHom h =
      (homFromUnit P M).symm (h n) := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp]
    apply LinearMap.ext
    intro r
    rw [LinearMap.comp_apply, ModuleCat.hom_ofHom, homFromUnit_symm_hom_apply,
      homFromUnit_symm_hom_apply]
    exact h.map_smul r n
  rw [he]

/-- An actual coefficient isomorphism acts through stock native Ext postcomposition. -/
def nativeCoefficientEquiv (hf : IsRegular f) (e : N ≃ₗ[P] M) :
    nativeExtOne P f N ≃ₗ[P] nativeExtOne P f M :=
  { coefficientMap P f N M e.toLinearMap with
    invFun := coefficientMap P f M N e.symm.toLinearMap
    left_inv := by
      intro x
      obtain ⟨n, rfl⟩ := connecting_surjective P f N hf x
      change coefficientMap P f M N e.symm.toLinearMap
        (coefficientMap P f N M e.toLinearMap (connecting P f N hf n)) = _
      rw [coefficientMap_connecting, coefficientMap_connecting]
      exact congrArg (connecting P f N hf) (e.symm_apply_apply n)
    right_inv := by
      intro x
      obtain ⟨m, rfl⟩ := connecting_surjective P f M hf x
      change coefficientMap P f N M e.toLinearMap
        (coefficientMap P f M N e.symm.toLinearMap (connecting P f M hf m)) = _
      rw [coefficientMap_connecting, coefficientMap_connecting]
      exact congrArg (connecting P f M hf) (e.apply_symm_apply m) }

@[simp] theorem nativeCoefficientEquiv_connecting (hf : IsRegular f)
    (e : N ≃ₗ[P] M) (n : N) :
    nativeCoefficientEquiv P f N M hf e (connecting P f N hf n) =
      connecting P f M hf (e n) := coefficientMap_connecting P f N M hf e.toLinearMap n

/-- The unit coefficient computation is an equivalence with the literal original quotient. -/
def nativeUnitEquiv (hf : IsRegular f) : quotientRing P f ≃ₗ[P] nativeExtOne P f P :=
  (Submodule.quotEquivOfEq (relationIdeal P f : Submodule P P)
    (LinearMap.range (LinearMap.lsmul P P f)) (by
      change (relationIdeal P f : Submodule P P) = LinearMap.range (multiply P f)
      exact (multiply_range P f).symm)) ≪≫ₗ nativeQuotientEquiv P f P hf

@[simp] theorem nativeUnitEquiv_mk (hf : IsRegular f) (p : P) :
    nativeUnitEquiv P f hf (Ideal.Quotient.mk (relationIdeal P f) p) =
      connecting P f P hf p := rfl

/-- The unit resolution frame respects the already proved quotient action. -/
def nativeUnitEquivOverQuotient (hf : IsRegular f) :
    let _ := nativeQuotientModule P f P hf
    quotientRing P f ≃ₗ[quotientRing P f] nativeExtOne P f P := by
  letI := nativeQuotientModule P f P hf
  refine { (nativeUnitEquiv P f hf).toAddEquiv with map_smul' := ?_ }
  intro a x
  refine Quotient.inductionOn' a ?_
  intro p
  change nativeUnitEquiv P f hf (p • x) = p • nativeUnitEquiv P f hf x
  exact (nativeUnitEquiv P f hf).map_smul p x

section ScalarChange
variable (Q : Type u) [CommRing Q] (φ : P →+* Q)

def scalarQuotientMap : quotientRing P f →+* quotientRing Q (φ f) :=
  Ideal.quotientMap _ φ (by
    apply Ideal.span_le.mpr
    intro a ha
    rcases Set.mem_singleton_iff.mp ha with rfl
    exact Ideal.subset_span (Set.mem_singleton _))

@[simp] theorem scalarQuotientMap_mk (p : P) :
    scalarQuotientMap P f Q φ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (φ p) := rfl

/-- Actual scalar extension of the degree-one arrow of the free resolution. -/
theorem baseChangedMultiply_commutes :
    let _ := φ.toAlgebra
    (TensorProduct.AlgebraTensorModule.rid P Q Q).toLinearMap.comp
        ((multiply P f).baseChange Q) =
      (multiply Q (φ f)).comp (TensorProduct.AlgebraTensorModule.rid P Q Q).toLinearMap := by
  let _ := φ.toAlgebra
  apply TensorProduct.AlgebraTensorModule.ext
  intro q p
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
    multiply_apply]
  change φ (f * p) * q = φ f * (φ p * q)
  rw [map_mul, mul_assoc]

/-- Base change of this actual regular two-term resolution, not a general Ext theorem. -/
def unitResolutionBaseChange (hf : IsRegular f) (hg : IsRegular (φ f)) :
    let _ := (scalarQuotientMap P f Q φ).toAlgebra
    let _ := nativeQuotientModule P f P hf
    let _ := nativeQuotientModule Q (φ f) Q hg
    (quotientRing Q (φ f) ⊗[quotientRing P f] nativeExtOne P f P) ≃ₗ[quotientRing Q (φ f)]
      nativeExtOne Q (φ f) Q := by
  letI := (scalarQuotientMap P f Q φ).toAlgebra
  letI := nativeQuotientModule P f P hf
  letI := nativeQuotientModule Q (φ f) Q hg
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (quotientRing Q (φ f)) _)
    (nativeUnitEquivOverQuotient P f hf).symm) ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid (quotientRing P f) (quotientRing Q (φ f))
      (quotientRing Q (φ f)) ≪≫ₗ nativeUnitEquivOverQuotient Q (φ f) hg

/-- Its normalizing equality is stated in the true connecting classes of both resolutions. -/
theorem unitResolutionBaseChange_connecting (hf : IsRegular f) (hg : IsRegular (φ f)) (p : P) :
    let _ := (scalarQuotientMap P f Q φ).toAlgebra
    let _ := nativeQuotientModule P f P hf
    let _ := nativeQuotientModule Q (φ f) Q hg
    unitResolutionBaseChange P f Q φ hf hg (1 ⊗ₜ connecting P f P hf p) =
      connecting Q (φ f) Q hg (φ p) := by
  let _ := (scalarQuotientMap P f Q φ).toAlgebra
  let _ := nativeQuotientModule P f P hf
  let _ := nativeQuotientModule Q (φ f) Q hg
  change (nativeUnitEquivOverQuotient Q (φ f) hg)
    (TensorProduct.AlgebraTensorModule.rid (quotientRing P f) (quotientRing Q (φ f))
      (quotientRing Q (φ f))
        ((TensorProduct.AlgebraTensorModule.congr
          (LinearEquiv.refl (quotientRing Q (φ f)) _)
          (nativeUnitEquivOverQuotient P f hf).symm) (1 ⊗ₜ connecting P f P hf p))) = _
  rw [TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  have h : (nativeUnitEquivOverQuotient P f hf).symm (connecting P f P hf p) =
      Ideal.Quotient.mk (relationIdeal P f) p :=
    (nativeUnitEquivOverQuotient P f hf).symm_apply_eq.mpr (nativeUnitEquiv_mk P f hf p).symm
  rw [h, TensorProduct.AlgebraTensorModule.rid_tmul]
  change nativeUnitEquiv Q (φ f) hg
    (scalarQuotientMap P f Q φ (Ideal.Quotient.mk _ p) * 1) = _
  rw [mul_one, scalarQuotientMap_mk, nativeUnitEquiv_mk]

end ScalarChange

section RelationChange
variable (g c : P) (h : f = c * g)
include h

theorem relationIdeal_le : relationIdeal P f ≤ relationIdeal P g := by
  apply Ideal.span_le.mpr
  intro p hp
  rcases Set.mem_singleton_iff.mp hp with rfl
  rw [h]
  exact (relationIdeal P g).mul_mem_left c (Ideal.subset_span (Set.mem_singleton g))

/-- The literal quotient map induced by the identity ambient ring map. -/
def factorQuotient : quotientRing P f →ₗ[P] quotientRing P g :=
  (relationIdeal P f).mapQ (relationIdeal P g) LinearMap.id (by
    change (relationIdeal P f : Submodule P P) ≤ (relationIdeal P g : Submodule P P)
    exact relationIdeal_le P f g c h)

@[simp] theorem factorQuotient_mk (p : P) :
    factorQuotient P f g c h (Ideal.Quotient.mk (relationIdeal P f) p) =
      Ideal.Quotient.mk (relationIdeal P g) p := rfl

/-- The actual chain map has degree-one multiplier c and degree-zero identity. -/
def factorResolutionMap : principalResolution P f ⟶ principalResolution P g where
  τ₁ := ModuleCat.ofHom (multiply P c)
  τ₂ := 𝟙 _
  τ₃ := ModuleCat.ofHom (factorQuotient P f g c h)
  comm₁₂ := by
    symm
    change ModuleCat.ofHom (multiply P f) ≫ 𝟙 _ =
      ModuleCat.ofHom (multiply P c) ≫ ModuleCat.ofHom (multiply P g)
    rw [Category.comp_id]
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp]
    apply LinearMap.ext
    intro p
    rw [LinearMap.comp_apply, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
      ModuleCat.hom_ofHom, multiply_apply, multiply_apply, multiply_apply, h]
    ring
  comm₂₃ := by
    symm
    change ModuleCat.ofHom (relationIdeal P f).mkQ ≫
      ModuleCat.ofHom (factorQuotient P f g c h) = 𝟙 _ ≫
        ModuleCat.ofHom (relationIdeal P g).mkQ
    rw [Category.id_comp]
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp]
    apply LinearMap.ext
    intro p
    rfl

/-- This map is true stock Ext pullback along the actual quotient map. -/
def factorExtPull : nativeExtOne P g N →ₗ[P] nativeExtOne P f N :=
  (Ext.mk₀ (ModuleCat.ofHom (factorQuotient P f g c h))).precompOfLinear P
    (ModuleCat.of P N) (by rfl)

theorem factorExtPull_connecting (hf : IsRegular f) (hg : IsRegular g) (n : N) :
    factorExtPull P f N g c h (connecting P g N hg n) =
      connecting P f N hf (c • n) := by
  have hn := ShortComplex.ShortExact.extClass_naturality
    (principalResolution_shortExact P f hf) (principalResolution_shortExact P g hg)
      (factorResolutionMap P f g c h)
  change (principalResolution_shortExact P f hf).extClass.comp
      (Ext.mk₀ (ModuleCat.ofHom (multiply P c))) (by rfl) =
    (Ext.mk₀ (ModuleCat.ofHom (factorQuotient P f g c h))).comp
      (principalResolution_shortExact P g hg).extClass (by rfl) at hn
  change (Ext.mk₀ (ModuleCat.ofHom (factorQuotient P f g c h))).comp
      ((principalResolution_shortExact P g hg).extClass.comp
        (Ext.mk₀ ((homFromUnit P N).symm n)) (by rfl)) (by rfl) = _
  rw [← Ext.comp_assoc_of_third_deg_zero, ← hn, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, connecting_apply]
  have he : ModuleCat.ofHom (multiply P c) ≫ (homFromUnit P N).symm n =
      (homFromUnit P N).symm (c • n) := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp]
    apply LinearMap.ext
    intro r
    rw [LinearMap.comp_apply, ModuleCat.hom_ofHom, homFromUnit_symm_hom_apply,
      homFromUnit_symm_hom_apply, multiply_apply, smul_smul, mul_comm]
  rw [he]

end RelationChange

end WP.Geometry.HypersurfaceExt
