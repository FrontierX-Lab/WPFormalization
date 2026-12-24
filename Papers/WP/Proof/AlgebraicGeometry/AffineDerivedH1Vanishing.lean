import Papers.WP.Proof.AlgebraicGeometry.FinitePrincipalSectionLifts
import Papers.WP.Proof.AlgebraicGeometry.PrincipalCechOneCorrection
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # True Ext-defined degree-one cohomology of affine quasicoherent modules -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

/-- The actual category of additive sheaves on the original topological space. -/
abbrev AdditiveSheaves (X : TopCat.{u}) :=
  Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

/-- The original additive restriction, without a coefficient action on the sheaf. -/
def abRes {X : TopCat.{u}} (F : AdditiveSheaves X) {U V : Opens X} (h : V ≤ U) :
    F.obj.obj (op U) →+ F.obj.obj (op V) := (F.obj.map (homOfLE h).op).hom

@[simp] theorem abRes_abRes {X : TopCat.{u}} (F : AdditiveSheaves X)
    {U V W : Opens X} (hWV : W ≤ V) (hVU : V ≤ U) (x : F.obj.obj (op U)) :
    abRes F hWV (abRes F hVU x) = abRes F (hWV.trans hVU) x := by
  exact congrArg (fun k => k x) (F.obj.map_comp (homOfLE hVU).op (homOfLE hWV).op).symm

/-- A sheaf morphism commutes with these original restrictions. -/
theorem app_abRes {X : TopCat.{u}} {F G : AdditiveSheaves X} (a : F ⟶ G)
    {U V : Opens X} (h : V ≤ U) (x : F.obj.obj (op U)) :
    a.hom.app (op V) (abRes F h x) = abRes G h (a.hom.app (op U) x) := by
  exact congrArg (fun k => k x) (a.hom.naturality (homOfLE h).op)

/-- An actual monomorphism of sheaves is injective on every original section group. -/
theorem app_injective {X : TopCat.{u}} {F G : AdditiveSheaves X} (a : F ⟶ G) [Mono a]
    (U : Opens X) : Function.Injective (a.hom.app (op U)) := by
  exact (AddCommGrpCat.mono_iff_injective _).mp inferInstance

/-- Evaluation preserves the actual kernel in a short exact sequence of sheaves.
No assertion that evaluation preserves cokernels is used. -/
theorem exists_kernel_section {X : TopCat.{u}} (S : ShortComplex (AdditiveSheaves X))
    (hS : S.ShortExact) (U : Opens X) (x : S.X₂.obj.obj (op U))
    (hx : S.g.hom.app (op U) x = 0) :
    ∃ y : S.X₁.obj.obj (op U), S.f.hom.app (op U) y = x := by
  let E : AdditiveSheaves X ⥤ AddCommGrpCat.{u} :=
    sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (op U)
  have he : (S.map E).Exact :=
    hS.exact.map_of_mono_of_preservesKernel E hS.mono_f inferInstance
  exact ((S.map E).ab_exact_iff.mp he) x hx

section NativeH

variable {X : TopCat.{u}} [HasExt.{u} (AdditiveSheaves X)]

/-- Surjectivity on genuine global sections of an injective presentation kills actual
Ext-defined H1, by Mathlib's original long exact sequence. -/
theorem subsingleton_H1_of_global_surjective
    (S : ShortComplex (AdditiveSheaves X)) (hS : S.ShortExact) [Injective S.X₂]
    (hp : Function.Surjective (S.g.hom.app (op ⊤))) : Subsingleton (S.X₁.H 1) := by
  apply subsingleton_of_forall_eq 0
  intro z
  obtain ⟨q, hq⟩ := Sheaf.H.longSequence_exact₁ hS z (Subsingleton.elim _ 0) rfl
  let eI := Sheaf.H.equiv₀ S.X₂ (isTerminalTop : IsTerminal (⊤ : Opens X))
  let eQ := Sheaf.H.equiv₀ S.X₃ (isTerminalTop : IsTerminal (⊤ : Opens X))
  obtain ⟨v, hv⟩ := hp (eQ q)
  have hmap : Sheaf.H.map S.g 0 (eI.symm v) = q := by
    apply eQ.injective
    rw [← Sheaf.H.equiv₀_naturality]
    simpa only [eI, AddEquiv.apply_symm_apply] using hv
  rw [← hq, ← hmap]
  exact congrArg (fun a => a (eI.symm v)) ((Sheaf.H.longSequence_exact hS 0 1 rfl).zero 1)

end NativeH

private lemma sub_sub_rearrange {G : Type u} [AddCommGroup G] (a b c d : G) :
    (a - b) - (c - d) = (a - c) - (b - d) := by abel

section Affine

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R)

/-- The actual Ext universe and enough-injectives construction, supplied entirely by Mathlib. -/
abbrev affineHasExt : HasExt.{u} (AdditiveSheaves (Spec R)) :=
  hasExt_of_enoughInjectives _

/-- The exact original additive tilde sheaf in the native site-sheaf category. -/
abbrev nativeTildeAbSheaf : AdditiveSheaves (Spec R) := tildeAbSheaf M

/-- The original tilde restriction agrees after forgetting coefficients. -/
theorem abRes_tilde {U V : (Spec R).Opens} (h : V ≤ U) (x : sections M U) :
    abRes (tildeAbSheaf M) h x = res M h x := rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Local lifts for a genuine exact sequence with the original tilde kernel correct and
actually glue to a global lift. Neither I nor Q is assumed quasicoherent or R-linear. -/
theorem global_surjective_of_tilde_kernel
    {I Q : AdditiveSheaves (Spec R)} (i : nativeTildeAbSheaf M ⟶ I) (p : I ⟶ Q)
    (w : i ≫ p = 0) (hS : (ShortComplex.mk i p w).ShortExact) :
    Function.Surjective (p.hom.app (op ⊤)) := by
  classical
  let S := ShortComplex.mk i p w
  let : Mono i := hS.mono_f
  intro q
  obtain ⟨n, f, s, hcover, hspan, hs⟩ :=
    @exists_finite_principal_lifts R I Q p hS.epi_g q
  change ∀ a, p.hom.app (op (PrimeSpectrum.basicOpen (f a))) (s a) =
    abRes Q le_top q at hs
  have hzero (a b : Fin n) :
      p.hom.app (op (PrimeSpectrum.basicOpen (f a * f b)))
        (abRes I (PrimeSpectrum.basicOpen_mul_le_right (f a) (f b)) (s b) -
          abRes I (PrimeSpectrum.basicOpen_mul_le_left (f a) (f b)) (s a)) = 0 := by
    rw [map_sub, app_abRes, app_abRes, hs b, hs a]
    rw [abRes_abRes, abRes_abRes, sub_self]
  choose c hc using fun a b => exists_kernel_section S hS
    (PrimeSpectrum.basicOpen (f a * f b))
    (abRes I (PrimeSpectrum.basicOpen_mul_le_right (f a) (f b)) (s b) -
      abRes I (PrimeSpectrum.basicOpen_mul_le_left (f a) (f b)) (s a)) (hzero a b)
  dsimp only [S] at hc
  have hnat {U V : (Spec R).Opens} (h : V ≤ U) (x : sections M U) :
      i.hom.app (op V) (res M h x) = abRes I h (i.hom.app (op U) x) :=
    app_abRes i h x
  have hcycle : IsPrincipalCocycle M f c := by
    intro a b d
    apply app_injective i (PrimeSpectrum.basicOpen (f a * f b * f d))
    simp only [map_add, map_sub, map_zero, hnat, hc, abRes_abRes]
    abel
  obtain ⟨b, hb⟩ := exists_principal_primitive M f hspan c hcycle
  let v : ∀ a, I.obj.obj (op (PrimeSpectrum.basicOpen (f a))) :=
    fun a => s a - i.hom.app (op (PrimeSpectrum.basicOpen (f a))) (b a)
  have hpair (a d : Fin n) :
      abRes I (PrimeSpectrum.basicOpen_mul_le_left (f a) (f d)) (v a) =
        abRes I (PrimeSpectrum.basicOpen_mul_le_right (f a) (f d)) (v d) := by
    have hbd := congrFun (congrFun hb a) d
    have heq :
        abRes I (PrimeSpectrum.basicOpen_mul_le_right (f a) (f d))
            (i.hom.app (op (PrimeSpectrum.basicOpen (f d))) (b d)) -
          abRes I (PrimeSpectrum.basicOpen_mul_le_left (f a) (f d))
            (i.hom.app (op (PrimeSpectrum.basicOpen (f a))) (b a)) =
        abRes I (PrimeSpectrum.basicOpen_mul_le_right (f a) (f d)) (s d) -
          abRes I (PrimeSpectrum.basicOpen_mul_le_left (f a) (f d)) (s a) := by
      rw [← hnat, ← hnat, ← map_sub]
      change i.hom.app _ (principalCoboundary M f b a d) = _
      rw [hbd]
      exact hc a d
    apply (sub_eq_zero.mp ?_).symm
    dsimp [v]
    rw [map_sub, map_sub]
    calc
      _ = (abRes I (PrimeSpectrum.basicOpen_mul_le_right (f a) (f d)) (s d) -
            abRes I (PrimeSpectrum.basicOpen_mul_le_left (f a) (f d)) (s a)) -
          (abRes I (PrimeSpectrum.basicOpen_mul_le_right (f a) (f d))
              (i.hom.app (op (PrimeSpectrum.basicOpen (f d))) (b d)) -
            abRes I (PrimeSpectrum.basicOpen_mul_le_left (f a) (f d))
              (i.hom.app (op (PrimeSpectrum.basicOpen (f a))) (b a))) :=
        sub_sub_rearrange _ _ _ _
      _ = 0 := by rw [heq, sub_self]
  have hcompat : TopCat.Presheaf.IsCompatible I.obj
      (fun a => PrimeSpectrum.basicOpen (f a)) v := by
    intro a d
    change abRes I inf_le_left (v a) = abRes I inf_le_right (v d)
    have hprod : ∀
        (hL : (PrimeSpectrum.basicOpen (f a * f d) : (Spec R).Opens) ≤
          PrimeSpectrum.basicOpen (f a))
        (hR : (PrimeSpectrum.basicOpen (f a * f d) : (Spec R).Opens) ≤
          PrimeSpectrum.basicOpen (f d)),
        abRes I hL (v a) = abRes I hR (v d) := fun _ _ => hpair a d
    have hmul : (PrimeSpectrum.basicOpen (f a * f d) : (Spec R).Opens) =
        PrimeSpectrum.basicOpen (f a) ⊓ PrimeSpectrum.basicOpen (f d) :=
      PrimeSpectrum.basicOpen_mul _ _
    exact (hmul ▸ hprod) inf_le_left inf_le_right
  obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing' I
    (fun a => PrimeSpectrum.basicOpen (f a)) ⊤ (fun _ => homOfLE le_top)
    (by rw [hcover]) v hcompat
  change ∀ a, abRes I le_top t = v a at ht
  refine ⟨t, ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext Q.property
  intro x _
  have hx : x ∈ (⨆ a, PrimeSpectrum.basicOpen (f a)) := by rw [hcover]; trivial
  obtain ⟨a, hxa⟩ := Opens.mem_iSup.mp hx
  refine ⟨PrimeSpectrum.basicOpen (f a), le_top, hxa, ?_⟩
  change abRes Q _ (p.hom.app (op ⊤) t) = abRes Q _ q
  rw [← app_abRes, ht a]
  dsimp [v]
  rw [map_sub, hs a]
  have hw := congrArg (fun z => z (b a))
    (congrArg (fun z => z.hom.app (op (PrimeSpectrum.basicOpen (f a)))) w)
  change p.hom.app _ (i.hom.app _ (b a)) = 0 at hw
  exact (congrArg (fun z => abRes Q le_top q - z) hw).trans (sub_zero _)

/-- The real Ext-defined H1 of the original tilde module sheaf vanishes on Spec R,
including the zero ring and arbitrary modules. The Ext instance is actually constructed. -/
theorem subsingleton_tilde_H1 :
    letI := affineHasExt (R := R)
    Subsingleton ((tildeAbSheaf M).H 1) := by
  let := affineHasExt (R := R)
  let F : AdditiveSheaves (Spec R) := tildeAbSheaf M
  let i : F ⟶ Injective.under F := Injective.ι F
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  exact subsingleton_H1_of_global_surjective S hS
    (global_surjective_of_tilde_kernel M i (cokernel.π i) (cokernel.condition i) hS)


/-- The genuine Ext-defined H1, bundled with the original structural coefficient action. -/
def tildeH1 : ModuleCat.{u} R :=
  letI := affineHasExt (R := R)
  letI : Module R ((tildeAbSheaf M).H 1) := cohomologyModule (tildeModuleSheaf M) 1
  ModuleCat.of R ((tildeAbSheaf M).H 1)

instance : Subsingleton (tildeH1 M) := subsingleton_tilde_H1 M

/-- The original H1 module is finite, using the empty set of generators. -/
theorem tildeH1_finite : Module.Finite R (tildeH1 M) where
  fg_top := ⟨∅, by
    ext x
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot,
      Submodule.mem_top, iff_true]
    exact Subsingleton.elim x 0⟩

/-- The coefficient action is the actual cohomology map of the original scalar endomorphism. -/
theorem tildeH1_smul (r : R) (x : tildeH1 M) :
    r • x = letI := affineHasExt (R := R)
      Sheaf.H.map (coefficientAction (tildeModuleSheaf M) r) 1 x := rfl

/-- The exact underlying additive sheaf of any native module on the original Spec R. -/
abbrev nativeModuleAbSheaf (N : (Spec R).Modules) : AdditiveSheaves (Spec R) :=
  (sheafCompose (Opens.grothendieckTopology (Spec R))
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).obj (modulesSpecToSheaf.obj N)

/-- Arbitrary native affine quasicoherent modules have actual H1 zero: Mathlib constructs
its isomorphism from tilde of actual global sections; no representation is assumed. -/
theorem subsingleton_quasicoherent_H1 (N : (Spec R).Modules) [N.IsQuasicoherent] :
    letI := affineHasExt (R := R)
    Subsingleton ((nativeModuleAbSheaf N).H 1) := by
  let := affineHasExt (R := R)
  let A : ModuleCat.{u} R := (modulesSpecToSheaf.obj N).obj.obj (op ⊤)
  let e : modulesSpecToSheaf.obj (tilde A) ≅ modulesSpecToSheaf.obj N :=
    modulesSpecToSheaf.mapIso (asIso N.fromTildeΓ)
  let ea := (sheafCompose (Opens.grothendieckTopology (Spec R))
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).mapIso e
  let eh := (Sheaf.functorH (Opens.grothendieckTopology (Spec R)) 1).mapIso ea
  apply subsingleton_of_forall_eq 0
  intro x
  apply (ConcreteCategory.bijective_of_isIso eh.inv).1
  exact @Subsingleton.elim ((tildeAbSheaf A).H 1) (subsingleton_tilde_H1 A)
    (eh.inv x) (eh.inv 0)

end Affine

end WP.AlgebraicGeometry.AffineH1
