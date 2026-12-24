import Papers.WP.Proof.Geometry.ActualSingleKernelComparisonFrames
import Mathlib.RingTheory.Polynomial.Ideal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace WP.Geometry.SectionConormal.BaseChangeGlobalPrincipal
open WP.Geometry.SectionConormal
variable {B C : Scheme.{0}} (σ : B ⟶ C) [QuasiCompact σ] [IsAffine C]
  (q : Γ(C, ⊤)) (hq : σ.ker.ideal ⟨⊤, isAffineOpen_top C⟩ = Ideal.span {q}) (hr : IsRegular q)

include hq in
theorem globalPrincipalGenerator_exists : ∃ s : Γ(ideal σ, ⊤),
    (inclusion σ).app ⊤ s = q := by
  change q ∈ Set.range ((inclusion σ).app ⊤)
  rw [inclusion_range σ
    ⟨⊤, isAffineOpen_top (C)⟩, hq]
  exact Ideal.subset_span (Set.mem_singleton _)

def globalPrincipalGenerator : Γ(ideal σ, ⊤) :=
  (globalPrincipalGenerator_exists σ q hq).choose

@[simp] theorem globalPrincipalGenerator_inclusion :
    (inclusion σ).app ⊤ (globalPrincipalGenerator σ q hq) =
      q := (globalPrincipalGenerator_exists σ q hq).choose_spec

def globalPrincipalGeneratorSections : (ideal σ).sections :=
  (ideal σ).val.sectionsMk (fun U =>
    (ideal σ).presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
      (globalPrincipalGenerator σ q hq)) (by
      intro U V f
      change (ideal σ).presheaf.map f
        ((ideal σ).presheaf.map (homOfLE le_top).op _) = _
      rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp]
      rfl)

/-- The actual multiplication map into the original kernel, with no local-free input. -/
def globalPrincipalKernelMap : SheafOfModules.unit C.ringCatSheaf ⟶ ideal σ :=
  (ideal σ).unitHomEquiv.symm (globalPrincipalGeneratorSections σ q hq)

theorem globalPrincipalKernelMap_inclusion (U : C.Opens)
    (r : Γ(C, U)) :
    (inclusion σ).app U
        ((globalPrincipalKernelMap σ q hq).val.app (op U) r) =
      r * C.presheaf.map (homOfLE le_top).op q := by
  change (inclusion σ).app U
    (r • (ideal σ).presheaf.map (homOfLE le_top).op
      (globalPrincipalGenerator σ q hq)) = _
  rw [Scheme.Modules.Hom.app_smul]
  have h := ConcreteCategory.congr_hom
    ((inclusion σ).mapPresheaf.naturality
      (homOfLE (show U ≤ ⊤ from le_top)).op) (globalPrincipalGenerator σ q hq)
  change r * _ = r * _
  congr 1
  exact h.trans (congrArg (C.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op)
    (globalPrincipalGenerator_inclusion σ q hq))

include hr in
theorem globalPrincipalKernelMap_basicOpen_bijective (f : Γ(C, ⊤)) :
    Function.Bijective ((globalPrincipalKernelMap σ q hq).val.app
      (op (C.basicOpen f))) := by
  let U := C.basicOpen f
  have hr : IsRegular (C.presheaf.map
      (homOfLE (C.basicOpen_le f)).op q) := by
    have h := (IsSMulRegular.of_isLocalization Γ(C, U)
      (Submonoid.powers f) hr.left.isSMulRegular).isLeftRegular
    exact ⟨h, h.right_of_commute (fun _ => Commute.all _ _)⟩
  constructor
  · intro a b h
    apply hr.right
    have h' := congrArg ((inclusion σ).app U) h
    change (inclusion σ).app U
        ((globalPrincipalKernelMap σ q hq).val.app (op U) a) =
      (inclusion σ).app U
        ((globalPrincipalKernelMap σ q hq).val.app (op U) b) at h'
    rw [globalPrincipalKernelMap_inclusion, globalPrincipalKernelMap_inclusion] at h'
    exact h'
  · intro s
    let a : Γ(C, U) := (inclusion σ).app U s
    have hs : a ∈
        σ.ker.ideal
          (C.affineBasicOpen
            (U := ⟨⊤, isAffineOpen_top (C)⟩) f) := by
      have he := inclusion_range σ
        (C.affineBasicOpen
          (U := ⟨⊤, isAffineOpen_top (C)⟩) f)
      exact (Set.ext_iff.mp he a).mp ⟨s, rfl⟩
    rw [← Scheme.IdealSheafData.map_ideal_basicOpen _
      ⟨⊤, isAffineOpen_top (C)⟩ f, hq,
      Ideal.map_span, Set.image_singleton] at hs
    obtain ⟨r, he⟩ : ∃ r : Γ(C, U), a =
        C.presheaf.map (homOfLE le_top).op q * r :=
      Ideal.mem_span_singleton.mp hs
    refine ⟨r, BaseChange.inclusion_injective σ U ?_⟩
    rw [globalPrincipalKernelMap_inclusion]
    change r * _ = a
    rw [he, mul_comm]

include hr in
theorem globalPrincipalKernelMap_isIso : IsIso (globalPrincipalKernelMap σ q hq) := by
  apply (isIso_iff_of_reflects_iso _ (Scheme.Modules.toPresheaf (C))).mp
  have h : IsIso ((SheafOfModules.toSheaf C.ringCatSheaf).map
      (globalPrincipalKernelMap σ q hq)) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (isBasis_basicOpen (C))
    intro f
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (globalPrincipalKernelMap_basicOpen_bijective σ q hq hr f)
  change IsIso ((sheafToPresheaf (Opens.grothendieckTopology
    (C)) AddCommGrpCat).map
      ((SheafOfModules.toSheaf C.ringCatSheaf).map (globalPrincipalKernelMap σ q hq)))
  infer_instance

/-- Actual local trivialization of the original kernel on a proved principal affine chart. -/
def globalPrincipalKernelIso : SheafOfModules.unit C.ringCatSheaf ≅ ideal σ := by
  let := globalPrincipalKernelMap_isIso σ q hq hr
  exact asIso (globalPrincipalKernelMap σ q hq)


end WP.Geometry.SectionConormal.BaseChangeGlobalPrincipal

namespace WP.Geometry.SectionConormal.PolynomialKernel
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.BaseChangeGlobalPrincipal
variable (R : Type) [CommRing R] (c : R)
abbrev Curve := Spec (CommRingCat.of (Polynomial R))
abbrev Base := Spec (CommRingCat.of R)

def mark : Base R ⟶ Curve R := Spec.map (CommRingCat.ofHom (evalRingHom c))
instance mark_closed : IsClosedImmersion (mark R c) :=
  IsClosedImmersion.spec_of_surjective _ (Polynomial.eval_surjective c)

def equation : Γ(Curve R, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv (X - C c)

theorem equation_principal : (mark R c).ker.ideal ⟨⊤, isAffineOpen_top (Curve R)⟩ =
    Ideal.span {equation R c} := by
  rw [mark, WP.Geometry.OriginalMarkedCartier.specMap_kernel_top]
  change (RingHom.ker (evalRingHom c)).comap
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).hom.hom = _
  rw [ker_evalRingHom]
  exact WP.Geometry.OriginalMarkedCartier.span_comap_equiv
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).commRingCatIsoToRingEquiv _

theorem equation_regular : IsRegular (equation R c) := by
  apply WP.Geometry.OriginalMarkedCartier.regular_of_injective
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).hom.hom
    (ConcreteCategory.bijective_of_isIso _).1
  change IsRegular ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).hom
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv _))
  rw [Iso.inv_hom_id_apply]
  exact (monic_X_sub_C c).isRegular

/-- True independent frame of the polynomial evaluation kernel over arbitrary rings. -/
def frame : unit (Curve R) ≅ ideal (mark R c) :=
  globalPrincipalKernelIso (mark R c) (equation R c)
    (equation_principal R c) (equation_regular R c)

theorem frame_inclusion (U : (Curve R).Opens) (r : Γ(Curve R, U)) :
    (inclusion (mark R c)).app U ((frame R c).hom.app U r) =
      r * (Curve R).presheaf.map (homOfLE le_top).op (equation R c) :=
  globalPrincipalKernelMap_inclusion (mark R c) (equation R c) (equation_principal R c) U r

end WP.Geometry.SectionConormal.PolynomialKernel

namespace WP.Geometry.SectionConormal.PolynomialKernel
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.GlobalConormal
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (c : R)

def curveMap : Curve S ⟶ Curve R := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))
def baseMap : Base S ⟶ Base R := Spec.map (CommRingCat.ofHom φ)

@[reassoc] theorem mark_triangle : mark S (φ c) ≫ curveMap φ = baseMap φ ≫ mark R c := by
  rw [mark, curveMap, baseMap, mark, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    simp
  · simp

/-- The coefficient action is the actual polynomial ring map, with no flatness assumption. -/
theorem equation_pull : (curveMap φ).appTop (equation R c) = equation S (φ c) := by
  have he := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.mapRingHom φ))) (X - C c)
  have he := he.symm
  change (curveMap φ).appTop (equation R c) =
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial S))).inv
      ((Polynomial.mapRingHom φ) (X - C c)) at he
  have ep : (Polynomial.mapRingHom φ) (X - C c) = X - C (φ c) := by simp
  rw [ep] at he
  exact he

theorem scheme_appLE_top {X Y : Scheme.{0}} (f : X ⟶ Y) :
    f.appLE ⊤ ⊤ le_top = f.appTop := by
  change f.appTop ≫ X.presheaf.map (𝟙 (op ⊤)) = f.appTop
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Restricting coefficients after a genuine scheme map is its ordinary naturality. -/
theorem section_restrict_appTop {X Y : Scheme.{0}} (f : X ⟶ Y) (W : Y.Opens)
    (r : Γ(Y, ⊤)) :
    f.app W (Y.presheaf.map (homOfLE le_top).op r) =
      X.presheaf.map (homOfLE le_top).op (f.appTop r) := by
  have h := f.map_appLE (show f ⁻¹ᵁ W ≤ f ⁻¹ᵁ W from le_rfl)
    (homOfLE (show W ≤ ⊤ from le_top)).op
  rw [Scheme.Hom.appLE_eq_app] at h
  have h' := f.appLE_map (show (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤ from le_top)
    (homOfLE (show f ⁻¹ᵁ W ≤ ⊤ from le_top)).op
  rw [scheme_appLE_top] at h'
  exact ConcreteCategory.congr_hom (h.trans h'.symm) r

/-- Independently produced principal generators give the true canonical theta coefficient square. -/
theorem theta_frame : (frame R c).hom ≫
    theta (mark R c) (mark S (φ c)) (curveMap φ) (baseMap φ) (mark_triangle φ c) =
  SheafOfModules.unitToPushforwardObjUnit (curveMap φ).toRingCatSheafHom ≫
    (Scheme.Modules.pushforward (curveMap φ)).map (frame S (φ c)).hom := by
  apply Scheme.Modules.hom_ext
  intro U
  ext r
  apply BaseChange.inclusion_injective (mark S (φ c)) (curveMap φ ⁻¹ᵁ U)
  have he := congrArg
    (fun m : ideal (mark R c) ⟶ (Scheme.Modules.pushforward (curveMap φ)).obj (unit (Curve S)) =>
      m.app U ((frame R c).hom.app U r))
    (theta_inclusion (mark R c) (mark S (φ c)) (curveMap φ) (baseMap φ) (mark_triangle φ c))
  change (inclusion (mark S (φ c))).app _
    ((theta (mark R c) (mark S (φ c)) (curveMap φ) (baseMap φ)
      (mark_triangle φ c)).app U ((frame R c).hom.app U r)) =
        (curveMap φ).app U ((inclusion (mark R c)).app U ((frame R c).hom.app U r)) at he
  change (inclusion (mark S (φ c))).app _
    ((theta (mark R c) (mark S (φ c)) (curveMap φ) (baseMap φ)
      (mark_triangle φ c)).app U ((frame R c).hom.app U r)) =
        (inclusion (mark S (φ c))).app _
          ((frame S (φ c)).hom.app _ ((curveMap φ).app U r))
  rw [he, frame_inclusion, frame_inclusion, map_mul, section_restrict_appTop, equation_pull]

/-- Whole basis-to-basis equality for the ORIGINAL beta, not an independently named isomorphism. -/
theorem beta_frame :
    (Scheme.Modules.pullback (curveMap φ)).map (frame R c).hom ≫
      beta (mark R c) (mark S (φ c)) (curveMap φ) (baseMap φ) (mark_triangle φ c) =
    (unitPullbackIso (curveMap φ)).hom ≫ (frame S (φ c)).hom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (curveMap φ)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  rw [beta, Equiv.apply_symm_apply, theta_frame]
  congr 1
  change SheafOfModules.unitToPushforwardObjUnit (curveMap φ).toRingCatSheafHom =
    (Scheme.Modules.pullbackPushforwardAdjunction (curveMap φ)).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit (curveMap φ).toRingCatSheafHom)
  exact (Equiv.apply_symm_apply _ _).symm

/-- Arbitrary coefficient ring changes preserve this actual canonical SINGLE ideal map. -/
theorem beta_isIso :
    IsIso (beta (mark R c) (mark S (φ c)) (curveMap φ) (baseMap φ) (mark_triangle φ c)) := by
  have hi : IsIso ((Scheme.Modules.pullback (curveMap φ)).map (frame R c).hom ≫
      beta (mark R c) (mark S (φ c)) (curveMap φ) (baseMap φ) (mark_triangle φ c)) := by
    rw [beta_frame]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((Scheme.Modules.pullback (curveMap φ)).map (frame R c).hom) _

end WP.Geometry.SectionConormal.PolynomialKernel
