import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePencilProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePoleAffineEquations
import Papers.WP.Proof.AlgebraicGeometry.ActualAffinePrincipalIdealComap

/-! A fibre of the literal section projection is the cut by its coordinate
minus the prescribed ground-field element on the affine open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (q : X ⟶ pt K) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

open WP.Geometry.OriginalMarkedCartier Polynomial

theorem point_closed (a : K) : IsClosedImmersion (affinePoint K a) := by
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  have he : affinePoint K a ≫ lineStructureMorphism K = 𝟙 _ := by
    change (Spec.map (CommRingCat.ofHom (aeval a).toRingHom) ≫ linePolynomialChart K false) ≫
      lineStructureMorphism K = _
    rw [Category.assoc, linePolynomialChart_ground, ← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact aeval_C _ r
  let : IsClosedImmersion (affinePoint K a ≫ lineStructureMorphism K) := by
    rw [he]
    infer_instance
  exact IsClosedImmersion.of_comp (affinePoint K a) (lineStructureMorphism K)

private abbrev j (K : Type) [Field K] := linePolynomialChart K false
private abbrev z (a : K) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv (Polynomial.X - C a)

private theorem point_ideal (a : K) [IsClosedImmersion (affinePoint K a)] :
    ((affinePoint K a).ker.comap (j K)).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {z a} := by
  let e := Spec.map (CommRingCat.ofHom (evalRingHom a))
  have h : affinePoint K a = e ≫ j K := rfl
  have hs : Set.range (affinePoint K a) ⊆ Set.range (j K) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨e y, rfl⟩
  have H := IsOpenImmersion.isPullback_lift_id (affinePoint K a) (j K) hs
  have he : IsOpenImmersion.lift (j K) (affinePoint K a) hs = e :=
    (cancel_mono (j K)).mp ((IsOpenImmersion.lift_fac _ _ _).trans h)
  rw [he] at H
  have hc : (affinePoint K a).ker.comap (j K) = e.ker := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
      ← H.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
  rw [hc, show e = Spec.map (CommRingCat.ofHom (evalRingHom a)) from rfl,
    specMap_kernel_top, CommRingCat.hom_ofHom, Polynomial.ker_evalRingHom]
  exact span_comap_equiv
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).commRingCatIsoToRingEquiv _

abbrev scalar (U : X.Opens) (a : K) : Γ(X, U) :=
  openCoefficientRestriction (le_top : U ≤ ⊤) (constants q a)

variable (U : X.Opens) (w : Γ(X, U)) (E : X ⟶ projectiveLine K) (a : K)

abbrev phi := sectionMorphism (U.ι ≫ q) (U.topIso.inv w)

private theorem phi_value : (phi q U w).appTop (z a) = U.topIso.inv (w - scalar q U a) := by
  have h := congrArg (fun f : CommRingCat.of (Polynomial K) ⟶ Γ(U.toScheme, ⊤) =>
    f (Polynomial.X - C a)) (sectionMorphism_coordinates (U.ι ≫ q) (U.topIso.inv w))
  change (phi q U w).appTop (z a) =
    Polynomial.eval₂RingHom (constants (U.ι ≫ q)).hom (U.topIso.inv w) (Polynomial.X - C a) at h
  rw [h, map_sub, map_sub]
  have hc : U.ι.appTop = X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ U.topIso.inv := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv, ← Functor.map_comp]
    rfl
  simp only [Polynomial.coe_eval₂RingHom, eval₂_X, eval₂_C, ← constants_naturality, hc]
  rfl

theorem chart_ideal (hU : IsAffineOpen U)
    (h : U.ι ≫ E = phi q U w ≫ linePolynomialChart K false) :
    (pullback.fst E (affinePoint K a)).ker.ideal ⟨U,hU⟩ = Ideal.span {w - scalar q U a} := by
  let : IsAffine U.toScheme := hU
  let : IsClosedImmersion (affinePoint K a) := point_closed a
  apply (actualAffinePrincipalIdeal_on_image _ U.ι U hU U.ι_image_top.symm
    (by simp) _).mp
  have e : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr
  rw [e, ← phi_value, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.IdealSheafData.comap_comp, h, Scheme.IdealSheafData.comap_comp]
  exact affinePrincipalIdeal_comap_top (phi q U w) _ _ (point_ideal a)

private theorem phi_flat [Flat E]
    (h : U.ι ≫ E = phi q U w ≫ linePolynomialChart K false) : Flat (phi q U w) := by
  have hs : Set.range (U.ι ≫ E) ⊆ Set.range (j K) := by
    rw [h]
    rintro _ ⟨x,rfl⟩
    exact ⟨phi q U w x, rfl⟩
  have H := IsOpenImmersion.isPullback_lift_id (U.ι ≫ E) (j K) hs
  have he : IsOpenImmersion.lift (j K) (U.ι ≫ E) hs = phi q U w :=
    (cancel_mono (j K)).mp ((IsOpenImmersion.lift_fac _ _ _).trans h)
  rw [he] at H
  exact MorphismProperty.of_isPullback (P := @Flat) H.flip inferInstance

set_option maxHeartbeats 900000 in
-- Pull back the monic linear polynomial by the flat coordinate morphism.
theorem chart_regular [Flat E] (hU : IsAffineOpen U)
    (h : U.ι ≫ E = phi q U w ≫ linePolynomialChart K false) :
    IsLeftRegular (w - scalar q U a) := by
  let : IsAffine U.toScheme := hU
  let f := phi q U w
  let : Flat f := phi_flat q U w E h
  let R := Γ(Spec (CommRingCat.of (Polynomial K)), ⊤)
  let T := Γ(U.toScheme, ⊤)
  let : Algebra R T := f.appTop.hom.toAlgebra
  let : Module.Flat R T := f.flat_appTop
  let e := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).commRingCatIsoToRingEquiv
  have hc : IsRegular (z a) := by
    have hl : IsLeftRegular (z a) := by
      intro x y he
      apply e.injective
      apply (isRegular_iff_mem_nonZeroDivisors.mpr (monic_X_sub_C a).mem_nonZeroDivisors).left
      change z a * x = z a * y at he
      have hp := congrArg e he
      rw [map_mul, map_mul] at hp
      simpa only [show z a = e.symm (Polynomial.X - C a) from rfl,
        RingEquiv.apply_symm_apply] using hp
    exact ⟨hl, hl.right_of_commute (fun _ => Commute.all _ _)⟩
  have hr : IsLeftRegular (f.appTop (z a)) :=
    fun _ _ h' => Module.Flat.isSMulRegular_of_isRegular (M := T) hc h'
  rw [show f = phi q U w from rfl, phi_value] at hr
  intro x y he
  apply (ConcreteCategory.bijective_of_isIso U.topIso.inv).injective
  apply hr
  change U.topIso.inv _ * U.topIso.inv _ = U.topIso.inv _ * U.topIso.inv _
  rw [← map_mul, ← map_mul, show (w - scalar q U a) * x = _ from he]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
