import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedCanonicalSmoothAffineRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTensorPullbackComposition

/-! Normalize the affine nodal comparison in the same smooth
canonical frame used to read the actual normalized line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A B R S : Type} [Field K] [CommRing A] [CommRing B] [CommRing R] [CommRing S]
  [Algebra K A] [Algebra K B] [Algebra K R] [Algebra K S]
  [Algebra A R] [Algebra B R] [Algebra A S] [Algebra B S] [Algebra R S]
  [IsScalarTower K A R] [IsScalarTower K B R] [IsScalarTower K A S] [IsScalarTower K B S]
  [IsScalarTower K R S] [IsScalarTower A R S] [IsScalarTower B R S]
  [Algebra.Etale A S] [Algebra.Etale B R] [Algebra.Etale B S] [Algebra.Etale R S]

set_option maxRecDepth 2400 in
set_option maxHeartbeats 2200000 in
-- Compare against the same smooth differential line before returning to the normalized frame.
omit [IsScalarTower K A R] in
/-- Returning from differentials to the chosen normalized affine line
commutes with restriction of the nodal comparison. On the smooth
refinement the entire normalized-frame map is the canonical original
comparison multiplied by the conductor coefficient. -/
theorem actualNormalizedCanonicalAffineComparison_smoothRestriction_normalizedFrame
    (L : ActualRelativeAffineCanonicalLine K A) (M : ActualRelativeAffineCanonicalLine K B)
    (hR : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap K R))))
    (hS : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap K S))))
    (frame : S ≃ₗ[S] Ω[S⁄K]) (c : R) (E : R ⊗[A] L.coefficientModule ≃ₗ[R] Ω[R⁄K])
    (hD : ∀ x : A,
      E ((1 : R) ⊗ₜ[A] L.fundamental (D K A x)) = c • D K R (algebraMap A R x)) :
    let N₀ := ActualRelativeAffineCanonicalLine.smooth hR
    let e := (M.extensionCompare (T := R) N₀).val ≪≫ₗ TensorProduct.lid R Ω[R⁄K]
    let α := (AlgebraTensorModule.cancelBaseChange A R S S L.coefficientModule).symm ≪≫ₗ
      AlgebraTensorModule.congr (LinearEquiv.refl S S) (E ≪≫ₗ e.symm) ≪≫ₗ
      AlgebraTensorModule.cancelBaseChange B R S S M.coefficientModule
    α.toLinearMap = algebraMap R S c • (L.extensionCompare (T := S) M).val.toLinearMap := by
  let N₀ := ActualRelativeAffineCanonicalLine.smooth hR
  let N := ActualRelativeAffineCanonicalLine.smooth hS
  let e := (M.extensionCompare (T := R) N₀).val ≪≫ₗ TensorProduct.lid R Ω[R⁄K]
  let qA := AlgebraTensorModule.cancelBaseChange A R S S L.coefficientModule
  let qB := AlgebraTensorModule.cancelBaseChange B R S S M.coefficientModule
  let κ := tensorKaehlerEquivOfFormallyEtale K R S
  let E' := AlgebraTensorModule.congr (LinearEquiv.refl S S) E
  let e' := AlgebraTensorModule.congr (LinearEquiv.refl S S) e
  let d := AlgebraTensorModule.congr (LinearEquiv.refl S S) (E ≪≫ₗ e.symm)
  let βA := (L.extensionCompare (T := S) N).val ≪≫ₗ TensorProduct.lid S Ω[S⁄K]
  let βB := (M.extensionCompare (T := S) N).val ≪≫ₗ TensorProduct.lid S Ω[S⁄K]
  let β := (L.extensionCompare (T := S) M).val
  have hF := actualNormalizedCanonicalAffineComparison_smoothRestriction K A R S L hS
    frame c E hD
  have he (x : B) :
      e ((1 : R) ⊗ₜ[B] M.fundamental (D K B x)) = (1 : R) • D K R (algebraMap B R x) := by
    let dx := D K R (algebraMap B R x)
    have hμ : M.extensionFundamental (T := R) dx = (1 : R) ⊗ₜ[B] M.fundamental (D K B x) := by
      change (AlgebraTensorModule.lTensor R R M.fundamental)
        ((tensorKaehlerEquivOfFormallyEtale K B R).symm dx) = _
      rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, AlgebraTensorModule.lTensor_tmul]
    have hh := DFunLike.congr_fun (M.extensionCompare (T := R) N₀).property dx
    change (M.extensionCompare (T := R) N₀).val (M.extensionFundamental (T := R) dx) =
      N₀.extensionFundamental (T := R) dx at hh
    change e ((1 : R) ⊗ₜ[B] M.fundamental (D K B x)) = (1 : R) • dx
    rw [← hμ, one_smul]
    change (TensorProduct.lid R N₀.coefficientModule)
      ((M.extensionCompare (T := R) N₀).val (M.extensionFundamental (T := R) dx)) = _
    rw [hh]
    exact DFunLike.congr_fun (N₀.extensionFundamental_sameRing) dx
  have hG := actualNormalizedCanonicalAffineComparison_smoothRestriction K B R S M hS
    frame 1 e he
  have hG' (p : S ⊗[R] (R ⊗[B] M.coefficientModule)) : βB (qB p) = κ (e' p) := by
    have h := DFunLike.congr_fun hG (qB p)
    change κ (e' (qB.symm (qB p))) = (algebraMap R S 1 : S) • βB (qB p) at h
    rw [qB.symm_apply_apply, map_one, one_smul] at h
    exact h.symm
  have hβ (x : S ⊗[A] L.coefficientModule) : βB (β x) = βA x := by
    have hb := L.extensionCompare_trans (T := S) M N frame
    exact congrArg (TensorProduct.lid S Ω[S⁄K]) (DFunLike.congr_fun hb x)
  have hd (p : S ⊗[R] (R ⊗[A] L.coefficientModule)) : e' (d p) = E' p := by
    induction p using TensorProduct.inductionOn with
    | tmul x y => simp [d, e', E', AlgebraTensorModule.congr_tmul]
    | add p q hp hq => simp only [map_add, hp, hq]
  change (qA.symm ≪≫ₗ d ≪≫ₗ qB).toLinearMap = algebraMap R S c • β.toLinearMap
  apply LinearMap.ext
  intro x
  apply βB.injective
  change βB (qB (d (qA.symm x))) = βB (algebraMap R S c • β x)
  rw [hG', hd, map_smul, hβ]
  exact DFunLike.congr_fun hF x


set_option maxHeartbeats 1750000 in
-- Use the genuine associated-module pullback and the exact iterated-to-single coefficient equivalences.
omit [Field K] [Algebra K A] [Algebra K B] [Algebra K R] [Algebra K S]
  [IsScalarTower K A R] [IsScalarTower K B R] [IsScalarTower K A S] [IsScalarTower K B S]
  [IsScalarTower K R S] [Algebra.Etale A S] [Algebra.Etale B R] [Algebra.Etale B S]
  [Algebra.Etale R S] in
/-- Actual affine inverse image of the original associated-module
map is the associated map of its literal coefficient base change,
in the one-step source and target affine frames. -/
theorem actualAffineTensorPullback_frame_hom {P : ModuleCat A} {Q : ModuleCat B}
    (m : (R ⊗[A] P) ≃ₗ[R] (R ⊗[B] Q))
    (n : (S ⊗[A] P) →ₗ[S] (S ⊗[B] Q))
    (h : ((AlgebraTensorModule.cancelBaseChange A R S S P).symm ≪≫ₗ
      AlgebraTensorModule.congr (LinearEquiv.refl S S) m ≪≫ₗ
      AlgebraTensorModule.cancelBaseChange B R S S Q).toLinearMap = n) :
    let k := CommRingCat.ofHom (algebraMap R S)
    let F := Scheme.Modules.pullback (Spec.map k)
    let G := tilde.functor (CommRingCat.of S)
    let H := tilde.functor (CommRingCat.of R)
    let P₀ := ModuleCat.of R (R ⊗[A] P)
    let Q₀ := ModuleCat.of R (R ⊗[B] Q)
    let p := affineTensorPullback k rfl P₀ ≪≫
      G.mapIso (AlgebraTensorModule.cancelBaseChange A R S S P).toModuleIso
    let q := affineTensorPullback k rfl Q₀ ≪≫
      G.mapIso (AlgebraTensorModule.cancelBaseChange B R S S Q).toModuleIso
    F.map (H.map m.toModuleIso.hom) ≫ q.hom =
      p.hom ≫ G.map (ModuleCat.ofHom n) := by
  intro k F G H P₀ Q₀ p q
  let c := (AlgebraTensorModule.cancelBaseChange A R S S P).toModuleIso
  let d := (AlgebraTensorModule.cancelBaseChange B R S S Q).toModuleIso
  let m' := (AlgebraTensorModule.congr (LinearEquiv.refl S S) m).toModuleIso
  have hp :
      F.map (H.map m.toModuleIso.hom) ≫ (affineTensorPullback k rfl Q₀).hom =
      (affineTensorPullback k rfl P₀).hom ≫ G.map m'.hom :=
    affineTensorPullback_naturality k rfl m.toModuleIso.hom
  have hc : m'.hom ≫ d.hom = c.hom ≫ ModuleCat.ofHom n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx := DFunLike.congr_fun h (c.hom x)
    change d.hom (m'.hom (c.inv (c.hom x))) = n (c.hom x) at hx
    change d.hom (m'.hom x) = n (c.hom x)
    have hi : c.inv (c.hom x) = x := ConcreteCategory.congr_hom c.hom_inv_id x
    simpa only [hi] using hx
  change F.map (H.map m.toModuleIso.hom) ≫ ((affineTensorPullback k rfl Q₀).hom ≫ G.map d.hom) =
    ((affineTensorPullback k rfl P₀).hom ≫ G.map c.hom) ≫ G.map (ModuleCat.ofHom n)
  rw [← Category.assoc, hp, Category.assoc, ← G.map_comp, hc, G.map_comp, Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves
