import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCartierIdealBaseChange
import Papers.WP.Proof.Geometry.ActualGlobalConormalBaseChangeIso

/-! Cartesian Cartier-ideal comparison for original closed immersions
with regular equations on an actual affine cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 950000 in
-- Both routes use the literal closed-subscheme and scheme-module pullbacks.
/-- An actual affine restriction proves isomorphy of the pulled ideal
comparison if its closed ideals have the required principal equations. -/
theorem cartierBeta_isIso_on_affine_patch
    {B X D Y X₀ Y₀ : Scheme.{0}} [IsAffine X₀] [IsAffine Y₀]
    (σ : B ⟶ X) (τ : D ⟶ Y) (f : Y ⟶ X) (g : D ⟶ B)
    [IsClosedImmersion σ] [IsClosedImmersion τ] (h : τ ≫ f = g ≫ σ)
    (hComap : τ.ker = σ.ker.comap f)
    (u : X₀ ⟶ X) (v : Y₀ ⟶ Y) [IsOpenImmersion u] [IsOpenImmersion v]
    (q : Y₀ ⟶ X₀) (hq : q ≫ u = v ≫ f)
    (r : Γ(X₀, ⊤)) (s : Γ(Y₀, ⊤))
    (hr : (σ.ker.comap u).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {r}) (hrReg : IsRegular r)
    (hs : (τ.ker.comap v).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {s}) (hsReg : IsRegular s) :
    IsIso ((Scheme.Modules.pullback v).map (beta σ τ f g h)) := by
  let σ₀ := pullback.fst u σ
  let τ₀ := pullback.fst v τ
  let gσ := pullback.snd u σ
  let gτ := pullback.snd v τ
  have hσ := pullback.condition (f := u) (g := σ)
  have hτ := pullback.condition (f := v) (g := τ)
  let d : pullback v τ ⟶ pullback u σ :=
    pullback.lift (τ₀ ≫ q) (gτ ≫ g) (by
      rw [Category.assoc, hq, ← Category.assoc τ₀ v, hτ, Category.assoc, h, Category.assoc])
  have hd₀ : τ₀ ≫ q = d ≫ σ₀ := (pullback.lift_fst _ _ _).symm
  have hd₁ : d ≫ gσ = gτ ≫ g := pullback.lift_snd _ _ _
  have hσKer : σ₀.ker = σ.ker.comap u :=
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion σ u
  have hτKer : τ₀.ker = τ.ker.comap v :=
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion τ v
  have hk : τ₀.ker = σ₀.ker.comap q := by
    rw [hτKer,hσKer,hComap, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, hq]
  have hσC : IsPullback σ₀ gσ u σ := IsPullback.of_hasPullback _ _
  have hτC : IsPullback τ₀ gτ v τ := IsPullback.of_hasPullback _ _
  have hi : IsIso (beta σ σ₀ u gσ hσ) := openBeta_isIso σ σ₀ u gσ hσ hσC
  have hj : IsIso (beta τ τ₀ v gτ hτ) := openBeta_isIso τ τ₀ v gτ hτ hτC
  have hAff : IsIso (beta σ₀ τ₀ q d hd₀) :=
    actualAffineCartierBeta_isIso σ₀ τ₀ q d hd₀ hk r s (hσKer ▸ hr) hrReg (hτKer ▸ hs) hsReg
  have hComp0 : IsIso (beta σ τ₀ (q ≫ u) (d ≫ gσ)
      (compositeSquare σ σ₀ τ₀ u gσ hσ q d hd₀)) := by
    rw [← beta_comp σ σ₀ τ₀ u gσ hσ q d hd₀]
    infer_instance
  have hComp1 : IsIso (beta σ τ₀ (v ≫ f) (gτ ≫ g)
      (compositeSquare σ τ τ₀ f g h v gτ hτ)) :=
    (beta_isIso_congr σ τ₀ hq hd₁ _ _).mp hComp0
  rw [← beta_comp σ τ τ₀ f g h v gτ hτ] at hComp1
  have hMid := IsIso.of_isIso_comp_left
    ((Scheme.Modules.pullbackComp v f).inv.app (ideal σ))
    ((Scheme.Modules.pullback v).map (beta σ τ f g h) ≫ beta τ τ₀ v gτ hτ)
  exact IsIso.of_isIso_comp_right _ (beta τ τ₀ v gτ hτ)

set_option maxHeartbeats 1050000 in
-- The proof follows the genuine affine open cover on the target curve.
/-- Any two actual Cartier closed immersions with a commuting square
and comap equality have invertible ideal comparison when the stated
regular-principal affine patches cover the target. -/
theorem cartierBeta_isIso_of_affine_cover
    {B X D Y : Scheme.{0}} (σ : B ⟶ X) (τ : D ⟶ Y) (f : Y ⟶ X) (g : D ⟶ B)
    [IsClosedImmersion σ] [IsClosedImmersion τ] (h : τ ≫ f = g ≫ σ)
    (hComap : τ.ker = σ.ker.comap f)
    (hLocal : ∀ y : Y, ∃ (U : X.affineOpens) (V : Y.affineOpens),
      y ∈ V.val ∧ V.val ≤ f ⁻¹ᵁ U.val ∧
      ∃ (r : Γ(U.val.toScheme, ⊤)) (s : Γ(V.val.toScheme, ⊤)),
        (σ.ker.comap U.val.ι).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {r} ∧ IsRegular r ∧
        (τ.ker.comap V.val.ι).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {s} ∧ IsRegular s) :
    IsIso (beta σ τ f g h) := by
  classical
  choose U V hy hContain r s hr hrReg hs hsReg using hLocal
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers Y (fun y => (V y).val.toScheme)
    (fun y => (V y).val.ι) (fun y => ⟨y,⟨y,hy y⟩,rfl⟩) (fun _ => inferInstance)
  apply isIso_of_openCover_pullbacks 𝒰
  intro y
  let u := (U y).val.ι
  let v := (V y).val.ι
  have hRange : Set.range (v ≫ f) ⊆ Set.range u := by
    rintro _ ⟨z,rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hContain y z.property
  let q := IsOpenImmersion.lift u (v ≫ f) hRange
  have hq : q ≫ u = v ≫ f := IsOpenImmersion.lift_fac _ _ _
  exact cartierBeta_isIso_on_affine_patch σ τ f g h hComap u v q hq
    (r y) (s y) (hr y) (hrReg y) (hs y) (hsReg y)

end WP.AlgebraicGeometry.MarkedCurves
