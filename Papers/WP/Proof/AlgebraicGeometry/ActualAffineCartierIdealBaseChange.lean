import Papers.WP.Proof.AlgebraicGeometry.ActualAffinePrincipalIdealComap
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealFrameBaseChange

/-! The original Cartier-ideal comparison on actual affine schemes with
regular principal local equations and the literal comap equality. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem restrictIdentityUnit (X : Scheme.{0}) :
    Scheme.Modules.restrictFunctorId.hom.app (unit X) =
      (Scheme.Modules.restrictUnitIso (𝟙 X)).hom := by
  apply WP.Geometry.ModuleHomSheaf.Pullback.schemeHom_ext_apply
  intro U x
  have hl := ConcreteCategory.congr_hom
    (Scheme.Modules.restrictFunctorId_hom_app_app (M := unit X) (U := U)) x
  let z : Γ(X, (𝟙 X) ''ᵁ U) := x
  have hr := WP.Geometry.NativeExtWhole.restrictUnit_hom_app (𝟙 X) U z
  have hm := ConcreteCategory.congr_hom
    (congrArg Iso.hom (Scheme.Hom.id_appIso U)) z
  exact hl.trans (hm.symm.trans hr.symm)

set_option maxHeartbeats 850000 in
-- Keep the same whole ideal and whole unit module through restriction along the identity.
/-- The actual affine Cartier equation specifies the coefficient of the
original ideal inclusion in its principal trivialization. -/
theorem actualAffinePrincipalIdeal_frame {B X : Scheme.{0}} [IsAffine X]
    (σ : B ⟶ X) [IsClosedImmersion σ] (r : Γ(X, ⊤))
    (hIdeal : σ.ker.ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {r})
    (hReg : IsRegular r) :
    ∃ a : unit X ≅ ideal σ, unitCoefficient (a.hom ≫ inclusion σ) = r := by
  have hj : (σ.ker.comap (𝟙 X)).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {r} := by
    rwa [Scheme.IdealSheafData.comap_id]
  let b := principalChartKernelIso σ (𝟙 X) r hj hReg
  let e : chartIdeal σ (𝟙 X) ≅ ideal σ := Scheme.Modules.restrictFunctorId.app _
  have hi : e.hom ≫ inclusion σ = chartInclusion σ (𝟙 X) := by
    have hn := Scheme.Modules.restrictFunctorId.hom.naturality (inclusion σ)
    change (Scheme.Modules.restrictFunctor (𝟙 X)).map (inclusion σ) ≫
      Scheme.Modules.restrictFunctorId.hom.app (unit X) = e.hom ≫ inclusion σ at hn
    rw [← hn, restrictIdentityUnit]
    rfl
  refine ⟨b ≪≫ e, ?_⟩
  rw [Iso.trans_hom, Category.assoc, hi, unitCoefficient]
  change (chartInclusion σ (𝟙 X)).app ⊤
    ((principalChartKernelMap σ (𝟙 X) r hj).val.app (Opposite.op ⊤) (1 : Γ(X, ⊤))) = r
  rw [principalChartKernelMap_inclusion, one_mul]
  change X.presheaf.map (𝟙 (Opposite.op (⊤ : X.Opens))) r = r
  exact ConcreteCategory.congr_hom (X.presheaf.map_id _) r

/-- On an actual affine chart, closed Cartier ideals with the literal
comap equality have an invertible canonical kernel comparison. -/
theorem actualAffineCartierBeta_isIso {B X D Y : Scheme.{0}} [IsAffine X] [IsAffine Y]
    (σ : B ⟶ X) (τ : D ⟶ Y) (f : Y ⟶ X) (g : D ⟶ B)
    [IsClosedImmersion σ] [IsClosedImmersion τ] (h : τ ≫ f = g ≫ σ)
    (hComap : τ.ker = σ.ker.comap f)
    (r : Γ(X, ⊤)) (s : Γ(Y, ⊤))
    (hr : σ.ker.ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {r}) (hrReg : IsRegular r)
    (hs : τ.ker.ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {s}) (hsReg : IsRegular s) :
    IsIso (beta σ τ f g h) := by
  obtain ⟨a,ha⟩ := actualAffinePrincipalIdeal_frame σ r hr hrReg
  obtain ⟨b,hb⟩ := actualAffinePrincipalIdeal_frame τ s hs hsReg
  apply cartierBeta_isIso_of_unit_frames σ τ f g h a b
  · rw [ha,hb, ← affinePrincipalIdeal_comap_top f σ.ker r hr, ← hComap, hs]
  · rwa [hb]

end WP.AlgebraicGeometry.MarkedCurves
