import Papers.WP.Proof.AlgebraicGeometry.ActualUnitSectionGeneratorLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorLine

/-! Local invertibility of a map of line bundles checked on actual open sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.SectionConormal
open TensorProduct KaehlerDifferential Opposite
open scoped TensorProduct

namespace Adjunction

open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {X Y : Scheme.{0}} {M N : X.Modules}

theorem map_iso (f : M ⟶ N) (u : M ≅ unit X) (v : N ≅ unit X)
    (hf : Function.Surjective (f.app ⊤)) : IsIso f := by
  let t := u.inv ≫ f ≫ v.hom
  obtain ⟨m, hm⟩ := hf (v.inv.app ⊤ (1 : Γ(X, ⊤)))
  let b : Γ(X, ⊤) := u.hom.app ⊤ m
  have he : t.app ⊤ b = (1 : Γ(X, ⊤)) := by
    change v.hom.app ⊤ (f.app ⊤ (u.inv.app ⊤ (u.hom.app ⊤ m))) = _
    have hu : u.inv.app ⊤ (u.hom.app ⊤ m) = m :=
      congrArg (fun k : M ⟶ M => k.app ⊤ m) u.hom_inv_id
    rw [hu, hm]
    exact congrArg (fun k : unit X ⟶ unit X => k.app ⊤ (1 : Γ(X, ⊤))) v.inv_hom_id
  have hc : b * unitCoefficient t = 1 := by
    have hs := Scheme.Modules.Hom.app_smul t b (1 : Γ(X, ⊤))
    change t.app ⊤ (b * (1 : Γ(X, ⊤))) = (show Γ(X, ⊤) from b * unitCoefficient t) at hs
    rw [mul_one, he] at hs
    exact hs.symm
  have hi : IsIso (u.inv ≫ f ≫ v.hom) :=
    actualUnitEndomorphism_isIso_of_coefficient_unit t (IsUnit.of_mul_eq_one_right b hc)
  exact (isIso_comp_right_iff f v.hom).mp ((isIso_comp_left_iff u.inv _).mp hi)

theorem over_iso (f : M ⟶ N) (U : X.Opens)
    (u : M.restrict U.ι ≅ unit U.toScheme) (v : N.restrict U.ι ≅ unit U.toScheme)
    (hf : Function.Surjective (f.app U)) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map f) := by
  apply map_iso _ u v
  change Function.Surjective (f.app (U.ι ''ᵁ ⊤))
  rwa [U.ι_image_top]

def frame (σ : Y ⟶ X) {U : X.Opens} (e : M.restrict U.ι ≅ unit U.toScheme)
    (V : Y.Opens) (hV : V ≤ σ ⁻¹ᵁ U) :
    ((Scheme.Modules.pullback σ).obj M).restrict V.ι ≅ unit V.toScheme := by
  let k := IsOpenImmersion.lift U.ι (V.ι ≫ σ) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hV x.property)
  have hk : k ≫ U.ι = V.ι ≫ σ := IsOpenImmersion.lift_fac _ _ _
  exact (Scheme.Modules.restrictFunctorIsoPullback V.ι).app _ ≪≫
    (Scheme.Modules.pullbackComp V.ι σ).app M ≪≫
    (Scheme.Modules.pullbackCongr hk.symm).app M ≪≫
    ((Scheme.Modules.pullbackComp k U.ι).app M).symm ≪≫
    (Scheme.Modules.pullback k).mapIso
      (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm ≪≫ e) ≪≫ unitPullbackIso k

end Adjunction

end WP.AlgebraicGeometry.MarkedCurves.Deligne
