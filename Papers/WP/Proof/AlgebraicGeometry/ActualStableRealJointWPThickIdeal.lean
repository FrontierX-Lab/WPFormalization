import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickChart

/-! Center an affine parameter in the genuine ideal of the marked section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}


namespace Fibre

open Tail SepTree.Cutting Metric

variable {P : Pieces Y d} {j : Index Y} {x : Model d}
    (hx : x ∈ (P j).coordinates.domain)

namespace MarkDisk

local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "mark" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "coords" => FramedChart.coordinates (P j)
local notation "base" => StableMarkedFamilyOver.family (P.family j)


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections

variable {X B M : Scheme.{0}} (σ : B ⟶ X) (π : X ⟶ B) (hσ : σ ≫ π = 𝟙 _)
    (u : M ⟶ X) [IsOpenImmersion u] (w : Γ(M, ⊤))

local notation "ε" => actualMarkedOpenEvaluation

theorem free_test {U : X.Opens} (s : Γ(X, U)) (h : σ.app U s = 0) :
    ∃ v : Γ(ideal σ, U), (show Γ(X, U) from (inclusion σ).app U v) = s := by
  let l : LinearMap.ker ((sections U).map (evaluation σ)).hom := ⟨s,h⟩
  exact ⟨(idealSectionsIso σ U).inv l,
    ConcreteCategory.congr_hom (idealSectionsIso_inv_inclusion σ U) l⟩

theorem test_read (a : Point M) (h : ⊤ ≤ (a ≫ u) ⁻¹ᵁ u ''ᵁ ⊤) :
    ε (a ≫ u) (u ''ᵁ ⊤) h ((u.appIso ⊤).inv w) = complexPointEval a w := by
  have hk : ⊤ ≤ u ⁻¹ᵁ u ''ᵁ ⊤ := (u.preimage_image_eq ⊤).ge
  have he : (u.appIso ⊤).inv ≫ (a ≫ u).appLE _ ⊤ h = a.appTop := by
    rw [← Scheme.Hom.appLE_comp_appLE a u (u ''ᵁ ⊤) ⊤ ⊤ hk le_rfl,← Category.assoc,
      Scheme.Hom.appIso_inv_appLE]
    rw [show (CategoryTheory.homOfLE (show (⊤ : M.Opens) ≤ ⊤ from le_rfl)).op = 𝟙 _
      from Subsingleton.elim _ _,CategoryTheory.Functor.map_id,Category.id_comp]
    rfl
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (ConcreteCategory.congr_hom he w)

include hσ in
theorem centered_test :
    ∃ (U : X.Opens) (v : Γ(ideal σ, U)),
      ∀ (a b : Point M), (a ≫ u) ≫ π ≫ σ = b ≫ u →
        ∃ h : ⊤ ≤ (a ≫ u) ⁻¹ᵁ U, ε (a ≫ u) U h ((inclusion σ).app U v) =
          complexPointEval a w - complexPointEval b w := by
  let V := u ''ᵁ ⊤
  let U := V ⊓ (π ≫ σ) ⁻¹ᵁ V
  let t := (u.appIso ⊤).inv w
  have h₁ : U ≤ 𝟙 X ⁻¹ᵁ V := inf_le_left
  have h₂ : U ≤ (π ≫ σ) ⁻¹ᵁ V := inf_le_right
  let s := Scheme.Hom.appLE (𝟙 X) V U h₁ t - (π ≫ σ).appLE V U h₂ t
  have he : Scheme.Hom.appLE (𝟙 X) V U h₁ ≫ σ.app U = (π ≫ σ).appLE V U h₂ ≫ σ.app U := by
    rw [← Scheme.Hom.appLE_eq_app σ, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    congr 1
    rw [Category.comp_id,← Category.assoc,hσ,Category.id_comp]
  obtain ⟨v,hv⟩ := free_test σ s (by
    rw [show s = _ - _ from rfl, map_sub]
    exact sub_eq_zero.mpr (ConcreteCategory.congr_hom he t))
  refine ⟨U,v,?_⟩
  intro a b ha
  have ht (c : Point M) : ⊤ ≤ (c ≫ u) ⁻¹ᵁ V := by
    rw [Scheme.Hom.comp_preimage,show V = u ''ᵁ ⊤ from rfl,u.preimage_image_eq]
    exact le_rfl
  have h : ⊤ ≤ (a ≫ u) ⁻¹ᵁ U := by
    rw [show U = _ ⊓ _ from rfl, Scheme.Hom.preimage_inf,← Scheme.Hom.comp_preimage,ha]
    exact le_inf (ht a) (ht b)
  have hq : Scheme.Hom.appLE (𝟙 X) V U h₁ ≫ (a ≫ u).appLE U ⊤ h =
      (a ≫ u).appLE V ⊤ (ht a) := by
    rw [Scheme.Hom.appLE_comp_appLE]
    congr 1
  have hr : (π ≫ σ).appLE V U h₂ ≫ (a ≫ u).appLE U ⊤ h =
      (b ≫ u).appLE V ⊤ (ht b) := by
    rw [Scheme.Hom.appLE_comp_appLE]
    congr 1
  refine ⟨h,?_⟩
  rw [← test_read u w a (ht a),← test_read u w b (ht b)]
  change ε (a ≫ u) U h (show Γ(X, U) from (inclusion σ).app U v) = _
  rw [hv,show s = _ - _ from rfl,map_sub]
  exact congrArg₂ (· - ·) (congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
    (ConcreteCategory.congr_hom hq t)) (congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
    (ConcreteCategory.congr_hom hr t))

end MarkDisk

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
