import Papers.WP.Proof.AlgebraicGeometry.ActualClutchConormalCancellation

/-! Preservation of the conormal at any test landing in the unchanged open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable StableMarkedFamilyOver

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {S T X Y U V : Scheme.{0}} {g n : ℕ}


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange

local notation "P" => Scheme.Modules.pullback

theorem conormal_over_open (σ : S ⟶ X) (τ : S ⟶ Y) (c : X ⟶ Y)
    [IsClosedImmersion σ] [IsClosedImmersion τ] (hc : σ ≫ c = τ)
    (B : Y.Opens) [IsIso (c ∣_ B)] (x : T ⟶ S) (hx : ∀ t : T, τ (x t) ∈ B) :
    IsIso ((P x).map (conormalMap τ σ c (𝟙 _) (hc.trans (Category.id_comp _).symm))) := by
  subst τ
  let V := c ⁻¹ᵁ B
  let W := σ ⁻¹ᵁ V
  let v := σ ∣_ V
  let _ : IsOpenImmersion (V.ι ≫ c) := by
    change IsOpenImmersion ((c ⁻¹ᵁ B).ι ≫ c)
    rw [← morphismRestrict_ι]
    infer_instance
  have L : IsPullback v (𝟙 W.toScheme) (c ∣_ B) ((σ ≫ c) ∣_ B) :=
    IsPullback.of_vert_isIso ⟨(morphismRestrict_comp σ c B).symm.trans
      (Category.id_comp _).symm⟩
  have K : IsPullback v W.ι (V.ι ≫ c) (σ ≫ c) := by
    have K := L.paste_vert (isPullback_morphismRestrict (σ ≫ c) B)
    rw [Category.id_comp, morphismRestrict_ι c] at K
    exact K
  have H := conormal_cancel σ (σ ≫ c) c (Category.id_comp _).symm v V.ι W.ι
    (isPullback_morphismRestrict σ V) K
  have e : Set.range x ⊆ Set.range W.ι := by
    rintro _ ⟨t,rfl⟩
    exact ⟨⟨x t,hx t⟩,rfl⟩
  exact pulled_iso_of_factor _ W.ι H x (IsOpenImmersion.lift W.ι x e)
    (IsOpenImmersion.lift_fac _ _ _)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
