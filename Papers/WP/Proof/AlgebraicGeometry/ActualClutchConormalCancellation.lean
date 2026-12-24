import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDropUnchanged
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedConormalComposition

/-! Compare conormals whenever both sections pull back to the same open marking. -/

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

theorem conormal_cancel (σ : S ⟶ X) (τ : S ⟶ Y) (c : X ⟶ Y)
    [IsClosedImmersion σ] [IsClosedImmersion τ] (hc : σ ≫ c = 𝟙 S ≫ τ)
    (v : U ⟶ V) [IsClosedImmersion v] (a : V ⟶ X) (b : U ⟶ S)
    [IsOpenImmersion a] [IsOpenImmersion (a ≫ c)]
    (H : IsPullback v b a σ) (K : IsPullback v b (a ≫ c) τ) :
    IsIso ((P b).map (conormalMap τ σ c (𝟙 _) hc)) := by
  let l := conormalMap σ v a b H.w
  let r := conormalMap τ v (a ≫ c) (b ≫ 𝟙 _) (compositeSquare τ σ v c (𝟙 _) hc a b H.w)
  let _ : IsIso l := openConormalMap_isIso _ _ _ _ _ H
  let _ : IsIso r := openConormalMap_isIso _ _ _ _ _
    (show IsPullback v (b ≫ 𝟙 _) (a ≫ c) τ by rw [Category.comp_id]; exact K)
  let _ : IsIso ((P b).map (conormalMap τ σ c (𝟙 _) hc) ≫ l) := by
    unfold l
    rw [ComplexEtale.conormal_comp]
    exact inferInstanceAs (IsIso ((Scheme.Modules.pullbackComp b (𝟙 _)).hom.app (conormal τ) ≫ r))
  exact IsIso.of_isIso_comp_right _ l

theorem pulled_iso_of_factor {L N : S.Modules} (m : L ⟶ N)
    (b : U ⟶ S) (hb : IsIso ((P b).map m)) (x : T ⟶ S)
    (y : T ⟶ U) (hy : y ≫ b = x) : IsIso ((P x).map m) := by
  subst x
  let α := Scheme.Modules.pullbackComp y b
  have he := α.hom.naturality m
  let _ : IsIso (α.hom.app L ≫ (P (y ≫ b)).map m) := by
    rw [← he]
    exact inferInstanceAs (IsIso ((P y).map ((P b).map m) ≫ α.hom.app N))
  exact IsIso.of_isIso_comp_left (α.hom.app L) _

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
