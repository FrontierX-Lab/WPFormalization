import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedConormalComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedDivisorTwistSection

/-! Intrinsic comparison on a section that factors through its target. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable

local notation:max "pt " R:max => Spec (CommRingCat.of R)


variable {S T X Y U V : Scheme.{0}} {g n : ℕ}

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange

local notation "P" => Scheme.Modules.pullback

theorem conormal_constant (σ : S ⟶ X) (τ : T ⟶ Y)
    (f : Y ⟶ X) (a : T ⟶ S) (h : τ ≫ f = a ≫ σ)
    (b : Y ⟶ S) (hf : f = b ≫ σ) : conormalMap σ τ f a h = 0 := by
  subst f
  have he : (P (b ≫ σ)).map (inclusion σ) = 0 := by
    let α := Scheme.Modules.pullbackComp b σ
    apply (cancel_epi (α.hom.app (ideal σ))).mp
    rw [comp_zero]
    rw [← α.hom.naturality]
    change (P b).map ((P σ).map (inclusion σ)) ≫ _ = _
    rw [actualClosedIdeal_pullbackInclusion_on_scheme_zero, Functor.map_zero, zero_comp]
  have hz : Comparison.beta σ τ (b ≫ σ) a h = 0 := by
    apply (cancel_mono (inclusion τ)).mp
    rw [beta_inclusion, he, zero_comp, zero_comp]
  rw [conormalMap, hz, Functor.map_zero, comp_zero, comp_zero, comp_zero]

theorem conormal_constant_bottom (σ : S ⟶ X) (τ : S ⟶ Y) (v : U ⟶ V)
    (c : Y ⟶ X) (j : V ⟶ Y) (x : U ⟶ S)
    (hc : τ ≫ c = 𝟙 _ ≫ σ) (hj : v ≫ j = x ≫ τ)
    (h : IsIso (conormalMap τ v j x hj)) (b : V ⟶ S) (hb : j ≫ c = b ≫ σ) :
    (P x).map (conormalMap σ τ c (𝟙 _) hc) = 0 := by
  apply (cancel_mono (conormalMap τ v j x hj)).mp
  rw [ComplexEtale.conormal_comp, conormal_constant _ _ _ _ _ b hb, comp_zero, zero_comp]

theorem conormal_composite_iso (σ : S ⟶ X) (τ : T ⟶ Y) (v : T ⟶ V)
    (r : Y ⟶ X) (x : T ⟶ S) (hr : τ ≫ r = x ≫ σ)
    (l : V ⟶ Y) (hl : v ≫ l = 𝟙 _ ≫ τ)
    (j : V ⟶ X) (hj : v ≫ j = x ≫ σ) (he : l ≫ r = j)
    (hm : IsIso (conormalMap σ τ r x hr))
    (hn : IsIso ((P (𝟙 T)).map (conormalMap τ v l (𝟙 _) hl))) :
    IsIso (conormalMap σ v j x hj) := by
  subst j
  have hn' : IsIso (conormalMap τ v l (𝟙 _) hl) := by
    let α := Scheme.Modules.pullbackId T
    let n := conormalMap τ v l (𝟙 _) hl
    let _ : IsIso (α.hom.app _ ≫ n) := by
      change IsIso (α.hom.app _ ≫ (𝟭 T.Modules).map n)
      rw [← α.hom.naturality]
      infer_instance
    exact IsIso.of_isIso_comp_left (α.hom.app _) n
  have h : IsIso ((P (𝟙 T)).map (conormalMap σ τ r x hr) ≫ conormalMap τ v l (𝟙 _) hl) :=
    inferInstance
  rw [ComplexEtale.conormal_comp] at h
  have e := IsIso.of_isIso_comp_left ((Scheme.Modules.pullbackComp (𝟙 T) x).hom.app
    (conormal σ)) (conormalMap σ v (l ≫ r) (𝟙 T ≫ x)
      (compositeSquare σ τ v r x hr l (𝟙 T) hl))
  have aux (y : T ⟶ S) (hy : y = x) (h' : v ≫ l ≫ r = y ≫ σ)
      (h'' : IsIso (conormalMap σ v (l ≫ r) y h')) :
      IsIso (conormalMap σ v (l ≫ r) x hj) := by
    subst y
    exact h''
  exact aux _ (Category.id_comp _) _ e

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
