import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedConormalComposition

/-! Composition specialized to a change of the curve with unchanged base.
This identifies the action of actual marked isomorphisms on conormals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {B C S T U : Scheme.{0}}
  (σ : B ⟶ C) (τ : S ⟶ T) (η : S ⟶ U)
  (f : T ⟶ C) (g : S ⟶ B) (h : τ ≫ f = g ≫ σ)
  (v : U ⟶ T) (e : η ≫ v = 𝟙 S ≫ τ)

local notation "P" => Scheme.Modules.pullback
local notation "K" => Scheme.Modules.pullbackComp
local notation "D" => Scheme.Modules.pullbackId

private theorem unit_path (M : B.Modules) :
    (K (𝟙 S) g).hom.app M = (D S).hom.app ((P g).obj M) := by
  have he := congr_arg Iso.hom (SheafOfModules.pullback_comp_id.{0} g.toRingCatSheafHom)
  have h' := congrArg (fun a => a.app M) he
  exact h'

theorem conormal_post :
    conormalMap σ τ f g h ≫ (D S).inv.app (conormal τ) ≫
      conormalMap τ η v (𝟙 S) e =
    conormalMap σ η (v ≫ f) g (by rw [← Category.assoc, e, Category.id_comp, h]) := by
  have hp := (D S).inv.naturality (conormalMap σ τ f g h)
  change conormalMap σ τ f g h ≫ (D S).inv.app (conormal τ) =
    (D S).inv.app ((P g).obj (conormal σ)) ≫ (P (𝟙 S)).map (conormalMap σ τ f g h) at hp
  rw [← Category.assoc, hp, Category.assoc, conormal_comp, unit_path,
    Iso.inv_hom_id_app_assoc]
  rfl

variable {gg n : ℕ} {F G L : StableMarkedCurveFamily S gg n}

theorem cotangent_comp (a : F ⟶ G) (b : G ⟶ L) (k : Fin n) :
    stableMarkedCotangent_iso a k ≪≫ stableMarkedCotangent_iso b k =
      stableMarkedCotangent_iso (a ≫ b) k := by
  apply Iso.ext
  simp only [stableMarkedCotangent_iso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, asIso_hom,
    Category.assoc (obj := S.Modules)]
  unfold markedCotangent
  rw [conormal_post]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
