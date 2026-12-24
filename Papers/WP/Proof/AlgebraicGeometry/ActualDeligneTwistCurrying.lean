import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTwistEvaluation

/-! Compatibility of the full product-ideal line with the one-section pole inclusion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.BaseChange
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace Divisor

variable {X A B D : Scheme.{0}} {I M : X.Modules}
    {σ : A ⟶ X} {τ : B ⟶ X} {δ : D ⟶ X}
    [IsClosedImmersion σ] [IsClosedImmersion τ] [IsClosedImmersion δ]

variable (h : δ.ker ≤ τ.ker) (hp : δ.ker = σ.ker * τ.ker)

theorem product_map (U : X.Opens) (a : Γ(ideal σ, U)) (b : Γ(ideal τ, U)) :
    (mapIdeal h).app U (actualClosedIdealProductSections σ τ δ hp U a b) =
      (show Γ(X,U) from (inclusion σ).app U a) • b := by
  let t := actualClosedIdealProductSections σ τ δ hp U a b
  let r : Γ(X,U) := (inclusion σ).app U a
  apply inclusion_injective τ U
  have hm : (inclusion τ).app U ((mapIdeal h).app U t) = (inclusion δ).app U t :=
    congrArg (fun f : ideal δ ⟶ unit X => f.app U t) (mapIdeal_inclusion h)
  exact hm.trans ((actualClosedIdealProductSections_inclusion σ τ δ hp U a b).trans
    (((inclusion τ).val.app (op U)).hom.map_smul r b).symm)

variable (hc : ∀ x : X, ∃ (U : X.affineOpens) (r : Γ(X, U.val)),
    x ∈ U.val ∧ σ.ker.ideal U = Ideal.span {r} ∧ r ∈ nonZeroDivisorsRight Γ(X, U.val))

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1800000 in
-- The map compares coefficients on three nested opens of the internal Hom sheaf.
theorem introduce_product (M : X.Modules) :
    mapHom X (ideal τ) M (mapIdeal h) (𝟙 M) ≫
      (actualClosedIdealProductHomSheafIso σ τ δ hp M hc).hom =
        introduce (inclusion σ) (homSheaf X (ideal τ) M) := by
  apply schemeHom_ext_apply
  intro U a
  let t : HomSection X (ideal τ) M U := a
  let L : HomSection X (ideal σ) (homSheaf X (ideal τ) M) U :=
    ((actualClosedIdealProductHomSheafIso σ τ δ hp M hc).hom).app U
      ((mapHom X (ideal τ) M (mapIdeal h) (𝟙 M)).app U a)
  let H := homSheaf X (ideal τ) M
  let R : HomSection X (ideal σ) H U := (introduce (inclusion σ) H).app U a
  change L = R
  ext V b
  have hs : R.val.app V b = (show Γ(X,V.unop.left) from (inclusion σ).app V.unop.left b) •
      H.presheaf.map V.unop.hom.op a :=
    introduce_app (inclusion σ) U a V b
  rw [hs]
  change (show HomSection X (ideal τ) M V.unop.left from L.val.app V b) =
    (show HomSection X (ideal τ) M V.unop.left from _)
  ext W c
  let V₁ := V.unop.left
  let W₁ := W.unop.left
  let i : (Over U)ᵒᵖ := op (Over.mk (W.unop.hom ≫ V.unop.hom))
  let b' := (ideal σ).presheaf.map W.unop.hom.op b
  let μ := actualClosedIdealProductSections σ τ δ hp W₁
  let r : Γ(X,V₁) := (inclusion σ).app V₁ b
  change t.val.app i ((mapIdeal h).app W₁ (μ b' c)) =
    X.presheaf.map W.unop.hom.op r • t.val.app i c
  have he : (inclusion σ).app W₁ b' = X.presheaf.map W.unop.hom.op r :=
    PresheafOfModules.naturality_apply (inclusion σ).val W.unop.hom.op b
  unfold μ
  rw [product_map, he]
  exact (t.val.app i).hom.map_smul _ _

end Divisor

end WP.AlgebraicGeometry.MarkedCurves.Deligne
