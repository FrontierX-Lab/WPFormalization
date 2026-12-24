import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphTransport

/-! The conormal comparison sends each graph equation to its original derivative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "P" => Scheme.Modules.pullback
local notation "δ" => actualValuationAtlasDerivative
open Adjunction Sections WP.Geometry.SectionConormal.Comparison
open Opposite KaehlerDifferential

variable {R : Type} [CommRing R] {X Y : Scheme.{0}}
variable {S : Type} [CommRing S]
    {p : Y ⟶ pt R} {q : X ⟶ pt S}
    (s : pt R ⟶ Y) (r : Y ⟶ X) (l : X ⟶ Y) (x : pt S ⟶ pt R) (t : pt S ⟶ X)
    {U V : X.Opens} {W : Y.Opens} {T : (pt R).Opens}

open WP.Geometry.ModuleHomSheaf.Pullback

local notation "L" => actualCanonicalModuleAtlasLine

variable [X.IsSeparated] [Y.IsSeparated]
    (F : ∀ z : X, ActualRelativeCanonicalModuleFrame q z)
    (G : ∀ z : Y, ActualRelativeCanonicalModuleFrame p z)
    (u : conormal s ≅ (P s).obj (L G)) (hu : Along G s u.hom)
    (v : conormal t ≅ (P t).obj (L F)) (hv : Along F t v.hom)
    (a : (P r).obj (L F) ≅ L G) (ha : Preserves F G r a.hom)

omit [Y.IsSeparated] in
include hv in
theorem evaluate_fibre (hl : l ≫ r = 𝟙 _) (hp : l ≫ p = q ≫ x)
    (he : t ≫ l = x ≫ s) {w : X}
    (hU : IsAffineOpen U) (j : U ≤ (F w).originalOpen)
    (hV : IsAffineOpen V) (h : V ≤ U) (d : V ≤ l ⁻¹ᵁ W)
    (k : t ⁻¹ᵁ V ≤ x ⁻¹ᵁ (s ⁻¹ᵁ W))
    (a : W ≤ r ⁻¹ᵁ U) (b : W ≤ p ⁻¹ᵁ T) (c : T ≤ (s ≫ r) ⁻¹ᵁ U)
    (z : Γ(X,U)) (hz : t.app U z = 0)
    (f : Γ(ideal s,W)) (hf : (show Γ(Y,W) from (inclusion s).app W f) =
      r.appLE U W a z - p.appLE T W b ((s ≫ r).appLE U T c z)) :
    (conormalMap s t l x he ≫ v.hom).app (t ⁻¹ᵁ V)
      (send x (𝟙 _) k (send s (𝟙 _) le_rfl f)) =
    send t (𝟙 _) (t.preimage_mono h) (δ F hU j z) := by
  rw [schemeHom_comp_apply,post,Category.id_comp]
  have h₁ := induced_local s t l x he (beta s t l x he) d k f
  change send x (conormalMap s t l x he) k (send s (𝟙 _) le_rfl f) = _ at h₁
  rw [h₁,post,Category.id_comp,along_value F t v.hom hv hV (h.trans j)]
  have h₂ := ideal_value s t l x he d f
  replace h₂ := h₂.trans (congrArg (l.appLE W V d) hf)
  rw [graph_specialization s r l x t hl hp he a b c d h z hz] at h₂
  rw [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp] at h₂
  have h₃ : openModuleRestriction (L F) h (δ F hU j z) =
      δ F hV (h.trans j) ((inclusion t).app V (send l (beta s t l x he) d f)) := by
    exact (actualValuationAtlasDerivative_restrict F hU hV h j z).trans
      (congrArg (δ F hV (h.trans j)) h₂.symm)
  rw [← h₃,send_restrict]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph
