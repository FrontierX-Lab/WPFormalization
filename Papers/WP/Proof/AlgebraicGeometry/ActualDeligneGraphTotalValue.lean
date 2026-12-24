import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphFibreValue

/-! The differential on the whole graph computes the same fibre value. -/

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

def via (e : x ≫ s ≫ r = t) : (P x).obj (conormal s) ≅ (P t).obj (L F) :=
  (P x).mapIso (u ≪≫ (P s).mapIso a.symm ≪≫ (Scheme.Modules.pullbackComp s r).app (L F)) ≪≫
    (Scheme.Modules.pullbackComp x (s ≫ r)).app (L F) ≪≫
    (Scheme.Modules.pullbackCongr e).app (L F)

include hu ha in
theorem evaluate_graph (e : x ≫ s ≫ r = t) {w : Y}
    (hU : IsAffineOpen U) (j : U ≤ (F (r w)).originalOpen)
    (hr : IsAffineOpen (r ⁻¹ᵁ U)) (hW : IsAffineOpen W) (i : W ≤ (G w).originalOpen)
    (hT : IsAffineOpen T)
    (k : t ⁻¹ᵁ V ≤ x ⁻¹ᵁ (s ⁻¹ᵁ W)) (h : V ≤ U)
    (m : W ≤ r ⁻¹ᵁ U) (b : W ≤ p ⁻¹ᵁ T) (c : T ≤ (s ≫ r) ⁻¹ᵁ U)
    (z : Γ(X,U)) (f : Γ(ideal s,W)) (hf : (show Γ(Y,W) from (inclusion s).app W f) =
      r.appLE U W m z - p.appLE T W b ((s ≫ r).appLE U T c z)) :
    (via s r x t F G u a e).hom.app (t ⁻¹ᵁ V)
      (send x (𝟙 _) k (send s (𝟙 _) le_rfl f)) =
    send t (𝟙 _) (t.preimage_mono h) (δ F hU j z) := by
  rw [post,Category.id_comp]
  unfold via
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [Functor.map_comp (P x) u.hom, Category.assoc,pre,post,Category.id_comp,
    along_value G s u.hom hu hW i]
  have h₁ : δ G hW i ((inclusion s).app W f) =
      send r a.hom m (δ F hU j z) := by
    refine (congrArg (δ G hW i) hf).trans ?_
    rw [remove_constant G hW i hT b, ha hU hr hW j i m]
  rw [h₁]
  exact retract s r x t e a m k (t.preimage_mono h) (δ F hU j z)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph
