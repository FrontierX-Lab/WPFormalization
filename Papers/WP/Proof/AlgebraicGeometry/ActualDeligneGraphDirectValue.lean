import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphMovingValue

/-! Evaluate an equation directly at a section before a further base change. -/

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
variable {S B : Type} [CommRing S] [CommRing B]
    {p : Y ⟶ pt R} {q : X ⟶ pt B}
    (s : pt R ⟶ Y) (r : Y ⟶ X) (l : X ⟶ Y) (x : pt S ⟶ pt R) (t : pt S ⟶ X)
    {U V : X.Opens} {W : Y.Opens} {T : (pt R).Opens}

open WP.Geometry.ModuleHomSheaf.Pullback

local notation "L" => actualCanonicalModuleAtlasLine

variable [X.IsSeparated] [Y.IsSeparated]
    (F : ∀ z : X, ActualRelativeCanonicalModuleFrame q z)
    (G : ∀ z : Y, ActualRelativeCanonicalModuleFrame p z)
    (u : conormal s ≅ (P s).obj (L G)) (hu : Along G s u.hom)
    (a : (P r).obj (L F) ≅ L G) (ha : Preserves F G r a.hom)


omit [X.IsSeparated] in
include hu in
theorem along_sub {w : Y} (hW : IsAffineOpen W) (i : W ≤ (G w).originalOpen)
    (j : T ≤ s ⁻¹ᵁ W) (f : Γ(ideal s,W)) :
    send s u.hom j f = send s (𝟙 _) j (δ G hW i ((inclusion s).app W f)) := by
  have he := congrArg (openModuleRestriction ((P s).obj (L G)) j)
    (along_value G s u.hom hu hW i f)
  unfold send at *
  change openModuleRestriction _ j (openModuleRestriction _ le_rfl _) =
    openModuleRestriction _ j (openModuleRestriction _ le_rfl _) at he
  rw [← openModuleRestriction_trans,← openModuleRestriction_trans] at he
  exact he

def direct : conormal s ≅ (P (s ≫ r)).obj (L F) :=
  u ≪≫ (P s).mapIso a.symm ≪≫ (Scheme.Modules.pullbackComp s r).app (L F)

include hu ha in
theorem direct_value {w : Y}
    (hU : IsAffineOpen U) (j : U ≤ (F (r w)).originalOpen)
    (hr : IsAffineOpen (r ⁻¹ᵁ U)) (hW : IsAffineOpen W) (i : W ≤ (G w).originalOpen)
    (hT : IsAffineOpen T) {A : (pt R).Opens}
    (k : A ≤ s ⁻¹ᵁ W) (h : A ≤ (s ≫ r) ⁻¹ᵁ U)
    (m : W ≤ r ⁻¹ᵁ U) (b : W ≤ p ⁻¹ᵁ T) (c : T ≤ (s ≫ r) ⁻¹ᵁ U)
    (z : Γ(X,U)) (f : Γ(ideal s,W)) (hf : (show Γ(Y,W) from (inclusion s).app W f) =
      r.appLE U W m z - p.appLE T W b ((s ≫ r).appLE U T c z)) :
    (direct s r F G u a).hom.app A (send s (𝟙 _) k f) =
      send (s ≫ r) (𝟙 _) h (δ F hU j z) := by
  rw [post, Category.id_comp]
  simp only [direct, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← post, along_sub s G u hu hW i]
  have h₁ : δ G hW i ((inclusion s).app W f) =
      send r a.hom m (δ F hU j z) := by
    refine (congrArg (δ G hW i) hf).trans ?_
    rw [remove_constant G hW i hT b, ha hU hr hW j i m]
  rw [h₁,post,Category.id_comp,send_comp]
  have hf' : compose r a.hom s
      ((P s).map a.inv ≫ ((Scheme.Modules.pullbackComp s r).app (L F)).hom) = 𝟙 _ := by
    unfold compose
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact Iso.inv_hom_id ((Scheme.Modules.pullbackComp s r).app (L F))
  rw [hf']

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph
