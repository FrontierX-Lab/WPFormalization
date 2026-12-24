import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphDifferential

/-! Equations of a graph lifted from one fibre. -/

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

private theorem eq_app {A B : Scheme.{0}} {f g : A ⟶ B} (h : f = g)
    {U : B.Opens} {V : A.Opens} {i : V ≤ f ⁻¹ᵁ U} {j : V ≤ g ⁻¹ᵁ U} :
    f.appLE U V i = g.appLE U V j := by subst g; rfl

theorem graph_equation [QuasiCompact s] (hs : s ≫ p = 𝟙 _) (hW : IsAffineOpen W)
    (a : W ≤ r ⁻¹ᵁ U) (b : W ≤ p ⁻¹ᵁ T) (c : T ≤ (s ≫ r) ⁻¹ᵁ U) (z : Γ(X,U)) :
    ∃ f : Γ(ideal s,W), (show Γ(Y,W) from (inclusion s).app W f) =
      r.appLE U W a z - p.appLE T W b ((s ≫ r).appLE U T c z) := by
  change _ ∈ Set.range ((inclusion s).app W)
  rw [inclusion_range s ⟨W,hW⟩]
  change _ ∈ s.ker.ideal ⟨W,hW⟩
  rw [Scheme.Hom.ker_apply,RingHom.mem_ker,map_sub,sub_eq_zero]
  have he : s ≫ p ≫ s ≫ r = s ≫ r := by
    rw [← Category.assoc, hs, Category.id_comp]
  rw [s.app_eq_appLE, ← CommRingCat.comp_apply,
    ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun d : Γ(X,U) ⟶ _ => d z) (eq_app he.symm)

theorem graph_specialization (hl : l ≫ r = 𝟙 _) (hp : l ≫ p = q ≫ x)
    (he : t ≫ l = x ≫ s) (a : W ≤ r ⁻¹ᵁ U)
    (b : W ≤ p ⁻¹ᵁ T) (c : T ≤ (s ≫ r) ⁻¹ᵁ U) (d : V ≤ l ⁻¹ᵁ W)
    (k : V ≤ U) (z : Γ(X,U)) (hz : t.app U z = 0) :
    l.appLE W V d (r.appLE U W a z - p.appLE T W b ((s ≫ r).appLE U T c z)) =
    (𝟙 X : X ⟶ X).appLE U V k z := by
  have hf : l ≫ p ≫ s ≫ r = q ≫ t := by
    rw [← Category.assoc, hp, Category.assoc, ← Category.assoc x, ← he,
      Category.assoc, hl, Category.comp_id]
  have hj : V ≤ q ⁻¹ᵁ (t ⁻¹ᵁ U) := by
    change V ≤ (q ≫ t) ⁻¹ᵁ U
    rw [← hf]
    exact d.trans (l.preimage_mono (b.trans (p.preimage_mono c)))
  have hf' : (l ≫ p) ≫ s ≫ r = q ≫ t := (Category.assoc _ _ _).trans hf
  have h : ∀ (j : V ≤ ((l ≫ p) ≫ s ≫ r) ⁻¹ᵁ U),
      ((l ≫ p) ≫ s ≫ r).appLE U V j z = 0 := by
    intro j
    rw [eq_app hf' (j := hj), ← Scheme.Hom.appLE_comp_appLE q t U _ V le_rfl hj,
      Scheme.Hom.appLE_eq_app, CommRingCat.comp_apply, hz, map_zero]
  rw [map_sub, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE, h, sub_zero]
  exact congrArg (fun d : Γ(X,U) ⟶ _ => d z) (eq_app hl)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph
