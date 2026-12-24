import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphDirectValue
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphMovingTest

/-! Graph equations commute with a change between arbitrary affine bases. -/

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
variable {S : Type} [CommRing S] {Z : Scheme.{0}}
    {p : Y ⟶ pt R} {q : Z ⟶ pt S}
    (s : pt R ⟶ Y) (r : Y ⟶ X) (l : Z ⟶ Y) (x : pt S ⟶ pt R) (v : pt S ⟶ Z)
    (d : Z ⟶ X)
    {U : X.Opens} {V : Z.Opens} {W : Y.Opens} {T : (pt R).Opens}

private theorem eq_app {A B : Scheme.{0}} {f g : A ⟶ B} (h : f = g)
    {U : B.Opens} {V : A.Opens} {i : V ≤ f ⁻¹ᵁ U} {j : V ≤ g ⁻¹ᵁ U} :
    f.appLE U V i = g.appLE U V j := by subst g; rfl


theorem moving_equation (hl : l ≫ r = d) (hp : l ≫ p = q ≫ x)
    (he : v ≫ l = x ≫ s) (a : W ≤ r ⁻¹ᵁ U)
    (b : W ≤ p ⁻¹ᵁ T) (c : T ≤ (s ≫ r) ⁻¹ᵁ U) (h : V ≤ l ⁻¹ᵁ W)
    (m : V ≤ d ⁻¹ᵁ U) (i : V ≤ q ⁻¹ᵁ (x ⁻¹ᵁ T)) (j : x ⁻¹ᵁ T ≤ (v ≫ d) ⁻¹ᵁ U)
    (z : Γ(X,U)) :
    l.appLE W V h (r.appLE U W a z - p.appLE T W b ((s ≫ r).appLE U T c z)) =
      d.appLE U V m z - q.appLE (x ⁻¹ᵁ T) V i ((v ≫ d).appLE U _ j z) := by
  have hf : (l ≫ p) ≫ s ≫ r = q ≫ v ≫ d := by
    rw [hp,Category.assoc,← Category.assoc x,← he,Category.assoc,hl]
  rw [map_sub, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE,
    ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  exact congrArg₂ (· - ·) (congrArg (fun u : Γ(X,U) ⟶ _ => u z) (eq_app hl))
    (congrArg (fun u : Γ(X,U) ⟶ _ => u z) (eq_app hf))

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph
