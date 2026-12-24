import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphMovingEquation

/-! Compare the two moving-graph evaluations on every common subopen. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open TopologicalSpace

namespace Sections

variable {X Y S T : Scheme.{0}} (σ : S ⟶ X) (τ : T ⟶ Y)
    (f : Y ⟶ X) (t : T ⟶ S) (e : τ ≫ f = t ≫ σ)
    {M : X.Modules} {N : Y.Modules} (a : (Scheme.Modules.pullback f).obj M ⟶ N)

theorem induced_sub {U : X.Opens} {V : Y.Opens} (k : V ≤ f ⁻¹ᵁ U)
    {A : T.Opens} (j : A ≤ τ ⁻¹ᵁ V) (l : A ≤ t ⁻¹ᵁ (σ ⁻¹ᵁ U)) (s : Γ(M,U)) :
    send t (induced σ τ f t e a) l (send σ (𝟙 _) le_rfl s) =
      send τ (𝟙 _) j (send f a k s) := by
  rw [send_comp, send_comp]
  apply congr _ _ e.symm
  unfold compose induced
  rw [CategoryTheory.Functor.map_id]
  let c := (Scheme.Modules.pullbackComp t σ).app M
  let d := (Scheme.Modules.pullbackComp τ f).app M
  let r := (Scheme.Modules.pullbackCongr e.symm).app M
  let w := (Scheme.Modules.pullback τ).map a
  change c.inv ≫ 𝟙 _ ≫ c.hom ≫ r.hom ≫ d.inv ≫ w = r.hom ≫ d.inv ≫ w ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, Iso.inv_hom_id_assoc]

end Sections
end WP.AlgebraicGeometry.MarkedCurves.Deligne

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

variable {B : Type} [CommRing B] {π₀ : X ⟶ pt B}

open WP.Geometry.ModuleHomSheaf.Pullback
local notation "L" => actualCanonicalModuleAtlasLine

variable [X.IsSeparated] [Z.IsSeparated]
    (F : ∀ z : X, ActualRelativeCanonicalModuleFrame π₀ z)
    (H : ∀ z : Z, ActualRelativeCanonicalModuleFrame q z)
    (u : conormal v ≅ (P v).obj (L H)) (hu : Along H v u.hom)
    (a : (P d).obj (L F) ≅ L H) (ha : Preserves F H d a.hom)

include hu ha in
theorem moving_lift (hl : l ≫ r = d) (hp : l ≫ p = q ≫ x)
    (he : v ≫ l = x ≫ s) (h₁ : W ≤ r ⁻¹ᵁ U)
    (b : W ≤ p ⁻¹ᵁ T) (c : T ≤ (s ≫ r) ⁻¹ᵁ U) (h : V ≤ l ⁻¹ᵁ W)
    (m : V ≤ d ⁻¹ᵁ U) (i : V ≤ q ⁻¹ᵁ (x ⁻¹ᵁ T)) (j : x ⁻¹ᵁ T ≤ (v ≫ d) ⁻¹ᵁ U)
    {w : Z} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (j' : U ≤ (F (d w)).originalOpen) (k' : V ≤ (H w).originalOpen)
    (hd : IsAffineOpen (d ⁻¹ᵁ U)) (hx : IsAffineOpen (x ⁻¹ᵁ T))
    (n : (v ≫ d) ⁻¹ᵁ U ≤ v ⁻¹ᵁ V) (o : (v ≫ d) ⁻¹ᵁ U ≤ x ⁻¹ᵁ (s ⁻¹ᵁ W))
    (z : Γ(X,U)) (f : Γ(ideal s,W)) (hf : (show Γ(Y,W) from (inclusion s).app W f) =
      r.appLE U W h₁ z - p.appLE T W b ((s ≫ r).appLE U T c z)) :
    (conormalMap s v l x he ≫ (direct v d F H u a).hom).app ((v ≫ d) ⁻¹ᵁ U)
      (send x (𝟙 _) o (send s (𝟙 _) le_rfl f)) =
    send (v ≫ d) (𝟙 _) le_rfl (δ F hU j' z) := by
  rw [schemeHom_comp_apply,post,Category.id_comp]
  have h₂ := induced_sub s v l x he (beta s v l x he) h n o f
  change send x (conormalMap s v l x he) o (send s (𝟙 _) le_rfl f) = _ at h₂
  rw [h₂]
  have h₃ := ideal_value s v l x he h f
  replace h₃ := h₃.trans (congrArg (l.appLE W V h) hf)
  rw [moving_equation s r l x v d hl hp he h₁ b c h m i j z] at h₃
  exact direct_value v d F H u hu a ha hU j' hd hV k' hx n le_rfl m i j z _ h₃

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph
