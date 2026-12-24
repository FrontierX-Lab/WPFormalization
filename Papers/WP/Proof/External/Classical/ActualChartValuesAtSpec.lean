import Papers.WP.Proof.External.Classical.ActualChartLiftIntoGradedSystem

/-! Evaluation on affine test schemes and comparison with the generic germ. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


variable {R S : CommRingCat.{0}}

def specValue (f : Spec R ⟶ W) (h : ⊤ ≤ f ⁻¹ᵁ U) : Γ(W, U) ⟶ R :=
  f.appLE U ⊤ h ≫ (Scheme.ΓSpecIso R).hom

theorem specValue_comp (f : Spec R ⟶ W) (h : ⊤ ≤ f ⁻¹ᵁ U) (a : R ⟶ S)
    (h' : ⊤ ≤ (Spec.map a ≫ f) ⁻¹ᵁ U) :
    specValue (Spec.map a ≫ f) h' = specValue f h ≫ a := by
  have h₀ : (⊤ : (Spec S).Opens) ≤ Spec.map a ⁻¹ᵁ ⊤ := le_top
  unfold specValue
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map a) f U ⊤ ⊤ h h₀, Category.assoc,
    Category.assoc, ← Scheme.ΓSpecIso_naturality]
  rfl

theorem specValue_germ {x : W} (hx : x ∈ U) (h : ⊤ ≤ W.fromSpecStalk x ⁻¹ᵁ U) :
    specValue (W.fromSpecStalk x) h = W.presheaf.germ U x hx := by
  let A := Spec (W.presheaf.stalk x)
  let i := homOfLE (show W.fromSpecStalk x ⁻¹ᵁ U ≤ ⊤ from le_top)
  have he : A.presheaf.map i.op ≫ A.presheaf.map (homOfLE h).op = 𝟙 _ := by
    rw [← Functor.map_comp, Subsingleton.elim (i.op ≫ _) (𝟙 _), A.presheaf.map_id]
  unfold specValue Scheme.Hom.appLE
  rw [Scheme.fromSpecStalk_app hx, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc (A.presheaf.map i.op), he, Category.id_comp, Iso.inv_hom_id,
    Category.comp_id]

theorem specValue_ground (f : Spec R ⟶ W)
    (q : W ⟶ Spec (CommRingCat.of K)) (h : ⊤ ≤ f ⁻¹ᵁ U) :
    affineGroundConstants q U ≫ specValue f h = Spec.preimage (f ≫ q) := by
  have aux (g : Spec R ⟶ Spec (CommRingCat.of K)) :
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop ≫ (Scheme.ΓSpecIso R).hom =
        Spec.preimage g := by
    obtain ⟨a, rfl⟩ : ∃ a, Spec.map a = g := ⟨_, Spec.map_preimage g⟩
    rw [Spec.preimage_map, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  unfold specValue affineGroundConstants
  rw [Category.assoc, ← Category.assoc _ (f.appLE _ _ _), Scheme.Hom.appLE_comp_appLE]
  exact aux (f ≫ q)

end GradedSections
end WP.NefFoundations
