import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedLineSectionNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeLineFromTwoSections
import Papers.WP.Proof.Geometry.RelativeProjectiveLineMarkedComplements

/-! The actual unit-source ratios on a generating chart pull back to their
same original values along maps that factor through that chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.UnitPullback
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "pull" => actualMarkedLinePullSection

set_option maxHeartbeats 900000 in
-- The computation uses the original unit map and module pullback comparison.
/-- Ratios formed using the actual unit-source morphisms commute with the
original scheme morphism through the whole chart. -/
theorem actualMarkedLinePullSection_ratio_comp {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
    {M : X.Modules} (t₀ t₁ : unit X ⟶ M) [IsIso (pull f t₀)] [IsIso (pull (g ≫ f) t₀)] :
    unitCoefficient (pull (g ≫ f) t₁ ≫ inv (pull (g ≫ f) t₀)) =
      g.appTop (unitCoefficient (pull f t₁ ≫ inv (pull f t₀))) := by
  let d₀ := pull f t₀
  let d₁ := pull f t₁
  let P := Scheme.Modules.pullback g
  let E := unitPullbackIso g
  let L := (Scheme.Modules.pullbackComp g f).hom.app M
  let a := E.inv ≫ P.map (d₁ ≫ inv d₀) ≫ E.hom
  have hd (t : unit X ⟶ M) : pull g (pull f t) ≫ L = pull (g ≫ f) t :=
    actualUnitSourceSection_pullbackComp g f t
  have h : a ≫ pull (g ≫ f) t₀ = pull (g ≫ f) t₁ := by
    calc
      _ = E.inv ≫ P.map ((d₁ ≫ inv d₀) ≫ d₀) ≫ L := by
        rw [← hd t₀]
        change (E.inv ≫ P.map (d₁ ≫ inv d₀) ≫ E.hom) ≫ (E.inv ≫ P.map d₀) ≫ L = _
        simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
      _ = E.inv ≫ P.map d₁ ≫ L := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      _ = _ := hd t₁
  have hConj : a = pull (g ≫ f) t₁ ≫ inv (pull (g ≫ f) t₀) := by
    apply (cancel_mono (pull (g ≫ f) t₀)).mp
    refine h.trans ?_
    exact ((Category.assoc _ _ _).trans (by rw [IsIso.inv_hom_id, Category.comp_id])).symm
  rw [← hConj]
  exact unitCoefficient_pullback g (d₁ ≫ inv d₀)

private theorem sectionMorphism_id_eval {R : Type} [CommRing R] (r : R) :
    sectionMorphism (𝟙 (Spec (CommRingCat.of R))) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom r)) := by
  apply ext_to_Spec
  rw [Scheme.Γ_map_op, Scheme.Γ_map_op, sectionMorphism_coordinates,
    ← Scheme.ΓSpecIso_inv_naturality]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · ext s
    change Polynomial.eval₂ (constants (𝟙 (Spec (CommRingCat.of R)))).hom _ (Polynomial.C s) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv (Polynomial.eval r (Polynomial.C s))
    rw [Polynomial.eval₂_C, Polynomial.eval_C]
    simp [constants]
  · change Polynomial.eval₂ (constants (𝟙 (Spec (CommRingCat.of R)))).hom _ Polynomial.X =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv (Polynomial.eval r Polynomial.X)
    rw [Polynomial.eval₂_X, Polynomial.eval_X]

set_option maxHeartbeats 1000000 in
-- The mark and chart morphisms remain the actual original scheme maps.
/-- A mark that factors through a genuine generated chart has exactly its
actual affine ratio as the resulting projective-line coordinate. -/
theorem actualRelativeLineMorphism_mark_of_chart {K R : Type} [Field K] [CommRing R]
    (ρ : Polynomial K →+* R) {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))
    {M : X.Modules} {U : X.Opens} (l : Spec (CommRingCat.of R) ⟶ U.toScheme)
    (hGround : (l ≫ U.ι) ≫ q = 𝟙 _) (t₀ t₁ : unit X ⟶ M)
    [IsIso (pull U.ι t₀)] [IsIso (pull (l ≫ U.ι) t₀)]
    (e : X ⟶ Line K R ρ) (b : Bool)
    (he : U.ι ≫ e = sectionMorphism (U.ι ≫ q)
      (unitCoefficient (pull U.ι t₁ ≫ inv (pull U.ι t₀))) ≫ polynomialChart K R ρ b) :
    (l ≫ U.ι) ≫ e = chartMark K R ρ b (actualMarkedLineRatio t₀ (l ≫ U.ι) t₁) := by
  let r := actualMarkedLineRatio t₀ (l ≫ U.ι) t₁
  have hc : l.appTop (unitCoefficient (pull U.ι t₁ ≫ inv (pull U.ι t₀))) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv r := by
    refine (actualMarkedLinePullSection_ratio_comp U.ι l t₀ t₁).symm.trans ?_
    exact (ConcreteCategory.congr_hom ((Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id) _).symm
  rw [Category.assoc l U.ι e, he, ← Category.assoc, sectionMorphism_comp,
    ← Category.assoc l U.ι q, hGround, hc, sectionMorphism_id_eval]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
