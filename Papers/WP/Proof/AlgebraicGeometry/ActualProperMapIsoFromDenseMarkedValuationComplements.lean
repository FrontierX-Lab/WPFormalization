import Papers.WP.Proof.AlgebraicGeometry.ActualProperMarkedCurveValuativeExtension

/-! The actual extension over the omitted valuation points is unique. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The original proper morphism is an isomorphism when its common dense open identification
omits one valuation point on each actual curve. -/
theorem actualProperMap_isIso_of_denseMarkedValuationComplements
    {X Y S : Scheme.{0}} [IsIntegral X] [IsIntegral Y] [S.IsSeparated]
    (qX : X ⟶ S) (qY : Y ⟶ S) [IsProper qX] [IsProper qY]
    (f : X ⟶ Y) (hBase : f ≫ qY = qX)
    (U : X.Opens) (V : Y.Opens) (hU : Dense (U : Set X)) (hV : Dense (V : Set Y))
    (x : X) (y : Y) [ValuationRing (X.presheaf.stalk x)] [ValuationRing (Y.presheaf.stalk y)]
    (hx : ∀ a : X, a ≠ x → a ∈ U) (hy : ∀ b : Y, b ≠ y → b ∈ V)
    (e : U.toScheme ≅ V.toScheme) (hRestrict : U.ι ≫ f = e.hom ≫ V.ι) : IsIso f := by
  have hOpenBase : e.hom ≫ V.ι ≫ qY = U.ι ≫ qX := by
    rw [← Category.assoc, ← hRestrict, Category.assoc, hBase]
  obtain ⟨E, _, hE⟩ :=
    exists_actualProperIso_of_openIso_and_omittedValuationPoints
      qX qY U V hU hV x y hx hy e hOpenBase
  let : Y.IsSeparated := ⟨by rw [← terminal.comp_from qY]; infer_instance⟩
  let : IsDominant U.ι := ⟨by simpa only [DenseRange, Scheme.Opens.range_ι] using hU⟩
  have h : f = E.hom := by
    apply ext_of_isDominant U.ι
    exact hRestrict.trans hE.symm
  rw [h]
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves
