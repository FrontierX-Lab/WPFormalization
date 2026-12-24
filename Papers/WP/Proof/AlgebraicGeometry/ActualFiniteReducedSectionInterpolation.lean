import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSectionEvaluation

/-! Actual values at all rational points of a finite reduced scheme
are attained by a single actual global function. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Evaluation of actual sections on an original finite reduced
scheme is onto the prescribed original field values. -/
theorem actualFiniteReducedScheme_section_exists_evaluation
    {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [Finite ↥X] [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] (v : X → K) :
    ∃ s : Γ(X, ⊤), ∀ x : X, evaluation (finiteReducedScheme_rationalPoint q x) s = v x := by
  obtain ⟨e⟩ := finiteReducedScheme_rationalPoints_isColimit q
  let K₀ := CommRingCat.of K
  let χ := Scheme.ΓSpecIso K₀
  let ρ := Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))
  let c (x : X) := sectionMorphism (𝟙 (Spec K₀)) (χ.inv (v x))
  let A := Cofan.mk (Spec (CommRingCat.of (Polynomial K))) c
  let f := e.desc A
  let s := (ρ.inv ≫ f.appTop) Polynomial.X
  refine ⟨s, fun x => ?_⟩
  let p := finiteReducedScheme_rationalPoint q x
  have h : p ≫ f = c x := e.fac A (Discrete.mk x)
  change (ρ.inv ≫ (f.appTop ≫ p.appTop) ≫ χ.hom) Polynomial.X = v x
  rw [← Scheme.Hom.comp_appTop, h, ← Category.assoc]
  have hc : ρ.inv ≫ (c x).appTop =
      CommRingCat.ofHom (Polynomial.eval₂RingHom (constants (𝟙 (Spec K₀))).hom (χ.inv (v x))) :=
    sectionMorphism_coordinates _ _
  rw [hc]
  change χ.hom (Polynomial.eval₂ (constants (𝟙 (Spec K₀))).hom (χ.inv (v x)) Polynomial.X) = v x
  rw [Polynomial.eval₂_X, Iso.inv_hom_id_apply]

end WP.AlgebraicGeometry.MarkedCurves
