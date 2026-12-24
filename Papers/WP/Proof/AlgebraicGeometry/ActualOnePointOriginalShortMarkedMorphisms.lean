import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointOriginalShortProjectiveMorphism

/-! The original projective chart map sends the original section to the actual short-cubic mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open WP.Geometry.GroundSections
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type) [CommRing R] (A B : R) {X : Scheme.{0}}

/-- Evaluate a function on the original open by the actual section it contains. -/
def evaluateOriginalOpenMark (P : X.Opens) (j : Spec (CommRingCat.of R) ⟶ P.toScheme) :
    Γ(X, P) →+* R := (P.topIso.inv ≫ evaluation j).hom

/-- A function that evaluates to one along the actual marking gives a principal open
which covers all omitted marked points. -/
theorem actualOriginalMark_basicOpen_sup_complement (P V : X.Opens)
    (j : Spec (CommRingCat.of R) ⟶ P.toScheme)
    (hV : (V : Set X) = (Set.range (j ≫ P.ι))ᶜ)
    (f : Γ(X, P)) (hEval : evaluateOriginalOpenMark R P j f = 1) : X.basicOpen f ⊔ V = ⊤ := by
  let a := P.topIso.inv f
  have hOne : j.appTop a = 1 := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).hom).injective
    rw [map_one]
    exact hEval
  have hPre : j ⁻¹ᵁ P.toScheme.basicOpen a = ⊤ := by
    rw [j.preimage_basicOpen_top, hOne, Scheme.basicOpen_one]
  apply top_unique
  intro x _
  by_cases hx : x ∈ Set.range (j ≫ P.ι)
  · obtain ⟨z, rfl⟩ := hx
    apply Or.inl
    rw [← P.ι_image_basicOpen_topIso_inv f]
    refine ⟨j z, ?_, rfl⟩
    change z ∈ j ⁻¹ᵁ P.toScheme.basicOpen a
    rw [hPre]
    exact Opens.mem_top z
  · exact Or.inr (hV.symm ▸ hx)

private theorem fromOriginalOpenSections_comp_mark (P : X.Opens)
    (j : Spec (CommRingCat.of R) ⟶ P.toScheme) {T : Type} [CommRing T] (f : T →+* Γ(X, P)) :
    j ≫ fromOriginalOpenSections P f =
      Spec.map (CommRingCat.ofHom ((evaluateOriginalOpenMark R P j).comp f)) := by
  have hΓ : (Spec (CommRingCat.of R)).toSpecΓ =
      Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom := by
    apply (cancel_mono (Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv)).mp
    rw [toSpecΓ_SpecMap_ΓSpecIso_inv, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  rw [fromOriginalOpenSections, ← Category.assoc, Scheme.toSpecΓ_naturality, hΓ,
    Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  rfl

private theorem markedChartCoordinate_evaluation (i : Fin 3) :
    markChartEvaluation R A B (chartCoordinate R A B 1 i) = (![0, 1, 0] : Fin 3 → R) i := by
  rw [chartCoordinate, markChartEvaluation_fraction, markHomogeneousEvaluation_variable]

/-- The actual morphism obtained by gluing the two projective charts respects the original
mark if its affine marked-chart readouts are the original infinity coordinates. -/
theorem actualOriginalShortProjectiveMorphism_preservesMark (P : X.Opens)
    (j : Spec (CommRingCat.of R) ⟶ P.toScheme) (F : X ⟶ projectiveCurve R A B)
    (f : chartRing R A B 1 →+* Γ(X, P))
    (hF : P.ι ≫ F = fromOriginalOpenSections P f ≫ intoCurve R A B 1)
    (hGround : ∀ r, evaluateOriginalOpenMark R P j (f (chartGround R A B 1 r)) = r)
    (hCoordinates : ∀ i, evaluateOriginalOpenMark R P j (f (chartCoordinate R A B 1 i)) =
      (![0, 1, 0] : Fin 3 → R) i) : (j ≫ P.ι) ≫ F = mark R A B := by
  let e := (evaluateOriginalOpenMark R P j).comp f
  have h : e.comp (chartEval R A B 1) = (markChartEvaluation R A B).comp (chartEval R A B 1) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, chartEval_C, e, hGround, markChartEvaluation_ground]
    · intro i
      simp only [RingHom.comp_apply, chartEval_X, e, hCoordinates, markedChartCoordinate_evaluation]
  have he : e = markChartEvaluation R A B := by
    apply RingHom.ext
    intro x
    obtain ⟨s, rfl⟩ := chartEval_surjective R A B 1 x
    exact DFunLike.congr_fun h s
  rw [Category.assoc, hF, ← Category.assoc, fromOriginalOpenSections_comp_mark,
    show (evaluateOriginalOpenMark R P j).comp f = markChartEvaluation R A B from he, mark]

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
