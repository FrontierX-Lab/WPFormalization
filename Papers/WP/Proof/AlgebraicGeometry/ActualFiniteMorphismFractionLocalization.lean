import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageFiniteMorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualFractionFieldAffineLimit

/-! The actual generic-fibre finite map between two proper models spreads
as a finite map over an original nonempty principal open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- Both structural and actual generic-fibre comparisons for a finite map of
proper models hold on a common nonempty principal open of the original domain. -/
theorem exists_actualFiniteMorphism_over_fractionLocalization {X Y : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of A)) (r : Y ⟶ Spec (CommRingCat.of A))
    [IsProper p] [IsProper r] [LocallyOfFinitePresentation r]
    (f : pullback (Spec.map (CommRingCat.ofHom (algebraMap A K))) p ⟶
      pullback (Spec.map (CommRingCat.ofHom (algebraMap A K))) r)
    (hf : f ≫ pullback.fst _ _ = pullback.fst _ _) [IsFinite f] :
    ∃ i : (FractionLocalizationIndex A)ᵒᵖ, let s := (actualFractionLocalizationSchemeBase A).app i
      ∃ a : pullback s p ⟶ pullback s r,
        IsFinite a ∧ a ≫ pullback.fst s r = pullback.fst s p ∧
          (actualBaseChangedAffineTransitionCone _ (actualFractionLocalizationSchemeBase A) p
            (actualFractionLocalizationSchemeCone A K) _
            (actualFractionLocalizationSchemeCone_base A K)).π.app i ≫ a =
          f ≫ (actualBaseChangedAffineTransitionCone _ (actualFractionLocalizationSchemeBase A) r
            (actualFractionLocalizationSchemeCone A K) _
            (actualFractionLocalizationSchemeCone_base A K)).π.app i := by
  let D := (actualFractionLocalizationRingDiagram A).op ⋙ Scheme.Spec
  let t := actualFractionLocalizationSchemeBase A
  let c := actualFractionLocalizationSchemeCone A K
  let q := Spec.map (CommRingCat.ofHom (algebraMap A K))
  have hc : IsLimit c := actualFractionLocalizationSchemeCone_isLimit A K
  have hq : ∀ i, c.π.app i ≫ t.app i = q := actualFractionLocalizationSchemeCone_base A K
  have _ {i j : (FractionLocalizationIndex A)ᵒᵖ} (v : i ⟶ j) : IsAffineHom (D.map v) := by
    change IsAffineHom (Spec.map ((actualFractionLocalizationRingDiagram A).map v.unop))
    infer_instance
  have _ (i : (FractionLocalizationIndex A)ᵒᵖ) : IsAffine (D.obj i) := by
    change IsAffine (Spec (CommRingCat.of (FractionLocalizationStage A i.unop)))
    infer_instance
  exact exists_actualBaseChangedFiniteMorphism_at_finiteStage D t r p c q hq hc f hf

end WP.AlgebraicGeometry.MarkedCurves
