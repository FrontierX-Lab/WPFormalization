import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorSectionBaseChange

/-! The canonical section of an original positive marked Cartier line is
zero at the defining mark and a genuine frame away from that mark. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S Y : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n) (k : Fin n)

private abbrev X := F.prestable.curve
private abbrev σ := F.prestable.marks k
private abbrev P (f : Y ⟶ X F) := Scheme.Modules.pullback f

private theorem section_comparison (f : Y ⟶ X F) :
    (P F f).map (actualSingleMarkDivisorSection F k) ≫ comparison f (ideal (σ F k)) (unit (X F)) =
      (P F f).map (homUnitIso (X F) (unit (X F))).inv ≫ comparison f (unit (X F)) (unit (X F)) ≫
        mapHom Y _ _ ((P F f).map (inclusion (σ F k))) (𝟙 _) := by
  rw [actualSingleMarkDivisorSection, Functor.map_comp, Category.assoc,
    comparison_naturality f (unit (X F)) (unit (X F))]
  rw [show (P F f).map (𝟙 (unit (X F))) = 𝟙 _ from (P F f).map_id _]

/-- Away from the actual kth marked image, the original canonical section
continues to trivialize its line after any pullback. -/
theorem actualSingleMarkDivisorSection_pullback_isIso_off_range (f : Y ⟶ X F)
    (hf : Disjoint (Set.range f) (Set.range (σ F k))) :
    IsIso ((P F f).map (actualSingleMarkDivisorSection F k)) := by
  let : IsClosedImmersion (σ F k) := stableMarked_section_isClosedImmersion F k
  let : IsIso ((P F f).map (inclusion (σ F k))) :=
    actualSectionIdeal_pullbackInclusion_off_range_isIso (σ F k) f hf
  let : IsIso (comparison f (ideal (σ F k)) (unit (X F))) :=
    actualSingleMarkDivisorLine_homComparison_isIso_over_any_base F k f
  let : IsIso (comparison f (unit (X F)) (unit (X F))) := by
    have hComp : IsIso (comparison f (unit (X F)) (unit (X F)) ≫
        (unitEvaluationIso f (unit (X F))).hom) := by
      rw [comparison_unit_evaluation]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (unitEvaluationIso f (unit (X F))).hom
  have h : IsIso ((P F f).map (actualSingleMarkDivisorSection F k) ≫
      comparison f (ideal (σ F k)) (unit (X F))) := by
    rw [section_comparison]
    change IsIso (_ ≫ _ ≫ (homIso Y (asIso ((P F f).map (inclusion (σ F k)))).symm
      (Iso.refl _)).hom)
    infer_instance
  exact IsIso.of_isIso_comp_right ((P F f).map (actualSingleMarkDivisorSection F k))
    (comparison f (ideal (σ F k)) (unit (X F)))

private theorem inclusion_pullback_along_mark_zero :
    (P F (σ F k)).map (inclusion (σ F k)) = 0 := by
  let f := σ F k
  let E := Scheme.Modules.pullbackPushforwardAdjunction f
  have hUnit : E.homEquiv _ _ (unitPullbackIso f).hom = evaluation f :=
    Equiv.apply_symm_apply _ _
  have hh : E.homEquiv _ _ ((P F f).map (inclusion f) ≫ (unitPullbackIso f).hom) = 0 := by
    rw [Adjunction.homEquiv_naturality_left, hUnit, inclusion_evaluation]
  apply (cancel_mono (unitPullbackIso f).hom).mp
  rw [zero_comp]
  apply (E.homEquiv _ _).injective
  rw [hh, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]

/-- The original canonical section vanishes along its defining marked
section, as a whole pulled-back morphism. -/
theorem actualSingleMarkDivisorSection_pullback_along_mark_zero :
    (P F (σ F k)).map (actualSingleMarkDivisorSection F k) = 0 := by
  let f := σ F k
  let : IsIso (comparison f (ideal f) (unit (X F))) :=
    actualSingleMarkDivisorLine_homComparison_isIso_over_any_base F k f
  apply (cancel_mono (comparison f (ideal f) (unit (X F)))).mp
  rw [zero_comp, section_comparison, inclusion_pullback_along_mark_zero]
  have hm : mapHom S ((P F f).obj (unit (X F))) ((P F f).obj (unit (X F)))
      (0 : (P F f).obj (ideal f) ⟶ (P F f).obj (unit (X F))) (𝟙 _) = 0 := by
    apply schemeHom_ext_apply
    intro U x
    let E := SheafOfModules.overFunctor S.ringCatSheaf U
    have hZero : E.map (0 : (P F f).obj (ideal f) ⟶ (P F f).obj (unit (X F))) = 0 := by
      ext V s
      rfl
    change E.map 0 ≫ x ≫ E.map (𝟙 _) = 0
    rw [hZero, zero_comp]
  exact (congrArg (fun a => (P F f).map (homUnitIso (X F) (unit (X F))).inv ≫
    comparison f (unit (X F)) (unit (X F)) ≫ a) hm).trans (by simp only [comp_zero])

end WP.AlgebraicGeometry.MarkedCurves
