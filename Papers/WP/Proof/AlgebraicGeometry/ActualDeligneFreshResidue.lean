import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshTwist

/-! Restriction of the new twist to the added section and vanishing of the old summand. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open AlgebraicGeometry.Scheme.IdealSheafData
open TopologicalSpace

open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace Fresh

variable {S : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))

private theorem hom_zero {A B C : S.Modules} :
    mapHom S A C (0 : B ⟶ A) (𝟙 C) = 0 := by
  apply schemeHom_ext_apply
  intro U x
  let E := SheafOfModules.overFunctor S.ringCatSheaf U
  have hZero : E.map (0 : B ⟶ A) = 0 := by
    ext V s
    rfl
  change E.map 0 ≫ x ≫ E.map (𝟙 _) = 0
  rw [hZero, zero_comp]

variable (M : F.prestable.curve.Modules)

theorem add_zero :
    (Scheme.Modules.pullback (last F)).map (add F h M) = 0 := by
  let _ := actualStableMarkedLogarithmicTwist_homComparison_isIso_over_any_base F (last F) M
  apply (cancel_mono (comparison (last F) (actualStableMarkingIdealModule F) M)).mp
  rw [zero_comp, add_compare, retainedMap_zero, hom_zero, comp_zero]

def residue :
    (Scheme.Modules.pullback (last F)).obj (actualStableMarkedLogarithmicTwist F M) ≅
      homSheaf S (markedCotangent F (Fin.last n))
        ((Scheme.Modules.pullback (last F)).obj
          (actualStableMarkedLogarithmicTwist (old F h) M)) := by
  let _ := actualStableMarkedLogarithmicTwist_homComparison_isIso_over_any_base F (last F) M
  let _ := last_pole_free F h M
  exact asIso (comparison (last F) (actualStableMarkingIdealModule F) M) ≪≫
    homIso S (cotangent F h) (asIso ((Scheme.Modules.pullback (last F)).map
      (actualStableMarkedLogarithmicTwist_inclusion (old F h) M)))

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
