import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedDivisorTwistSection
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorSectionVanishing

/-! Adding a smooth section compares the original logarithmic twists over every base. -/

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

variable (M : F.prestable.curve.Modules)

def add (h : HasFiniteGeometricAutomorphisms
    (actualPrestableSelectedMarks Fin.castSuccEmb F)) (M : F.prestable.curve.Modules) :
    actualStableMarkedLogarithmicTwist (old F h) M ⟶ actualStableMarkedLogarithmicTwist F M :=
  mapHom F.prestable.curve _ M (retainedMap F h) (𝟙 _)

theorem add_compare {Y : Scheme.{0}} (f : Y ⟶ F.prestable.curve) :
    (Scheme.Modules.pullback f).map (add F h M) ≫
      comparison f (actualStableMarkingIdealModule F) M =
    comparison f (actualStableMarkingIdealModule (old F h)) M ≫
      mapHom Y _ _ ((Scheme.Modules.pullback f).map (retainedMap F h)) (𝟙 _) := by
  rw [add, comparison_naturality, (Scheme.Modules.pullback f).map_id]

theorem add_iso {Y : Scheme.{0}} (f : Y ⟶ F.prestable.curve)
    (hf : Disjoint (Set.range f) (Set.range (last F))) :
    IsIso ((Scheme.Modules.pullback f).map (add F h M)) := by
  let _ := retainedMap_iso F h f hf
  let _ := actualStableMarkedLogarithmicTwist_homComparison_isIso_over_any_base F f M
  let _ := actualStableMarkedLogarithmicTwist_homComparison_isIso_over_any_base (old F h) f M
  have hi : IsIso ((Scheme.Modules.pullback f).map (add F h M) ≫
      comparison f (actualStableMarkingIdealModule F) M) := by
    rw [add_compare]
    change IsIso (_ ≫ (homIso Y
      (asIso ((Scheme.Modules.pullback f).map (retainedMap F h))).symm (Iso.refl _)).hom)
    infer_instance
  exact IsIso.of_isIso_comp_right _ (comparison f (actualStableMarkingIdealModule F) M)

theorem retainedMap_zero :
    (Scheme.Modules.pullback (last F)).map (retainedMap F h) = 0 := by
  let P := Scheme.Modules.pullback (last F)
  let _ := actualSectionIdeal_pullbackInclusion_off_range_isIso
    (retained F h) (last F) (last_disjoint F h)
  have he : retainedMap F h ≫ inclusion (retained F h) = lastMap F ≫ inclusion (last F) :=
    (Divisor.mapIdeal_inclusion (retained_le F h)).trans
      (Divisor.mapIdeal_inclusion (last_le F)).symm
  apply (cancel_mono (P.map (inclusion (retained F h)))).mp
  rw [zero_comp, ← Functor.map_comp, he, Functor.map_comp,
    actualClosedIdeal_pullbackInclusion_on_scheme_zero, comp_zero]

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
