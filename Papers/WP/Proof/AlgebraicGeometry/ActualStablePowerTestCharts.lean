import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexPowerChartMorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitrarySections

/-! The chart formulas for the chosen-frame pullback, followed by a
specified marked isomorphism on the test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R T : Type} [CommRing R] [CommRing T] [Algebra R T] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "U" => actualStableLogarithmicSectionAlgebra_grade_arbitraryBase
local notation "pos" => actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase
local notation "recn" => actualStableLogarithmicGroundProj_reconstruction_arbitraryBase

private abbrev D (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) := U F (C F)

private theorem markedCharts (H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (a : F ≅ H) (hF : pos F (C F)) (hH : pos H (C H)) :
    ∃ φ : D F →+*ᵍ D H, (∀ x, φ x = forward a x) ∧
      ActualGradedChartMorphism φ
        ((recn H (C H) hH).hom ≫ a.inv.iso.hom ≫ (recn F (C F) hF).inv) := by
  let q := recn F (C F) hF
  let r := recn H (C H) hH
  let j := actualStableLogarithmicGroundProj_markedIso_arbitraryBase a.inv (C F) (C H)
  have he : j.hom ≫ r.hom = q.hom ≫ a.inv.iso.inv :=
    actualStableLogarithmicGroundProj_markedIso_arbitraryBase_naturality a.inv (C F) (C H) hF hH
  have h : r.hom ≫ a.inv.iso.hom ≫ q.inv = j.inv := by
    apply (cancel_epi j.hom).mp
    rw [← Category.assoc, he, Category.assoc, Iso.inv_hom_id_assoc, q.hom_inv_id, j.hom_inv_id]
  let hdeg := actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade
    a.inv (C F) (C H)
  refine ⟨gradedAlgebraEquivMap (marked a) hdeg, fun x => DFunLike.congr_fun (marked_map a) x, ?_⟩
  rw [h]
  exact actualGradedChartMorphism_map _ (gradedAlgebraEquivMap_irrelevant (marked a) hdeg)

private abbrev changedFamily (A : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (B : Type) [CommRing B] [Algebra R B] :=
  cartesianStableFamily A (Spec.algebraMap R B)

variable (T) (H : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1750000 in
-- The pullback and marked maps retain their own charts until the composition.
/-- On each affine test, composing a section pullback with the actual
marked arrow is described by the same morphism of reconstructed curves. -/
theorem exists_actualStablePowerTestCharts (a : changedFamily F T ≅ H)
    (hF : pos F (C F)) (hY : pos (changedFamily F T) (C (changedFamily F T))) (hH : pos H (C H)) :
    ∃ φ : D F →+*ᵍ D H, (∀ x, φ x = forward a (pull F (Spec.algebraMap R T) x)) ∧
      ActualGradedChartMorphism φ
        ((recn H (C H) hH).hom ≫ a.inv.iso.hom ≫
          pullback.fst F.prestable.projection (Spec.algebraMap R T) ≫ (recn F (C F) hF).inv) := by
  obtain ⟨φ, e, hp⟩ := exists_actualStableMarkedChosenPowerChartMorphism F T hF hY
  obtain ⟨ψ, e', hr⟩ := markedCharts (changedFamily F T) H a hY hH
  refine ⟨ψ.comp φ, ?_, ?_⟩
  · intro x
    exact (e' (φ x)).trans (congrArg (forward a) (e x))
  · simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hp.comp hr


section Complex

variable [Algebra ℂ R]

/-- The first projection of any affine base change of an original stable family
is induced by its canonical graded logarithmic section map. -/
theorem exists_actualStableComplexChosenPowerProjection (hRange : 2 < 2 * g + n) :
    ∃ (hF : pos F (C F)) (hY : pos (changedFamily F T) (C (changedFamily F T))),
      ∃ φ : D F →+*ᵍ D (changedFamily F T),
        (∀ x, φ x = pull F (Spec.algebraMap R T) x) ∧
        ActualGradedChartMorphism φ
          ((recn (changedFamily F T) (C (changedFamily F T)) hY).hom ≫
            pullback.fst F.prestable.projection (Spec.algebraMap R T) ≫
              (recn F (C F) hF).inv) := by
  let hF := actualStableComplexLogarithmicProj_affinePositiveCover F (C F) hRange
  let hY := actualStableLogarithmicProj_affinePositiveCover_pullback_arbitraryBase
    F (C F) (Spec.algebraMap R T) (C (changedFamily F T)) hF
  exact ⟨hF, hY, exists_actualStableMarkedChosenPowerChartMorphism F T hF hY⟩

/-- A marked isomorphism after an arbitrary affine base change induces the
composite graded map on the original logarithmic section rings. -/
theorem exists_actualStableComplexPowerTestCharts (hRange : 2 < 2 * g + n)
    (a : changedFamily F T ≅ H) :
    ∃ (hF : pos F (C F)) (hH : pos H (C H)),
      ∃ φ : D F →+*ᵍ D H,
        (∀ x, φ x = forward a (pull F (Spec.algebraMap R T) x)) ∧
        ActualGradedChartMorphism φ
          ((recn H (C H) hH).hom ≫ a.inv.iso.hom ≫
            pullback.fst F.prestable.projection (Spec.algebraMap R T) ≫ (recn F (C F) hF).inv) := by
  let : Algebra ℂ T := ((algebraMap R T).comp (algebraMap ℂ R)).toAlgebra
  let hF := actualStableComplexLogarithmicProj_affinePositiveCover F (C F) hRange
  let hY := actualStableLogarithmicProj_affinePositiveCover_pullback_arbitraryBase
    F (C F) (Spec.algebraMap R T) (C (changedFamily F T)) hF
  let hH := actualStableComplexLogarithmicProj_affinePositiveCover H (C H) hRange
  refine ⟨hF, hH, ?_⟩
  exact exists_actualStablePowerTestCharts (T := T) (F := F) (H := H) a hF hY hH

end Complex

end WP.AlgebraicGeometry.MarkedCurves
