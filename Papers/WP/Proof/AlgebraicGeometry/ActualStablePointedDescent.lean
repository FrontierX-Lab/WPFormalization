import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableStabilityCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedStableFiniteCoefficientModel

/-! Spreading stability and descending the marked family with its stability proof. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

open WP.Geometry.Prestable ActualFiniteCoefficientStage PrestableLog

/-- In the stable range, generic stability persists on an actual nonempty
principal open of the original integral Noetherian complex base. -/
theorem actualGenericStableOpen_of_range {g m : ℕ} (hr : 2 < 2 * g + m) :
    ActualGenericStableOpen g m := by
  intro B _ _ _ _ F h
  let K := FractionRing B
  let _ : Algebra ℂ K := ((algebraMap B K).comp (algebraMap ℂ B)).toAlgebra
  let _ : IsProper F.projection := F.proper
  let A := logarithmicFiniteFrames F
  have ht := (stable_iff_cover F A (Spec.algebraMap B K) hr).mp h
  obtain ⟨a, ha, hv⟩ := exists_actualRankOnePositivePowerCover_over_principalOpen
    B K F.projection (opens F A) A.frame A.covers ht
  let _ : Algebra ℂ (Localization.Away a) :=
    ((algebraMap B (Localization.Away a)).comp (algebraMap ℂ B)).toAlgebra
  exact ⟨a, ha, (stable_iff_cover F A (Spec.algebraMap B (Localization.Away a)) hr).mpr hv⟩

/-- The actual stable marked family over any complex algebra is the pullback
of a stable family over a finitely generated complex subalgebra. -/
theorem exists_actualPointedStableFiniteModel (R : Type) [CommRing R] [Algebra ℂ R]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (hr : 2 < 2 * g + (n + 1)) :
    ∃ (v : Finset R) (G : StableMarkedCurveFamily (stageSpec ℂ R v) g (n + 1)),
      Nonempty (F ⟶ cartesianStableFamily G (baseMap ℂ R v)) :=
  exists_actualPointedStableFiniteCoefficientModelIso R F (actualGenericStableOpen_of_range hr)

end WP.AlgebraicGeometry.MarkedCurves
