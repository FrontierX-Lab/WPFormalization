import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.Actual

/-! The actual common-boundary-cut event is Borel. The existential physical
tuple is recognized by the original MI orbit sum; no event selector or
probability bound is assumed. The actual intrinsic-area version is the SAME
event using the normal cut creator, with every rank and both incidences kept. -/
noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.CommonBoundary
open WP WP.External WP.Critical WP.V5.CompetingCuts
open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,z} G H)

lemma orbit_length_exists_iff_positive {g n r : ℕ} (o : T.Orbit g n r)
    (L : ℝ) (X : G.Moduli g n (fun _ => 0)) :
    (∃ f : Fin r → H.Primitive g n X, T.orbitMem o X f ∧
      (∑ i, H.length (f i)) ≤ L) ↔
      0 < T.orbitSum o (sumLengthTest r L) X := by
  constructor
  · rintro ⟨f, hf, hL⟩
    have hh := ENNReal.le_tsum
      (f := fun f : {f : Fin r → H.Primitive g n X // T.orbitMem o X f} =>
        sumLengthTest r L (fun i => H.length (f.val i))) ⟨f, hf⟩
    have hOne : (1 : ℝ≥0∞) ≤ T.orbitSum o (sumLengthTest r L) X := by
      simpa only [MulticurveTopology.orbitSum, sumLengthTest, ite_eq_left hL] using hh
    exact zero_lt_one.trans_le hOne
  · intro h
    by_contra hnone
    apply h.ne'
    apply ENNReal.tsum_eq_zero.mpr
    intro f
    have hnot : ¬(∑ i, H.length (f.val i)) ≤ L :=
      fun hL => hnone ⟨f.val, f.property, hL⟩
    simp only [sumLengthTest, ite_eq_right hnot]

lemma orbit_length_exists_measurable (MI : MirzakhaniIntegration G H T)
    {g n r : ℕ} (o : T.Orbit g n r) (L : ℝ) :
    MeasurableSet {X : G.Moduli g n (fun _ => 0) |
      ∃ f : Fin r → H.Primitive g n X, T.orbitMem o X f ∧
        (∑ i, H.length (f i)) ≤ L} := by
  have he : {X : G.Moduli g n (fun _ => 0) |
      ∃ f : Fin r → H.Primitive g n X, T.orbitMem o X f ∧
        (∑ i, H.length (f i)) ≤ L} =
      {X | 0 < T.orbitSum o (sumLengthTest r L) X} := by
    ext X
    exact orbit_length_exists_iff_positive T o L X
  rw [he]
  exact measurableSet_lt measurable_const
    (MI.orbitSum_measurable o _ (sumLengthTest_measurable r L))

theorem common_boundary_competing_event_measurable
    (MI : MirzakhaniIntegration G H T) (g n : ℕ) (u : ℝ) :
    MeasurableSet (twoSideCompetingEvent T g n u) := by
  have he : twoSideCompetingEvent T g n u =
      ⋃ r : ℕ, ⋃ hr : 0 < r, ⋃ o : TwoSideOrbit T g n r,
        {X | ¬(r = 1 ∧ (twoSideAllocation T hr o).1.val = 0) ∧
          ∃ f : Fin r → H.Primitive g n X, T.orbitMem o.val X f ∧
            (∑ i, H.length (f i)) ≤ 2 * Real.pi * u *
              min (orbitSideComplexity T hr o 0 : ℝ) (orbitSideComplexity T hr o 1 : ℝ)} := by
    ext X
    simp only [twoSideCompetingEvent, mem_ofPred_eq, mem_iUnion]
  rw [he]
  apply MeasurableSet.iUnion
  intro r
  apply MeasurableSet.iUnion
  intro hr
  apply MeasurableSet.iUnion
  intro o
  by_cases hbad : r = 1 ∧ (twoSideAllocation T hr o).1.val = 0
  · simp [hbad]
  · simpa only [hbad, not_false_eq_true, true_and] using orbit_length_exists_measurable T MI o.val
      (2 * Real.pi * u * min (orbitSideComplexity T hr o 0 : ℝ)
        (orbitSideComplexity T hr o 1 : ℝ))

theorem actual_common_boundary_event_measurable
    (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (MI : MirzakhaniIntegration G H T) (g n : ℕ) (u : ℝ) :
    MeasurableSet (actualTwoSideCompetingEvent A T g n u) := by
  rw [actual_twoSide_event_eq A T Cuts]
  exact common_boundary_competing_event_measurable T MI g n u

end WP.V5.CommonBoundary
