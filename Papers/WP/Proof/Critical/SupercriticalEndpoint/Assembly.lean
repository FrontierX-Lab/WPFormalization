import Papers.WP.Proof.Critical.SupercriticalCommonBoundary.PhysicalSource

/-! Assembly of the three (Q.1) branches on the original WP space.
The deterministic event split uses the exact density of each surface. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.EndpointCuts
open Set MeasureTheory WP.External WP.Critical WP.V5.CompetingCuts WP.V5.CommonBoundary
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open scoped ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)

include AC Cuts in
/-- The probability of the measurable orbit cover is at most the sum
of the three source branch probabilities, without any upper density cutoff. -/
theorem actual_competing_probability_le_branch_sum {g n : ℕ} (hg : 3 ≤ g)
    {u : ℝ} (hu : 0 ≤ u) :
    wpProbability G g n (actualTwoSideCompetingEvent A T g n u) ≤
      wpProbability G g n (allPositiveSourceEvent T g n u) +
        wpProbability G g n (allSmallPlanarSourceEvent T g n u) +
        wpProbability G g n (largeTwoSideEvent T g n ((n : ℝ) / g) u) := by
  have hgr : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hsplit := twoSide_competing_event_split T hg ((n : ℝ) / g) u
    (by rw [div_mul_cancel₀ _ hgr.ne']) hu
  rw [actual_twoSide_event_eq A T Cuts]
  exact (measure_mono hsplit).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))

end WP.V5.EndpointCuts
