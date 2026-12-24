import Papers.WP.Proof.Critical.OriginalIntersections.Whole
import Papers.WP.Proof.Critical.CriticalSpectrumBadEvents

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
open scoped ENNReal Topology
namespace WP.V5.Stage1.AllPantsNeighborhood
open Set MeasureTheory Filter WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry WP.Critical
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}

/-- Original short-pants waist intersections are excluded by an actual
measurable event with the source half-power rate. The proved original I.3
producer is consumed, not postulated as a source field. -/
theorem original_short_pants_intersection_envelope
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,z} G H)
    (AC:AmbientCurveCompatibility A T)(Cuts:ActualCutRealizationData A T AC.complete_domain)
    (MI:MirzakhaniIntegration G H T)(S:ℝ)(hS:0≤S)(c:ℝ)(hc:0<c) :
    ∃C:ℝ,0<C ∧ ∀n:ℕ→ℕ,Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c)→
      ∃E:(g:ℕ)→Set (G.Moduli g (n g) (fun _=>0)),∀ᶠg in atTop,
        MeasurableSet (E g) ∧ (wpProbability G g (n g)) (E g)≤ENNReal.ofReal (C*(g:ℝ)^(-1/2:ℝ)) ∧
        ∀X:G.Moduli g (n g) (fun _=>0),X∉E g→¬HasIntersectingShortPants T S X := by
  obtain ⟨C,hC,hMajor⟩:=OriginalIntersections.original_intersecting_majorant A T AC Cuts MI 2 S hS c hc
  refine ⟨C,hC,?_⟩
  intro n hn
  obtain ⟨M,hM⟩:=hMajor n hn
  let E:(g:ℕ)→Set (G.Moduli g (n g) (fun _=>0)):=fun g=>
    toMeasurable (wpProbability G g (n g)) {X|1≤M g X}
  refine ⟨E,?_⟩
  filter_upwards [hM] with g hm
  refine ⟨measurableSet_toMeasurable _ _,?_,?_⟩
  · change (wpProbability G g (n g)) (toMeasurable _ {X|1≤M g X})≤_
    rw [measure_toMeasurable]
    have hMarkov:=meas_ge_le_lintegral_div hm.1 (by norm_num:(1:ENNReal)≠0) (by norm_num:(1:ENNReal)≠⊤)
    have hMarkov':(wpProbability G g (n g)) {X|1≤M g X}≤∫⁻X,M g X ∂wpProbability G g (n g):=by
      simpa only [div_one] using hMarkov
    exact hMarkov'.trans hm.2.2
  · intro X hX hBad
    apply hX
    exact subset_toMeasurable (wpProbability G g (n g)) {X|1≤M g X}
      ((one_le_allShortIntersecting_count_of_pants_bad T S X hBad).trans (hm.2.1 X))

end WP.V5.Stage1.AllPantsNeighborhood
