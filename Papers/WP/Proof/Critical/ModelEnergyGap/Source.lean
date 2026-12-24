import Papers.WP.Proof.Critical.ModelEnergyGap.Distribution
import Papers.WP.Proof.Critical.PantsEnergy.Whole

/-! Original physical waist-source model-gap law. The PPP is supplied by the
actual skeleton producer; it is not a new source field or theorem premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.ModelGap
open Set Filter MeasureTheory WP.Probability WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.CriticalActualGap WP.V5.Stage1.PantsEnergy
open scoped _root_.Topology ENNReal

theorem original_waist_model_gap_law
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (c : ℝ) (hc : 0<c) (n : ℕ→ℕ)
    (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c)) :
    ∃ hE : ModelEnergyRange, ∃ hν : IsFiniteMeasureOnCompacts (energyIntensity c hE),
      ∃ Ξ : (g : ℕ) → G.Moduli g (n g) (fun _ => 0) → PointMeasure ActualOperator.LowEnergy,
        (∀ g X,(Ξ g X).toMeasure=
          Measure.sum (fun γ : {γ : H.Primitive g (n g) X //
            ∃U : Finset (Fin (n g)),H.planarSide γ=some U ∧ U.card=2} =>
            Measure.dirac (waistToEnergy hE ⟨H.length γ.val,H.length_pos γ.val⟩))) ∧
        (let _ := hν
         ∃ Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
           IsPoissonPointProcessLaw ActualOperator.LowEnergy (energyIntensity c hE) Q ∧
           LawConverges (fun g => wpProbability G g (n g))
             (fun g X => firstGap (Ξ g X)) Q firstGap ∧
           (Q : Measure (PointMeasure ActualOperator.LowEnergy))
             {ξ | 0<firstGap ξ ∧ firstGap ξ<1/4}=1 ∧
           ∀t : ℝ,0≤t → t<1/4 →
             (Q : Measure (PointMeasure ActualOperator.LowEnergy)) {ξ | t<firstGap ξ}=
               ENNReal.ofReal (Real.exp (-((energyIntensity c hE)
                 {e : ActualOperator.LowEnergy | e.val≤t}).toReal))) := by
  obtain ⟨hE,hν,Ξ,hAtoms,_hZero,_hMeas,hPQ⟩ :=
    original_literal_waist_energy_PPP H A T AC Cuts MI RG c hc n hn
  let _ := hν
  obtain ⟨Q,hQ,hLaw⟩ := hPQ
  refine ⟨hE,hν,Ξ,hAtoms,Q,hQ,?_,original_model_gap_between_endpoints c hE Q hQ hc,?_⟩
  · exact lawConverges_continuous_map (fun g => wpProbability G g (n g)) Ξ
      (Q : Measure _) id hLaw firstGap firstGap_continuous
  · intro t _ht0 ht
    exact original_model_gap_void c hE Q hQ t ht

end WP.V5.Stage1.ModelGap
