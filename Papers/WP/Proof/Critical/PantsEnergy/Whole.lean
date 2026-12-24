import Papers.WP.Proof.Critical.PantsEnergy.Intensity

/-! Pure source statement. The energy range certificate and random measures
are CONCLUSIONS, with a literal atom-by-atom identity. Their construction and
the published scalar inputs remain in the proof, rather than in the TYPE. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.PantsEnergy
open Set Filter MeasureTheory WP.Probability WP.RandomGeometry WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.GoodPantsLowerCount
open scoped _root_.Topology NNReal ENNReal
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ}

lemma pantsEnergyPointMeasure_aemeasurable (μ : Measure (G.Moduli g n (fun _ => 0))) :
    AEMeasurable (pantsEnergyPointMeasure H) μ := by
  let _ : SecondCountableTopology (PointMeasure ℝ≥0) :=
    (pointMeasure_vague_metrizable_secondCountable ℝ≥0).2
  have hm (b : ℝ≥0) : AEMeasurable (fun X : G.Moduli g n (fun _ => 0) =>
      (planarLengthPointMeasure H X 1 (by norm_num) 2).count ℝ≥0 (nnrealPrefixWindow b)) μ := by
    have he (X : G.Moduli g n (fun _ => 0)) :
        (planarLengthPointMeasure H X 1 (by norm_num) 2).count ℝ≥0 (nnrealPrefixWindow b)=
          H.pantsCount X b := by
      apply Nat.cast_injective (R := ℝ≥0∞)
      rw [← PointMeasure.count_spec]
      change (planarLengthPointMeasure H X 1 (by norm_num) 2).toMeasure (Iic b)=_
      rw [planarLengthPointMeasure_Iic]
      simp only [div_one]
      rfl
    simp_rw [he]
    exact (H.measurable_pantsCount (b:ℝ)).aemeasurable
  exact energyPointMeasure_continuous.measurable.comp_aemeasurable
    (CountReconstruction.nnreal_aemeasurable_of_prefix_counts μ _ hm)

lemma pantsEnergyPointMeasure_atoms (X : G.Moduli g n (fun _ => 0))
    (hE : ModelEnergyRange) :
    (pantsEnergyPointMeasure H X).toMeasure=
      Measure.sum (fun γ : {γ : H.Primitive g n X //
        ∃U : Finset (Fin n),H.planarSide γ=some U ∧ U.card=2} =>
        Measure.dirac (waistToEnergy hE ⟨H.length γ.val,H.length_pos γ.val⟩)) := by
  change Measure.map energyHomeomorph (Measure.sum (fun γ :
    {γ : H.Primitive g n X // ∃U : Finset (Fin n),H.planarSide γ=some U ∧ U.card=2} =>
      Measure.dirac (Real.toNNReal (1*H.length γ.val))))=_
  rw [Measure.map_sum energyHomeomorph.continuous.measurable.aemeasurable]
  apply congrArg Measure.sum
  funext γ
  rw [Measure.map_dirac' energyHomeomorph.continuous.measurable]
  congr 1
  apply Subtype.ext
  change modelEnergy ((Real.toNNReal (1*H.length γ.val) : ℝ≥0):ℝ)=modelEnergy (H.length γ.val)
  rw [one_mul,Real.coe_toNNReal _ (H.length_pos γ.val).le]

/-- The paper's waist-energy process on the ORIGINAL [0,1/4), with the
ORIGINAL intensity energyIntensity and ALL physical multiplicities. The
literal sum identity uniquely identifies every random measure. No spectral
process, PPP law, moment, limit, or result certificate is a premise. -/
theorem original_literal_waist_energy_PPP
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
        (∀ g X,(Ξ g X).toMeasure {⟨0,by norm_num⟩}=0) ∧
        (∀ g,AEMeasurable (Ξ g) (wpProbability G g (n g))) ∧
        (let _ := hν
         ∃ Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
           IsPoissonPointProcessLaw ActualOperator.LowEnergy (energyIntensity c hE) Q ∧
           LawConverges (fun g => wpProbability G g (n g)) Ξ Q id) := by
  let hE : ModelEnergyRange := modelEnergy_range
  let hν := original_energyIntensity_finiteOnCompacts c hE
  refine ⟨hE,hν,fun _ X => pantsEnergyPointMeasure H X,
    fun _ X => pantsEnergyPointMeasure_atoms H X hE,
    fun _ X => pantsEnergyPointMeasure_zero H X,
    fun _ => pantsEnergyPointMeasure_aemeasurable H _,?_⟩
  obtain ⟨Q,hQ,hweak⟩ := original_waist_energy_process_limit H A T AC Cuts MI RG c hc n hn
  refine ⟨Q,?_,hweak⟩
  intro d B hd
  have hr := congrArg (fun ν : Measure ActualOperator.LowEnergy =>
    fun i : Fin d => (ν (B i).carrier).toNNReal) (pushedWaistIntensity_eq_original c hE)
  change windowRates ActualOperator.LowEnergy (pushedWaistIntensity c) B=
    windowRates ActualOperator.LowEnergy (energyIntensity c hE) B at hr
  rw [← hr]
  exact hQ d B hd

end WP.V5.Stage1.PantsEnergy
