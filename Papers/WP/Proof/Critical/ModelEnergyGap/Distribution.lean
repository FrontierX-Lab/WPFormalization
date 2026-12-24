import Papers.WP.Proof.Critical.ModelEnergyGap.GapVoid
import Papers.WP.Proof.Critical.ModelEnergyGap.Mass

/-! ANY genuine PPP at the ORIGINAL beta-pushforward intensity has the
paper's literal capped first-gap law and lies strictly between both endpoints. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.ModelGap
open Set Filter MeasureTheory WP.Probability
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.CriticalActualGap WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Stage1.PantsTrimming WP.V5.Stage1.PantsUI WP.V5.Stage1.LocalizedLowerCount
open scoped _root_.Topology ENNReal

variable (c : ℝ) (hE : ModelEnergyRange)
  [hν : IsFiniteMeasureOnCompacts (energyIntensity c hE)]
  (Q : ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy))
  (hQ : IsPoissonPointProcessLaw ActualOperator.LowEnergy (energyIntensity c hE) Q)
include hQ

theorem original_model_gap_void (t : ℝ) (ht : t<1/4) :
    (Q : Measure (PointMeasure ActualOperator.LowEnergy)) {ξ | t<firstGap ξ}=
      ENNReal.ofReal (Real.exp (-((energyIntensity c hE)
        {e : ActualOperator.LowEnergy | e.val≤t}).toReal)) :=
  genuine_PPP_firstGap_void _ Q hQ t ht

theorem original_model_gap_physical_formula (S : ℝ) (hS : 0≤S) :
    (Q : Measure (PointMeasure ActualOperator.LowEnergy)) {ξ | modelEnergy S<firstGap ξ}=
      ENNReal.ofReal (Real.exp (-(c^2/(4*Real.pi^2)*(Real.cosh (S/2)-1)))) := by
  rw [original_model_gap_void c hE Q hQ _ (modelEnergy_below_quarter S),
    original_energy_prefix_at_waist c hE S hS,ENNReal.toReal_ofReal (mass_nonneg c S),
    physical_mass_closed c S hS]

theorem original_model_gap_between_endpoints (hc : 0<c) :
    (Q : Measure (PointMeasure ActualOperator.LowEnergy))
      {ξ | 0<firstGap ξ ∧ firstGap ξ<1/4}=1 := by
  have hpos : (Q : Measure (PointMeasure ActualOperator.LowEnergy)) {ξ | 0<firstGap ξ}=1 := by
    rw [original_model_gap_void c hE Q hQ 0 (by norm_num),
      original_energy_prefix_nonpositive c hE 0 le_rfl]
    norm_num
  have hupperzero : (Q : Measure (PointMeasure ActualOperator.LowEnergy)) {ξ | (1/4:ℝ)≤firstGap ξ}=0 := by
    have hle (k : ℕ) :
        (Q : Measure (PointMeasure ActualOperator.LowEnergy)) {ξ | (1/4:ℝ)≤firstGap ξ}≤
          ENNReal.ofReal (Real.exp (-mass c k)) := by
      have hs : {ξ : PointMeasure ActualOperator.LowEnergy | (1/4:ℝ)≤firstGap ξ} ⊆
          {ξ | modelEnergy k<firstGap ξ} :=
        fun _ hξ => (modelEnergy_below_quarter k).trans_le hξ
      have hbound := measure_mono (μ:=(Q : Measure (PointMeasure ActualOperator.LowEnergy))) hs
      rw [original_model_gap_void c hE Q hQ _ (modelEnergy_below_quarter k),
        original_energy_prefix_at_waist c hE k (by positivity),
        ENNReal.toReal_ofReal (mass_nonneg c k)] at hbound
      exact hbound
    exact le_antisymm (ge_of_tendsto' (physical_void_tendsto_zero c hc) hle) bot_le
  have hmp : MeasurableSet {ξ : PointMeasure ActualOperator.LowEnergy | 0<firstGap ξ} :=
    measurableSet_lt measurable_const firstGap_measurable
  have hmu : MeasurableSet {ξ : PointMeasure ActualOperator.LowEnergy | firstGap ξ<1/4} :=
    measurableSet_lt firstGap_measurable measurable_const
  have hpa : ∀ᵐξ ∂(Q : Measure (PointMeasure ActualOperator.LowEnergy)),0<firstGap ξ :=
    (ae_iff_measure_eq hmp.nullMeasurableSet).mpr (by simpa only [measure_univ] using hpos)
  have hua : ∀ᵐξ ∂(Q : Measure (PointMeasure ActualOperator.LowEnergy)),firstGap ξ<1/4 := by
    apply ae_iff.mpr
    simpa only [not_lt] using hupperzero
  have hmb : MeasurableSet {ξ : PointMeasure ActualOperator.LowEnergy |
      0<firstGap ξ ∧ firstGap ξ<1/4} := hmp.inter hmu
  have h : (Q : Measure (PointMeasure ActualOperator.LowEnergy))
      {ξ | 0<firstGap ξ ∧ firstGap ξ<1/4}=
        (Q : Measure (PointMeasure ActualOperator.LowEnergy)) univ :=
    (ae_iff_measure_eq hmb.nullMeasurableSet).mp (hpa.and hua)
  simpa only [measure_univ] using h

/-- Original inverse-beta normalization, with its UNIQUE actual nonnegative
physical waist; t=0 is included and produces S=0. -/
theorem original_model_gap_inverse_beta_formula (t : ℝ) (ht0 : 0≤t) (ht : t<1/4) :
    ∃ S : ℝ,0≤S ∧ modelEnergy S=t ∧
      (∀s : ℝ,0 ≤ s → modelEnergy s=t → s=S) ∧
      (Q : Measure (PointMeasure ActualOperator.LowEnergy)) {ξ | t<firstGap ξ}=
        ENNReal.ofReal (Real.exp (-(c^2/(4*Real.pi^2)*(Real.cosh (S/2)-1)))) := by
  have hex : ∃S : ℝ,0≤S ∧ modelEnergy S=t := by
    by_cases h : 0<t
    · obtain ⟨S,hS,hSt,_hcut⟩ := modelEnergy_prefix_cutoff t h ht
      exact ⟨S,hS.le,hSt⟩
    · have htzero : t=0 := le_antisymm (le_of_not_gt h) ht0
      exact ⟨0,le_rfl,modelEnergy_at_zero.trans htzero.symm⟩
  obtain ⟨S,hS,hSt⟩ := hex
  refine ⟨S,hS,hSt,?_,?_⟩
  · intro s hs hst
    exact modelEnergy_strictMonoOn.injOn hs hS (hst.trans hSt.symm)
  · rw [← hSt]
    exact original_model_gap_physical_formula c hE Q hQ S hS

end WP.V5.Stage1.ModelGap
