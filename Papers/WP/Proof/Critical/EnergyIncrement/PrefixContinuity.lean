import Papers.WP.Proof.Critical.ModelEnergyGap.GapVoid
import Papers.WP.Proof.Critical.ModelEnergyGap.Mass
import Papers.WP.Proof.Critical.PantsEnergy.Intensity

/-! Actual original-intensity prefix continuity and shrinking energy windows.
All chosen beta-chart certificates remain inside proofs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.EnergyIncrement
open Set Filter MeasureTheory WP.Probability
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PantsEnergy WP.V5.Stage1.PantsTrimming WP.V5.Stage1.PantsUI
open WP.V5.Stage1.ModelGap
open scoped _root_.Topology ENNReal NNReal

theorem energy_prefix_finite (c : ℝ) (hE : ModelEnergyRange) (a : ℝ) (ha : a<1/4) :
    energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤a}<⊤ := by
  have _ := original_energyIntensity_finiteOnCompacts c hE
  exact window_measure_lt_top ActualOperator.LowEnergy (energyIntensity c hE) (lowPrefixWindow a ha)

theorem energy_prefix_toReal_continuous (c : ℝ) (hE : ModelEnergyRange) :
    Continuous (fun t : ActualOperator.LowEnergy =>
      (energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤t.val}).toReal) := by
  have he (t : ActualOperator.LowEnergy) :
      (energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤t.val}).toReal=
        c^2/(4*Real.pi^2)*(Real.cosh (((energyHomeomorph.symm t:ℝ≥0):ℝ)/2)-1) := by
    have hcut : ∀s : ℝ,0 ≤ s → (modelEnergy s≤t.val ↔ s≤(energyHomeomorph.symm t:ℝ≥0)) := by
      intro s hs
      have hmap : modelEnergy s=(energyHomeomorph ⟨s,hs⟩).val := rfl
      rw [hmap]
      exact energyOrderIso.le_symm_apply.symm
    calc
      _ = (ENNReal.ofReal (mass c (energyHomeomorph.symm t))).toReal :=
        congrArg ENNReal.toReal (original_energy_prefix_mass c hE t.val
          (energyHomeomorph.symm t) (energyHomeomorph.symm t).property hcut)
      _ = mass c (energyHomeomorph.symm t) :=
        ENNReal.toReal_ofReal (mass_nonneg c (energyHomeomorph.symm t))
      _ = _ := physical_mass_closed c (energyHomeomorph.symm t) (energyHomeomorph.symm t).property
  have hc : Continuous (fun t : ActualOperator.LowEnergy =>
      c^2/(4*Real.pi^2)*(Real.cosh (((energyHomeomorph.symm t:ℝ≥0):ℝ)/2)-1)) :=
    continuous_const.mul ((Real.continuous_cosh.comp
      ((NNReal.continuous_coe.comp energyHomeomorph.symm.continuous).div_const 2)).sub continuous_const)
  exact hc.congr (fun t => (he t).symm)

theorem energy_prefix_toReal_continuousAt (c : ℝ) (hE : ModelEnergyRange)
    (t : ℝ) (ht0 : 0<t) (ht : t<1/4) :
    ContinuousAt (fun a : ℝ =>
      (energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤a}).toReal) t := by
  have ho : ContinuousOn (fun a : ℝ =>
      (energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤a}).toReal) (Ico 0 (1/4)) :=
    continuousOn_iff_continuous_domRestrict.mpr (energy_prefix_toReal_continuous c hE)
  exact (ho t ⟨ht0.le,ht⟩).continuousAt (Ico_mem_nhds ht0 ht)

theorem energy_interval_eq_prefix_sub (c : ℝ) (hE : ModelEnergyRange)
    (a b : ℝ) (hab : a≤b) (hb : b<1/4) :
    energyIntensity c hE {e : ActualOperator.LowEnergy | a<e.val ∧ e.val≤b}=
      energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤b}-
        energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤a} := by
  have he : {e : ActualOperator.LowEnergy | a<e.val ∧ e.val≤b}=
      {e : ActualOperator.LowEnergy | e.val≤b}\{e | e.val≤a} := by
    ext e
    simp only [Set.mem_sdiff,mem_ofPred_eq,not_le,and_comm]
  calc
    _ = energyIntensity c hE
        ({e : ActualOperator.LowEnergy | e.val≤b}\{e | e.val≤a}) :=
      congrArg (energyIntensity c hE) he
    _ = _ := measure_sdiff (fun _ he => he.trans hab)
      (measurableSet_le measurable_subtype_coe measurable_const).nullMeasurableSet
      (energy_prefix_finite c hE a (hab.trans_lt hb)).ne

theorem shrinking_energy_interval_mass_tendsto_zero
    (c : ℝ) (hE : ModelEnergyRange) (t : ℝ) (ht0 : 0<t) (ht : t<1/4) :
    Tendsto (fun η : ℝ => energyIntensity c hE
      {e : ActualOperator.LowEnergy | t-η<e.val ∧ e.val≤t}) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hr : Tendsto (fun η : ℝ =>
      (energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤t-η}).toReal)
      (𝓝[>] (0:ℝ))
      (𝓝 ((energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤t}).toReal)) := by
    have hsub : Tendsto (fun η : ℝ => t-η) (𝓝 (0:ℝ)) (𝓝 t) := by
      have hf : Continuous (fun η : ℝ => t-η) := continuous_const.sub continuous_id
      simpa only [sub_zero] using hf.tendsto (0:ℝ)
    exact ((energy_prefix_toReal_continuousAt c hE t ht0 ht).tendsto.comp hsub).mono_left
      nhdsWithin_le_nhds
  have hp : Tendsto (fun η : ℝ =>
      energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤t-η})
      (𝓝[>] (0:ℝ)) (𝓝 (energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤t})) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
    have he := ENNReal.ofReal_toReal (energy_prefix_finite c hE t ht).ne
    have hh : Tendsto (fun η : ℝ => ENNReal.ofReal
        ((energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤t-η}).toReal))
        (𝓝[>] (0:ℝ)) (𝓝 (energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤t})) :=
      he ▸ h
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with η hη
    change 0<η at hη
    exact ENNReal.ofReal_toReal (energy_prefix_finite c hE (t-η) (by linarith [hη])).ne
  have hs := ENNReal.Tendsto.sub tendsto_const_nhds hp
    (Or.inl (energy_prefix_finite c hE t ht).ne)
  have hs0 : Tendsto (fun η : ℝ =>
      energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤t}-
      energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤t-η})
      (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tsub_self (energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤t}) ▸ hs
  apply hs0.congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  change 0<η at hη
  exact (energy_interval_eq_prefix_sub c hE (t-η) t (by linarith [hη]) ht).symm

end WP.V5.Stage1.EnergyIncrement
