import Papers.WP.Proof.Critical.EnergyIncrement.PrefixContinuity
import Papers.WP.Proof.Critical.PantsUI.EnergyMean

/-! Right continuity buffers for the ORIGINAL energy intensity and literal
model counts. The same u is chosen before ALL critical cusp sequences.
This does not identify an actual spectral upper mean. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.EnergyRightBuffer
open Set Filter MeasureTheory WP.External
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.EnergyIncrement WP.V5.Stage1.PantsUI
open WP.V5.Stage1.LocalizedLowerCount
open scoped _root_.Topology ENNReal

theorem original_energy_prefix_right_buffer
    (c : ℝ) (hE : ModelEnergyRange) (t : ℝ) (ht0 : 0<t) (ht : t<1/4)
    (ε : ℝ) (hε : 0<ε) :
    ∃u : ℝ,t<u ∧ u<1/4 ∧
      energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤u}<
        energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤t}+ENNReal.ofReal ε := by
  have hmargin : (energyIntensity c hE
      {e : ActualOperator.LowEnergy | e.val≤t}).toReal <
      (energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤t}).toReal+ε := by
    exact lt_add_of_pos_right _ hε
  have hcdf : ∀ᶠu : ℝ in 𝓝[>] t,
      (energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤u}).toReal<
        (energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤t}).toReal+ε :=
    ((energy_prefix_toReal_continuousAt c hE t ht0 ht).tendsto.eventually
    (gt_mem_nhds hmargin)).filter_mono nhdsWithin_le_nhds
  have hgt : ∀ᶠu : ℝ in 𝓝[>] t,t<u := self_mem_nhdsWithin
  have hlt : ∀ᶠu : ℝ in 𝓝[>] t,u<1/4 :=
    (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,hu,hut,huq⟩ := (hcdf.and (hgt.and hlt)).exists
  refine ⟨u,hut,huq,?_⟩
  calc
    _ = ENNReal.ofReal ((energyIntensity c hE
        {e : ActualOperator.LowEnergy | e.val≤u}).toReal) :=
      (ENNReal.ofReal_toReal (energy_prefix_finite c hE u huq).ne).symm
    _ < ENNReal.ofReal ((energyIntensity c hE
        {e : ActualOperator.LowEnergy | e.val≤t}).toReal+ε) :=
      (ENNReal.ofReal_lt_ofReal_iff
        (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε)).mpr hu
    _ = ENNReal.ofReal ((energyIntensity c hE
        {e : ActualOperator.LowEnergy | e.val≤t}).toReal)+ENNReal.ofReal ε :=
      ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le
    _ = _ := congrArg (fun x : ℝ≥0∞ => x+ENNReal.ofReal ε)
      (ENNReal.ofReal_toReal (energy_prefix_finite c hE t ht).ne)

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
include MI

theorem original_right_buffer_mean_before_all_sequences
    (hE : ModelEnergyRange) (c : ℝ) (hc : 0≤c)
    (t : ℝ) (ht0 : 0<t) (ht : t<1/4) (ε : ℝ) (hε : 0<ε) :
    ∃u : ℝ,t<u ∧ u<1/4 ∧
      energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤u}≤
        energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤t}+ENNReal.ofReal ε ∧
      ∀n : ℕ→ℕ,Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c) →
        ∀ᶠg in atTop,(∫⁻X : G.Moduli g (n g) (fun _ => 0),
          (pantsEnergyCount H X u:ℝ≥0∞) ∂wpProbability G g (n g))≤
          energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤t}+ENNReal.ofReal ε := by
  obtain ⟨u,hut,huq,hm⟩ := original_energy_prefix_right_buffer c hE t ht0 ht ε hε
  refine ⟨u,hut,huq,hm.le,?_⟩
  intro n hn
  have h := literal_energy_count_mean_tendsto T MI hE c hc n hn u huq
  exact (h.eventually (gt_mem_nhds hm)).mono (fun _ hx => hx.le)

end WP.V5.Stage1.EnergyRightBuffer
