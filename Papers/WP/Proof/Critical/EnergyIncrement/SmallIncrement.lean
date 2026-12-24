import Papers.WP.Proof.Critical.EnergyIncrement.CountDifference

/-! A physical source buffer is selected BEFORE every critical cusp
sequence. Actual spectral deficit/L1 matching is not assumed or proved here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.EnergyIncrement
open Set Filter MeasureTheory WP.External
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.LocalizedLowerCount
open scoped _root_.Topology ENNReal
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
include MI

theorem original_energy_increment_small_before_all_sequences
    (hE : ModelEnergyRange) (c : ℝ) (hc : 0≤c)
    (t : ℝ) (ht0 : 0<t) (ht : t<1/4) (ε : ℝ) (hε : 0<ε) :
    ∃η : ℝ,0<η ∧ η<t ∧
      energyIntensity c hE {e : ActualOperator.LowEnergy | t-η<e.val ∧ e.val≤t}≤
        ENNReal.ofReal ε ∧
      ∀n : ℕ→ℕ,Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c) →
        ∀ᶠg in atTop,(∫⁻X : G.Moduli g (n g) (fun _ => 0),
          ((pantsEnergyCount H X t-pantsEnergyCount H X (t-η):ℕ):ℝ≥0∞)
            ∂wpProbability G g (n g))≤ENNReal.ofReal ε := by
  have hmass := (shrinking_energy_interval_mass_tendsto_zero c hE t ht0 ht).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  have hpos : ∀ᶠη : ℝ in 𝓝[>] (0:ℝ),0<η := self_mem_nhdsWithin
  have hlt : ∀ᶠη : ℝ in 𝓝[>] (0:ℝ),η<t :=
    (eventually_lt_nhds ht0).filter_mono nhdsWithin_le_nhds
  obtain ⟨η,hm,hη0,hηt⟩ := (hmass.and (hpos.and hlt)).exists
  refine ⟨η,hη0,hηt,hm.le,?_⟩
  intro n hn
  have h := literal_energy_count_difference_mean_tendsto H T MI hE c hc n hn
    (t-η) t (by linarith) ht
  exact (h.eventually (gt_mem_nhds hm)).mono (fun _ hx => hx.le)

end WP.V5.Stage1.EnergyIncrement
