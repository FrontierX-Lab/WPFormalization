import Papers.WP.Proof.Critical.PantsUI.Tails
import Papers.WP.Proof.Critical.PantsEnergy.Intensity

/-! The SOURCE energy prefix means converge to the ORIGINAL beta-pushforward
intensity, including the zero endpoint and c=0. This is not a spectral mean. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.PantsUI
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Critical WP.Probability
open WP.V5.Stage1.PantsTrimming WP.V5.Stage1.PantsEnergy
open WP.V5.Stage1.GoodPantsLowerCount WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology NNReal ENNReal
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}

lemma original_energy_prefix_nonpositive (c : ℝ) (hE : ModelEnergyRange)
    (a : ℝ) (ha : a≤0) :
    energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤a}=0 := by
  have hsub : {e : ActualOperator.LowEnergy | e.val≤a} ⊆ {⟨0,by norm_num⟩} := by
    intro e he
    exact Subtype.ext (le_antisymm (he.trans ha) e.property.1)
  have _ := original_energyIntensity_nullSingleton c hE
  exact le_antisymm ((measure_mono hsub).trans_eq (measure_singleton _)) bot_le

lemma original_energy_prefix_mass (c : ℝ) (hE : ModelEnergyRange)
    (a S : ℝ) (hS : 0≤S)
    (hcut : ∀s : ℝ,0 ≤ s → (modelEnergy s ≤ a ↔ s ≤ S)) :
    energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤a}=
      ENNReal.ofReal (mass c S) := by
  rw [← pushedWaistIntensity_eq_original c hE]
  change ((criticalPantsLengthIntensity c).map energyHomeomorph)
    {e : ActualOperator.LowEnergy | e.val≤a}=_
  rw [energyHomeomorph.measurableEmbedding.map_apply]
  have he : energyHomeomorph ⁻¹' {e : ActualOperator.LowEnergy | e.val≤a}=Iic (⟨S,hS⟩:ℝ≥0) := by
    ext s
    exact hcut s s.property
  rw [he,criticalPantsLengthIntensity,nonnegativeIntensity_apply]
  have hi : NNReal.toReal '' Iic (⟨S,hS⟩:ℝ≥0)=Icc (0:ℝ) S := by
    ext s
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t.property,ht⟩
    · intro hs
      exact ⟨⟨s,hs.1⟩,hs.2,rfl⟩
  rw [hi,surviving_criticalIntensity_apply c _ measurableSet_Icc S subset_rfl,
    integral_Icc_eq_integral_Ioc]
  rfl

theorem literal_energy_count_mean_tendsto
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (hE : ModelEnergyRange) (c : ℝ) (hc : 0≤c) (n : ℕ→ℕ)
    (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (a : ℝ) (ha4 : a<1/4) :
    Tendsto (fun g => ∫⁻X : G.Moduli g (n g) (fun _ => 0),
      (pantsEnergyCount H X a:ℝ≥0∞) ∂wpProbability G g (n g)) atTop
      (𝓝 (energyIntensity c hE {e : ActualOperator.LowEnergy | e.val≤a})) := by
  by_cases ha : 0<a
  · obtain ⟨S,hS,_hSa,hcut⟩ := modelEnergy_prefix_cutoff a ha ha4
    rw [original_energy_prefix_mass c hE a S hS.le hcut]
    simp_rw [pantsEnergyCount_eq_prefix H _ a S hcut]
    exact pantsCount_mean_tendsto T MI n c hc hn S hS.le
  · rw [original_energy_prefix_nonpositive c hE a (le_of_not_gt ha)]
    simp_rw [pantsEnergyCount_nonpositive H _ a (le_of_not_gt ha),Nat.cast_zero,lintegral_zero]
    exact tendsto_const_nhds

end WP.V5.Stage1.PantsUI
