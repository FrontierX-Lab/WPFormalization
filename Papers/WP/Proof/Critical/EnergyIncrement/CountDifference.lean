import Papers.WP.Proof.Critical.EnergyIncrement.PrefixContinuity
import Papers.WP.Proof.Critical.PantsUI.EnergyMean
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-! Actual source energy-count differences. Finite expectation is derived
eventually from the proved prefix mean, never assumed as a new input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.EnergyIncrement
open Set Filter MeasureTheory WP.External
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.GoodPantsLowerCount WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Stage1.PantsEnergy WP.V5.Stage1.PantsUI
open scoped _root_.Topology ENNReal
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)

theorem literal_energyCount_mono {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (a b : ℝ) (hab : a≤b) (hb : b<1/4) :
    pantsEnergyCount H X a ≤ pantsEnergyCount H X b := by
  by_cases hb0 : 0<b
  · let _ := pantsEnergyCount_finite H X b hb0 hb
    let f : {γ : H.Primitive g n X // modelEnergy (H.length γ)≤a ∧
        ∃U : Finset (Fin n),H.planarSide γ=some U ∧ U.card=2} →
        {γ : H.Primitive g n X // modelEnergy (H.length γ)≤b ∧
        ∃U : Finset (Fin n),H.planarSide γ=some U ∧ U.card=2} :=
      fun γ => ⟨γ.val,γ.property.1.trans hab,γ.property.2⟩
    have hf : Function.Injective f := by
      intro x y h
      have hv := congrArg (fun γ : {γ : H.Primitive g n X // modelEnergy (H.length γ)≤b ∧
        ∃U : Finset (Fin n),H.planarSide γ=some U ∧ U.card=2} => γ.val) h
      change x.val=y.val at hv
      exact Subtype.ext hv
    exact Nat.card_le_card_of_injective f hf
  · rw [pantsEnergyCount_nonpositive H X a (hab.trans (le_of_not_gt hb0)),
      pantsEnergyCount_nonpositive H X b (le_of_not_gt hb0)]

variable (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
include MI

theorem literal_energy_count_difference_mean_tendsto
    (hE : ModelEnergyRange) (c : ℝ) (hc : 0≤c) (n : ℕ→ℕ)
    (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (a b : ℝ) (hab : a≤b) (hb : b<1/4) :
    Tendsto (fun g => ∫⁻X : G.Moduli g (n g) (fun _ => 0),
      ((pantsEnergyCount H X b-pantsEnergyCount H X a:ℕ):ℝ≥0∞)
        ∂wpProbability G g (n g)) atTop
      (𝓝 (energyIntensity c hE {e : ActualOperator.LowEnergy | a<e.val ∧ e.val≤b})) := by
  have ha := hab.trans_lt hb
  have hfa := literal_energy_count_mean_tendsto T MI hE c hc n hn a ha
  have hfb := literal_energy_count_mean_tendsto T MI hE c hc n hn b hb
  have hfin : ∀ᶠg in atTop,(∫⁻X : G.Moduli g (n g) (fun _ => 0),
      (pantsEnergyCount H X a:ℝ≥0∞) ∂wpProbability G g (n g))<⊤ :=
    hfa.eventually (gt_mem_nhds (energy_prefix_finite c hE a ha))
  have hd := ENNReal.Tendsto.sub hfb hfa (Or.inl (energy_prefix_finite c hE b hb).ne)
  rw [← energy_interval_eq_prefix_sub c hE a b hab hb] at hd
  apply hd.congr'
  filter_upwards [hfin] with g hg
  have hm : AEMeasurable (fun X : G.Moduli g (n g) (fun _ => 0) =>
      (pantsEnergyCount H X a:ℝ≥0∞)) (wpProbability G g (n g)) :=
    ((measurable_of_countable (fun N : ℕ => (N:ℝ≥0∞))).comp
    (pantsEnergyCount_measurable_below_quarter H a ha (g:=g) (n:=n g))).aemeasurable
  simp_rw [ENNReal.natCast_sub]
  symm
  exact lintegral_sub' hm hg.ne (Eventually.of_forall (fun X => by
    change (pantsEnergyCount H X a:ℝ≥0∞) ≤ (pantsEnergyCount H X b:ℝ≥0∞)
    exact_mod_cast literal_energyCount_mono H X a b hab hb))

end WP.V5.Stage1.EnergyIncrement
