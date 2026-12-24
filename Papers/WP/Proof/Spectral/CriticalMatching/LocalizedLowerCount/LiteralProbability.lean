import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.Whole
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalExceptional

/-! The original localized lower-count probability for any critical genus
sequence, on a single WP family and the literal model funnel. -/
noncomputable section
set_option autoImplicit false
universe u v w z

namespace WP.V5.Stage1.LocalizedLowerCount
open Set MeasureTheory Filter WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral.FunnelLongWaist WP.V5.Stage1.ActualSourceNoncompact WP.V5.Stage1.GenusReindex
open WP.V5.Spectral.FunnelEnergyProof
open scoped ENNReal _root_.Topology

/-- The waist count with the bottom of the literal closed operator as its
energy coordinate. It keeps the source's two-cusp side criterion. -/
def literalPantsEnergyCount
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (a : ℝ) : ℕ :=
  Nat.card {γ : H.Primitive g n X //
    actualFunnelEnergy literalFunnelFamily ⟨H.length γ, H.length_pos γ⟩ ≤ a ∧
      ∃ U : Finset (Fin n), H.planarSide γ = some U ∧ U.card = 2}

theorem literal_pants_energy_count_eq
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (a : ℝ) :
    literalPantsEnergyCount H X a = pantsEnergyCount H X a := by
  unfold literalPantsEnergyCount pantsEnergyCount
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun γ => by rw [actual_funnel_spectral_bottom])

/-- The original probability in (15.18) tends to one on arbitrary critical
sequences. Both complete-quotient graphs and eventual noncompactness are
provided on the same source used to define the actual positive count. -/
theorem literal_localized_lower_count_probability
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}
    (D : ClassicalBorderedSlices W)
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain) (MI : MirzakhaniIntegration G H T)
    (R : SpectralClassicalRegularity W (closed_source_graph_certificates W))
    (gs ns : ℕ → ℕ) (c : ℝ) (hreg : CriticalRegime gs ns c)
    (t eta : ℝ) (heta : 0 < eta) (hetat : eta < t) (ht : t < 1 / 4) :
    Tendsto (fun i => (wpProbability G (gs i) (ns i))
      {X | (literalPantsEnergyCount H X (t - eta) : ENNReal) ≤
        sourcePositiveCount W (closed_source_graph_certificates W) R (gs i) (ns i) t X})
      atTop (𝓝 1) := by
  simp_rw [literal_pants_energy_count_eq]
  let hGraph := closed_source_graph_certificates W
  let f (g n : ℕ) := (wpProbability G g n)
    {X | (pantsEnergyCount H X (t - eta) : ENNReal) ≤ sourcePositiveCount W hGraph R g n t X}
  have hreal : Tendsto (fun i => (f (gs i) (ns i)).toReal) atTop (𝓝 1) := by
    apply critical_genus_reindex c hreg.2.1.le (fun g n => (f g n).toReal) 1 ?_ gs ns hreg.1 hreg.2.2
    intro m hm
    have hdiag := localized_lower_count_probability_tendsto_one D literalFunnelFamily T AC Cuts MI hGraph R
      m c hreg.2.1 hm (critical_actual_source_eventually_noncompact W m c hreg.2.1 hm) t eta heta hetat ht
    simpa only [f, Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.continuousAt_toReal (by norm_num : (1 : ENNReal) ≠ ⊤)).tendsto.comp hdiag
  have hprob := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  simp only [ENNReal.ofReal_one] at hprob
  apply hprob.congr'
  filter_upwards [hreg.1.eventually_ge_atTop 3] with i hi
  have hs : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
  let _ := wpProbability_isProbabilityMeasure G (gs i) (ns i) hs (R.uniformRegularity.1 (gs i) (ns i) hs)
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

end WP.V5.Stage1.LocalizedLowerCount
