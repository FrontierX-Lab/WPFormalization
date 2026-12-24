import Papers.WP.Proof.Spectral.CriticalMatching.OneSidedDeficit.ActualDeficit
import Papers.WP.Proof.Critical.PantsUI.Tails
import Papers.WP.Proof.Critical.EnergyIncrement.SmallIncrement

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT
namespace WP.V5.Stage1.ActualSpectralDeficit
open Set MeasureTheory Filter WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount
open scoped ENNReal _root_.Topology
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc₀:CompleteAmbient A}
  {B₀:SourceBundle A hc₀}{W₀:ClassicalWPSource B₀}

/-- The one-sided term of the actual spectral matching argument vanishes.
All actual lower-count probabilities, full pants L1 tails and small-window
increment expectations are supplied by proved SAME-source producers. No
actual mean, eta identity, point law or desired UI/matching field is assumed.
The original eventual noncompactness and full `(0,t]` operator are retained. -/
theorem actual_one_sided_deficit_tendsto_zero
    (D₀:ClassicalBorderedSlices W₀)(F₀:ActualFunnelFamily)
    (T:MulticurveTopology.{u,v,w,uT} G H)(AC:AmbientCurveCompatibility A T)
    (Cuts:ActualCutRealizationData A T AC.complete_domain)(MI:MirzakhaniIntegration G H T)
    (hGraph:SourceGraphCertificates W₀)(R:SpectralClassicalRegularity W₀ hGraph)
    (n:ℕ→ℕ)(c:ℝ)(hc:0 < c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (hnc:∀ᶠg in atTop,∀(hs:WP.Stable g (n g))(X:G.Moduli g (n g) (fun _=>0)),
      ¬IsCompact (univ:Set (ActualPDE.Surface (sourceLift W₀ g (n g) hs X).group)))
    (t:ℝ)(ht0:0 < t)(ht4:t < 1/4) :
    Tendsto (fun g=>∫⁻X:G.Moduli g (n g) (fun _=>0),
      sourceCountDeficit W₀ hGraph R g (n g) t X ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  by_cases htop:ε=⊤
  · exact Eventually.of_forall (fun _=>htop ▸ le_top)
  let δ:ℝ:=ε.toReal/3
  have hδ:0 < δ:=div_pos (ENNReal.toReal_pos hε.ne' htop) (by norm_num)
  have hδENN:0 < ENNReal.ofReal δ:=ENNReal.ofReal_pos.mpr hδ
  obtain ⟨K,hUI⟩:=PantsUI.literal_energy_counts_asymptotic_uniform_integrability
    A T AC Cuts MI t ht4 c hc δ hδ
  have hE:ModelEnergyRange:=modelEnergy_range
  obtain ⟨η,hη0,hηt,_hmass,hInc⟩:=EnergyIncrement.original_energy_increment_small_before_all_sequences
    H T MI hE c hc.le t ht0 ht4 δ hδ
  have hBad:=localized_lower_count_failure_tendsto_zero D₀ F₀ T AC Cuts MI hGraph R n c hc hn hnc
    t η hη0 hηt ht4
  have hCap:Tendsto (fun g=>(K:ENNReal)*(wpProbability G g (n g))
      {X | ¬(pantsEnergyCount H X (t-η):ENNReal) ≤ sourcePositiveCount W₀ hGraph R g (n g) t X})
      atTop (𝓝 0):=by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hBad
      (Or.inr (show (K:ENNReal) ≠ ⊤ from ENNReal.natCast_ne_top K))
  have hSmall:∀ᶠg in atTop,(K:ENNReal)*(wpProbability G g (n g))
      {X | ¬(pantsEnergyCount H X (t-η):ENNReal) ≤ sourcePositiveCount W₀ hGraph R g (n g) t X}
      ≤ ENNReal.ofReal δ:=ENNReal.tendsto_nhds_zero.1 hCap _ hδENN
  filter_upwards [hUI n hn,hInc n hn,hSmall] with g hui hinc hsmall
  have hZ:=pantsEnergyCount_measurable H t ht0 ht4 (g:=g) (n:=n g)
  have hZa:=pantsEnergyCount_measurable H (t-η) (by linarith) (by linarith) (g:=g) (n:=n g)
  have hm:MeasurableSet {X:G.Moduli g (n g) (fun _=>0) |
      ¬(pantsEnergyCount H X (t-η):ENNReal) ≤ sourcePositiveCount W₀ hGraph R g (n g) t X}:=by
    apply MeasurableSet.compl
    exact measurableSet_le ((measurable_of_countable (fun k:ℕ=>(k:ENNReal))).comp hZa)
      (sourcePositiveCount_measurable W₀ hGraph R g (n g) t)
  have hbudget:=deficit_lintegral_budget (wpProbability G g (n g))
    (fun X=>pantsEnergyCount H X t) (fun X=>pantsEnergyCount H X (t-η))
    (sourcePositiveCount W₀ hGraph R g (n g) t) hZ hZa hm K
  calc
    _ ≤ _:=hbudget
    _ ≤ ENNReal.ofReal δ+(ENNReal.ofReal δ+ENNReal.ofReal δ):=
      add_le_add hinc (add_le_add hsmall (hui t le_rfl K le_rfl).2)
    _ = ε:=by
      rw [←ENNReal.ofReal_add hδ.le hδ.le,←ENNReal.ofReal_add hδ.le (by positivity)]
      have hd:δ+(δ+δ)=ε.toReal:=by dsimp only [δ];ring
      rw [hd,ENNReal.ofReal_toReal htop]

end WP.V5.Stage1.ActualSpectralDeficit
