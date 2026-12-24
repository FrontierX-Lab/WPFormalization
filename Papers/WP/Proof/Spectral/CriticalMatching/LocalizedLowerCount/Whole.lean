import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.CatalogueCount
import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.SpectralCount
import Papers.WP.Proof.Critical.ActualPantsNeighborhoods.Whole
import Papers.WP.Proof.Critical.PantsTrimming.Trimming

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT
namespace WP.V5.Stage1.LocalizedLowerCount
open WP.Critical
open Set MeasureTheory Filter WP.RandomGeometry WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Task2.CriticalMoving
open scoped ENNReal _root_.Topology UpperHalfPlane MatrixGroups
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}
  {hc₀:CompleteAmbient A}{B₀:SourceBundle A hc₀}{W₀:ClassicalWPSource B₀}

/-- The actual failure probability in the source localized lower count.
Small waists, the count cap and all geometric/trial events are supplied by
proved same-object producers. No count law, good event, error family or
spectral comparison is a hypothesis. Only eventual normal noncompactness
of the FIXED operator family is retained. -/
theorem localized_lower_count_failure_tendsto_zero
    (D₀:ClassicalBorderedSlices W₀)(F₀:ActualFunnelFamily)
    (T:MulticurveTopology.{u,v,w,uT} G H)(AC:AmbientCurveCompatibility A T)
    (Cuts:ActualCutRealizationData A T AC.complete_domain)(MI:MirzakhaniIntegration G H T)
    (hGraph:SourceGraphCertificates W₀)(R:SpectralClassicalRegularity W₀ hGraph)
    (n:ℕ → ℕ)(c:ℝ)(hc:0 < c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (hnc:∀ᶠg in atTop,∀(hs:WP.Stable g (n g))(X:G.Moduli g (n g) (fun _=>0)),
      ¬IsCompact (univ:Set (ActualPDE.Surface (sourceLift W₀ g (n g) hs X).group)))
    (t η:ℝ)(hη:0 < η)(hηt:η < t)(ht:t < 1/4) :
    Tendsto (fun g=>(wpProbability G g (n g))
      {X | ¬(pantsEnergyCount H X (t-η):ENNReal) ≤ sourcePositiveCount W₀ hGraph R g (n g) t X})
      atTop (𝓝 0) := by
  have ha:0 < t-η:=sub_pos.mpr hηt
  have ha4:t-η < 1/4:=by linarith
  obtain ⟨S,hS,hSa,hPrefix⟩:=modelEnergy_prefix_cutoff (t-η) ha ha4
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  by_cases htop:ε=⊤
  · exact Eventually.of_forall (fun _=>htop ▸ le_top)
  let δ:ℝ:=ε.toReal/3
  have hδ:0 < δ:=div_pos (ENNReal.toReal_pos hε.ne' htop) (by norm_num)
  have hδENN:0 < ENNReal.ofReal δ:=ENNReal.ofReal_pos.mpr hδ
  obtain ⟨d,hd,hdS,_hd1,K,hTrim⟩:=PantsTrimming.original_pants_two_cutoff_trimming
    T MI S hS c hc.le δ hδ
  obtain ⟨C1,hC1,hAll⟩:=AllPantsNeighborhood.all_original_pants_neighborhood_measurable_envelope
    A T AC Cuts W₀ D₀ MI d S 0 hd hdS (by norm_num) c hc
  obtain ⟨E1,hE1,hBad1,_hGood1⟩:=hAll n hn
  obtain ⟨C2,hC2,hCapped⟩:=fixed_wp_capped_lower_count_measurable_half_envelope
    D₀ F₀ T AC Cuts MI hGraph R d S t η hd hη ht K c hc
  obtain ⟨E2,hE2⟩:=hCapped n hn
  have hRate:Tendsto (fun g:ℕ=>ENNReal.ofReal (C2*(g:ℝ)^(-1/2:ℝ))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul critical_half_power_tendsto_zero)
  have hSmall1:∀ᶠg in atTop,(wpProbability G g (n g)) (E1 g) ≤ ENNReal.ofReal δ:=
    ENNReal.tendsto_nhds_zero.1 hBad1 _ hδENN
  have hSmall2:∀ᶠg in atTop,(wpProbability G g (n g)) (E2 g) ≤ ENNReal.ofReal δ:=by
    filter_upwards [hE2,ENNReal.tendsto_nhds_zero.1 hRate _ hδENN] with g h2 hb
    exact h2.2.1.trans hb
  filter_upwards [hTrim n hn,hE1,hE2,hSmall1,hSmall2,hnc,eventually_ge_atTop (3:ℕ)]
    with g htrim h1 h2 hb1 hb2 hncg hg
  let E0:Set (G.Moduli g (n g) (fun _=>0)):=
    {X | 0 < H.pantsCount X d}∪{X | K < H.pantsCount X S}
  have h0:=htrim d hd.le le_rfl K le_rfl
  have hSub:{X:G.Moduli g (n g) (fun _=>0) |
      ¬(pantsEnergyCount H X (t-η):ENNReal) ≤ sourcePositiveCount W₀ hGraph R g (n g) t X}
      ⊆(E0∪E1 g)∪E2 g:=by
    intro X hFailure
    by_contra hOutside
    have hx0:X∉E0:=fun h=>hOutside (Or.inl (Or.inl h))
    have hx1:X∉E1 g:=fun h=>hOutside (Or.inl (Or.inr h))
    have hx2:X∉E2 g:=fun h=>hOutside (Or.inr h)
    have hNd:H.pantsCount X d=0:=by
      have hnot:¬0 < H.pantsCount X d:=fun h=>hx0 (Or.inl h)
      omega
    have hNS:H.pantsCount X S ≤ K:=le_of_not_gt (fun h=>hx0 (Or.inr h))
    obtain ⟨k,κ,o,hκ,leaf,hinj,hEnum,hleaf,hWin,_hLabels,_hCover,_hNeighborhood⟩:=h1.2.2 X hx1
    have hkEq:k=H.pantsCount X S:=catalogue_card_eq_prefix H X d S k κ hinj hEnum hNd
    have hk:k ≤ K:=hkEq ▸ hNS
    have hEnergy:∀i,modelEnergy (H.length (κ i)) ≤ t-η:=fun i=>
      (hPrefix _ (H.length_pos (κ i)).le).2 (hWin i).2
    have hs:WP.Stable g (n g):=by unfold WP.Stable;omega
    have hB:=B₀.regularity g (n g) hs X
    have hcount:=h2.2.2 hs X hx2 k hk o κ hκ hB leaf hleaf hWin (hncg hs X) hEnergy
    have hz:pantsEnergyCount H X (t-η)=k:=
      (pantsEnergyCount_eq_prefix H X (t-η) S hPrefix).trans hkEq.symm
    apply hFailure
    rw [hz,sourcePositiveCount_of_stable W₀ hGraph R g (n g) hs t X]
    exact hcount
  calc
    _ ≤ (wpProbability G g (n g)) ((E0∪E1 g)∪E2 g):=measure_mono hSub
    _ ≤ ((wpProbability G g (n g)) E0+(wpProbability G g (n g)) (E1 g))+
        (wpProbability G g (n g)) (E2 g):=
      (measure_union_le _ _).trans (add_le_add (measure_union_le E0 (E1 g)) le_rfl)
    _ ≤ (ENNReal.ofReal δ+ENNReal.ofReal δ)+ENNReal.ofReal δ:=
      add_le_add (add_le_add h0.2 hb1) hb2
    _=ε:=by
      rw [←ENNReal.ofReal_add hδ.le hδ.le,←ENNReal.ofReal_add (by positivity) hδ.le]
      have hReal:δ+δ+δ=ε.toReal:=by dsimp only [δ];ring
      rw [hReal,ENNReal.ofReal_toReal htop]

/-- Full source probability statement15.7, at the unchanged actual random
operator/point measure and literal beta-threshold waist count. Finite unstable
or closed prefixes are allowed; only eventual normal geometry is required. -/
theorem localized_lower_count_probability_tendsto_one
    (D₀:ClassicalBorderedSlices W₀)(F₀:ActualFunnelFamily)
    (T:MulticurveTopology.{u,v,w,uT} G H)(AC:AmbientCurveCompatibility A T)
    (Cuts:ActualCutRealizationData A T AC.complete_domain)(MI:MirzakhaniIntegration G H T)
    (hGraph:SourceGraphCertificates W₀)(R:SpectralClassicalRegularity W₀ hGraph)
    (n:ℕ → ℕ)(c:ℝ)(hc:0 < c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (hnc:∀ᶠg in atTop,∀(hs:WP.Stable g (n g))(X:G.Moduli g (n g) (fun _=>0)),
      ¬IsCompact (univ:Set (ActualPDE.Surface (sourceLift W₀ g (n g) hs X).group)))
    (t η:ℝ)(hη:0 < η)(hηt:η < t)(ht:t < 1/4) :
    Tendsto (fun g=>(wpProbability G g (n g))
      {X | (pantsEnergyCount H X (t-η):ENNReal) ≤ sourcePositiveCount W₀ hGraph R g (n g) t X})
      atTop (𝓝 1) := by
  have hBad:=localized_lower_count_failure_tendsto_zero D₀ F₀ T AC Cuts MI hGraph R n c hc hn hnc
    t η hη hηt ht
  have hOne:Tendsto (fun g=>1-(wpProbability G g (n g))
      {X | ¬(pantsEnergyCount H X (t-η):ENNReal) ≤ sourcePositiveCount W₀ hGraph R g (n g) t X})
      atTop (𝓝 1):=by
    simpa only [Function.comp_def,tsub_zero] using (ENNReal.continuous_sub_left (a:=(1:ENNReal)) (by simp)).tendsto 0 |>.comp hBad
  apply hOne.congr'
  filter_upwards [eventually_ge_atTop (3:ℕ)] with g hg
  have hs:WP.Stable g (n g):=by unfold WP.Stable;omega
  let _:=wpProbability_isProbabilityMeasure G g (n g) hs (R.uniformRegularity.1 g (n g) hs)
  have hMeas:MeasurableSet {X:G.Moduli g (n g) (fun _=>0) |
      ¬(pantsEnergyCount H X (t-η):ENNReal) ≤ sourcePositiveCount W₀ hGraph R g (n g) t X}:=by
    apply MeasurableSet.compl
    exact measurableSet_le ((measurable_of_countable (fun k:ℕ=>(k:ENNReal))).comp
      (pantsEnergyCount_measurable H (t-η) (by linarith) (by linarith)))
      (sourcePositiveCount_measurable W₀ hGraph R g (n g) t)
  have hcpl:=measure_compl hMeas (measure_ne_top (wpProbability G g (n g)) _)
  rw [measure_univ] at hcpl
  simpa only [compl_ofPred,not_not] using hcpl.symm

end WP.V5.Stage1.LocalizedLowerCount
