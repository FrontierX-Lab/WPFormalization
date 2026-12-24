import Papers.WP.Proof.Spectral.CriticalMatching.BudgetedCuspidalExclusion.FixedWPExclusion
import Papers.WP.Proof.Spectral.CriticalMatching.ActualEtaMatching.Source
import Papers.WP.Proof.Critical.EnergyIncrement.SmallIncrement
import Papers.WP.Proof.Critical.ActualPantsNeighborhoods.Whole
import Papers.WP.Proof.Critical.PantsTrimming.Trimming
import Papers.WP.Proof.Spectral.CriticalMatching.ActualSourceNoncompact.SourceCusps

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Stage1.ActualCuspidalExclusion
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Spectral.NormalQuadraticWaist WP.V5.Stage1.HuangPrefixCDF
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.ActualSpectralDeficit
open scoped ENNReal _root_.Topology


open WP.V5.Stage1.SharpCountMatching WP.V5.Spectral.NativeFullAssembly
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry

open WP.Critical WP.Probability WP.V5.Stage1.ActualEtaMatching WP.V5.Stage1.GoodPantsLowerCount

open WP.V5.Stage1.BudgetedCuspidalExclusion WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.Stage1.EnergyIncrement WP.V5.Stage1.PantsEnergy

/-- Original source15.8(b) probability exclusion on the SAME actual
operator, all multiplicities and the fixed source cusp atlas. Actual count
matching, physical model increments, uniform trial accuracy and geometric
bad events are proved inputs consumed internally, not realization fields. -/
theorem source_actual_cuspidal_window_failure_tendsto_zero {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
    (W:ClassicalWPSource B)(D:ClassicalBorderedWPSource W A.bordered)
    (hGraph:SourceGraphCertificates W)(R:SpectralClassicalRegularity W hGraph)
    (S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)
    (b:HuangBump)
    (FS:SchulzeExact.NormalSourceFamily)(BG:∀s:Waist,CoreGeodesicBackground s)
    (J:PlanarJordanClassics)(PC:PlanarRegionClassics)
    (F:ActualFunnelFamily)(T:MulticurveTopology.{u,v,w,z} G H)
    (AC:AmbientCurveCompatibility A.ambient T)
    (Cuts:ActualCutRealizationData A.ambient T AC.complete_domain)(MI:MirzakhaniIntegration G H T)
    (hE:ModelEnergyRange)(n:ℕ→ℕ)(c:ℝ)(hc:0 < c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (t:ℝ)(ht0:0<t)(ht4:t<1/4)
 :
    Tendsto (fun g=>(wpProbability G g (n g))
      {X:G.Moduli g (n g) (fun _=>0)|∃hs:WP.Stable g (n g),
        Cusps.cuspidalLowMeasure ((literalCuspData W hGraph).atlas g (n g) hs X)
          (hGraph g (n g) hs X) {e|e.val≤t}≠0}) atTop (𝓝 0):=by
  have hMatch:=source_actual_prefix_count_matching G H A B W D hGraph R S RH b
    FS BG J PC F T AC Cuts MI hE n c hc hn t ht0 ht4
  have hnc:=critical_actual_source_eventually_noncompact W n c hc hn
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  by_cases htop:ε=⊤
  · exact Eventually.of_forall (fun _=>htop ▸ le_top)
  let δ:ℝ:=ε.toReal/5
  have hδ:0<δ:=div_pos (ENNReal.toReal_pos hε.ne' htop) (by norm_num)
  have hδENN:0<ENNReal.ofReal δ:=ENNReal.ofReal_pos.mpr hδ
  obtain ⟨η,hη,hηt,_hmass,hIncrement⟩:=
    original_energy_increment_small_before_all_sequences H T MI hE c hc.le t ht0 ht4 δ hδ
  have ha0:0<t-η:=sub_pos.mpr hηt
  have ha4:t-η<1/4:=by linarith
  obtain ⟨U,hU,_hUa,hPrefix⟩:=modelEnergy_prefix_cutoff (t-η) ha0 ha4
  obtain ⟨d,hd,hdU,_hd1,K,hTrim⟩:=
    PantsTrimming.original_pants_two_cutoff_trimming T MI U hU c hc.le δ hδ
  obtain ⟨C1,hC1,hAll⟩:=AllPantsNeighborhood.all_original_pants_neighborhood_measurable_envelope
    A.ambient T AC Cuts W D.slices MI d U 0 hd hdU (by norm_num) c hc
  obtain ⟨E1,hE1,hBad1,_hGood1⟩:=hAll n hn
  obtain ⟨C2,hC2,hCap⟩:=fixed_wp_capped_cuspidal_exclusion_measurable_half_envelope
    D.slices F T AC Cuts MI hGraph d U t η hd hη ht4 K c hc
  obtain ⟨E2,hE2⟩:=hCap n hn
  have hRate:Tendsto (fun g:ℕ=>ENNReal.ofReal (C2*(g:ℝ)^(-1/2:ℝ))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul critical_half_power_tendsto_zero)
  have hSmall1:∀ᶠg in atTop,(wpProbability G g (n g)) (E1 g)≤ENNReal.ofReal δ:=
    ENNReal.tendsto_nhds_zero.1 hBad1 _ hδENN
  have hSmall2:∀ᶠg in atTop,(wpProbability G g (n g)) (E2 g)≤ENNReal.ofReal δ:=by
    filter_upwards [hE2,ENNReal.tendsto_nhds_zero.1 hRate _ hδENN] with g h2 hg
    exact h2.2.1.trans hg
  have hSmall3:∀ᶠg in atTop,(wpProbability G g (n g))
      {X|sourcePositiveCountNat W hGraph R g (n g) t ht4 X≠pantsEnergyCount H X t}≤
        ENNReal.ofReal δ:=by
    filter_upwards [hMatch.2.eventually (gt_mem_nhds hδ)] with g hg
    let _:=WP.RandomGeometry.wpProbability_isFinite G g (n g)
    have h:=ENNReal.ofReal_le_ofReal hg.le
    rw [measureReal_def] at h
    rwa [ENNReal.ofReal_toReal (measure_ne_top (wpProbability G g (n g)) _)] at h
  filter_upwards [hTrim n hn,hE1,hE2,hSmall1,hSmall2,hSmall3,hIncrement n hn,hnc,
    eventually_ge_atTop (3:ℕ)] with g htrim h1 h2 hb1 hb2 hb3 hinc hncg hg
  let E0:Set (G.Moduli g (n g) (fun _=>0)):=
    {X|0<H.pantsCount X d}∪{X|K<H.pantsCount X U}
  let E3:Set (G.Moduli g (n g) (fun _=>0)):=
    {X|sourcePositiveCountNat W hGraph R g (n g) t ht4 X≠pantsEnergyCount H X t}
  let E4:Set (G.Moduli g (n g) (fun _=>0)):=
    {X|0<pantsEnergyCount H X t-pantsEnergyCount H X (t-η)}
  have hb0:(wpProbability G g (n g)) E0≤ENNReal.ofReal δ:=(htrim d hd.le le_rfl K le_rfl).2
  have hb4:(wpProbability G g (n g)) E4≤ENNReal.ofReal δ:=by
    have hm:Measurable (fun X:G.Moduli g (n g) (fun _=>0)=>
        ((pantsEnergyCount H X t-pantsEnergyCount H X (t-η):ℕ):ENNReal)):=
      (measurable_of_countable (fun N:ℕ=>(N:ENNReal))).comp
        ((pantsEnergyCount_measurable_below_quarter H t ht4).sub
          (pantsEnergyCount_measurable_below_quarter H (t-η) ha4))
    have hM:=meas_ge_le_lintegral_div (μ:=wpProbability G g (n g)) hm.aemeasurable
      (by norm_num : (1:ENNReal)≠0) (by norm_num : (1:ENNReal)≠⊤)
    rw [div_one] at hM
    apply (measure_mono (show E4⊆{X|1≤((pantsEnergyCount H X t-pantsEnergyCount H X (t-η):ℕ):ENNReal)} from ?_)).trans (hM.trans hinc)
    intro X hX
    exact_mod_cast (show 1≤pantsEnergyCount H X t-pantsEnergyCount H X (t-η) by exact hX)
  have hSub:{X:G.Moduli g (n g) (fun _=>0)|∃hs:WP.Stable g (n g),
      Cusps.cuspidalLowMeasure ((literalCuspData W hGraph).atlas g (n g) hs X)
        (hGraph g (n g) hs X) {e|e.val≤t}≠0}⊆(((E0∪E1 g)∪E2 g)∪E3)∪E4:=by
    rintro X ⟨hs,hFail⟩
    by_contra hOutside
    have hx0:X∉E0:=fun h=>hOutside (Or.inl (Or.inl (Or.inl (Or.inl h))))
    have hx1:X∉E1 g:=fun h=>hOutside (Or.inl (Or.inl (Or.inl (Or.inr h))))
    have hx2:X∉E2 g:=fun h=>hOutside (Or.inl (Or.inl (Or.inr h)))
    have hx3:X∉E3:=fun h=>hOutside (Or.inl (Or.inr h))
    have hx4:X∉E4:=fun h=>hOutside (Or.inr h)
    have hNd:H.pantsCount X d=0:=by
      have hnot:¬0<H.pantsCount X d:=fun h=>hx0 (Or.inl h)
      omega
    have hNU:H.pantsCount X U≤K:=le_of_not_gt (fun h=>hx0 (Or.inr h))
    obtain ⟨k,κ,o,hκ,leaf,hinj,hEnum,hleaf,hWin,_hLabels,_hCover,_hNeigh⟩:=h1.2.2 X hx1
    have hkEq:k=H.pantsCount X U:=catalogue_card_eq_prefix H X d U k κ hinj hEnum hNd
    have hk:k≤K:=hkEq ▸ hNU
    have hEnergy:∀i,modelEnergy (H.length (κ i))≤t-η:=fun i=>
      (hPrefix _ (H.length_pos (κ i)).le).2 (hWin i).2
    have hZ:pantsEnergyCount H X (t-η)=k:=
      (pantsEnergyCount_eq_prefix H X (t-η) U hPrefix).trans hkEq.symm
    have hmono:=literal_energyCount_mono H X (t-η) t (by linarith) ht4
    have hInc:pantsEnergyCount H X t=pantsEnergyCount H X (t-η):=by
      have hnot:¬0<pantsEnergyCount H X t-pantsEnergyCount H X (t-η):=hx4
      omega
    have hN:sourcePositiveCountNat W hGraph R g (n g) t ht4 X=k:=
      (not_ne_iff.mp hx3).trans (hInc.trans hZ)
    have hdim:Module.finrank ℂ (CriticalMatching.actualWindowSpace
        (sourceLift W g (n g) hs X).group (hGraph g (n g) hs X) t)=k:=by
      have heN:=sourcePositiveCountNat_cast W hGraph R g (n g) t ht4 X
      have heS:=sourcePositiveCount_of_stable W hGraph R g (n g) hs t X
      have heR:=CriticalMatching.source_actualLowPoint_window_eq_finrank B
        (literalFamily W hGraph) g (n g) hs (R.lowCounting g (n g) hs) t X
      have he:=heN.trans (heS.trans heR)
      rw [hN] at he
      exact_mod_cast he.symm
    have hZero:=h2.2.2 hs X hx2 k hk o κ hκ (B.regularity g (n g) hs X)
      leaf hleaf hWin (hncg hs X) hEnergy hdim
    exact hFail hZero
  calc
    _≤(wpProbability G g (n g)) ((((E0∪E1 g)∪E2 g)∪E3)∪E4):=measure_mono hSub
    _≤((((wpProbability G g (n g)) E0+(wpProbability G g (n g)) (E1 g))+
        (wpProbability G g (n g)) (E2 g))+(wpProbability G g (n g)) E3)+
          (wpProbability G g (n g)) E4:=by
      have h01:=measure_union_le (μ:=wpProbability G g (n g)) E0 (E1 g)
      have h012:=(measure_union_le (μ:=wpProbability G g (n g)) (E0∪E1 g) (E2 g)).trans
        (add_le_add h01 le_rfl)
      have h0123:=(measure_union_le (μ:=wpProbability G g (n g)) ((E0∪E1 g)∪E2 g) E3).trans
        (add_le_add h012 le_rfl)
      exact (measure_union_le _ _).trans (add_le_add h0123 le_rfl)
    _≤(((ENNReal.ofReal δ+ENNReal.ofReal δ)+ENNReal.ofReal δ)+ENNReal.ofReal δ)+ENNReal.ofReal δ:=
      add_le_add (add_le_add (add_le_add (add_le_add hb0 hb1) hb2) hb3) hb4
    _=ε:=by
      rw [←ENNReal.ofReal_add hδ.le hδ.le,
        ←ENNReal.ofReal_add (by positivity) hδ.le,
        ←ENNReal.ofReal_add (by positivity) hδ.le,
        ←ENNReal.ofReal_add (by positivity) hδ.le]
      have he:(((δ+δ)+δ)+δ)+δ=ε.toReal:=by dsimp only [δ];ring
      rw [he,ENNReal.ofReal_toReal htop]

end WP.V5.Stage1.ActualCuspidalExclusion
