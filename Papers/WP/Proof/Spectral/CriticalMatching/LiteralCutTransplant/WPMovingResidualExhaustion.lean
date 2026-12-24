import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalLeafResidualObservation
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.ResidualCountBudgets
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingPrefixLaw
import Papers.WP.Proof.Spectral.CriticalMatching.ActualCuspidalExclusion.ExpectedWindow
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeModelMean

/-! Corollary 16.2's actual cuspidal exhaustion in probability and mean,
using the explicit original K.11–K.12 and K.19 source conclusions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift WP.V5.Stage1.LeafNeighborhood
open WP.V5.PreassignedCut WP.V5.Stage1.PrimitiveTransport WP.V5.Stage1.CutNeighborhood
open WP.V5.ActualCutFibre WP.V5.CutCoreDictionary
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral WP.V5.Spectral.FunnelModes WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.ActualCuspidalExclusion WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.Stage1.PantsEnergy WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.SharpCountMatching
open WP.V5.Critical.DisjointPants WP.V5.Stage1.EnergyIncrement
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

private theorem original_residual_regime_implies_moving_growth (c : ℕ→ℝ)
    (hc : Tendsto c atTop (𝓝 0)) (hp : ∀ᶠ g in atTop,0 < c g)
    (hStrong : Tendsto (fun g=>c g*Real.log g/Real.log (c g)⁻¹) atTop atTop) :
    Tendsto (fun g=>c g*Real.log g) atTop atTop := by
  have hC : Tendsto c atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hc,hp⟩
  have hLog : Tendsto (fun g=>Real.log (c g)⁻¹) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hC)
  apply tendsto_atTop_mono' _ _ hStrong
  filter_upwards [tendsto_atTop.1 hStrong 0,tendsto_atTop.1 hLog 1] with g hF hT
  have ht : 0 < Real.log (c g)⁻¹ := zero_lt_one.trans_le hT
  have h := mul_le_mul_of_nonneg_left hT hF
  rwa [mul_one,div_mul_cancel₀ _ ht.ne'] at h

/-- The stronger original residual range implies the growth range for Theorem 16.1. -/
theorem moving_residual_regime_moving_growth (c : ℕ→ℝ)
    (hc : Tendsto c atTop (𝓝 0)) (hp : ∀ᶠ g in atTop,0 < c g)
    (hStrong : Tendsto (fun g=>c g*Real.log g/Real.log (c g)⁻¹) atTop atTop) :
    Tendsto (fun g=>c g*Real.log g) atTop atTop :=
  original_residual_regime_implies_moving_growth c hc hp hStrong

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}

/-- The source cuspidal count vanishes in probability and mean in the
residual range (16.6). The original same-count isolation envelope at the
longer residual radius, model uniform integrability, and L¹ count matching
are the stated K.11–K.12 and K.19 paper dependencies. -/
theorem wp_moving_residual_exhaustion_of_original_good_event
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain) (MI : MirzakhaniIntegration G H T)
    {B : SourceBundle A AC.complete_domain} {W : ClassicalWPSource B}
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (Native : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hCY : PositiveHyperbolicEigenfunctionHarnack) (hG : SourceGraphCertificates W)
    (Q : SpectralClassicalRegularity W hG)
    (n : ℕ→ℕ) (hc : Tendsto (fun g=>cuspScale g (n g)) atTop (𝓝 0))
    (hp : ∀ᶠ g in atTop,0 < cuspScale g (n g))
    (hStrong : Tendsto (fun g=>cuspScale g (n g)*Real.log g/Real.log (cuspScale g (n g))⁻¹) atTop atTop)
    (a : ℝ) (ha : 0 < a)
    (hMatch : Tendsto (fun g=>∫⁻ X : G.Moduli g (n g) (fun _=>0),
      let t := 1/4-a*(cuspScale g (n g))^2
      ENNReal.ofReal |(movingSourcePrefixCount hG Q g (n g) a X:ℝ)-(pantsEnergyCount H X t:ℝ)|
      ∂wpProbability G g (n g)) atTop (𝓝 0))
    (hTail : ∀ ε : ℝ,0<ε→∃ K : ℕ,∀ᶠ g in atTop,
      (∫⁻ X : G.Moduli g (n g) (fun _=>0),
        let Z := pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2)
        if K<Z then (Z:ℝ≥0∞) else 0 ∂wpProbability G g (n g)) ≤ ENNReal.ofReal ε)
    (hGeometry : ∀ η > 0, ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _=>0)),
      Tendsto (fun g=>wpProbability G g (n g) (E g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop,
        let c := cuspScale g (n g)
        ∀ (hs : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _=>0)), X∉E g →
        let k := pantsEnergyCount H X (1/4-(a+η)*c^2)
        ∃ (o : T.Orbit g (n g) k) (κ : Fin k→H.Primitive g (n g) X),
          ∃ hκ : T.orbitMem o X κ, ∃ leaf : Fin k→Fin (T.cut o).components,
          (∀ i,PantsLeafData (T.cut o) i (leaf i)) ∧
          (∀ i,modelEnergy (H.length (κ i))≤1/4-(a+η)*c^2 ∧
            ∃ U : Finset (Fin (n g)),H.planarSide (κ i)=some U ∧ U.card=2) ∧
          let X₀ := A.model g (n g) X
          let hX := AC.complete_domain g (n g) X
          let l := sourceLift W g (n g) hs X
          let F := cutClasses X₀.surface hX X₀.curves l (physicalCut A X κ)
          ∀ (z : Fin k→ℍ), (∀ i,z i∈cutOpen l.group F) →
            (∀ i,sourceImage X₀ hX l F (z i) =
              ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) →
            Function.Injective (jointNeighborhoodProjection l.group (fun _=>F) z
              (fun _=>edgeResidualRadius g c+2))) :
    let t (g : ℕ) := 1/4-a*(cuspScale g (n g))^2
    let U (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) := sourceCuspWindow W hG g (n g) (t g) X
    Tendsto (fun g=>wpProbability G g (n g) {X | U g X≠0}) atTop (𝓝 0) ∧
      Tendsto (fun g=>∫⁻ X,U g X ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  classical
  dsimp only
  let c (g : ℕ) := cuspScale g (n g)
  let μ (g : ℕ) := wpProbability G g (n g)
  let t (a : ℝ) (g : ℕ) := 1/4-a*c g^2
  let Z (a : ℝ) (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) := pantsEnergyCount H X (t a g)
  let N (g : ℕ) := movingSourcePrefixCount hG Q g (n g) a
  let U (g : ℕ) := sourceCuspWindow W hG g (n g) (t a g)
  have hCLog := original_residual_regime_implies_moving_growth c hc hp hStrong
  have hLog := (original_moving_log_waist_regime n hc hCLog).2
  have hThreshold (b : ℝ) (hb : 0 < b) :
      ∀ᶠ g in atTop,0<t b g ∧ t b g<1/4 ∧ b*c g^2≤1/8 := by
    have hSmall := (hc.pow 2).const_mul b
    simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] at hSmall
    filter_upwards [hp,hSmall.eventually_lt_const (by norm_num : (0:ℝ)<1/8)] with g hg he
    exact ⟨by dsimp only [t]; linarith,sub_lt_self _ (mul_pos hb (sq_pos_of_pos hg)),he.le⟩
  have hNIdent (g : ℕ) (ht : t a g<1/4) :
      N g=sourcePositiveCountNat W hG Q g (n g) (t a g) ht := by
    unfold N movingSourcePrefixCount
    rw [dite_eq_left (show 1/4-a*(cuspScale g (n g))^2<1/4 from ht)]
  have hMeasN : ∀ᶠ g in atTop,Measurable (N g) := by
    filter_upwards [hThreshold a ha] with g hg
    rw [hNIdent g hg.2.1]
    exact sourcePositiveCountNat_measurable W hG Q g (n g) (t a g) hg.2.1
  have hMeasZ (b : ℝ) (hb : 0<b) : ∀ᶠ g in atTop,Measurable (Z b g) :=
    (hThreshold b hb).mono (fun g hg=>pantsEnergyCount_measurable_below_quarter H _ hg.2.1)
  have hProb : Tendsto (fun g=>μ g {X | U g X≠0}) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    by_cases hTop : ε=⊤
    · exact Eventually.of_forall (fun _=>hTop ▸ le_top)
    let δ := ε.toReal/5
    have hδ : 0<δ := div_pos (ENNReal.toReal_pos hε.ne' hTop) (by norm_num)
    have hd : 0<ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
    let κ₀ := edgeIntensityConstant
    have hκ : 0<κ₀ := by unfold κ₀ edgeIntensityConstant; positivity
    obtain ⟨b,hb⟩ := exists_gt (max (a+1) (κ₀/δ))
    have hb' : a+1<b := (le_max_left _ _).trans_lt hb
    have hb₀ : 0<b := by linarith
    have hbδ : κ₀/b<δ := by
      have hh := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hb)
      exact (div_lt_iff₀ hb₀).mpr (by linarith)
    have hη₀ : ContinuousAt (fun η : ℝ=>κ₀/a-κ₀/(a+η)) 0 :=
      continuousAt_const.sub (continuousAt_const.div (by fun_prop) (by simpa using ha.ne'))
    have hηs : ∀ᶠ η : ℝ in 𝓝[>] 0, κ₀/a-κ₀/(a+η)<δ := by
      have hηL : Tendsto (fun η : ℝ=>κ₀/a-κ₀/(a+η)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [add_zero,sub_self] using hη₀.tendsto.mono_left nhdsWithin_le_nhds
      exact hηL.eventually_lt_const hδ
    have hηB : ∀ᶠ η : ℝ in 𝓝[>] 0, η∈Ioo (0:ℝ) 1 :=
      eventually_and.mpr ⟨self_mem_nhdsWithin,
        nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)⟩
    obtain ⟨η,hη,hηδ⟩ := (hηB.and hηs).exists
    have hηb : a+η<b := by linarith [hη.2]
    have hb2 : 0 < a+η := add_pos ha hη.1
    obtain ⟨J,c₀,K,hJ,hc₀,hK,hZero⟩ :=
      source_original_pants_leaf_K4_cuspidal_zero T AC Cuts D M Native FF hs03 hCY hG a η b ha hη.1 hηb
    obtain ⟨E,hE,hGeo⟩ := hGeometry η hη.1
    obtain ⟨L,hL⟩ := hTail δ hδ
    have hRate : Tendsto (fun g=>Real.sqrt (L:ℝ)*(K*c g^(-J)*
        Real.exp (-Real.sqrt (a+η)*c g*edgeResidualRadius g (c g))/η)) atTop (𝓝 0) := by
      have h := (edge_residual_cutoff_superpolynomial c hc hp hStrong (Real.sqrt (a+η)) J
        (Real.sqrt_pos.mpr hb2)).const_mul K
      simp only [mul_zero] at h
      have hf := (h.div_const η).const_mul (Real.sqrt (L:ℝ))
      simpa only [zero_div,mul_zero,mul_assoc] using hf
    have hBMean := moving_edge_full_model_mean T MI n hc hp hLog b hb₀
    have hStrip := moving_edge_model_threshold_strip_mean T MI n hc hp hLog a η ha hη.1
    have hZa := moving_edge_full_model_count_eventually_integrable T MI n hc hp hLog a ha
    have hZη := moving_edge_full_model_count_eventually_integrable T MI n hc hp hLog (a+η) hb2
    filter_upwards [hp,hc.eventually_lt_const hc₀,hThreshold a ha,hThreshold (a+η) hb2,hThreshold b hb₀,
      hMeasN,hGeo,eventually_ge_atTop (2:ℕ), hL,
      ENNReal.tendsto_nhds_zero.1 hMatch _ hd,ENNReal.tendsto_nhds_zero.1 hE _ hd,
      hRate.eventually_lt_const zero_lt_one,hBMean.eventually_lt_const (ENNReal.ofReal_lt_ofReal_iff hδ |>.2 hbδ),
      hStrip.eventually_lt_const hηδ,hZa,hZη] with g hg hc' hta htη htb hN hGeo hg₂
        hTail hMatch hE hRate hHigh hStrip hZa hZη
    let c₁ := c g
    let A₀ := {X : G.Moduli g (n g) (fun _=>0) | N g X≠Z a g X}
    let A₁ := {X : G.Moduli g (n g) (fun _=>0) | 0<Z a g X-Z (a+η) g X}
    let A₂ := {X : G.Moduli g (n g) (fun _=>0) | 0<Z b g X}
    let A₃ := {X : G.Moduli g (n g) (fun _=>0) | L<Z a g X}
    have hZA : Measurable (Z a g) := pantsEnergyCount_measurable_below_quarter H _ hta.2.1
    have hZB : Measurable (Z (a+η) g) := pantsEnergyCount_measurable_below_quarter H _ htη.2.1
    have h0 : μ g A₀≤ENNReal.ofReal δ :=
      (residual_count_mismatch_measure_le_l1 (μ g) (N g) (Z a g) hN hZA).trans hMatch
    have hMono (X) : Z (a+η) g X≤Z a g X := by
      apply literal_energyCount_mono H X _ _ _ hta.2.1
      dsimp only [Z,t]
      nlinarith [mul_nonneg hη.1.le (sq_nonneg (c g))]
    have h1 : μ g A₁≤ENNReal.ofReal δ := by
      apply (residual_nonzero_count_measure_le_mean (μ g) (fun X=>Z a g X-Z (a+η) g X) (hZA.sub hZB)).trans
      have he (X) : ((Z a g X-Z (a+η) g X:ℕ):ℝ≥0∞) =
          ENNReal.ofReal ((Z a g X:ℝ)-(Z (a+η) g X:ℝ)) := by
        rw [←Nat.cast_sub (hMono X),ENNReal.ofReal_natCast]
      simp_rw [he]
      have hi : Integrable (fun X=>(Z a g X:ℝ)-(Z (a+η) g X:ℝ)) (μ g) := hZa.sub hZη
      have hPos : 0≤ᵐ[μ g] fun X=>(Z a g X:ℝ)-(Z (a+η) g X:ℝ) :=
        Eventually.of_forall (fun X=>sub_nonneg.mpr (by exact_mod_cast hMono X))
      rw [←ofReal_integral_eq_lintegral_ofReal hi hPos]
      exact ENNReal.ofReal_le_ofReal hStrip.le
    have h2 : μ g A₂≤ENNReal.ofReal δ :=
      (residual_nonzero_count_measure_le_mean (μ g) (Z b g)
        (pantsEnergyCount_measurable_below_quarter H _ htb.2.1)).trans hHigh.le
    have h3 : μ g A₃≤ENNReal.ofReal δ := by
      have hm := lintegral_indicator_one (μ:=μ g) (measurableSet_lt measurable_const hZA : MeasurableSet A₃)
      rw [←hm]
      apply (lintegral_mono ?_).trans hTail
      intro X
      change A₃.indicator (fun _=>(1:ℝ≥0∞)) X ≤ if L<Z a g X then (Z a g X:ℝ≥0∞) else 0
      by_cases he : L<Z a g X
      · rw [indicator_of_mem (show X∈A₃ from he),ite_eq_left he]
        exact_mod_cast (show 1≤Z a g X by omega)
      · rw [indicator_of_notMem (show X∉A₃ from he),ite_eq_right he]
    have hSub : {X | U g X≠0}⊆(((E g∪A₀)∪A₁)∪A₂)∪A₃ := by
      intro X hBad
      by_contra! hOut
      have hE₀ : X∉E g := fun hh=>hOut (Or.inl (Or.inl (Or.inl (Or.inl hh))))
      have hEq : N g X=Z a g X := by
        by_contra hh
        exact hOut (Or.inl (Or.inl (Or.inl (Or.inr hh))))
      have hZaη : Z a g X=Z (a+η) g X := by
        have hh : ¬0<Z a g X-Z (a+η) g X := fun he=>hOut (Or.inl (Or.inl (Or.inr he)))
        have hm := hMono X
        omega
      have hNoHigh : Z b g X=0 := by
        have hh : ¬0<Z b g X := fun he=>hOut (Or.inl (Or.inr he))
        omega
      have hCap : Z a g X≤L := le_of_not_gt (fun hh=>hOut (Or.inr hh))
      have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
      obtain ⟨o,γ,hγ,leaf,hLeaf,hModel,hInj⟩ := hGeo hs X hE₀
      let k := Z (a+η) g X
      have hDim : Module.finrank ℂ (actualWindowSpace (sourceLift W g (n g) hs X).group
          (hG g (n g) hs X) (t a g))=k := by
        have h := (sourcePositiveCountNat_cast W hG Q g (n g) (t a g) hta.2.1 X).trans
          ((sourcePositiveCount_of_stable W hG Q g (n g) hs (t a g) X).trans
            (source_actualLowPoint_window_eq_finrank B (literalFamily W hG) g (n g) hs
              (Q.lowCounting g (n g) hs) (t a g) X))
        have hN₀ : N g X=sourcePositiveCountNat W hG Q g (n g) (t a g) hta.2.1 X :=
          congrFun (hNIdent g hta.2.1) X
        rw [←hN₀,hEq,hZaη] at h
        exact_mod_cast h.symm
      have hBand (i : Fin k) : a+η ≤ (1/4-modelEnergy (H.length (γ i)))/c₁^2 ∧
          (1/4-modelEnergy (H.length (γ i)))/c₁^2≤b := by
        refine ⟨(le_div_iff₀ (sq_pos_of_pos hg)).mpr (by linarith [(hModel i).1]),?_⟩
        apply (div_le_iff₀ (sq_pos_of_pos hg)).mpr
        by_contra! hFar
        let _ := pantsEnergyCount_finite H X (t b g) htb.1 htb.2.1
        let _ : Nonempty {γ' : H.Primitive g (n g) X //
          modelEnergy (H.length γ')≤t b g ∧ ∃ L : Finset (Fin (n g)),H.planarSide γ'=some L ∧ L.card=2} :=
          ⟨⟨γ i,by dsimp only [t]; linarith,(hModel i).2⟩⟩
        exact (ne_of_gt (Nat.card_pos (α:={p : H.Primitive g (n g) X //
          modelEnergy (H.length p)≤t b g ∧ ∃ L : Finset (Fin (n g)),H.planarSide p=some L ∧ L.card=2}))) hNoHigh
      have hKCap : k≤L := by
        change Z (a+η) g X≤L
        rwa [←hZaη]
      have hr₀ : 0≤K*c₁^(-J)*Real.exp (-Real.sqrt (a+η)*c₁*edgeResidualRadius g c₁)/η :=
        div_nonneg (mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg hg.le _)) (Real.exp_nonneg _)) hη.1.le
      have hSmall : Real.sqrt (k:ℝ)*(K*c₁^(-J)*Real.exp (-Real.sqrt (a+η)*c₁*edgeResidualRadius g c₁)/η)<1 :=
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hKCap)) hr₀).trans_lt hRate
      have hn : 0<n g := by
        by_contra! hh
        have hn₀ : n g=0 := Nat.eq_zero_of_le_zero hh
        have hg' := hg
        dsimp only [c,cuspScale] at hg'
        simp only [hn₀,Nat.cast_zero,zero_div,lt_self_iff_false] at hg'
      have hcusp := hZero c₁ hg hc' htb.2.2 g (n g) k hs o X γ hγ leaf hLeaf hBand
        (actual_source_cusp_not_compact W g (n g) hs X hn) hDim hSmall hInj
      exact hBad (by simpa only [U,sourceCuspWindow,dite_eq_left hs] using hcusp)
    calc
      _ ≤ μ g ((((E g∪A₀)∪A₁)∪A₂)∪A₃) := measure_mono hSub
      _ ≤ μ g (E g)+μ g A₀+μ g A₁+μ g A₂+μ g A₃ := by
        apply (measure_union_le _ _).trans
        refine add_le_add ?_ le_rfl
        apply (measure_union_le _ _).trans
        refine add_le_add ?_ le_rfl
        apply (measure_union_le _ _).trans
        exact add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ENNReal.ofReal δ+ENNReal.ofReal δ+ENNReal.ofReal δ+ENNReal.ofReal δ+ENNReal.ofReal δ :=
        add_le_add (add_le_add (add_le_add (add_le_add hE h0) h1) h2) h3
      _ = ε := by
        rw [←ENNReal.ofReal_add hδ.le hδ.le,←ENNReal.ofReal_add (by positivity) hδ.le,
          ←ENNReal.ofReal_add (by positivity) hδ.le,←ENNReal.ofReal_add (by positivity) hδ.le,
          show δ+δ+δ+δ+δ=ε.toReal by unfold δ;ring,ENNReal.ofReal_toReal hTop]
  refine ⟨hProb,?_⟩
  have hUC : ∀ᶠ g in atTop,Measurable (U g) := by
    filter_upwards [hThreshold a ha] with g hg
    exact sourceCuspWindow_measurable W hG Q g (n g) (t a g) hg.2.1
  have hDom : ∀ᶠ g in atTop,∀ X,U g X≤(N g X:ℝ≥0∞) := by
    filter_upwards [hThreshold a ha] with g hg X
    rw [hNIdent g hg.2.1]
    exact sourceCuspWindow_le_total W hG Q g (n g) (t a g) hg.2.1 X
  exact residual_count_mean_tendsto_zero_of_probability μ N (Z a) U hMeasN (hMeasZ a ha)
    hUC hDom hMatch hTail hProb

end WP.V5.Stage1.LiteralCutTransplant
