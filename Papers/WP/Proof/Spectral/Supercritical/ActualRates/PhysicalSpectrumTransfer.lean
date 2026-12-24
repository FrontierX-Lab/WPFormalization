import Papers.WP.Proof.Spectral.Supercritical.ActualRates.SourceCutGapEvent
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.PhysicalScoreCutoff
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.RetainedFraction
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseSpectrumLimit

/-! The Section 17 spectral law from its actual cut event, supplying all
probability and count transfers on the same original samples. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates
open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseCapCount WP.Probability
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualSourceNoncompact WP.V5.Stage1.NestedPlanarOrbits
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.PruningScoreLawTransfer
open WP.V5.Stage1.SupercriticalPlanarScore WP.V5.Stage1.NativeRetainedStar WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.PruningRetainedStarLower WP.V5.Stage1.FermiCollar WP.V5.EndpointCuts WP.V5.EndpointWaists
open Filter Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology

private lemma physicalP_pos : 0 < physicalP := by
  unfold physicalP
  positivity

private lemma supercriticalScale_pos {P : PsiTheory} (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n) :
    0 < supercriticalScale P g n := by
  unfold supercriticalScale
  exact mul_pos physicalP_pos (Real.sqrt_pos.mpr
    (mul_pos (pantsScale_positive g n hg hn) (dense_parameters_positive P g n hg hn).2.2.2.1))

private lemma trimDistortion_limit (C_M : ℝ) :
    Tendsto (fun q : ℝ =>
      let δ := (supercriticalCutoffs q C_M).1
      let b := (supercriticalCutoffs q C_M).2.1
      (1+4*δ/b)/(1-3*b/Real.pi)) atTop (𝓝 1) := by
  have hb : Tendsto (fun q : ℝ => (supercriticalCutoffs q C_M).2.1) atTop (𝓝 0) := by
    apply (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/20)).congr'
    exact Eventually.of_forall (fun q => by
      change q^(-(1/20:ℝ))=q^(-1/20:ℝ)
      rw [neg_div])
  have h1 := (tendsto_const_nhds (x:=(1:ℝ))).add (hb.const_mul 4)
  have h2 := (tendsto_const_nhds (x:=(1:ℝ))).sub ((hb.const_mul 3).div_const Real.pi)
  rw [mul_zero,add_zero] at h1
  rw [mul_zero,zero_div,sub_zero] at h2
  have h := h1.div h2 one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  let b := (supercriticalCutoffs q C_M).2.1
  have hb₀ : 0 < b := Real.rpow_pos_of_pos hq _
  have hδ : (supercriticalCutoffs q C_M).1 = b^2 := by
    change q^(-1/10:ℝ)=(q^(-1/20:ℝ))^2
    rw [←Real.rpow_mul_natCast hq.le]
    congr 1
    norm_num
  change (1+4*b)/(1-3*b/Real.pi) =
    (1+4*(supercriticalCutoffs q C_M).1/b)/(1-3*b/Real.pi)
  rw [hδ,show 4*b^2/b = 4*b by field_simp]

private lemma short_score_mono {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (δ : ℝ) {s t : ℝ} (hst : s ≤ t) :
    shortCapScoreCount (H := H) X δ s ≤ shortCapScoreCount (H := H) X δ t := by
  classical
  unfold shortCapScoreCount
  apply Finset.card_le_card
  intro c hc
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨ha,hb.trans hst⟩

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {SB : SourceBundle A AC.complete_domain}
  (W₀ : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W₀)
  (R₀ : SpectralClassicalRegularity W₀ hGraph)

/-- A closed positive prefix of the original spectrum at the A_g scale. -/
lemma actual_scaled_prefix_eq_low_energy {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (hs : Stable g n) (t : ℝ≥0) :
    actualScaledMeasure (literalFamily W₀ hGraph g n hs) P g n X (Iic t) =
      ActualOperator.lowEnergyMeasure (sourceLift W₀ g n hs X).group (hGraph g n hs X)
        {e | e.val ≤ (t:ℝ)/supercriticalScale P g n} := by
  let F := literalFamily W₀ hGraph g n hs
  let s := supercriticalScale P g n
  have hsP : 0 < s := supercriticalScale_pos g n hg hn
  change ((actualLowVariable F X).map (scaleEnergy s hsP.le)) (Iic t) = _
  have hm : Measurable (scaleEnergy s hsP.le) :=
    (measurable_const.mul measurable_subtype_coe).subtype_mk
  rw [Measure.map_apply hm measurableSet_Iic]
  congr 1
  ext e
  change scaleEnergy s hsP.le e ≤ t ↔ e.val ≤ (t:ℝ)/s
  rw [←NNReal.coe_le_coe]
  change s*e.val ≤ (t:ℝ) ↔ e.val ≤ (t:ℝ)/s
  rw [mul_comm,le_div_iff₀ hsP]

lemma original_Ag_prefix_measure {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (hs : Stable g n) (t : ℝ≥0) :
    ((sourceDenseSpectrumPointAg W₀ hGraph R₀ g n X).count ℝ≥0 (nnrealPrefixWindow t) : ℝ≥0∞) =
      ActualOperator.lowEnergyMeasure (sourceLift W₀ g n hs X).group (hGraph g n hs X)
        {e | e.val ≤ (t:ℝ)/supercriticalScale P g n} := by
  rw [← PointMeasure.count_spec,sourceDenseSpectrumPointAg_eq_source W₀ hGraph R₀ g n hg hn X hs]
  exact actual_scaled_prefix_eq_low_energy A T AC W₀ hGraph hg hn X hs t

variable (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)

include C MI in
/-- From the actual §17 cut event and its same-piece Neumann gaps, prove the
literal spectral and physical score sandwich on a shared WP event. -/
theorem original_supercritical_prefix_sandwich_of_cut_gap_event_of_readout
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g)
    (Ξ : ∀ g n, G.Moduli g n (fun _ => 0) → PointMeasure ℝ≥0)
    (hΞ : ∀ g n, 1 ≤ g → 2 ≤ n → ∀ (X : G.Moduli g n (fun _ => 0)) (hs : Stable g n),
      (Ξ g n X).toMeasure = actualScaledMeasure (literalFamily W₀ hGraph g n hs) P g n X)
    (a C_M : ℝ) (ha : 0 < a) (hC : 0 < C_M)
    (hEvent : SupercriticalCutGapEvent A T AC Cuts W₀ n a C_M) :
    MultiplicativePrefixSandwich (fun g => wpProbability G g (n g))
      (fun g => Ξ g (n g))
      (fun _ X => originalSupercriticalScorePoint H X) := by
  intro w ζ hζ₀ hζ₁
  have hζ0 : 0 < (ζ:ℝ) := by exact_mod_cast hζ₀
  have hζ1 : (ζ:ℝ) < 1 := by exact_mod_cast hζ₁
  let q g := primitivePlanarEffectiveScale g (n g)
  let δ g := (supercriticalCutoffs (q g) C_M).1
  let b g := (supercriticalCutoffs (q g) C_M).2.1
  let R g := (supercriticalCutoffs (q g) C_M).2.2.2.1
  let τ g := (supercriticalCutoffs (q g) C_M).2.2.2.2
  let Λmax := 2*(w:ℝ)/physicalP
  let η := (ζ:ℝ)/4
  let PS g := physicalP*denseS P g (n g)
  let scale g := supercriticalScale P g (n g)
  let β g := PS g/scale g
  let μ g := wpProbability G g (n g)
  have hP : 0 < physicalP := physicalP_pos
  have hη : 0 < η := by dsimp [η]; positivity
  have hΛmax : 0 ≤ Λmax := by dsimp [Λmax]; positivity
  obtain ⟨E,hE,hElim,hCut⟩ := hEvent
  obtain ⟨hmI,hIlim⟩ := actual_supercritical_isolation_event T MI M hM n hn hDensity C_M
  let I (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) := nestedPathEvent T (physicalP*R g) (δ g)
  obtain ⟨D,hD,hDlim,hFrac⟩ := actual_retained_mass_fraction_negligible A T AC Cuts MI M hM n hn hDensity C_M η hη
  obtain ⟨U,hU,hUlim,hScores⟩ := actual_short_cut_contains_bounded_score_window H T MI n hn M hM
    hDensity C_M (4*(w:ℝ)) (by positivity)
  let Bad (g : ℕ) := (E g ∪ I g) ∪ (D g ∪ U g)
  refine ⟨Bad,Eventually.of_forall (fun g => (hE g |>.union (hmI g)).union
    ((hD g).union (hU g))),?_,?_⟩
  · have hD' : Tendsto (fun g => (μ g).real (D g)) atTop (𝓝 0) := by
      simpa only [measureReal_def,Function.comp_def,ENNReal.toReal_zero] using
        ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hDlim)
    have hh := (hElim.add hIlim).add (hD'.add hUlim)
    simp only [add_zero] at hh
    apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ hh
    refine Eventually.of_forall (fun g => ?_)
    let _ := wpProbability_isFinite G g (n g)
    exact (measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))
  obtain ⟨hDistLim,hCounts⟩ := actual_supercritical_window_count_sandwich A T AC Cuts C n hn a C_M Λmax ha hC hΛmax
  have hQ := primitive_planar_scale_tendsto_atTop n hn
  have hNg := WP.Spectral.fast_cusps_eventually_two n hn
  have hAdivS := actual_scale_quotient_tendsto P n hNg
  have htrim := hQ.eventually (supercritical_comparison_window a C_M Λmax ha hC hΛmax)
  have hα := (trimDistortion_limit C_M).comp hQ
  have hLb : Tendsto R atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp hQ
  filter_upwards [hCut,hScores,hCounts,htrim,hNg,eventually_ge_atTop (2:ℕ),
    hAdivS.eventually (eventually_gt_nhds (half_lt_self hP)),
    hα.eventually (eventually_lt_nhds (show (1:ℝ)<1+η by linarith)),
    hDistLim.eventually (eventually_lt_nhds (show (1:ℝ)<1+(ζ:ℝ) by linarith)),
    hLb.eventually_ge_atTop Λmax] with g he hscores hcounts htr hn₂ hg haRatio halpha hd hRcut
  intro X hX t ht
  let hs : Stable g (n g) := by unfold Stable; omega
  let l := sourceLift W₀ g (n g) hs X
  let hG := hGraph g (n g) hs X
  let Λ := (t:ℝ)/scale g
  let α := (1+4*δ g/b g)/(1-3*b g/Real.pi)
  let c := supercriticalWindowDistortion (q g) a C_M Λmax
  have hg₁ : 1 ≤ g := by omega
  have hfPos := dense_parameters_positive P g (n g) hg₁ hn₂
  have hS : 0 < denseS P g (n g) := hfPos.2.2.2.2
  have hSQ : Real.sqrt (q g) ≤ denseS P g (n g) := by
    unfold denseS
    apply Real.sqrt_le_sqrt
    exact le_mul_of_one_le_right hfPos.2.2.1.le (areaMoment_two_ge_one P _ ⟨hfPos.1.1.le,hfPos.1.2⟩)
  have hscale : 0 < scale g := supercriticalScale_pos g (n g) hg₁ hn₂
  have hPS : 0 < PS g := mul_pos hP hS
  have hβ : 0 < β g := div_pos hPS hscale
  have hA : physicalP/2*denseS P g (n g) ≤ scale g := (le_div_iff₀ hS).mp haRatio.le
  have hβ₂ : β g ≤ 2 := by
    apply (div_le_iff₀ hscale).mpr
    dsimp only [PS]
    linarith
  have hΛ : Λ ∈ Icc 0 (Λmax/Real.sqrt (q g)) := by
    refine ⟨div_nonneg t.property hscale.le,?_⟩
    have hbound := (mul_le_mul_of_nonneg_left hSQ (half_pos hP).le).trans hA
    have hQpos : 0 < Real.sqrt (q g) := Real.sqrt_pos.mpr hfPos.2.2.1
    dsimp only [Λ]
    have hwt : (t:ℝ) ≤ w := by exact_mod_cast ht
    calc
      (t:ℝ)/scale g ≤ (w:ℝ)/scale g := div_le_div_of_nonneg_right hwt hscale.le
      _ ≤ (w:ℝ)/(physicalP/2*Real.sqrt (q g)) :=
        div_le_div_of_nonneg_left w.property (mul_pos (half_pos hP) hQpos) hbound
      _ = _ := by dsimp only [Λmax]; field_simp [hP.ne',hQpos.ne']
  have hΛτ : Λ ≤ τ g :=
    hΛ.2.trans (div_le_div_of_nonneg_right hRcut (Real.sqrt_nonneg _))
  have hTrim : (0 < b g) ∧ b g ≤ (2*Real.exp 1)⁻¹ ∧ δ g ≤ b g/4 := ⟨htr.2.1,htr.2.2.1,htr.2.2.2.1⟩
  have hδ0 : 0 ≤ δ g := Real.rpow_nonneg hfPos.2.2.1.le _
  have hbπ : b g < Real.pi/3 := by
    have hExp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hb₂ : b g ≤ (2:ℝ)⁻¹ := hTrim.2.1.trans
      ((inv_le_inv₀ (by positivity : 0 < (2:ℝ)*Real.exp 1) (by norm_num : 0 < (2:ℝ))).mpr
        (by linarith))
    norm_num at hb₂
    linarith [Real.pi_gt_three]
  have hα0 : 0 < α := by
    apply div_pos
    · linarith [div_nonneg (by positivity : 0 ≤ 4*δ g) hTrim.1.le]
    · apply sub_pos.mpr
      exact (div_lt_one Real.pi_pos).mpr (by linarith)
  obtain ⟨k,f,o,hf,root,side,hfull,hroot,hside,hPieces⟩ := he X (fun h => hX (Or.inl (Or.inl h)))
  obtain ⟨p,hp,hY,hGap⟩ := hPieces hs
  have hsides := fun i => (hside i).1
  have hgen := fun i => (hside i).2.1
  have hlabel := fun i => (hside i).2.2.1
  have hcap := fun i => (hside i).2.2.2
  have hlen (i : Fin k) : H.length (f i) ≤ δ g :=
    (mem_pruningWaists.mp ((hfull (f i)).mpr (mem_range_self i))).1
  have hnc := actual_source_cusp_not_compact W₀ g (n g) hs X (by omega)
  have hIso : X ∉ I g := fun h => hX (Or.inl (Or.inr h))
  have haveCount := hcounts X o f hf l p hp hY side root hroot hsides hgen hcap hlen hIso hGap hG hnc Λ hΛ
  let m := selectedNativeCapFraction A T AC o X f l p side (b g) (τ g)
  have hm : m ≤ η := hFrac g hg X (fun h => hX (Or.inr (Or.inl h))) o f hf l p hp hY
    side (b g) (δ g) hTrim.1.le hTrim.2.1 hbπ.le hTrim.2.2 hlen hsides hgen hlabel
  have hm1 : m < 1 := hm.trans_lt (by dsimp [η]; linarith)
  have hc : 0 ≤ c := (zero_le_one : (0:ℝ) ≤ 1).trans
    (htr.2.2.2.2.2.2.2.2.1)
  have hComp := original_count_sandwich_by_short_cap_scores A T AC Cuts o X f hf l
    p hp hY side hsides hgen hlabel (b g) (δ g) (τ g) Λ c hTrim.1.le hδ0 hbπ
    hTrim.2.2 hTrim.2.1 hfull hlen hS hg hΛ.1 hΛτ hc hG hm1 haveCount
  have hPSΛ : physicalP*denseS P g (n g)*Λ = β g*(t:ℝ) := by
    dsimp only [Λ,β,PS]
    ring
  dsimp only at hComp
  rw [hPSΛ] at hComp
  have hLower : (1-(ζ:ℝ))* (t:ℝ) ≤ (1-m)*(t:ℝ)/α := by
    apply (le_div_iff₀ hα0).mpr
    have h1 : (1-(ζ:ℝ))*α ≤ 1-m := by
      refine (mul_le_mul_of_nonneg_left halpha.le (sub_nonneg.mpr hζ1.le)).trans ?_
      dsimp only [η] at hm ⊢
      nlinarith [sq_nonneg (ζ:ℝ)]
    calc
      _ = ((1-(ζ:ℝ))*α)*(t:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 t.property
  have hL₂ : β g*(((1-ζ)*t:ℝ≥0):ℝ) ≤ (1-m)*(β g*(t:ℝ))/α := by
    rw [NNReal.coe_mul,NNReal.coe_sub hζ₁.le,NNReal.coe_one]
    exact (mul_le_mul_of_nonneg_left hLower hβ.le).trans_eq (by ring)
  have hUp₂ : c*(β g*(t:ℝ)) ≤ β g*(((1+ζ)*t:ℝ≥0):ℝ) := by
    rw [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one]
    calc
      _ ≤ (1+(ζ:ℝ))*(β g*(t:ℝ)) := mul_le_mul_of_nonneg_right hd.le (mul_nonneg hβ.le t.property)
      _ = _ := by ring
  have hW₂ : β g*(((1+ζ)*t:ℝ≥0):ℝ) ≤ 4*(w:ℝ) := by
    rw [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one]
    have ht' : (t:ℝ) ≤ w := by exact_mod_cast ht
    calc
      _ ≤ 2*(2*(w:ℝ)) := by
        gcongr
        linarith
      _ = _ := by ring
  have hW₁ : β g*(((1-ζ)*t:ℝ≥0):ℝ) ≤ 4*(w:ℝ) := by
    apply le_trans _ hW₂
    rw [NNReal.coe_mul,NNReal.coe_sub hζ₁.le,NNReal.coe_one,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one]
    gcongr
    linarith
  have hSgood : X ∉ U g := fun h => hX (Or.inr (Or.inr h))
  have hEq1 := hscores X hSgood _ hW₁
  have hEq2 := hscores X hSgood _ hW₂
  have hSpectrum : ((Ξ g (n g) X).count ℝ≥0 (nnrealPrefixWindow t) : ℝ≥0∞) =
      ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ (t:ℝ)/scale g} := by
    rw [← PointMeasure.count_spec,hΞ g (n g) hg₁ hn₂ X hs]
    exact actual_scaled_prefix_eq_low_energy A T AC W₀ hGraph hg₁ hn₂ X hs t
  change (originalSupercriticalScorePoint H X).count ℝ≥0 (nnrealPrefixWindow ((1-ζ)*t)) ≤
      (Ξ g (n g) X).count ℝ≥0 (nnrealPrefixWindow t) ∧ _
  constructor
  · apply (Nat.cast_le (α := ℝ≥0∞)).mp
    rw [hSpectrum,
      supercritical_score_prefix_eq_capCount H hg₁ hn₂,←hEq1]
    exact (Nat.cast_le.mpr (short_score_mono X (δ g) hL₂)).trans hComp.1
  · apply (Nat.cast_le (α := ℝ≥0∞)).mp
    rw [hSpectrum,
      supercritical_score_prefix_eq_capCount H hg₁ hn₂,←hEq2]
    exact hComp.2.trans (Nat.cast_le.mpr (short_score_mono X (δ g) hUp₂))

include C MI in
/-- From the actual §17 cut event and its same-piece Neumann gaps, prove the
literal spectral and physical score sandwich on a shared WP event. -/
theorem original_supercritical_prefix_sandwich_of_cut_gap_event
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g)
    (a C_M : ℝ) (ha : 0 < a) (hC : 0 < C_M)
    (hEvent : SupercriticalCutGapEvent A T AC Cuts W₀ n a C_M) :
    MultiplicativePrefixSandwich (fun g => wpProbability G g (n g))
      (fun g => sourceDenseSpectrumPointAg W₀ hGraph R₀ g (n g))
      (fun _ X => originalSupercriticalScorePoint H X) := by
  apply original_supercritical_prefix_sandwich_of_cut_gap_event_of_readout A T AC Cuts W₀ hGraph C MI
    n hn M hM hDensity (sourceDenseSpectrumPointAg W₀ hGraph R₀) _ a C_M ha hC hEvent
  intro g n hg hn X hs
  rw [sourceDenseSpectrumPointAg_eq_source W₀ hGraph R₀ g n hg hn X hs]
  rfl

include C MI in
/-- The genuine spectral law (17.2) conditional on the original
same-surface cut event and piece gaps from (17.5). -/
theorem source_supercritical_spectral_poisson_of_cut_gap_event_of_readout
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g)
    (Ξ : ∀ g n, G.Moduli g n (fun _ => 0) → PointMeasure ℝ≥0)
    (hΞ : ∀ g n, 1 ≤ g → 2 ≤ n → ∀ (X : G.Moduli g n (fun _ => 0)) (hs : Stable g n),
      (Ξ g n X).toMeasure = actualScaledMeasure (literalFamily W₀ hGraph g n hs) P g n X)
    (hm : ∀ g n, Measurable (Ξ g n))
    (a C_M : ℝ) (ha : 0 < a) (hC : 0 < C_M)
    (hEvent : SupercriticalCutGapEvent A T AC Cuts W₀ n a C_M) :
    ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => Ξ g (n g)) Q id := by
  obtain ⟨Q,hQ,hYlaw⟩ := original_supercritical_score_poisson H T C MI id n tendsto_id hn M hM hDensity
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((pants_fast_cusps_tendsto_atTop n hn).eventually_ge_atTop 1)
  have hY : ∀ᶠ g in atTop, AEMeasurable (fun X : G.Moduli g (n g) (fun _ => 0) =>
      originalSupercriticalScorePoint H X) (wpProbability G g (n g)) :=
    Eventually.of_forall (fun g => finiteTypeScorePoint_aemeasurable H _ (n g-1) _)
  exact ⟨Q,hQ,lawConverges_of_multiplicative_sandwich _ _ _ hprob
    (Eventually.of_forall (fun g => (hm g (n g)).aemeasurable)) hY quadraticLengthIntensity Q hQ hYlaw
    (original_supercritical_prefix_sandwich_of_cut_gap_event_of_readout A T AC Cuts W₀ hGraph C MI
      n hn M hM hDensity Ξ hΞ a C_M ha hC hEvent)⟩

include C MI in
/-- The genuine spectral law (17.2) conditional on the original
same-surface cut event and piece gaps from (17.5). -/
theorem source_supercritical_spectral_poisson_of_cut_gap_event
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g)
    (a C_M : ℝ) (ha : 0 < a) (hC : 0 < C_M)
    (hEvent : SupercriticalCutGapEvent A T AC Cuts W₀ n a C_M) :
    ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => sourceDenseSpectrumPointAg W₀ hGraph R₀ g (n g)) Q id := by
  apply source_supercritical_spectral_poisson_of_cut_gap_event_of_readout A T AC Cuts W₀ hGraph C MI
    n hn M hM hDensity (sourceDenseSpectrumPointAg W₀ hGraph R₀) _ _ a C_M ha hC hEvent
  · intro g n hg hn X hs
    rw [sourceDenseSpectrumPointAg_eq_source W₀ hGraph R₀ g n hg hn X hs]
    rfl
  · intro g n
    unfold sourceDenseSpectrumPointAg
    exact (pointMeasureDilation_continuous_fixed _).measurable.comp
      (sourceDenseSpectrumPoint_measurable W₀ hGraph R₀ g n)

end WP.V5.Stage1.SupercriticalActualRates
