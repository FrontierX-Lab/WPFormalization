import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCapPhysicalSync
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.ShortWaistPlanarity
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.NativeShortWaistPlanarity
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.NativeOversizedCaps
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseEpsilonScale

/-! Match the old and actual physical small-cap types on the original
    Q.5 WP good event. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Topology
universe u v w z

namespace WP.V5.Stage1.PruningCapScoreComparison
open WP WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.RawFibre
open WP.V5.Stage1.SupercriticalActualRates WP.V5.Stage1.SinglePlanar
open WP.V5.EndpointWaists WP.V5.EndpointCuts WP.V5.DenseGeometry WP.V5.DenseShifts WP.V5.DenseScales

private theorem qPruning_cusp_budget_small (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ)/(g : ℝ)^3) atTop (𝓝 0))
    (C₁ : ℝ) :
    ∀ᶠ g in atTop, 2*qWaistCutoff g (n g) C₁ < (n g : ℝ) := by
  have hlog : Tendsto (fun g : ℕ => Real.log ((g : ℝ)+2)/(g : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R:=ℝ)))
    simpa only [Function.comp_def,pow_one,one_mul,add_assoc,add_neg_cancel,add_zero] using h
  have hlogn : Tendsto (fun g => Real.log ((n g : ℝ)+2)/(g : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hlog.const_mul 3)
    · exact Eventually.of_forall (fun g => div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) g, Nat.cast_nonneg (α:=ℝ) (n g)])) (by positivity))
    · filter_upwards [eventually_ge_atTop (1 : ℕ),hsub.eventually_lt_const (show (0:ℝ) < 1 by norm_num)]
        with g hg h
      have hgR : (1:ℝ) ≤ g := by exact_mod_cast hg
      have hgR₀ : (0:ℝ) < g := zero_lt_one.trans_le hgR
      have hnG : (n g : ℝ) ≤ (g : ℝ)^3 := by
        have h' := (div_lt_iff₀ (pow_pos hgR₀ 3)).mp h
        simpa using h'.le
      have hLogPow : Real.log (((g:ℝ)+2)^3) = 3*Real.log ((g:ℝ)+2) := by
        rw [Real.log_pow]
        norm_num
      rw [← mul_div_assoc,←hLogPow]
      apply div_le_div_of_nonneg_right _ hgR₀.le
      exact Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (g:ℝ)])
  have tLog := hlogn.const_mul (2*C₁)
  rw [mul_zero] at tLog
  have hLogSmall := tLog.eventually_lt_const (by norm_num : (0:ℝ) < 1)
  have hE := (actual_epsilon_cusp_genus_ratio n hn).eventually
    (lt_mem_nhds (by norm_num : (1:ℝ) < 5/2))
  filter_upwards [hLogSmall,hE,eventually_ge_atTop (1 : ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hL hE hg hn₂
  have hgR : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hε : 0 < denseEpsilon g (n g) :=
    sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr
      (general_planar_saddle_mem g (n g) hg hn₂).2)
  have hεn : (g : ℝ) < denseEpsilon g (n g) * (n g : ℝ) := by
    simpa only [one_mul] using (lt_div_iff₀ hgR).mp hE
  have hLog : 2*C₁*Real.log ((n g : ℝ)+2) < (g : ℝ) := by
    rw [← mul_div_assoc] at hL
    simpa only [one_mul] using (div_lt_iff₀ hgR).mp hL
  unfold qWaistCutoff
  rw [mul_div_assoc,← mul_assoc,← mul_div_assoc]
  apply (div_lt_iff₀ hε).mpr
  rw [mul_comm (n g:ℝ)]
  exact hLog.trans hεn

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {SB : SourceBundle A AC.complete_domain} (W₀ : ClassicalWPSource SB)
  (Slices : ClassicalBorderedSlices W₀) (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)

/-- For each physical short waist, both descriptions give its planar
    cusp number on the original sample. -/
def PhysicalShortWaistTypeAgreement {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (β : Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group) (δ : ℝ) : Prop :=
  ∀ (γ : H.Primitive g n X) (hδ : H.length γ ≤ δ),
    ∃ (S₀ S₁ : Finset (Fin n)) (hγ : H.simple γ),
      let D := descriptor (A.model g n X) (AC.complete_domain g n X)
        (chosenSourceLift (A.model g n X).surface) β (ambientSingletonWaistWindow A T AC X γ hγ δ hδ)
      H.planarSide γ = some S₀ ∧ S₀.card = S₁.card ∧ D.PlanarSide 0 S₁ ∧
        ∀ S : Finset (Fin n), D.PlanarSide 0 S → S₀.card = S.card

include Cuts Slices C MI in
/-- On the dense pruning window, the actual small cap and the old Q.5
    label pick the same physical cusp number for each short original waist. -/
theorem q_native_short_cap_types_high_probability (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ)/(g : ℝ)^3) atTop (𝓝 0))
    (C₁ : ℝ) (hC₁ : 4 ≤ C₁) :
    let δ g := qPruningLength (n g)
    ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (Bad g)) ∧
      Tendsto (fun g => wpProbability G g (n g) (Bad g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop,∀ (st : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _ => 0)), X ∉ Bad g →
        PhysicalShortWaistTypeAgreement A T AC X (sourceCuspEquiv W₀ g (n g) st X) (δ g) := by
  intro δ
  let K (g : ℕ) := qWaistCutoff g (n g) C₁
  let μ (g : ℕ) := wpProbability G g (n g)
  have hnLimit := dense_cusps_tendsto n hn
  have hlog : Tendsto (fun g => Real.log ((n g : ℝ)+2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2
      (tendsto_natCast_atTop_atTop.comp hnLimit))
  have hδlim : Tendsto δ atTop (𝓝 0) := hlog.inv_tendsto_atTop
  have hδ₀ : ∀ᶠ g in atTop, 0 ≤ δ g := (hlog.eventually_ge_atTop 1).mono (fun g h =>
    inv_nonneg.mpr (zero_le_one.trans h))
  have hδI : ∀ᶠ g in atTop, δ g ∈ Icc (0:ℝ) 1 :=
    hδ₀.and ((hδlim.eventually_lt_const (by norm_num : (0:ℝ)<1)).mono (fun _ h => h.le))
  obtain ⟨D,_,B₀,hB₀,hB₀real,hOld⟩ :=
    actual_short_waist_planarity_at_shrinking_length T C MI n δ hδlim hδ₀
  have hB₀limit : Tendsto (fun g => μ g (B₀ g)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB₀real
    rw [ENNReal.ofReal_zero] at h
    apply h.congr
    intro g
    let _ := wpProbability_isFinite G g (n g)
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  let B₁ (g : ℕ) := qOversizedCapEvent H g (n g) (K g) (δ g)
  have hB₁lim := qOversizedCap_probability_tendsto_zero H T MI id n tendsto_id hnLimit C₁ hC₁
  obtain ⟨E,hE,N,hN,hNp⟩ := original_native_short_nonplanar_probability_bound
    A AC.complete_domain T MI W₀ Slices
  have hStable (g : ℕ) (h : N ≤ g) : WP.Stable g (n g) := by unfold WP.Stable; omega
  let B₂ (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    if h : N ≤ g ∧ δ g ∈ Icc (0:ℝ) 1 then
      originalNonplanarShortWaistEvent A AC.complete_domain W₀ (hStable g h.1) (δ g) else ∅
  let B₃ (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    if h : N ≤ g then nativeOversizedCapEvent A AC.complete_domain W₀ (hStable g h) (K g) (δ g) else ∅
  have hB₂ (g : ℕ) : MeasurableSet (B₂ g) := by
    unfold B₂
    split_ifs with h
    · exact (hNp g (n g) h.1 _ (δ g) h.2).1
    · exact MeasurableSet.empty
  have hB₃ (g : ℕ) : MeasurableSet (B₃ g) := by
    unfold B₃
    split_ifs with h
    · exact (native_oversized_cap_probability_le_lintegral A AC.complete_domain T MI W₀ Slices
        (hN.trans h) (hStable g h) (K g) (δ g)).1
    · exact MeasurableSet.empty
  have hB₂lim : Tendsto (fun g => μ g (B₂ g)) atTop (𝓝 0) := by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hδlim.pow 2).const_mul E)
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,ENNReal.ofReal_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall (fun _ => zero_le))
    filter_upwards [eventually_ge_atTop N,hδI] with g hg hd
    have hh : N ≤ g ∧ δ g ∈ Icc (0:ℝ) 1 := ⟨hg,hd⟩
    simpa only [μ,B₂,dite_eq_left hh,Function.comp_def] using (hNp g (n g) hg (hStable g hg) (δ g) hd).2
  have hB₃lim : Tendsto (fun g => μ g (B₃ g)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (qOversizedCap_ofReal_mean_tendsto_zero H T MI id n tendsto_id hnLimit C₁ hC₁)
      (Eventually.of_forall (fun _ => zero_le))
    filter_upwards [eventually_ge_atTop N] with g hg
    let st := hStable g hg
    have hOldInt : Integrable (fun X : G.Moduli g (n g) (fun _ => 0) =>
        (qOversizedCapCount H X (K g) (δ g) : ℝ)) (μ g) := by
      simp only [qOversizedCapCount,Nat.cast_sum]
      exact integrable_finsetSum _ (fun k _ => single_planar_integrable G T MI (by omega) k (δ g))
    have hEq := ofReal_integral_eq_lintegral_ofReal hOldInt
      (Eventually.of_forall (fun X => Nat.cast_nonneg (qOversizedCapCount H X (K g) (δ g))))
    simp only [ENNReal.ofReal_natCast] at hEq
    change μ g (B₃ g) ≤ ENNReal.ofReal (∫ X : G.Moduli g (n g) (fun _ => 0),
      (qOversizedCapCount H X (K g) (δ g) : ℝ) ∂μ g)
    rw [show B₃ g = nativeOversizedCapEvent A AC.complete_domain W₀ st (K g) (δ g)
      from dite_eq_left hg,hEq]
    exact ((native_oversized_cap_probability_le_lintegral A AC.complete_domain T MI W₀ Slices
        (hN.trans hg) st (K g) (δ g)).2).trans_eq
      (native_oversized_cap_count_lintegral_eq A AC.complete_domain T MI W₀ Slices
        (hN.trans hg) st (K g) (δ g)).2
  let Bad (g : ℕ) := (B₀ g ∪ B₁ g) ∪ (B₂ g ∪ B₃ g)
  refine ⟨Bad,fun g => ((hB₀ g).union (qOversizedCapEvent_measurable H g _ _ _)).union
    ((hB₂ g).union (hB₃ g)),?_,?_⟩
  · have ht := (hB₀limit.add hB₁lim).add (hB₂lim.add hB₃lim)
    simp only [add_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall (fun _ => zero_le)) (Eventually.of_forall (fun g =>
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))))
  · filter_upwards [hOld,eventually_ge_atTop N,hδI,
      qPruning_cusp_budget_small n hn hsub C₁] with g hOld hg hd hK
    intro st X hX γ hγδ
    have h₀ : X ∉ B₀ g := fun h => hX (Or.inl (Or.inl h))
    have h₁ : X ∉ B₁ g := fun h => hX (Or.inl (Or.inr h))
    have h₂ : X ∉ B₂ g := fun h => hX (Or.inr (Or.inl h))
    have h₃ : X ∉ B₃ g := fun h => hX (Or.inr (Or.inr h))
    obtain ⟨S₀,hS₀⟩ := Option.ne_none_iff_exists'.mp (hOld.2 X h₀ γ hγδ)
    have hγ := H.planar_simple γ S₀ hS₀
    let σ := ambientSingletonWaistWindow A T AC X γ hγ (δ g) hγδ
    let D := descriptor (A.model g (n g) X) (AC.complete_domain g (n g) X)
      (chosenSourceLift (A.model g (n g) X).surface) (sourceCuspEquiv W₀ g (n g) st X) σ
    have hN₂ : X ∉ originalNonplanarShortWaistEvent A AC.complete_domain W₀ st (δ g) := by
      simpa only [B₂,dite_eq_left (show N ≤ g ∧ δ g ∈ Icc (0:ℝ) 1 from ⟨hg,hd⟩)] using h₂
    obtain ⟨S₁,hS₁⟩ : ∃ S₁, D.PlanarSide 0 S₁ := by
      by_contra h
      exact hN₂ ⟨σ,h⟩
    have hk₀ : (S₀.card : ℝ) ≤ K g := by
      by_contra! h
      exact h₁ ((mem_qOversizedCapEvent_iff H X (K g) (δ g)).mpr ⟨γ,hγδ,S₀,hS₀,h⟩)
    have hk₁ (S : Finset (Fin (n g))) (hS : D.PlanarSide 0 S) : (S.card : ℝ) ≤ K g := by
      by_contra! h
      have hN₃ : X ∉ nativeOversizedCapEvent A AC.complete_domain W₀ st (K g) (δ g) := by
        simpa only [B₃,dite_eq_left hg] using h₃
      exact hN₃ ⟨σ,S,hS,h⟩
    have hsmall (k : ℕ) (hk : (k : ℝ) ≤ K g) : 2*k < 2*g+n g := by
      have hlt : 2*(k:ℝ) < 2*(g:ℝ)+(n g:ℝ) := by
        change 2*K g < (n g:ℝ) at hK
        linarith only [hk,hK,Nat.cast_nonneg (α:=ℝ) g]
      exact_mod_cast hlt
    have hMatch (S : Finset (Fin (n g))) (hS : D.PlanarSide 0 S) : S₀.card = S.card :=
      same_small_original_waist_cusp_count A T AC Cuts X (by omega) γ hγ (δ g) hγδ
        (sourceCuspEquiv W₀ g (n g) st X) S₀ S hS₀ hS (hsmall _ hk₀) (hsmall _ (hk₁ S hS))
    exact ⟨S₀,S₁,hγ,hS₀,hMatch S₁ hS₁,hS₁,hMatch⟩

end WP.V5.Stage1.PruningCapScoreComparison
