import Papers.WP.Proof.RandomGeometry.GeneralPlanarTypeTailAsymptotics
import Papers.WP.Proof.Statements.V5.DenseGeometry.ScalarStatements
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.Tail
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.Mean

/-! The L.2 single-waist exclusion at the original bounded-density scale. -/
noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates
open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.EndpointWaists
open Filter Set MeasureTheory
open scoped ENNReal BigOperators _root_.Topology

/-- The original long low-ratio waist event has vanishing probability
with the same logarithmic cusp cutoff as the full short cut. The ratio
coefficient can be chosen independently of that cutoff. -/
theorem actual_long_waist_event_uniform_probability
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (M : ℝ) (hM : 0 < M) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n : ℕ → ℕ) (_hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
        (_hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M * g), ∀ C_M ≥ C₀, ∀ D > 0,
      let q g := primitivePlanarEffectiveScale g (n g)
      let δ g := (supercriticalCutoffs (q g) C_M).1
      let K g := (supercriticalCutoffs (q g) C_M).2.2.1
      let u g := δ g/(D*Real.log (q g+2))
      Tendsto (fun g => (wpProbability G g (n g)).real
        (qLongWaistEvent H g (n g) (K g) (u g))) atTop (𝓝 0) := by
  obtain ⟨x₀,hx₀,hx⟩ := (super_compact_weight_tail P).1 M hM
  let e₀ := 1-x₀/xCritical
  have he₀ : 0 < e₀ := sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx₀.2)
  refine ⟨4/e₀,by positivity,?_⟩
  intro n hn hDensity C_M hCM D hD₀
  dsimp only
  let q g := primitivePlanarEffectiveScale g (n g)
  let δ g := (supercriticalCutoffs (q g) C_M).1
  let L g := Real.log (q g+2)
  let u g := δ g/(D*L g)
  let K g := C_M*L g
  let Bad g := qLongWaistEvent H g (n g) (K g) (u g)
  have hCM₀ : 0 < C_M := (show 0 < 4/e₀ by positivity).trans_le hCM
  have hCM' := (div_le_iff₀ he₀).mp hCM
  have hQ := primitive_planar_scale_tendsto_atTop n hn
  have hQ₂ := tendsto_atTop_add_const_right _ 2 hQ
  have hδ : Tendsto δ atTop (𝓝 0) := by
    apply ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp hQ).congr'
    exact Eventually.of_forall (fun g => by dsimp [δ,supercriticalCutoffs]; rw [neg_div])
  have hL := Real.tendsto_log_atTop.comp hQ₂
  have hU : Tendsto u atTop (𝓝 0) := by
    have h := hδ.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (hL.const_mul_atTop hD₀))
    rw [mul_zero] at h
    simpa only [u,div_eq_mul_inv,Function.comp_def] using h
  have hTU := hU.const_mul (2*Real.pi)
  rw [mul_zero] at hTU
  have hTilt := hTU.eventually
    (eventually_lt_nhds (show (0:ℝ) < e₀/4 by positivity))
  let W := generalPlanarTotalWeight P xCritical
  have hW : 0 ≤ W := general_planar_total_weight_nonneg P _ Analysis.xCritical_pos_parameter.le
  let E := 32/e₀^2*Real.exp (3/2)*W
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨A,C,hA,hC,hMean⟩ := qLongWaistCount_mean_bound_effective_scale H T MI
  have hT := pants_fast_cusps_tendsto_atTop n hn
  have hlim := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hQ₂).const_mul (C*E)
  rw [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ hlim
  filter_upwards [eventually_ge_atTop (2:ℕ),hT.eventually_ge_atTop 2,hDensity,
    primitive_planar_size_eventually n hT A,hQ.eventually_gt_atTop 0,hL.eventually_gt_atTop 0,
    hTilt,hU.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))]
    with g hg hn₂ hden hsize hq hl htilt hu₁
  have hu : 0 ≤ u g := div_nonneg (Real.rpow_nonneg hq.le _) (mul_nonneg hD₀.le hl.le)
  have hu₂ : (u g)^2 ≤ 1 := by simpa using pow_le_pow_left₀ hu hu₁.le 2
  let e := denseEpsilon g (n g)
  have he : e₀ ≤ e := by
    unfold e denseEpsilon e₀
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (hx g (n g) hg (by omega) hden).2
      Analysis.xCritical_pos_parameter.le
  have hs := general_planar_saddle_mem g (n g) (by omega) hn₂
  have ht : 2*Real.pi*u g ≤ e/4 := htilt.le.trans (by linarith)
  have hcoef : 2 ≤ e*C_M/2 := by
    have h := mul_le_mul_of_nonneg_right he hCM₀.le
    linarith
  have hexp : Real.exp (-e*K g/2) ≤ ((q g+2)^2)⁻¹ := by
    calc
      _ ≤ Real.exp (-(2*L g)) := by
        apply Real.exp_le_exp.mpr
        rw [show -e*K g/2 = -(e*C_M/2*L g) by dsimp [K]; ring]
        exact neg_le_neg (mul_le_mul_of_nonneg_right hcoef hl.le)
      _ = _ := by
        dsimp [L]
        rw [show (2:ℝ)*Real.log (q g+2) = Real.log ((q g+2)^2) by rw [Real.log_pow]; norm_num,
          Real.exp_neg,Real.exp_log (by positivity)]
  have hsum := qLongWaistTypes_sum_le_tail P hs ht (K := K g) (n g)
  have hWeight : (∑ k ∈ qLongWaistTypes (n g) (K g), qLongWaistWeight P
      (primitiveSaddleX g (n g)) (u g) k) ≤ E*((q g+2)^2)⁻¹ := by
    refine hsum.trans ((qLongWaistTail_le P (K := K g) hs ht).trans ?_)
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤32)
      (sq_pos_of_pos he₀) (pow_le_pow_left₀ he₀.le he 2)
    have hmul := mul_le_mul hdiv hexp (Real.exp_pos _).le (by positivity : 0 ≤ 32/e₀^2)
    calc
      _ = (32/e^2*Real.exp (-e*K g/2))*(Real.exp (3/2)*W) := by
        change 32/e^2*Real.exp (3/2-e*K g/2)*W = _
        rw [show 3/2-e*K g/2 = 3/2 + (-e*K g/2) by ring,Real.exp_add]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hmul (by positivity)).trans_eq (by dsimp [E]; ring)
  have hWeight₀ : 0 ≤ ∑ k ∈ qLongWaistTypes (n g) (K g), qLongWaistWeight P
      (primitiveSaddleX g (n g)) (u g) k :=
    Finset.sum_nonneg (fun k _ => qLongWaistWeight_nonneg P hs.1.le _ _)
  have hnum : C*(q g*(u g)^2*∑ k ∈ qLongWaistTypes (n g) (K g),
      qLongWaistWeight P (primitiveSaddleX g (n g)) (u g) k) ≤ (C*E)*(q g+2)⁻¹ := by
    calc
      _ ≤ C*(((q g+2)*1)*(E*((q g+2)^2)⁻¹)) := by
        gcongr
        linarith
      _ = _ := by field_simp
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((qLongWaistEvent_probability_le_mean H T MI hg (K g) (u g)).trans
      (ENNReal.ofReal_le_ofReal ((hMean g (n g) hg hn₂ hsize (K g) (u g) hu).trans hnum)))
  exact hreal.trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- The original long low-ratio waist event has vanishing probability
with the same logarithmic cusp cutoff as the full short cut. The ratio
coefficient can be chosen independently of that cutoff. -/
theorem actual_long_waist_event_high_probability
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C_M ≥ C₀, ∀ D > 0,
      let q g := primitivePlanarEffectiveScale g (n g)
      let δ g := (supercriticalCutoffs (q g) C_M).1
      let K g := (supercriticalCutoffs (q g) C_M).2.2.1
      let u g := δ g/(D*Real.log (q g+2))
      Tendsto (fun g => (wpProbability G g (n g)).real
        (qLongWaistEvent H g (n g) (K g) (u g))) atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀, hResult⟩ := actual_long_waist_event_uniform_probability T MI M hM
  exact ⟨C₀, hC₀, hResult n hn hDensity⟩

/-- The actual L.2 estimate excludes every long planar waist at the root
ratio threshold, including the full range of cusp types. -/
theorem actual_long_waist_low_ratio_high_probability
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g) (C_M : ℝ) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D ≥ D₀,
      let q g := primitivePlanarEffectiveScale g (n g)
      let δ g := (supercriticalCutoffs (q g) C_M).1
      let u g := δ g/(D*Real.log (q g+2))
      ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
        (∀ g, MeasurableSet (Bad g)) ∧
        Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) ∧
        ∀ᶠ g in atTop, ∀ X ∉ Bad g, ∀ c : H.Primitive g (n g) X, ∀ S,
          H.planarSide c = some S → H.length c ≤ qLongWaistRadius (u g) S.card →
          H.length c ≤ δ g := by
  obtain ⟨C₀,hC₀,hEvent⟩ := actual_long_waist_event_high_probability T MI n hn M hM hDensity
  have hπ : 0 < 2*Real.pi := by positivity
  refine ⟨2*Real.pi*C₀,mul_pos hπ hC₀,?_⟩
  intro D hD
  dsimp only
  let q g := primitivePlanarEffectiveScale g (n g)
  let δ g := (supercriticalCutoffs (q g) C_M).1
  let L g := Real.log (q g+2)
  let u g := δ g/(D*L g)
  let K g := (D/(2*Real.pi))*L g
  let Bad g := qLongWaistEvent H g (n g) (K g) (u g)
  have hD₀ : 0 < D := (mul_pos hπ hC₀).trans_le hD
  have hDC : C₀ ≤ D/(2*Real.pi) := (le_div_iff₀ hπ).mpr (by simpa only [mul_comm C₀] using hD)
  have hQ := primitive_planar_scale_tendsto_atTop n hn
  have hL := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 hQ)
  refine ⟨Bad,fun g => qLongWaistEvent_measurable H g (n g) _ _,
    hEvent _ hDC D hD₀,?_⟩
  filter_upwards [hQ.eventually_gt_atTop 0,hL.eventually_gt_atTop 0] with g hq hl
  intro X hX c S hSide hLen
  apply le_of_not_gt
  intro hLong
  have hu : 0 ≤ u g := div_nonneg (Real.rpow_nonneg hq.le _) (mul_nonneg hD₀.le hl.le)
  have huK : 2*Real.pi*u g*K g = δ g := by
    have hLne : L g ≠ 0 := hl.ne'
    dsimp [u,K]
    field_simp [hD₀.ne',hLne,Real.pi_ne_zero]
  have hK : K g < (S.card:ℝ) := by
    by_contra! h
    have hle : (S.card:ℝ)-1 ≤ K g := by linarith
    exact (hLong.trans_le hLen).not_ge
      ((mul_le_mul_of_nonneg_left hle (mul_nonneg (by positivity) hu)).trans_eq huK)
  exact hX ((qLongWaistCount_pos_iff H X (K g) (u g)).mpr ⟨c,S,hSide,hK,hLen⟩)

end WP.V5.Stage1.SupercriticalActualRates
