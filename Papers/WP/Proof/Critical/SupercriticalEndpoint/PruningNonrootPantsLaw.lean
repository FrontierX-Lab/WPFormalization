import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningLength
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRoot
import Papers.WP.Proof.RandomGeometry.PantsConcentration
import Papers.WP.Proof.RandomGeometry.V5Dense.DensePhysicalWaist
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseScaleBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The exact pruning cutoff contains at least two actual two-cusp pants
waists outside events of vanishing probability at growing density. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.DenseGeometry WP.V5.DenseScales WP.V5.DenseShifts
open scoped Topology ENNReal

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    (H : HyperbolicCurveGeometry.{u, v, w} G)

def qTooFewPantsEvent (g n : ℕ) : Set (G.Moduli g n (fun _ => 0)) :=
  {X | H.pantsCount X (qPruningLength n) < 2}

theorem qTooFewPantsEvent_measurable (g n : ℕ) : MeasurableSet (qTooFewPantsEvent H g n) :=
  measurableSet_lt (H.measurable_pantsCount _) measurable_const

/-- Each of the distinct pants waists belongs to the actual pruning
family, so at least two of them force a rank of at least two. -/
theorem qPruning_rank_ge_two_of_not_mem_qTooFewPantsEvent {g n r : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (hX : X ∉ qTooFewPantsEvent H g n)
    (f : Fin r → H.Primitive g n X)
    (hcover : ∀ γ ∈ pruningWaists X (qPruningLength n), γ ∈ range f) : 2 ≤ r := by
  classical
  have hN : 2 ≤ H.pantsCount X (qPruningLength n) := Nat.le_of_not_lt hX
  change 2 ≤ H.planarCount X 2 (qPruningLength n) at hN
  rw [H.planarCount_eq_card] at hN
  have hsub : H.shortPlanar X 2 (qPruningLength n) ⊆ Finset.univ.image f := by
    intro γ hγ
    obtain ⟨hl, S, hS, _⟩ := (H.mem_shortPlanar X 2 _ γ).mp hγ
    obtain ⟨i, hi⟩ := hcover γ (mem_pruningWaists.mpr ⟨hl, S, hS⟩)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hcard : (Finset.univ.image f).card ≤ r := by
    calc
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = _ := by simp
  exact hN.trans ((Finset.card_le_card hsub).trans hcard)

private theorem qPruning_pantsScale_tendsto (ns : ℕ → ℕ) (hd : DenseGrowth ns) :
    Tendsto (fun g => pantsScale g (ns g) * qPruningLength (ns g) ^ 2) atTop atTop := by
  let k := xCritical / (4 * physicalP)
  have hk : 0 < k := by unfold k physicalP; positivity [WP.Analysis.xCritical_pos_parameter]
  have hn := dense_cusps_tendsto ns hd
  have hnat : Tendsto (fun g : ℕ => (ns g : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp hn)
  have hratio₀ := primitive_planar_scale_ratio_tendsto_one ns (hn.eventually_ge_atTop 2)
  have hratio := hratio₀.eventually_lt_const (by norm_num : (1 : ℝ) < 2)
  have hnum := (actual_Q_cusp_ratio ns hd).eventually_const_lt (show k / 2 < k by linarith)
  have hlog₀ := isLittleO_log_rpow_rpow_atTop (s := 1) 2 (by norm_num)
  have hlog := hlog₀.tendsto_div_nhds_zero
  simp only [Real.rpow_two, Real.rpow_one] at hlog
  have hsmall : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hlog, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (pow_pos (Real.log_pos hx) _) (zero_lt_one.trans hx)
  have hbase : Tendsto (fun g => ((ns g : ℝ) + 2) * qPruningLength (ns g) ^ 2)
      atTop atTop := by
    convert (tendsto_inv_nhdsGT_zero.comp hsmall).comp hnat using 1
    ext g
    simp [qPruningLength, inv_div, inv_pow, div_eq_mul_inv]
  apply tendsto_atTop_mono' atTop _ (Tendsto.const_mul_atTop (show 0 < k / 8 by positivity) hbase)
  filter_upwards [hnum, hratio, hn.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ)]
    with g hQ hq hng hg
  have hnR : (2 : ℝ) ≤ ns g := by exact_mod_cast hng
  have hp := WP.V5.DenseCapCount.pantsScale_positive g (ns g) hg hng
  have h₁ : (k / 2) * (ns g : ℝ) < denseQ g (ns g) :=
    (lt_div_iff₀ (by linarith)).mp hQ
  have h₂ : denseQ g (ns g) < 2 * pantsScale g (ns g) := (div_lt_iff₀ hp).mp hq
  have h₃ := mul_le_mul_of_nonneg_left (show (ns g : ℝ) + 2 ≤ 2 * (ns g : ℝ) by linarith) hk.le
  have h₄ : k / 8 * ((ns g : ℝ) + 2) ≤ pantsScale g (ns g) := by linarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)

/-- The bad event that fewer than two actual two-cusp pants waists are
short enough to be pruned has original WP probability tending to zero. -/
theorem qTooFewPantsEvent_probability_tendsto_zero
    (T : MulticurveTopology.{u, v, w, z} G H) (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (ns : ℕ → ℕ) (hd : DenseGrowth ns) :
    Tendsto (fun g => wpProbability G g (ns g) (qTooFewPantsEvent H g (ns g))) atTop (𝓝 0) := by
  let L (g : ℕ) := qPruningLength (ns g)
  let q (g : ℕ) := pantsScale g (ns g) * (L g) ^ 2
  have hn := dense_cusps_tendsto ns hd
  have hnfast : Tendsto (fun g : ℕ => (ns g : ℝ) / Real.sqrt (g : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hd
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with g hg
    have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
    apply div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by linarith))
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simpa [pow_two] using mul_le_mul_of_nonneg_right hgR (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
  have hnat : Tendsto (fun g : ℕ => (ns g : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp hn)
  have hL : Tendsto L atTop (𝓝 0) := (Real.tendsto_log_atTop.comp hnat).inv_tendsto_atTop
  have hLp : ∀ᶠ g in atTop, 0 < L g := Eventually.of_forall (fun g =>
    inv_pos.mpr (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (ns g)])))
  have hq : Tendsto q atTop atTop := qPruning_pantsScale_tendsto ns hd
  have hconc := pants_concentration P G H T C MI ns hnfast L hLp hL hq (1 / 2) (by norm_num)
  have hlimit := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hconc
  simp only [ENNReal.ofReal_zero] at hlimit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimit
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hq.eventually_ge_atTop 4,
    WP.Spectral.wpProbability_eventually_probability P G ns (hn.eventually_ge_atTop 1)]
    with g hqg hprob
  let _ : IsProbabilityMeasure (wpProbability G g (ns g)) := hprob
  change _ ≤ ENNReal.ofReal ((wpProbability G g (ns g)) _).toReal
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply measure_mono
  intro X hX
  have hc : H.pantsCount X (L g) < 2 := hX
  have hcR : (H.pantsCount X (L g) : ℝ) ≤ 1 := by
    exact_mod_cast (show H.pantsCount X (L g) ≤ 1 by omega)
  have hfrac : (H.pantsCount X (L g) : ℝ) / q g ≤ 1 / 2 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  change (1 / 2 : ℝ) ≤ |(H.pantsCount X (L g) : ℝ) / q g - 1|
  rw [abs_of_nonpos (by linarith)]
  linarith

end WP.V5.EndpointCuts
