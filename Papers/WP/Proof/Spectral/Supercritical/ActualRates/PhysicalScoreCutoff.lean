import Papers.WP.Proof.Spectral.Supercritical.ActualRates.AllTypeScoreLaw
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.PhysicalScoreVoid
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCapScoreCutoff

/-! The actual bounded-density short-cut catalogue contains every cap
in a fixed physical score window, with high WP probability. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u v w z

namespace WP.V5.Stage1.SupercriticalPlanarScore
open WP WP.External WP.RandomGeometry WP.Probability WP.V5.DenseGeometry WP.V5.DenseCapCount
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.EndpointWaists
open MeasureTheory Set Filter
open scoped BigOperators NNReal ENNReal _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

/-- Exact equality between the two positive scalar choices for the same
original physical score prefixes. -/
theorem supercritical_score_prefix_eq_capCount {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ≥0) :
    (originalSupercriticalScorePoint H X).count ℝ≥0 (nnrealPrefixWindow t) =
      capScoreCount H X ((physicalP*denseS P g n/supercriticalScale P g n)*(t:ℝ)) univ := by
  rw [originalSupercriticalScorePoint_prefix H hg hn,capScoreCount]
  simp only [capScoreMarkIndices,mem_univ,Finset.filter_true]
  have hS := (dense_parameters_positive P g n hg hn).2.2.2.2
  have hA : 0 < supercriticalScale P g n := by
    unfold supercriticalScale
    exact mul_pos (by unfold physicalP; positivity) (Real.sqrt_pos.mpr
      (mul_pos (pantsScale_positive g n hg hn) (dense_parameters_positive P g n hg hn).2.2.2.1))
  have hP : 0 < physicalP := by unfold physicalP; positivity
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  unfold capScoreRadius
  push_cast
  field_simp [hS.ne',hA.ne',hP.ne']
  all_goals ring

include T MI in
/-- With the literal (17.4) length cutoff, all physical waists in a bounded
score window are retained in the short catalogue. The negligible event
uses the actual complete all-type large-type tail. -/
theorem actual_short_cut_contains_bounded_score_window (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g)
    (C_M W : ℝ) (hW : 0 ≤ W) :
    let δ (g : ℕ) := (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) C_M).1
    ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (Bad g)) ∧
      Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, ∀ X ∉ Bad g, ∀ t ≤ W,
        shortCapScoreCount (H := H) X (δ g) t = capScoreCount H X t univ := by
  dsimp only
  let q (g : ℕ) := primitivePlanarEffectiveScale g (n g)
  let δ (g : ℕ) := (supercriticalCutoffs (q g) C_M).1
  let Bad (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    if h : 1 ≤ g ∧ 2 ≤ n g then
      {X | shortCapScoreCount (H := H) X (δ g) W ≠ capScoreCount H X W univ}
    else ∅
  have hmeas (g : ℕ) : MeasurableSet (Bad g) := by
    by_cases hh : 1 ≤ g ∧ 2 ≤ n g
    · simp only [Bad,dite_eq_left hh]
      exact (measurableSet_eq_fun (measurable_shortCapScoreCount (H := H) hh.1 hh.2 (δ g) W)
        (capScoreCount_measurable H g (n g) W univ)).compl
    · simp [Bad,hh]
  have hQ := primitive_planar_scale_tendsto_atTop n hn
  have hδ : Tendsto (fun g => δ g * Real.sqrt (q g)) atTop atTop := by
    apply ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/5)).comp hQ).congr'
    filter_upwards [hQ.eventually_gt_atTop (0:ℝ)] with g hg
    change (q g)^(2/5:ℝ) = (q g)^(-1/10:ℝ)*Real.sqrt (q g)
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hg]
    congr 1
    norm_num
  have he := (eventually_ge_atTop (1:ℕ)).and (WP.Spectral.fast_cusps_eventually_two n hn)
  have hBadLimit : Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun a ha => Eventually.of_forall (fun _ => ha.trans_le measureReal_nonneg),?_⟩
    intro a ha
    obtain ⟨J,hJ⟩ := scoreBadEvent_small H T MI n hn M hM hDensity W hW (a/2) (half_pos ha)
    filter_upwards [hJ J le_rfl,he,hδ.eventually_ge_atTop ((J:ℝ)*W)] with g hg hg' hshort
    let _ := wpProbability_isFinite G g (n g)
    have hp := dense_parameters_positive P g (n g) hg'.1 hg'.2
    have hQ₀ : 0 < Real.sqrt (q g) := Real.sqrt_pos.mpr hp.2.2.1
    have hS : Real.sqrt (q g) ≤ denseS P g (n g) := by
      unfold denseS
      apply Real.sqrt_le_sqrt
      exact le_mul_of_one_le_right hp.2.2.1.le (areaMoment_two_ge_one P _ ⟨hp.1.1.le,hp.1.2⟩)
    have hsub : Bad g ⊆ scoreBadEvent H n W J g := by
      intro X hx
      by_contra hX
      simp only [Bad,dite_eq_left hg',Set.mem_ofPred_eq] at hx
      apply hx
      apply (shortCapScoreCount_eq_full_iff hg'.1 hg'.2 X (δ g) W).mpr
      intro c S hSide hScore
      have hk := H.planar_stable c S hSide
      have hk0 : 0 ≤ (S.card:ℝ)-1 := by
        have hs : (2:ℝ) ≤ S.card := by exact_mod_cast hk
        linarith
      have hphys := (capScore_le_iff_length_le P hg'.1 hg'.2 hk W (H.length c)).mp hScore
      have hlen : H.length c ≤ scoreWaistRadius g (n g) S.card W :=
        hphys.trans (div_le_div_of_nonneg_left (mul_nonneg hW hk0) hQ₀ hS)
      by_cases hlarge : J+2 ≤ S.card
      · have hmem : S.card ∈ Finset.Icc (J+2) (n g) :=
          Finset.mem_Icc.mpr ⟨hlarge,by simpa using Finset.card_le_univ S⟩
        have hpos : 0 < H.planarCount X S.card (scoreWaistRadius g (n g) S.card W) := by
          rw [H.planarCount_eq_card,Finset.card_pos]
          exact ⟨c,(H.mem_shortPlanar _ _ _ _).mpr ⟨hlen,S,hSide,rfl⟩⟩
        have hsum : H.planarCount X S.card (scoreWaistRadius g (n g) S.card W) ≤
            largeTypeScoreCount H X J W :=
          Finset.single_le_sum (f := fun k => H.planarCount X k (scoreWaistRadius g (n g) k W))
            (fun _ _ => Nat.zero_le _) hmem
        exact False.elim (hX (hpos.trans_le hsum))
      · apply hlen.trans
        unfold scoreWaistRadius
        apply (div_le_iff₀ hQ₀).mpr
        have hs : (S.card:ℝ) ≤ (J:ℝ)+1 := by exact_mod_cast (show S.card ≤ J+1 by omega)
        exact (mul_le_mul_of_nonneg_left (show (S.card:ℝ)-1 ≤ J by linarith)
          hW).trans ((by rw [mul_comm W] : W*(J:ℝ) = J*W).le.trans hshort)
    exact ((measureReal_mono hsub).trans hg).trans_lt (half_lt_self ha)
  refine ⟨Bad,hmeas,hBadLimit,?_⟩
  filter_upwards [he] with g hg
  intro X hX t ht
  have hFull : shortCapScoreCount (H := H) X (δ g) W = capScoreCount H X W univ := by
    by_contra hneq
    exact hX (by simpa only [Bad,dite_eq_left hg,Set.mem_ofPred_eq] using hneq)
  have hP := (shortCapScoreCount_eq_full_iff hg.1 hg.2 X (δ g) W).mp hFull
  exact (shortCapScoreCount_eq_full_iff hg.1 hg.2 X (δ g) t).mpr
    (fun c S hs hscore => hP c S hs (hscore.trans ht))

end WP.V5.Stage1.SupercriticalPlanarScore
