import Papers.WP.Proof.Spectral.Supercritical.EligibleCapMass.Count
import Papers.WP.Proof.RandomGeometry.V5Dense.ActualMomentCriticalBounds
import Papers.WP.Proof.RandomGeometry.GeneralPlanarTypeTailAsymptotics
import Papers.WP.Proof.RandomGeometry.V5Dense.DensePhysicalWaist
import Papers.WP.Proof.Spectral.Supercritical.RetainedCapBudget.Eligibility
import Papers.WP.Proof.Spectral.Supercritical.TrimmedMassRatio.Ratio

/-! The one-waist part of (Q.6), with the short physical length applied
before the boundary volume envelope. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z

namespace WP.V5.Stage1.PruningRetainedArea
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.Stage1.SinglePlanar WP.V5.Stage1.SupercriticalPlanarScore
open WP.V5.DenseM2 WP.V5.DensePositiveMoments WP.V5.DenseShifts WP.V5.DenseCapCount
open WP.V5.DenseScales
open scoped ENNReal _root_.Topology Classical

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H T)

/-- The complete weighted count of eligible short physical waists.
Each cusp type has its actual untrimmed planar-cap area, by Gauss–Bonnet. -/
def shortEligibleCapArea {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (tau delta : ℝ) : ℝ :=
  2 * Real.pi * ∑ j : Fin (n - 1), ((j.val : ℝ) + 1) *
    (H.planarCount X (j.val + 2) (min delta (physicalP * tau * ((j.val : ℝ) + 1))) : ℝ)

lemma shortEligibleCapArea_nonneg {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (tau delta : ℝ) :
    0 ≤ shortEligibleCapArea H X tau delta :=
  mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))

lemma shortEligibleCapArea_measurable {g n : ℕ} (tau delta : ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => shortEligibleCapArea H X tau delta) := by
  apply Measurable.const_mul
  exact Finset.measurable_sum _ (fun j _ =>
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (H.measurable_planarCount g n (j.val + 2) _)).const_mul _)

include T MI in
lemma shortEligibleCapArea_integrable {g n : ℕ} (hg : 2 ≤ g) (tau delta : ℝ) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) => shortEligibleCapArea H X tau delta)
      (wpProbability G g n) := by
  apply Integrable.const_mul
  exact integrable_finsetSum _ (fun j _ =>
    (single_planar_integrable G T MI hg (j.val + 2) _).const_mul _)

include T MI in
/-- The actual WP mean is controlled by the original third moment.
The physical volume error is bounded on lengths up to `delta` before
the nonnegative length integral is extended to `physicalP * tau * (k-1)`. -/
theorem short_eligible_cap_area_mean_le :
    ∃ A : ℝ, 0 < A ∧ ∀ g n : ℕ, 2 ≤ g → 2 ≤ n →
      A ≤ min (2 * (g : ℝ) - 1) ((n - 1 : ℕ) : ℝ) →
      primitiveSaddleX g n ∈ Ico (0 : ℝ) xCritical →
      ∀ tau delta : ℝ, 0 ≤ tau → 0 ≤ delta →
      (∫ X : G.Moduli g n (fun _ => 0), shortEligibleCapArea H X tau delta
        ∂wpProbability G g n) ≤
      (6 * Real.pi * physicalP ^ 2) * Real.exp delta * denseQ g n * tau ^ 2 *
        areaMoment P 3 (primitiveSaddleX g n) := by
  obtain ⟨A, hA, hbound⟩ := actual_supercritical_one_waist_bound H T MI
  refine ⟨A, hA, ?_⟩
  intro g n hg hn hsize hx tau delta hτ hδ
  obtain ⟨hQ, htype⟩ := hbound g n hg hn hsize
  let f : ℕ → ℝ := fun j => ((j : ℝ) + 1) ^ 3 *
    generalPlanarTypeWeight P (j + 2) (primitiveSaddleX g n)
  have hf (j : ℕ) : 0 ≤ f j :=
    mul_nonneg (by positivity) (general_planar_type_weight_nonneg P _ _ hx.1)
  have hpow (j : ℕ) : Real.rpow ((j : ℝ) + 1) 3 = ((j : ℝ) + 1) ^ 3 := by
    exact Real.rpow_natCast _ 3
  have hs : Summable f := by
    have h := (actual_moment_radius_comparison P 3 (by norm_num) 2 (by norm_num)
      (by norm_num) _ hx).1
    simpa only [f, hpow] using h
  have hsum : (∑ j : Fin (n - 1), f j.val) ≤ areaMoment P 3 (primitiveSaddleX g n) := by
    rw [Fin.sum_univ_eq_sum_range f, areaMoment]
    simpa only [hpow] using hs.sum_le_tsum (Finset.range (n - 1)) (fun j _ => hf j)
  have hP : 0 ≤ physicalP := by unfold physicalP; positivity
  unfold shortEligibleCapArea
  rw [integral_const_mul, integral_finsetSum _ (fun j _ =>
    (single_planar_integrable G T MI hg (j.val + 2) _).const_mul ((j.val : ℝ) + 1))]
  simp_rw [integral_const_mul]
  calc
    _ ≤ 2 * Real.pi * ∑ j : Fin (n - 1), ((j.val : ℝ) + 1) *
        ((3 * physicalP ^ 2 * Real.exp delta * denseQ g n * tau ^ 2) *
          (((j.val : ℝ) + 1) ^ 2 * generalPlanarTypeWeight P (j.val + 2) (primitiveSaddleX g n))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      let L := min delta (physicalP * tau * ((j.val : ℝ) + 1))
      have hL : 0 ≤ L := le_min hδ (mul_nonneg (mul_nonneg hP hτ) (by positivity))
      have htype' := htype (j.val + 2) (by omega) (by omega) L hL
      have hw := general_planar_type_weight_nonneg P (j.val + 2) (primitiveSaddleX g n) hx.1
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ 3 * primitivePlanarEffectiveScale g n * L ^ 2 *
            generalPlanarTypeWeight P (j.val + 2) (primitiveSaddleX g n) * Real.exp L := htype'
        _ ≤ 3 * primitivePlanarEffectiveScale g n * (physicalP * tau * ((j.val : ℝ) + 1)) ^ 2 *
            generalPlanarTypeWeight P (j.val + 2) (primitiveSaddleX g n) * Real.exp delta := by
          gcongr
          · exact min_le_right _ _
          · exact min_le_left _ _
        _ = _ := by unfold denseQ; ring
    _ = (6 * Real.pi * physicalP ^ 2) * Real.exp delta * denseQ g n * tau ^ 2 *
        ∑ j : Fin (n - 1), f j.val := by
      simp only [Finset.mul_sum, f]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ _ := by unfold denseQ; gcongr

include T MI in
/-- The area clause of (Q.6) on the paper's log cutoffs, for the measurable
count dominating the retained caps. Constants are fixed before the dense
cusp family. -/
theorem dense_short_eligible_cap_area_mean_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ → ℕ, DenseGrowth n →
      ∀ᶠ g : ℕ in atTop,
        let L := Real.log ((n g : ℝ) + 2)
        let R := L ^ 2
        let tau := R / denseS P g (n g)
        (∫ X : G.Moduli g (n g) (fun _ => 0), shortEligibleCapArea H X tau L⁻¹
          ∂wpProbability G g (n g)) ≤ C * R ^ 2 / denseEpsilon g (n g) := by
  obtain ⟨A, hA, hmean⟩ := short_eligible_cap_area_mean_le H T MI
  obtain ⟨D, hD, hthird⟩ := actual_moment_critical_bound P 3 (by norm_num)
  let c := Real.sqrt (2 / (WP.Analysis.criticalB * xCritical)) / 2
  have hc : 0 < c := by
    unfold c
    exact div_pos (Real.sqrt_pos.mpr (div_pos (by norm_num)
      (mul_pos WP.Analysis.criticalB_pos WP.Analysis.critical_x_pos))) (by norm_num)
  have hP : 0 < physicalP := by unfold physicalP; positivity
  refine ⟨(6 * Real.pi * physicalP ^ 2) * Real.exp 1 * (D / c), by positivity, ?_⟩
  intro n hn
  have hnt := dense_cusps_tendsto n hn
  have hxt := dense_saddle_tendsto_left n hn
  have hxmem : ∀ᶠ g : ℕ in atTop, primitiveSaddleX g (n g) ∈ Ico (0 : ℝ) xCritical := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hnt.eventually_ge_atTop 2] with g hg hng
    have hx := (dense_parameters_positive P g (n g) hg hng).1
    exact ⟨hx.1.le, hx.2⟩
  have hM2 : ∀ᶠ g : ℕ in atTop,
      c < Real.sqrt (denseEpsilon g (n g)) * areaMoment P 2 (primitiveSaddleX g (n g)) :=
    (dense_momentTwo_critical_leading P n hn).eventually
      (eventually_gt_nhds (show c < Real.sqrt (2 / (WP.Analysis.criticalB * xCritical)) by
        dsimp only [c] at hc ⊢
        linarith))
  have hlog : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2)) atTop atTop := by
    have hnr : Tendsto (fun g : ℕ => (n g : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hnt
    exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (2 : ℝ) hnr)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hnt.eventually_ge_atTop 2,
    primitive_planar_size_eventually n hnt A, hxmem, hM2,
    hxt.eventually hthird, hlog.eventually_ge_atTop 1]
    with g hg hng hsize hx hm2 hm3 hL
  let e := denseEpsilon g (n g)
  let m₂ := areaMoment P 2 (primitiveSaddleX g (n g))
  let m₃ := areaMoment P 3 (primitiveSaddleX g (n g))
  let L := Real.log ((n g : ℝ) + 2)
  let R := L ^ 2
  let S := denseS P g (n g)
  let Q := denseQ g (n g)
  have he : 0 < e := sub_pos.mpr ((div_lt_one WP.Analysis.critical_x_pos).mpr hx.2)
  have hm₂ : 0 < m₂ := by
    have hm₂' : 0 < Real.sqrt e * m₂ := hc.trans hm2
    exact (mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr he)).mp hm₂'
  have hQ : 0 < Q := (dense_parameters_positive P g (n g) (by omega) hng).2.2.1
  have hS2 : S ^ 2 = Q * m₂ := Real.sq_sqrt (mul_nonneg hQ.le hm₂.le)
  have hδ : 0 ≤ L⁻¹ := inv_nonneg.mpr (show 0 ≤ L from le_trans (by norm_num) hL)
  have hδ1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have ht : 0 ≤ R / S := div_nonneg (sq_nonneg L) (Real.sqrt_nonneg _)
  have hp : e ^ (-(3 / 2 : ℝ)) * (Real.sqrt e * e) = 1 := by
    calc
      _ = e ^ (-(3 / 2 : ℝ)) * (e ^ (1 / 2 : ℝ) * e ^ (1 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_one]
      _ = e ^ (-(3 / 2 : ℝ) + (1 / 2 + 1)) := by
        rw [Real.rpow_add he, Real.rpow_add he (1 / 2 : ℝ)]
      _ = 1 := by norm_num
  have hm₃ : m₃ ≤ D * e ^ (-(3 / 2 : ℝ)) := by
    simpa only [m₃, e, denseEpsilon, show -(3 - 3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num]
      using hm3
  have hrel : m₃ / m₂ ≤ (D / c) / e := by
    have hmul := mul_le_mul_of_nonneg_right hm₃ (show 0 ≤ Real.sqrt e * e by positivity)
    rw [mul_assoc, hp, mul_one] at hmul
    have hmul' := mul_le_mul_of_nonneg_right hm2.le (show 0 ≤ e by positivity)
    change c * e ≤ Real.sqrt e * m₂ * e at hmul'
    apply (div_le_div_iff₀ hm₂ he).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).mpr
    have hm₃0 : 0 ≤ m₃ := actual_moment_nonnegative P 3 _ hx.1
    nlinarith only [mul_le_mul_of_nonneg_right hmul' hm₃0,
      mul_le_mul_of_nonneg_right hmul hm₂.le]
  have hscale : Q * (R / S) ^ 2 * m₃ = R ^ 2 * (m₃ / m₂) := by
    rw [div_pow, hS2]
    field_simp [hQ.ne', hm₂.ne'] <;> ring
  change (∫ X : G.Moduli g (n g) (fun _ => 0), shortEligibleCapArea H X (R / S) L⁻¹
    ∂wpProbability G g (n g)) ≤ _
  calc
    _ ≤ (6 * Real.pi * physicalP ^ 2) * Real.exp L⁻¹ * Q * (R / S) ^ 2 * m₃ :=
      hmean g (n g) hg hng hsize hx (R / S) L⁻¹ ht hδ
    _ = (6 * Real.pi * physicalP ^ 2) * Real.exp L⁻¹ * (R ^ 2 * (m₃ / m₂)) := by
      rw [← hscale]
      ring
    _ ≤ (6 * Real.pi * physicalP ^ 2) * Real.exp 1 * (R ^ 2 * ((D / c) / e)) := by
      have hm₃0 : 0 ≤ m₃ := actual_moment_nonnegative P 3 _ hx.1
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hδ1) (by positivity))
        (mul_le_mul_of_nonneg_left hrel (sq_nonneg R))
        (mul_nonneg (sq_nonneg R) (div_nonneg hm₃0 hm₂.le)) (by positivity)
    _ = _ := by change _ = _ * R ^ 2 / e; ring

/-- The measurable bad event for the cap-area contribution to central mass.
The deterministic lower bound on total trimmed area is at least `π*n`. -/
def shortEligibleCapAreaEvent (g n : ℕ) (tau delta : ℝ) :
    Set (G.Moduli g n (fun _ => 0)) :=
  {X | Real.pi * (n : ℝ) / 2 ≤ shortEligibleCapArea H X tau delta}

lemma shortEligibleCapAreaEvent_measurable (g n : ℕ) (tau delta : ℝ) :
    MeasurableSet (shortEligibleCapAreaEvent H g n tau delta) :=
  measurableSet_le measurable_const (shortEligibleCapArea_measurable H tau delta)

include T MI in
/-- Markov's inequality on the original WP space at the exact thresholds in
(Q.6). Together with the pointwise cap domination, this controls the bad
event for central mass after the separate non-nesting step. -/
theorem dense_short_eligible_cap_area_event_probability_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ → ℕ, DenseGrowth n →
      ∀ᶠ g : ℕ in atTop,
        let L := Real.log ((n g : ℝ) + 2)
        let R := L ^ 2
        let tau := R / denseS P g (n g)
        (wpProbability G g (n g)).real (shortEligibleCapAreaEvent H g (n g) tau L⁻¹) ≤
          C * R ^ 2 / (g : ℝ) := by
  obtain ⟨D, hD, hmean⟩ := dense_short_eligible_cap_area_mean_le H T MI
  refine ⟨2 * D / Real.pi, by positivity, ?_⟩
  intro n hn
  have hε := (actual_epsilon_cusp_genus_ratio n hn).eventually
    (eventually_gt_nhds (show (1 : ℝ) < 5 / 2 by norm_num))
  filter_upwards [hmean n hn, hε, eventually_ge_atTop (2 : ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hm he hg hng
  let L := Real.log ((n g : ℝ) + 2)
  let R := L ^ 2
  let tau := R / denseS P g (n g)
  let θ := Real.pi * (n g : ℝ) / 2
  have hnr : 0 < (n g : ℝ) := by exact_mod_cast (show 0 < n g by omega)
  have hgr : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hep := (dense_parameters_positive P g (n g) (by omega) hng).2.1
  have he' : (g : ℝ) ≤ denseEpsilon g (n g) * (n g : ℝ) := by
    have h := (lt_div_iff₀ hgr).mp he
    simpa only [one_mul] using h.le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := wpProbability G g (n g))
    (f := fun X => shortEligibleCapArea H X tau L⁻¹)
    (ae_of_all _ (fun X => shortEligibleCapArea_nonneg H X _ _))
    (shortEligibleCapArea_integrable H T MI hg tau L⁻¹) θ
  change (wpProbability G g (n g)).real (shortEligibleCapAreaEvent H g (n g) tau L⁻¹) ≤
    (2 * D / Real.pi) * R ^ 2 / (g : ℝ)
  calc
    _ ≤ (D * R ^ 2 / denseEpsilon g (n g)) / θ := by
      apply (le_div_iff₀ hθ).mpr
      simpa only [shortEligibleCapAreaEvent, mul_comm] using hmarkov.trans hm
    _ = (2 * D / Real.pi) * R ^ 2 / (denseEpsilon g (n g) * (n g : ℝ)) := by
      dsimp only [θ]
      field_simp [hep.ne', hnr.ne', Real.pi_ne_zero]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hgr he'

/-- The persistence hypothesis gives the decay needed for the source
central-mass estimate, with the actual genus and logarithmic cutoffs. -/
theorem persistence_log_fourth_div_genus_tendsto_zero (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hwindow : PersistenceWindow P n) :
    Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ 4 / (g : ℝ)) atTop (𝓝 0) := by
  let B := |xCritical / (4 * physicalP) * Real.sqrt
    (2 / (WP.Analysis.criticalB * xCritical))| + 1
  let C := Real.sqrt (B * 3)
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hb := (actual_squaredS_moment_scale P n hn).eventually
    (eventually_lt_nhds (show xCritical / (4 * physicalP) * Real.sqrt
      (2 / (WP.Analysis.criticalB * xCritical)) < B from
      (le_abs_self _).trans_lt (lt_add_one _)))
  have he := (actual_epsilon_cusp_genus_ratio n hn).eventually
    (eventually_lt_nhds (show (5 / 2 : ℝ) < 3 by norm_num))
  have hnt := dense_cusps_tendsto n hn
  have hnr : Tendsto (fun g : ℕ => (n g : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hnt
  have hL := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (2 : ℝ) hnr)
  have hu := hwindow.const_mul C
  rw [mul_zero] at hu
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ hu
  filter_upwards [hb, he, hL.eventually_ge_atTop 1, hnt.eventually_ge_atTop 2,
    eventually_ge_atTop (1 : ℕ)] with g hb' he' hLg hng hg
  let G' := (g : ℝ)
  let N := (n g : ℝ)
  let L := Real.log (N + 2)
  let e := denseEpsilon g (n g)
  let S := denseS P g (n g)
  have hg1 : 1 ≤ G' := by dsimp only [G']; exact_mod_cast hg
  have hg0 : 0 < G' := by linarith
  have hn0 : 0 < N := by dsimp only [N]; exact_mod_cast (show 0 < n g by omega)
  have hl : 1 ≤ L := hLg
  have hpos := dense_parameters_positive P g (n g) hg hng
  have he0 : 0 < e := hpos.2.1
  have hs0 : 0 < S := hpos.2.2.2.2
  have he1 : e ≤ 1 := sub_le_self _ (div_nonneg hpos.1.1.le WP.Analysis.critical_x_pos.le)
  have heroot : e ≤ Real.sqrt e := by
    have hh := Real.sqrt_le_sqrt (mul_le_of_le_one_right he0.le he1)
    rw [← pow_two, Real.sqrt_sq he0.le] at hh
    exact hh
  have hpow : e ^ 6 ≤ e * Real.sqrt e :=
    (pow_le_pow_of_le_one he0.le he1 (by norm_num : 2 ≤ 6)).trans
      (by rw [pow_two]; exact mul_le_mul_of_nonneg_left heroot he0.le)
  have hsq : (e ^ 3 * S / G') ^ 2 ≤ B * 3 := by
    calc
      _ = e ^ 6 * S ^ 2 / G' ^ 2 := by ring
      _ ≤ (e * Real.sqrt e) * S ^ 2 / G' ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (sq_nonneg S)) (sq_nonneg G')
      _ = (S ^ 2 * Real.sqrt e / N) * (e * N / G') / G' := by
        field_simp [hg0.ne', hn0.ne'] <;> ring
      _ ≤ (B * 3) / G' := by
        apply div_le_div_of_nonneg_right _ hg0.le
        exact mul_le_mul hb'.le he'.le (by positivity) hB.le
      _ ≤ B * 3 := div_le_self (by positivity) hg1
  have hratio : e ^ 3 * S / G' ≤ C := by
    have hh := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity : 0 ≤ e ^ 3 * S / G')] at hh
    exact hh
  change L ^ 4 / G' ≤ C * (L ^ 10 / (e ^ 3 * S))
  calc
    _ ≤ L ^ 10 / G' :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ hl (by norm_num)) hg0.le
    _ = (e ^ 3 * S / G') * (L ^ 10 / (e ^ 3 * S)) := by
      field_simp [hg0.ne', he0.ne', hs0.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)

include T MI in
/-- The actual WP bad-area event has probability tending to zero under
    the corresponding retained-area scale limit. -/
theorem short_eligible_cap_area_event_tendsto_zero_of_limit (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hlimit : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ 4 / (g : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun g : ℕ =>
      let L := Real.log ((n g : ℝ) + 2)
      wpProbability G g (n g) (shortEligibleCapAreaEvent H g (n g)
        (L ^ 2 / denseS P g (n g)) L⁻¹)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hprob⟩ := dense_short_eligible_cap_area_event_probability_le H T MI
  have hzero := hlimit.const_mul C
  rw [mul_zero] at hzero
  have hreal : Tendsto (fun g : ℕ =>
      let L := Real.log ((n g : ℝ) + 2)
      (wpProbability G g (n g)).real (shortEligibleCapAreaEvent H g (n g)
        (L ^ 2 / denseS P g (n g)) L⁻¹)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) ?_ hzero
    filter_upwards [hprob n hn] with g hg
    have hnormalize : C * (Real.log ((n g : ℝ) + 2) ^ 4 / (g : ℝ)) =
        C * (Real.log ((n g : ℝ) + 2) ^ 2) ^ 2 / (g : ℝ) := by ring
    simpa only [hnormalize, measureReal_def] using hg
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  rw [ENNReal.ofReal_zero] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro g
  let := wpProbability_isFinite G g (n g)
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

include T MI in
/-- The actual WP bad-area event has probability tending to zero under
(18.6). -/
theorem persistence_short_eligible_cap_area_event_tendsto_zero (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hwindow : PersistenceWindow P n) :
    Tendsto (fun g : ℕ =>
      let L := Real.log ((n g : ℝ) + 2)
      wpProbability G g (n g) (shortEligibleCapAreaEvent H g (n g)
        (L ^ 2 / denseS P g (n g)) L⁻¹)) atTop (𝓝 0) :=
  short_eligible_cap_area_event_tendsto_zero_of_limit H T MI n hn
    (persistence_log_fourth_div_genus_tendsto_zero n hn hwindow)

/-- A finite count on primitive geodesics, with the same short windows as
`shortEligibleCapArea`. Distinct cusp types are disjoint. -/
def shortEligibleWaists {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (tau delta : ℝ) :
    Finset (H.Primitive g n X) :=
  (Finset.range (n - 1)).biUnion (fun j =>
    H.shortPlanar X (j + 2) (min delta (physicalP * tau * ((j : ℝ) + 1))))

private theorem short_eligible_waist_mem {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (tau delta : ℝ) (gamma : H.Primitive g n X) (hp : IsPlanarPrimitive H gamma)
    (hl : H.length gamma ≤ delta)
    (hτ : H.length gamma ≤ physicalP * tau * ((planarPrimitiveCuspType H gamma : ℝ) - 1)) :
    gamma ∈ shortEligibleWaists H X tau delta := by
  have hlo := planarPrimitiveCuspType_ge_two H gamma hp
  have hhi := planarPrimitiveCuspType_le_cusps H gamma hp
  apply Finset.mem_biUnion.mpr
  refine ⟨planarPrimitiveCuspType H gamma - 2, Finset.mem_range.mpr (by omega), ?_⟩
  apply (H.mem_shortPlanar X _ _ gamma).mpr
  have he : planarPrimitiveCuspType H gamma - 2 + 2 = planarPrimitiveCuspType H gamma := by omega
  rw [he]
  refine ⟨le_min hl ?_, (planarPrimitiveCuspType_spec H gamma _).mp ⟨hp, rfl⟩⟩
  convert hτ using 2
  rw [Nat.cast_sub hlo]
  push_cast
  ring

private lemma short_waist_cusp_type_eq {g n j : ℕ} {X : G.Moduli g n (fun _ => 0)}
    {L : ℝ} {gamma : H.Primitive g n X} (h : gamma ∈ H.shortPlanar X j L) :
    planarPrimitiveCuspType H gamma = j :=
  ((planarPrimitiveCuspType_spec H gamma j).mpr ((H.mem_shortPlanar X j L gamma).mp h).2).2

private theorem short_eligible_waist_area_sum {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (tau delta : ℝ) :
    2 * Real.pi * ∑ gamma ∈ shortEligibleWaists H X tau delta,
      ((planarPrimitiveCuspType H gamma : ℝ) - 1) = shortEligibleCapArea H X tau delta := by
  unfold shortEligibleWaists
  rw [Finset.sum_biUnion]
  · unfold shortEligibleCapArea
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((j : ℝ) + 1) *
      (H.planarCount X (j + 2) (min delta (physicalP * tau * ((j : ℝ) + 1))) : ℝ))]
    apply Finset.sum_congr rfl
    intro j _
    let L := min delta (physicalP * tau * ((j : ℝ) + 1))
    calc
      _ = ∑ _gamma ∈ H.shortPlanar X (j + 2) L, ((j : ℝ) + 1) := by
        apply Finset.sum_congr rfl
        intro gamma hgamma
        rw [short_waist_cusp_type_eq H hgamma]
        push_cast
        ring
      _ = ((j : ℝ) + 1) * (H.planarCount X (j + 2) L : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, H.planarCount_eq_card, mul_comm]
  · intro j _ k _ hjk
    apply Finset.disjoint_left.mpr
    intro gamma hj hk
    have hje := short_waist_cusp_type_eq H hj
    have hke := short_waist_cusp_type_eq H hk
    exact hjk (by omega)

/-- Distinct short retained primitives are counted with their full cap area. -/
theorem selected_short_eligible_waist_area_le {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (tau delta : ℝ) (F : Finset (H.Primitive g n X))
    (hF : ∀ gamma ∈ F, IsPlanarPrimitive H gamma ∧ H.length gamma ≤ delta ∧
      H.length gamma ≤ physicalP * tau * ((planarPrimitiveCuspType H gamma : ℝ) - 1)) :
    2 * Real.pi * ∑ gamma ∈ F, ((planarPrimitiveCuspType H gamma : ℝ) - 1) ≤
      shortEligibleCapArea H X tau delta := by
  rw [← short_eligible_waist_area_sum H X tau delta]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro gamma hgamma
    obtain ⟨hp, hl, hτ⟩ := hF gamma hgamma
    exact short_eligible_waist_mem H X tau delta gamma hp hl hτ
  · intro gamma hgamma _
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hgamma
    rw [short_waist_cusp_type_eq H hj]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]

section NativeCaps
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.FermiCollar
open scoped UpperHalfPlane MatrixGroups

variable {H}
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (kappa : Fin k → H.Primitive g n X) (ho : T.orbitMem o X kappa)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance shortAreaDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance shortAreaFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)
local notation "pieces" => CutComponentRealization.piece (Cuts.cut o X kappa ho)

/-- The same physically retained edges contribute their actual full areas,
while the retention test uses the prescribed ambient trimming mask. -/
theorem actual_retained_full_area_le
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (U : Fin k → Finset (Fin (T.cut o).components)) (K : Set (OrbitSurface l.group))
    (b tau delta : ℝ) (hsmall : delta ≤ b / 4) (hlen : ∀ e, H.length (kappa e) ≤ delta)
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hlabel : ∀ e, H.planarSide (kappa e) = some ((T.cut o).cuspSet (U e))) :
    (∑ e ∈ retainedSourceEdges A T AC o X kappa l p U K b tau,
      nativeSideMass A T AC o X kappa l p (U e) univ) ≤ shortEligibleCapArea H X tau delta := by
  let E := retainedSourceEdges A T AC o X kappa l p U K b tau
  have hfull (e : Fin k) : nativeSideMass A T AC o X kappa l p (U e) univ =
      2 * Real.pi * ((planarPrimitiveCuspType H (kappa e) : ℝ) - 1) := by
    have hA := (SourceBranchArea.original_native_planar_branch_area A T AC Cuts o X kappa ho l
      p hp hY e (U e) (hside e) (hgen e)).1
    have hk0 : 0 ≤ (((T.cut o).cuspSet (U e)).card : ℝ) - 1 := by
      have he : (2 : ℝ) ≤ ((T.cut o).cuspSet (U e)).card := by
        exact_mod_cast H.planar_stable (kappa e) _ (hlabel e)
      linarith
    unfold nativeSideMass
    simp only [Set.preimage_univ]
    rw [hA, ENNReal.toReal_ofReal (by positivity),
      planarPrimitiveCuspType_of_side H (kappa e) _ (hlabel e)]
  have hF (gamma : H.Primitive g n X) (hgamma : gamma ∈ E.image kappa) :
      IsPlanarPrimitive H gamma ∧ H.length gamma ≤ delta ∧
      H.length gamma ≤ physicalP * tau * ((planarPrimitiveCuspType H gamma : ℝ) - 1) := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hgamma
    obtain ⟨hp', hlen'⟩ := retained_source_edge_eligible A T AC Cuts o X kappa ho l
      p hp hY U K b tau delta hsmall e he (hlen e) (hside e) (hgen e) _ (hlabel e) rfl
    exact ⟨hp', hlen e, hlen'⟩
  change (∑ e ∈ E, _) ≤ _
  simp_rw [hfull]
  rw [← Finset.mul_sum]
  calc
    _ = 2 * Real.pi * ∑ gamma ∈ E.image kappa, ((planarPrimitiveCuspType H gamma : ℝ) - 1) := by
      dsimp only [E]
      rw [Finset.sum_image]
      intro a _ b' _ heq
      exact T.orbit_injective o X kappa ho heq
    _ ≤ _ := selected_short_eligible_waist_area_le H X tau delta (E.image kappa) hF

include o ho in
/-- The trimmed area of the original complete surface is at least `π*n`
for every actual finite cut satisfying the original trimming bounds. -/
theorem actual_trimmed_area_cusp_lower (hg : 1 ≤ g) (b delta : ℝ) (hb : 0 ≤ b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hbπ : b ≤ Real.pi / 3) (hδ : delta ≤ b / 4)
    (hlen : ∀ e, H.length (kappa e) ≤ delta) :
    Real.pi * (n : ℝ) ≤ (OrbitSurface.area l.group (actualTrimmedAmbient l.group F b)).toReal := by
  have hA : 2 * Real.pi * (n : ℝ) ≤ (OrbitSurface.area l.group univ).toReal := by
    have harea : OrbitSurface.area l.group univ = (B).surface.area univ := by
      have hh := (sourceIsometry_area (B).surface hc l).measure_preimage (s := univ)
        MeasurableSet.univ
      simpa only [preimage_univ] using hh
    have ht := A.topology g n X
    have he := (B).euler_eq
    rw [ht.1, ht.2, A.cusped] at he
    have hneg : n ≤ (B).negativeEuler := by omega
    rw [harea, (B).gauss_bonnet, ENNReal.toReal_ofReal (by positivity)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hneg) (by positivity)
  have hlenF : ∀ c ∈ F, Classes.length l.group c < b := by
    intro c hmem
    obtain ⟨gamma, hgamma, rfl⟩ := Finset.mem_map.mp hmem
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hgamma
    simp only [Equiv.toEmbedding_apply]
    rw [CoherentLift.primitiveEquiv_length, A.length_eq]
    linarith [H.length_pos (kappa e), hlen e]
  have hs := PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l
    (physicalCut A X kappa) (physicalCut_simple A T AC o X kappa ho)
  have hd := PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l
    (physicalCut A X kappa) (physicalCut_disjoint A T AC o X kappa ho)
  have hf := source_lift_finite_area (B).surface hc l
  have hr := TrimmedMassRatio.actual_trimmed_total_area_ratio l.group F hs hd hf b hb hlenF hsmall
  have hhalf : (1 : ℝ) / 2 ≤ 1 - 3 * b / (2 * Real.pi) := by
    have hh : 3 * b / (2 * Real.pi) ≤ 1 / 2 :=
      (div_le_iff₀ (mul_pos (by norm_num) Real.pi_pos)).mpr (by linarith)
    linarith
  have hmass := (le_div_iff₀ (TrimmedMassRatio.actual_total_area_toReal_pos l.group hf)).mp
    (hhalf.trans hr.1)
  linarith

/-- Outside the bad-area event the retained physical cap areas sum to at most
half of the actual trimmed area. In the non-nesting case their trimmed
mass can therefore be removed while retaining at least half centrally. -/
theorem actual_retained_full_area_le_half_trimmed_of_not_mem
    (hg : 1 ≤ g) (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (U : Fin k → Finset (Fin (T.cut o).components)) (b tau delta : ℝ) (hb : 0 ≤ b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hbπ : b ≤ Real.pi / 3) (hδ : delta ≤ b / 4)
    (hlen : ∀ e, H.length (kappa e) ≤ delta)
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hlabel : ∀ e, H.planarSide (kappa e) = some ((T.cut o).cuspSet (U e)))
    (hbad : X ∉ shortEligibleCapAreaEvent H g n tau delta) :
    (∑ e ∈ retainedSourceEdges A T AC o X kappa l p U (actualTrimmedAmbient l.group F b) b tau,
      nativeSideMass A T AC o X kappa l p (U e) univ) ≤
      (OrbitSurface.area l.group (actualTrimmedAmbient l.group F b)).toReal / 2 := by
  have hcount := actual_retained_full_area_le T A AC Cuts o X kappa ho l p hp hY U
    (actualTrimmedAmbient l.group F b) b tau delta hδ hlen hside hgen hlabel
  have hA := actual_trimmed_area_cusp_lower T A AC o X kappa ho l hg b delta hb hsmall hbπ hδ hlen
  have hbound : shortEligibleCapArea H X tau delta < Real.pi * (n : ℝ) / 2 :=
    lt_of_not_ge hbad
  exact hcount.trans (hbound.le.trans (div_le_div_of_nonneg_right hA (by norm_num)))

end NativeCaps

end WP.V5.Stage1.PruningRetainedArea
