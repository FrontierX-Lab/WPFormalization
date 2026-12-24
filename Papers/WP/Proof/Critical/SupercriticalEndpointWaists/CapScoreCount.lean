import Papers.WP.Proof.Spectral.Supercritical.PlanarScores.OneWaist
import Papers.WP.Proof.RandomGeometry.GeneralPlanarTypeTailEvents
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseMomentAsymptotic

/-! The original WP count of planar waists in a bounded score window,
with the paper's exact mark and length normalization. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.EndpointWaists

open Set MeasureTheory Filter WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.Stage1.SinglePlanar WP.V5.DenseCapCount
open scoped BigOperators ENNReal Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H T)

/-- The exact original length condition equivalent to score at most `t`. -/
def capScoreRadius (P : PsiTheory) (g n k : ℕ) (t : ℝ) : ℝ :=
  t * ((k : ℝ) - 1) / denseS P g n

/-- The index `j` labels the stable cusp size `j+2`. -/
def capScoreMarkIndices (g n : ℕ) (marks : Set ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (n - 1)).filter (fun j => capMark g n (j + 2) ∈ marks)

/-- The score-prefix count sums the original primitive-waist counts over
the feasible cusp sizes whose marks lie in the specified set. -/
def capScoreCount {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (t : ℝ) (marks : Set ℝ) : ℕ :=
  ∑ j ∈ capScoreMarkIndices g n marks,
    H.planarCount X (j + 2) (capScoreRadius P g n (j + 2) t)

theorem capScore_le_iff_length_le (P : PsiTheory) {g n k : ℕ}
    (hg : 1 ≤ g) (hn : 2 ≤ n) (hk : 2 ≤ k) (t ell : ℝ) :
    capScore P g n k ell ≤ t ↔ ell ≤ capScoreRadius P g n k t := by
  have hkpos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hS := (dense_parameters_positive P g n hg hn).2.2.2.2
  unfold capScore capScoreRadius
  rw [div_le_iff₀ hkpos, le_div_iff₀ hS, mul_comm ell]

theorem capScoreCount_measurable (g n : ℕ) (t : ℝ) (marks : Set ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => capScoreCount H X t marks) := by
  unfold capScoreCount
  exact Finset.measurable_sum _ (fun j _ => H.measurable_planarCount g n (j + 2) _)

/-- Positive count is equivalent to a literal waist in the requested
score and mark window, with its original set of cusp labels. -/
theorem capScoreCount_pos_iff {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ) (marks : Set ℝ) :
    0 < capScoreCount H X t marks ↔
      ∃ γ : H.Primitive g n X, ∃ S : Finset (Fin n),
        H.planarSide γ = some S ∧ capScore P g n S.card (H.length γ) ≤ t ∧
          capMark g n S.card ∈ marks := by
  classical
  rw [capScoreCount, Finset.sum_pos_iff]
  constructor
  · rintro ⟨j, hj, hpos⟩
    obtain ⟨γ, hγ, S, hS, hcard⟩ :=
      (generalPlanar_count_pos_iff H X (j + 2) _).mp hpos
    refine ⟨γ, S, hS, ?_, ?_⟩
    · rw [hcard]
      exact (capScore_le_iff_length_le P hg hn (by omega) t _).mpr hγ
    · rw [hcard]
      exact (Finset.mem_filter.mp hj).2
  · rintro ⟨γ, S, hS, hscore, hmark⟩
    have hmin := H.planar_stable γ S hS
    have hmax : S.card ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ S
    let j := S.card - 2
    have hj : S.card = j + 2 := by dsimp [j]; omega
    have hm : j ∈ capScoreMarkIndices g n marks := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega), by rwa [← hj]⟩
    refine ⟨j, hm, (generalPlanar_count_pos_iff H X (j + 2) _).mpr ⟨γ, ?_, S, hS, hj⟩⟩
    rw [← hj]
    exact (capScore_le_iff_length_le P hg hn hmin t _).mp hscore

/-- Dividing the mark axis partitions the exact count on every surface. -/
theorem capScoreCount_add_compl {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (t : ℝ) (marks : Set ℝ) :
    capScoreCount H X t marks + capScoreCount H X t marksᶜ = capScoreCount H X t univ := by
  classical
  simp only [capScoreCount, capScoreMarkIndices, Finset.sum_filter, mem_univ, ite_true]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by
    by_cases h : capMark g n (j + 2) ∈ marks <;> simp [h])

include T MI in
theorem capScoreCount_integrable {g n : ℕ} (hg : 2 ≤ g) (t : ℝ) (marks : Set ℝ) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      (capScoreCount H X t marks : ℝ)) (wpProbability G g n) := by
  simp only [capScoreCount, Nat.cast_sum]
  exact integrable_finsetSum _ (fun j _ => single_planar_integrable G T MI hg (j + 2) _)

include T MI in
theorem capScoreCount_event_probability_le_mean {g n : ℕ}
    (hg : 2 ≤ g) (t : ℝ) (marks : Set ℝ) :
    wpProbability G g n {X | 0 < capScoreCount H X t marks} ≤
      ENNReal.ofReal (∫ X : G.Moduli g n (fun _ => 0),
        (capScoreCount H X t marks : ℝ) ∂wpProbability G g n) := by
  have hi := capScoreCount_integrable H T MI hg (n := n) t marks
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => by positivity))]
  apply meas_le_lintegral₀ hi.aemeasurable.ennreal_ofReal
  intro X hX
  have hx : (1 : ℕ) ≤ capScoreCount H X t marks := hX
  simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ capScoreCount H X t marks by
    exact_mod_cast hx)

/-- The stated persistence scale puts bounded score/mark windows inside
    the actual pruning-length scale. -/
theorem persistence_log_div_epsilonS_tendsto_zero (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hw : PersistenceWindow P n) :
    Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) /
      (denseEpsilon g (n g) * denseS P g (n g))) atTop (𝓝 0) := by
  let L := fun g : ℕ => Real.log ((n g : ℝ) + 2)
  let ε := fun g : ℕ => denseEpsilon g (n g)
  let S := fun g : ℕ => denseS P g (n g)
  have hlog : Tendsto L atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact tendsto_atTop_add_const_right _ 2
      (tendsto_natCast_atTop_atTop.comp (WP.V5.DenseShifts.dense_cusps_tendsto n hn))
  have hpos : ∀ᶠ g in atTop, (1 : ℕ) ≤ g ∧ 2 ≤ n g ∧ 1 ≤ L g := by
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      (WP.V5.DenseShifts.dense_cusps_tendsto n hn).eventually_ge_atTop 2,
      hlog.eventually_ge_atTop 1] with g hg hng hL
    exact ⟨hg, hng, hL⟩
  apply squeeze_zero' _ _ hw
  · filter_upwards [hpos] with g ⟨hg, hng, hL⟩
    have hp := dense_parameters_positive P g (n g) hg hng
    exact div_nonneg (zero_le_one.trans hL) (mul_pos hp.2.1 hp.2.2.2.2).le
  · filter_upwards [hpos] with g ⟨hg, hng, hL⟩
    have hp := dense_parameters_positive P g (n g) hg hng
    have hε : 0 < ε g := hp.2.1
    have hε₁ : ε g ≤ 1 :=
      sub_le_self _ (div_nonneg hp.1.1.le Analysis.xCritical_pos_parameter.le)
    have hS : 0 < S g := hp.2.2.2.2
    have hL' : 0 < L g := zero_lt_one.trans_le hL
    have hratio : ε g ^ 2 / L g ^ 9 ≤ 1 :=
      (div_le_one (pow_pos hL' _)).mpr <|
        (pow_le_one₀ hε.le hε₁).trans (one_le_pow₀ hL)
    calc
      _ = (L g ^ 10 / (ε g ^ 3 * S g)) * (ε g ^ 2 / L g ^ 9) := by
        change L g / (ε g * S g) = _
        field_simp [hε.ne', hS.ne', hL'.ne']
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hratio

/-- A bounded physical score and bounded mark force cutoff eligibility
under the original length-scale limit. The cap need not have been
preselected among short waists. -/
theorem capScore_bounded_mark_length_le_of_log_scale (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hsmall : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) /
      (denseEpsilon g (n g) * denseS P g (n g))) atTop (𝓝 0)) (W M : ℝ)
    (hW : 0 ≤ W) (_hM : 0 ≤ M) :
    ∀ᶠ g in atTop, ∀ k : ℕ, 2 ≤ k → ∀ t ∈ Icc (0 : ℝ) W, ∀ ell : ℝ,
      capScore P g (n g) k ell ≤ t → capMark g (n g) k ≤ M →
        ell ≤ (Real.log ((n g : ℝ) + 2))⁻¹ := by
  let L := fun g : ℕ => Real.log ((n g : ℝ) + 2)
  let ε := fun g : ℕ => denseEpsilon g (n g)
  let S := fun g : ℕ => denseS P g (n g)
  have hlog : Tendsto L atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact tendsto_atTop_add_const_right _ 2
      (tendsto_natCast_atTop_atTop.comp (WP.V5.DenseShifts.dense_cusps_tendsto n hn))
  have hpos : ∀ᶠ g in atTop, (1 : ℕ) ≤ g ∧ 2 ≤ n g ∧ 1 ≤ L g := by
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      (WP.V5.DenseShifts.dense_cusps_tendsto n hn).eventually_ge_atTop 2,
      hlog.eventually_ge_atTop 1] with g hg hng hL
    exact ⟨hg, hng, hL⟩
  have hWMs := hsmall.const_mul (W * M)
  rw [mul_zero] at hWMs
  filter_upwards [hpos, hWMs.eventually_lt_const zero_lt_one] with g ⟨hg, hng, hL⟩ hcut
  intro k hk t ht ell hscore hmark
  have hp := dense_parameters_positive P g (n g) hg hng
  have hL' := zero_lt_one.trans_le hL
  have hmark₀ : 0 ≤ capMark g (n g) k := by
    have hr : (2 : ℝ) ≤ k := by exact_mod_cast hk
    unfold capMark
    exact mul_nonneg hp.2.1.le (by linarith)
  calc
    ell ≤ capScoreRadius P g (n g) k t := (capScore_le_iff_length_le P hg hng hk t ell).mp hscore
    _ = t * capMark g (n g) k / (ε g * S g) := by
      have hε : ε g ≠ 0 := hp.2.1.ne'
      have hS : S g ≠ 0 := hp.2.2.2.2.ne'
      unfold capScoreRadius capMark
      change t * ((k : ℝ) - 1) / S g = _
      change _ = t * (ε g * ((k : ℝ) - 1)) / _
      field_simp
    _ ≤ W * M / (ε g * S g) :=
      div_le_div_of_nonneg_right (mul_le_mul ht.2 hmark hmark₀ hW)
        (mul_pos hp.2.1 hp.2.2.2.2).le
    _ ≤ (L g)⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ hL').mpr
      convert hcut.le using 1
      ring

/-- A bounded physical score and bounded mark force cutoff eligibility
under the stated persistence hypothesis. The cap need not have been
preselected among short waists. -/
theorem persistence_capScore_bounded_mark_length_le (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hw : PersistenceWindow P n) (W M : ℝ)
    (hW : 0 ≤ W) (_hM : 0 ≤ M) :
    ∀ᶠ g in atTop, ∀ k : ℕ, 2 ≤ k → ∀ t ∈ Icc (0 : ℝ) W, ∀ ell : ℝ,
      capScore P g (n g) k ell ≤ t → capMark g (n g) k ≤ M →
        ell ≤ (Real.log ((n g : ℝ) + 2))⁻¹ :=
  capScore_bounded_mark_length_le_of_log_scale P n hn
    (persistence_log_div_epsilonS_tendsto_zero P n hn hw) W M hW _hM

end WP.V5.EndpointWaists
