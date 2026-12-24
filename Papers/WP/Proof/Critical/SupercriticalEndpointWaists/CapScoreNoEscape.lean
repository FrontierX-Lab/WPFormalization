import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreTail
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.Mean

/-! Compact-mark reduction for the whole score window, and the same
large-cap bound on the all-length planar-waist event used in Cheeger. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.EndpointWaists

open Set MeasureTheory Filter WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.DenseCapCount WP.V5.DenseShifts
open scoped ENNReal Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H T)

/-- The two tail events use the same original primitive family, with
`u=t/(2πS)` and the strict cutoff `k>1+M/ε`. -/
theorem capScoreCount_high_mark_event_eq_longWaistEvent {g n : ℕ}
    (hg : 1 ≤ g) (hn : 2 ≤ n) (t M : ℝ) :
    {X : G.Moduli g n (fun _ => 0) | 0 < capScoreCount H X t (Ioi M)} =
      qLongWaistEvent H g n (1 + M / denseEpsilon g n)
        (t / (2 * Real.pi * denseS P g n)) := by
  have hp := dense_parameters_positive P g n hg hn
  have hr (k : ℕ) : qLongWaistRadius (t / (2 * Real.pi * denseS P g n)) k =
      capScoreRadius P g n k t := by
    unfold qLongWaistRadius capScoreRadius
    field_simp [Real.pi_ne_zero, hp.2.2.2.2.ne']
  have hM (k : ℕ) : M < capMark g n k ↔ 1 + M / denseEpsilon g n < (k : ℝ) := by
    unfold capMark
    rw [mul_comm (denseEpsilon g n), ← div_lt_iff₀ hp.2.1]
    constructor <;> intro h <;> linarith
  ext X
  change (0 < capScoreCount H X t (Ioi M)) ↔
    (0 < qLongWaistCount H X (1 + M / denseEpsilon g n) (t / (2 * Real.pi * denseS P g n)))
  rw [capScoreCount_pos_iff H hg hn, qLongWaistCount_pos_iff H]
  constructor
  · rintro ⟨γ, S, hS, ht, hm⟩
    refine ⟨γ, S, hS, (hM S.card).mp hm, ?_⟩
    rw [hr]
    exact (capScore_le_iff_length_le P hg hn (H.planar_stable γ S hS) t _).mp ht
  · rintro ⟨γ, S, hS, hm, hlength⟩
    rw [hr] at hlength
    exact ⟨γ, S, hS, (capScore_le_iff_length_le P hg hn
      (H.planar_stable γ S hS) t _).mpr hlength, (hM S.card).mpr hm⟩

include T MI in
/-- The bounded-score probability is quadratic at zero. The same estimate
with the mark tail factor covers all physical planar waists in the Cheeger
ratio event. -/
theorem subcubic_capScoreCount_and_longWaist_probabilities (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (W : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ g in atTop, ∀ t ∈ Icc (0 : ℝ) W,
      wpProbability G g (n g) {X | 0 < capScoreCount H X t univ} ≤
        ENNReal.ofReal (D * t ^ 2) ∧
      ∀ M : ℝ, 0 ≤ M →
        wpProbability G g (n g) (qLongWaistEvent H g (n g)
          (1 + M / denseEpsilon g (n g)) (t / (2 * Real.pi * denseS P g (n g)))) ≤
          ENNReal.ofReal (D * t ^ 2 * Real.exp (-M / 4)) := by
  obtain ⟨D, hD, htail⟩ := subcubic_capScoreCount_all_and_upper_tail_mean H T MI n hn hsub W
  refine ⟨D, hD, ?_⟩
  filter_upwards [htail, eventually_ge_atTop (2 : ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g htail hg hng
  intro t ht
  obtain ⟨hall, hupper⟩ := htail t ht
  constructor
  · exact (capScoreCount_event_probability_le_mean H T MI hg t univ).trans
      (ENNReal.ofReal_le_ofReal hall)
  · intro M hM
    rw [← capScoreCount_high_mark_event_eq_longWaistEvent H (by omega) hng]
    exact (capScoreCount_event_probability_le_mean H T MI hg t (Ioi M)).trans
      (ENNReal.ofReal_le_ofReal (hupper M hM))

set_option maxHeartbeats 1500000 in
-- Simultaneous use of the two original WP moment bounds and the exact count.
include T MI in
/-- One original WP event removes both mark tails for the entire bounded
score window. Its complement identifies the all-mark and compact-mark
counts simultaneously at every score threshold. -/
theorem subcubic_capScoreCount_compact_mark_restriction (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (W η : ℝ) (hW : 0 ≤ W) (hη : 0 < η) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ᶠ g in atTop,
      let bad : Set (G.Moduli g (n g) (fun _ => 0)) :=
        {X | 0 < capScoreCount H X W (Icc m M)ᶜ}
      MeasurableSet bad ∧ wpProbability G g (n g) bad ≤ ENNReal.ofReal η ∧
        ∀ X ∉ bad, ∀ t ∈ Icc (0 : ℝ) W,
          capScoreCount H X t univ = capScoreCount H X t (Icc m M) := by
  obtain ⟨D, hD, htail⟩ := subcubic_capScoreCount_all_and_upper_tail_mean H T MI n hn hsub W
  let A : ℝ := 6 * Real.exp (5 / 4)
  let a := A * W ^ 2
  have ha : 0 ≤ a := by dsimp [a, A]; positivity
  let r := min 1 (η / (2 * (a + 1)))
  have hr : 0 < r := lt_min zero_lt_one (div_pos hη (by positivity))
  have hr₁ : r ≤ 1 := min_le_left _ _
  let m := r ^ 2
  have hm : 0 < m := pow_pos hr _
  have hm₁ : m ≤ 1 := pow_le_one₀ hr.le hr₁
  have hsmall : A * W ^ 2 * Real.sqrt m ≤ η / 2 := by
    change a * Real.sqrt (r ^ 2) ≤ _
    rw [Real.sqrt_sq hr.le]
    have h := (le_div_iff₀ (show 0 < 2 * (a + 1) by positivity)).mp
      (show r ≤ η / (2 * (a + 1)) from min_le_right _ _)
    nlinarith only [h, hr.le]
  let M := 4 * (1 + 2 * D * W ^ 2 / η)
  have hM : 1 ≤ M := by
    have h := show 0 ≤ 2 * D * W ^ 2 / η by positivity
    dsimp only [M]
    linarith only [h]
  have hlarge : D * W ^ 2 * Real.exp (-M / 4) ≤ η / 2 := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have he := Real.add_one_le_exp (M / 4)
    have he' : 2 * D * W ^ 2 / η ≤ Real.exp (M / 4) := by
      dsimp only [M] at he
      linarith only [he]
    have h := (div_le_iff₀ hη).mp he'
    nlinarith only [h]
  refine ⟨m, M, hm, hm₁.trans hM, ?_⟩
  filter_upwards [htail, subcubic_capScoreCount_lower_tail_mean H T MI n hn hsub W m hm hm₁,
    eventually_ge_atTop (2 : ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g upper lower hg hng
  let bad : Set (G.Moduli g (n g) (fun _ => 0)) :=
    {X | 0 < capScoreCount H X W (Icc m M)ᶜ}
  let low : Set (G.Moduli g (n g) (fun _ => 0)) :=
    {X | 0 < capScoreCount H X W (Iic m)}
  let high : Set (G.Moduli g (n g) (fun _ => 0)) :=
    {X | 0 < capScoreCount H X W (Ioi M)}
  refine ⟨measurableSet_lt measurable_const (capScoreCount_measurable H g (n g) W _), ?_, ?_⟩
  · have hWmem : W ∈ Icc (0 : ℝ) W := ⟨hW, le_rfl⟩
    have hlow : wpProbability G g (n g) low ≤ ENNReal.ofReal (η / 2) :=
      (capScoreCount_event_probability_le_mean H T MI hg W (Iic m)).trans
        (ENNReal.ofReal_le_ofReal ((lower W hWmem).trans hsmall))
    have hhigh : wpProbability G g (n g) high ≤ ENNReal.ofReal (η / 2) :=
      (capScoreCount_event_probability_le_mean H T MI hg W (Ioi M)).trans
        (ENNReal.ofReal_le_ofReal (((upper W hWmem).2 M (zero_le_one.trans hM)).trans hlarge))
    have hsubset : bad ⊆ low ∪ high := by
      intro X hX
      obtain ⟨γ, S, hs, ht, hmark⟩ :=
        (capScoreCount_pos_iff H (by omega) hng X W (Icc m M)ᶜ).mp hX
      by_cases h : capMark g (n g) S.card ≤ m
      · exact Or.inl ((capScoreCount_pos_iff H (by omega) hng X W (Iic m)).mpr
          ⟨γ, S, hs, ht, h⟩)
      · have hgt : M < capMark g (n g) S.card :=
          lt_of_not_ge (fun hle => hmark ⟨(lt_of_not_ge h).le, hle⟩)
        exact Or.inr ((capScoreCount_pos_iff H (by omega) hng X W (Ioi M)).mpr
          ⟨γ, S, hs, ht, hgt⟩)
    have hsum : ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf
    calc
      _ ≤ wpProbability G g (n g) (low ∪ high) := measure_mono hsubset
      _ ≤ wpProbability G g (n g) low + wpProbability G g (n g) high :=
        measure_union_le _ _
      _ ≤ _ := (add_le_add hlow hhigh).trans_eq hsum
  · intro X hX t ht
    have hz : capScoreCount H X t (Icc m M)ᶜ = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hpos
      obtain ⟨γ, S, hs, hsco, hmark⟩ :=
        (capScoreCount_pos_iff H (by omega) hng X t (Icc m M)ᶜ).mp hpos
      exact hX ((capScoreCount_pos_iff H (by omega) hng X W (Icc m M)ᶜ).mpr
        ⟨γ, S, hs, hsco.trans ht.2, hmark⟩)
    simpa only [hz, add_zero] using (capScoreCount_add_compl H X t (Icc m M)).symm

end WP.V5.EndpointWaists
