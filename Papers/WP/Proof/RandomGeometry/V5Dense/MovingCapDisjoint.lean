import Papers.WP.Proof.RandomGeometry.V5Dense.MovingCapMean

/-! The normalized ordered disjoint moment in a general moving cusp band. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
universe u v w z

namespace WP.V5.DenseCapCount.Mobile
open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry

open WP.V5.DenseShifts WP.V5.DenseScales WP.V5.EndpointWaists

variable (κ ℓ₀ : ℕ → ℝ)
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T)

private theorem relative_envelopes_ratio_tendsto_one (F M : ℕ → ℝ)
    (hM : ∀ᶠ g in atTop, 0 < M g)
    (hRel : ∀ e : ℝ, 0 < e → e ≤ 1 →
      ∀ᶠ g in atTop, (1-e)*M g ≤ F g ∧ F g ≤ (1+e)^2*M g) :
    Tendsto (fun g => F g / M g) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro d hd
  let e := min (1/2:ℝ) (d/4)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he₁ : e ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hed : e ≤ d/4 := min_le_right _ _
  filter_upwards [hM,hRel e he he₁] with g hg hRelg
  rw [Real.dist_eq,abs_lt]
  have hlo := (le_div_iff₀ hg).mpr hRelg.1
  have hhi := (div_le_iff₀ hg).mpr hRelg.2
  have he₂ : e^2 ≤ e := by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr he₁)]
  exact ⟨by linarith,by nlinarith only [hhi,he₂,hed,hd]⟩

private theorem band_intensity_eventually_pos (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hk : Tendsto κ atTop atTop)
    (hw : Tendsto (fun g => denseEpsilon g (n g) * κ g) atTop (𝓝 0))
    (hmass : Tendsto (fun g =>
      denseQ g (n g) * (ℓ₀ g) ^ 2 * (κ g) ^ (-3 / 2 : ℝ)) atTop atTop) :
    ∀ᶠ g in atTop, 0 < intensity κ ℓ₀ P g (n g) :=
  (intensity_top κ ℓ₀ P n hn hk hw hmass).eventually_gt_atTop 0

include MI in
/-- The literal physical mean is `(1+o(1))` times the intensity in the moving band. -/
theorem moving_cap_count_mean_normalized (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hk : Tendsto κ atTop atTop) (hl : Tendsto ℓ₀ atTop (𝓝 0))
    (hp : ∀ᶠ g in atTop, 0 < ℓ₀ g)
    (hw : Tendsto (fun g => denseEpsilon g (n g) * κ g) atTop (𝓝 0))
    (hmass : Tendsto (fun g =>
      denseQ g (n g) * (ℓ₀ g) ^ 2 * (κ g) ^ (-3 / 2 : ℝ)) atTop atTop) :
    Tendsto (fun g =>
      (∫ X : G.Moduli g (n g) (fun _ => 0), (capCount κ ℓ₀ H X : ℝ)
        ∂wpProbability G g (n g)) / intensity κ ℓ₀ P g (n g)) atTop (𝓝 1) := by
  apply relative_envelopes_ratio_tendsto_one _ _
    (band_intensity_eventually_pos κ ℓ₀ P n hn hk hw hmass)
  exact moving_cap_count_mean_relative κ ℓ₀ H T MI n hn hk hl hp hw

/-- Actual ordered two-cap disjoint-star WP mean at the moving cutoff. -/
def movingDisjointOrbitMean (g n : ℕ) : ℝ :=
  ∑ j : Fin 2 → ↥(movingCapBand κ g),
    (∫⁻ X : G.Moduli g n (fun _ => 0),
      generalPlanarStarWindowSum T g n 2 (fun i => (j i).val+2)
        (pantsWindowTest (fun _ => Ioc 0 (ℓ₀ g))) X
        ∂wpProbability G g n).toReal

include MI in
/-- The two-waist disjoint orbit expectation in the moving band is `(1+o(1))μ²`,
where μ denotes the mean of the original physical planar count. -/
theorem moving_disjoint_orbit_mean_normalized (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hk : Tendsto κ atTop atTop) (hl : Tendsto ℓ₀ atTop (𝓝 0))
    (hp : ∀ᶠ g in atTop, 0 < ℓ₀ g)
    (hw : Tendsto (fun g => denseEpsilon g (n g) * κ g) atTop (𝓝 0))
    (hmass : Tendsto (fun g =>
      denseQ g (n g) * (ℓ₀ g) ^ 2 * (κ g) ^ (-3 / 2 : ℝ)) atTop atTop) :
    Tendsto (fun g => movingDisjointOrbitMean κ ℓ₀ T g (n g) /
      (∫ X : G.Moduli g (n g) (fun _ => 0), (capCount κ ℓ₀ H X : ℝ)
        ∂wpProbability G g (n g))^2) atTop (𝓝 1) := by
  let I := fun g => intensity κ ℓ₀ P g (n g)
  let D := fun g => movingDisjointOrbitMean κ ℓ₀ T g (n g)
  let μ := fun g => ∫ X : G.Moduli g (n g) (fun _ => 0), (capCount κ ℓ₀ H X : ℝ)
    ∂wpProbability G g (n g)
  have hI : ∀ᶠ g in atTop, 0<I g := band_intensity_eventually_pos κ ℓ₀ P n hn hk hw hmass
  have hD : Tendsto (fun g => D g / (I g)^2) atTop (𝓝 1) := by
    apply relative_envelopes_ratio_tendsto_one _ _ (hI.mono (fun _ h => pow_pos h _))
    intro e he he₁
    apply original_cap_band_disjoint_physical_moment_relative T MI n hn ℓ₀ hl
      (hp.mono fun _ h => h.le) 1 4 e he he₁ (movingCapBand κ)
    filter_upwards [hw.eventually_lt_const zero_lt_one, hk.eventually_ge_atTop 0,
      eventually_ge_atTop (1:ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2]
      with g hscale hkg hg hng
    intro j
    have hsum : ((∑ i, ((j i).val+2) : ℕ):ℝ) ≤ 4 * κ g := by
      rw [Nat.cast_sum]
      calc
        _ ≤ ∑ _i : Fin (1+1), 2 * κ g := by
          apply Finset.sum_le_sum
          intro i _
          have hh : (j i).val + 2 ≤ 2 * ⌊κ g⌋₊ := (Finset.mem_filter.mp (j i).property).2.2
          have hh' : (((j i).val+2:ℕ):ℝ) ≤ 2 * (⌊κ g⌋₊:ℝ) := by exact_mod_cast hh
          exact hh'.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hkg) (by norm_num))
        _ = _ := by simp [Finset.sum_const]; ring
    have hε := (dense_parameters_positive P g (n g) hg hng).2.1
    apply (le_div_iff₀ hε).mpr
    nlinarith only [hscale, mul_le_mul_of_nonneg_right hsum hε.le]
  have hμ : Tendsto (fun g => μ g / I g) atTop (𝓝 1) :=
    moving_cap_count_mean_normalized κ ℓ₀ T MI n hn hk hl hp hw hmass
  have ht : Tendsto (fun g => (D g/(I g)^2)/(μ g/I g)^2) atTop (𝓝 1) := by
    have ht := hD.div (hμ.pow 2) (show (1:ℝ)^2≠0 by norm_num)
    rw [one_pow,div_one] at ht
    exact ht
  apply ht.congr'
  filter_upwards [hI] with g hg
  change (D g/(I g)^2)/(μ g/I g)^2 = D g/(μ g)^2
  rw [div_pow]
  by_cases hm : μ g=0
  · simp [hm]
  · field_simp [hg.ne',hm]

end WP.V5.DenseCapCount.Mobile
