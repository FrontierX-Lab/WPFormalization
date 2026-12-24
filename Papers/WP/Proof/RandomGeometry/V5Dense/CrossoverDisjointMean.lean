import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverCapMean

/-! The same actual one-cap mean normalizes the ordered disjoint two-cap
moment in (P.4). -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal BigOperators
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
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

private theorem crossover_intensity_eventually_pos (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c)) :
    ∀ᶠ g in atTop, 0 < crossoverCapIntensity P g (n g) := by
  obtain ⟨a,b,ha,hb,hI⟩ := original_crossover_caps_intensity_growth P n hn c hc hCubic
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hI,hLog.eventually_ge_atTop 1] with g hg hLg
  change 1 ≤ Real.log (g:ℝ) at hLg
  exact (mul_pos ha (Real.rpow_pos_of_pos (by linarith) _)).trans_le hg.1

include MI in
/-- The literal physical mean is `(1+o(1))` times the intensity in (P.4). -/
theorem original_crossover_cap_count_mean_normalized (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c)) :
    Tendsto (fun g =>
      (∫ X : G.Moduli g (n g) (fun _ => 0), (originalCrossoverCapCount H X : ℝ)
        ∂wpProbability G g (n g)) / crossoverCapIntensity P g (n g)) atTop (𝓝 1) := by
  apply relative_envelopes_ratio_tendsto_one _ _ (crossover_intensity_eventually_pos P n hn c hc hCubic)
  exact original_crossover_cap_count_mean_relative H T MI n hn c hc hCubic

/-- Actual ordered two-cap disjoint-star WP mean at the literal (P.4) window. -/
def originalCrossoverDisjointOrbitMean (g n : ℕ) : ℝ :=
  ∑ j : Fin 2 → ↥(crossoverCapBand g),
    (∫⁻ X : G.Moduli g n (fun _ => 0),
      generalPlanarStarWindowSum T g n 2 (fun i => (j i).val+2)
        (pantsWindowTest (fun _ => Ioc 0 (crossoverCapLength g))) X
        ∂wpProbability G g n).toReal

include MI in
/-- The two-waist disjoint orbit expectation in (P.4) is `(1+o(1))μ²`,
where μ denotes the mean of the original physical planar count. -/
theorem original_crossover_disjoint_orbit_mean_normalized (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c)) :
    Tendsto (fun g => originalCrossoverDisjointOrbitMean T g (n g) /
      (∫ X : G.Moduli g (n g) (fun _ => 0), (originalCrossoverCapCount H X : ℝ)
        ∂wpProbability G g (n g))^2) atTop (𝓝 1) := by
  let I := fun g => crossoverCapIntensity P g (n g)
  let D := fun g => originalCrossoverDisjointOrbitMean T g (n g)
  let μ := fun g => ∫ X : G.Moduli g (n g) (fun _ => 0), (originalCrossoverCapCount H X : ℝ)
    ∂wpProbability G g (n g)
  have hI : ∀ᶠ g in atTop, 0<I g := crossover_intensity_eventually_pos P n hn c hc hCubic
  have hD : Tendsto (fun g => D g / (I g)^2) atTop (𝓝 1) := by
    apply relative_envelopes_ratio_tendsto_one _ _ (hI.mono (fun _ h => pow_pos h _))
    exact original_crossover_caps_physical_moments_relative T MI n hn c hc hCubic 1
  have hμ : Tendsto (fun g => μ g / I g) atTop (𝓝 1) :=
    original_crossover_cap_count_mean_normalized T MI n hn c hc hCubic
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

end WP.V5.DenseCapCount
