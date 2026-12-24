import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRadialSteps

/-! Only the one-point probabilities of failure are needed. Dependence
between mesh points is arbitrary, and the almost-sure modulus may have a
sample-dependent constant. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ → ℕ} {B p : ℕ → ℝ} {bad : ℕ → ℕ → Set Ω}

private def countCost (N : ℕ → ℕ) (B : ℕ → ℝ) (bad : ℕ → ℕ → Set Ω)
    (n : ℕ) (ω : Ω) : ℝ :=
  (1 + ∑ i ∈ Finset.range (N n), (bad n i).indicator (fun _ => (1 : ℝ)) ω) * B n

private theorem countCost_converges (hB : ∀ n, 0 ≤ B n)
    (hm : ∀ n i, i < N n → MeasurableSet (bad n i))
    (hprob : ∀ n i, i < N n → μ.real (bad n i) ≤ p n)
    (hlim : Tendsto (fun n => (1 + (N n : ℝ) * p n) * B n) atTop (𝓝 0)) :
    TendstoInMeasure μ (countCost N B bad) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hlim' := hlim.div_const ε
  rw [zero_div] at hlim'
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hlim'
  have hi (i : ℕ) (hi : i ∈ Finset.range (N n)) :
      Integrable ((bad n i).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator (hm n i (Finset.mem_range.mp hi))
  have hI : Integrable (countCost N B bad n) μ :=
    ((integrable_const (1 : ℝ)).add (integrable_finsetSum _ hi)).mul_const _
  have hpos (ω : Ω) : 0 ≤ countCost N B bad n ω := by
    unfold countCost
    exact mul_nonneg (add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)) (hB n)
  simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (hpos _)]
  rw [le_div_iff₀ hε, mul_comm]
  apply (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hpos) hI ε).trans
  unfold countCost
  rw [integral_mul_const, integral_add (integrable_const _) (integrable_finsetSum _ hi),
    integral_finsetSum _ hi]
  simp only [integral_const, probReal_univ, one_smul]
  apply mul_le_mul_of_nonneg_right _ (hB n)
  apply add_le_add_right
  calc
    _ ≤ ∑ _i ∈ Finset.range (N n), p n := by
      refine Finset.sum_le_sum ?_
      intro i hi'
      rw [integral_indicator (hm n i (Finset.mem_range.mp hi')), setIntegral_const,
        smul_eq_mul, mul_one]
      exact hprob n i (Finset.mem_range.mp hi')
    _ = _ := by simp

theorem ae_dist_le_of_radial {X : Ω → Type*} [∀ ω, PseudoMetricSpace (X ω)]
    (s t : ∀ ω, X ω) (d : Ω → ℝ)
    (hB : ∀ n, 0 ≤ B n)
    (hm : ∀ n i, i < N n → MeasurableSet (bad n i))
    (hprob : ∀ n i, i < N n → μ.real (bad n i) ≤ p n)
    (hlim : Tendsto (fun n => (1 + (N n : ℝ) * p n) * B n) atTop (𝓝 0))
    (hmesh : ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∃ (x : ℕ → X ω) (z : ℕ → ℝ) (h : ℝ), x 0 = s ω ∧ x (N n + 1) = t ω ∧
        0 ≤ h ∧ ((N n : ℝ) + 1) * h ≤ d ω ∧
        (∀ i ≤ N n, dist (x i) (x (i + 1)) ≤ C * B n) ∧
        ∀ i < N n, ω ∉ bad n i → Radial x z h i) :
    ∀ᵐ ω ∂μ, dist (s ω) (t ω) ≤ d ω := by
  obtain ⟨σ, hσ, hσ'⟩ :=
    (countCost_converges hB hm hprob hlim).exists_seq_tendsto_ae
  filter_upwards [hσ', hmesh] with ω hω hmesh'
  obtain ⟨C, hC, hgeom⟩ := hmesh'
  have hfin := tendsto_const_nhds (x := d ω) |>.add (hω.const_mul C)
  rw [mul_zero, add_zero] at hfin
  apply ge_of_tendsto hfin
  filter_upwards [hσ.tendsto_atTop.eventually hgeom] with m hm'
  obtain ⟨x, z, h, h₀, h₁, hh, hd, hstep, hrad⟩ := hm'
  let b (i : ℕ) := (bad (σ m) i).indicator (fun _ => (1 : ℝ)) ω
  have hb (i : ℕ) (_ : i < N (σ m)) : 0 ≤ b i :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hr (i : ℕ) (hi : i < N (σ m)) : Radial x z h i ∨ 1 ≤ b i := by
    by_cases hbad : ω ∈ bad (σ m) i
    · exact Or.inr (by simp [b, hbad])
    · exact Or.inl (hrad i hi hbad)
  have ha := dist_le_radial_mesh x z b hh (mul_nonneg hC (hB _)) hstep hb hr
  rw [h₀, h₁] at ha
  exact ha.trans (add_le_add hd (le_of_eq (by unfold countCost b; ring)))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
