import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentScale
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedStarComparison

/-! The window errors following (Q.14), with the parameters of (Q.2). -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology ENNReal

namespace WP.V5.Stage1.PruningRetainedStarComparison

open WP WP.V5.DenseGeometry WP.V5.EndpointWaists WP.V5.DenseScales
open WP.V5.Stage1.NestedPlanarOrbits

private theorem eventual_log_div_pow_of_bound (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) {m : ℕ}
    (hw : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ m /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0)) (j : ℕ) (hj : j ≤ m) :
    Tendsto (fun g => Real.log ((n g : ℝ) + 2) ^ j /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0) := by
  have hn' := WP.V5.DenseShifts.dense_cusps_tendsto n hn
  have hL := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (2 : ℝ)
    (tendsto_natCast_atTop_atTop.comp hn'))
  have ⟨_, _, _, _, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  apply squeeze_zero' ?_ ?_ hw
  · filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hscale] with g hLg hs
    exact div_nonneg (pow_nonneg (zero_le_one.trans hLg) _) (mul_nonneg (pow_nonneg hs.1.le _) hs.2.2.1.le)
  · filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hscale] with g hLg hs
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hLg hj)
      (mul_nonneg (pow_nonneg hs.1.le _) hs.2.2.1.le)

private theorem eventual_log_div_pow (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hw : PersistenceWindow P n) (j : ℕ) (hj : j ≤ 10) :
    Tendsto (fun g => Real.log ((n g : ℝ) + 2) ^ j /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0) :=
  eventual_log_div_pow_of_bound P n hn (m := 10) hw j hj

/-- The eighth logarithmic power suffices for the scalar window bounds. -/
theorem persistence_log_eighth_div_scale_tendsto_zero (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hw : PersistenceWindow P n) :
    Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ 8 /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0) :=
  eventual_log_div_pow P n hn hw 8 (by norm_num)

/-- Relate the square root of the dense cap-overlap parameter to the score scale. -/
theorem sqrt_denseEta_le (N ε S C : ℝ)
    (hN : 0 < N) (hε : 0 < ε) (hS : 0 < S) (hC : 0 ≤ C)
    (hscale : Real.sqrt ε * S ^ 2 ≤ C * N) :
    Real.sqrt ((N * ε ^ (3 / 2 : ℝ))⁻¹) ≤ Real.sqrt C / (S * ε) := by
  let s := Real.sqrt ε
  have hs : 0 < s := Real.sqrt_pos.mpr hε
  have heq : s ^ 2 = ε := Real.sq_sqrt hε.le
  have hpow : ε ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num,
      Real.rpow_mul_natCast hε.le, ← Real.sqrt_eq_rpow]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hC, hpow, ← heq]
  apply (le_div_iff₀ (sq_pos_of_pos (mul_pos hS (sq_pos_of_pos hs)))).mpr
  have hcalc : (N * s ^ 3)⁻¹ * (S * s ^ 2) ^ 2 = s * S ^ 2 / N := by
    field_simp [hN.ne', hs.ne']
  rw [hcalc]
  exact (div_le_iff₀ hN).mpr hscale

/-- Multiplication by the full-tree energy factor preserves decay at
the actual Q.7 expectation scale. This is the product `A L`
appearing under the second square root in (Q.13). -/
theorem persistence_attachment_energy_scale_tendsto_zero (P : PsiTheory)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (a : ℝ) (ha : 0 < a) :
    Tendsto (fun g =>
      let L := Real.log ((n g : ℝ) + 2)
      let ε := denseEpsilon g (n g)
      let γ := a * (ε ^ 2 / L ^ 4)
      let b := (Real.sqrt L)⁻¹
      let δ := L⁻¹
      (400 * (1 + δ / (b * γ))) * (δ * (L ^ 2) ^ 3 * Real.sqrt (denseEta g (n g))))
      atTop (𝓝 0) := by
  obtain ⟨_, C, _, hC, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  have hn' := WP.V5.DenseShifts.dense_cusps_tendsto n hn
  have hL := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (2 : ℝ)
    (tendsto_natCast_atTop_atTop.comp hn'))
  have hu := (eventual_log_div_pow P n hn hw 9 (by norm_num)).const_mul
    (400 * (1 + a⁻¹) * Real.sqrt C)
  rw [mul_zero] at hu
  apply squeeze_zero' ?_ ?_ hu
  · filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hscale] with g hLg hs
    dsimp only
    have hLg₀ : 0 < Real.log ((n g : ℝ) + 2) := zero_lt_one.trans_le hLg
    positivity
  · filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hscale, hn'.eventually_ge_atTop 1] with
      g hLg hs hng
    let L := Real.log ((n g : ℝ) + 2)
    let ε := denseEpsilon g (n g)
    let S := denseS P g (n g)
    let N := (n g : ℝ)
    let γ := a * (ε ^ 2 / L ^ 4)
    let b := (Real.sqrt L)⁻¹
    have hL₀ : 0 < L := zero_lt_one.trans_le hLg
    have hε : 0 < ε := hs.1
    have hS : 0 < S := hs.2.2.1
    have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n g by omega)
    have hb₀ : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr hL₀)
    have hγ₀ : 0 < γ := by dsimp [γ]; positivity
    have hroot : Real.sqrt L ≤ L :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hLg, le_self_pow₀ hLg (by norm_num : 2 ≠ 0)⟩
    have hδb : L⁻¹ / b ≤ 1 := by
      have h : L⁻¹ / b = Real.sqrt L / L := by rw [show b = (Real.sqrt L)⁻¹ from rfl, div_inv_eq_mul, div_eq_inv_mul, mul_comm]
      rw [h]
      exact (div_le_one hL₀).mpr hroot
    have hape : L ^ 4 / ε ^ 2 ≥ 1 := by
      apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
      rw [one_mul]
      exact (pow_le_one₀ hε.le hs.2.1).trans (one_le_pow₀ hLg)
    have hγratio : γ⁻¹ = a⁻¹ * (L ^ 4 / ε ^ 2) := by
      dsimp [γ]; field_simp
    have hfactor : 1 + L⁻¹ / (b * γ) ≤ (1 + a⁻¹) * (L ^ 4 / ε ^ 2) := by
      have hchange : L⁻¹ / (b * γ) = (L⁻¹ / b) * γ⁻¹ := by ring
      rw [hchange, hγratio, add_mul, one_mul]
      exact add_le_add hape (mul_le_of_le_one_left (by positivity) hδb)
    have heta : Real.sqrt (denseEta g (n g)) ≤ Real.sqrt C / (S * ε) :=
      sqrt_denseEta_le N ε S C hN hε hS hC.le hs.2.2.2.2
    change (400 * (1 + L⁻¹ / (b * γ))) *
      (L⁻¹ * (L ^ 2) ^ 3 * Real.sqrt (denseEta g (n g))) ≤ _
    rw [show L⁻¹ * (L ^ 2) ^ 3 = L ^ 5 by field_simp]
    calc
      _ ≤ (400 * ((1 + a⁻¹) * (L ^ 4 / ε ^ 2))) *
          (L ^ 5 * (Real.sqrt C / (S * ε))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfactor (by norm_num))
          (mul_le_mul_of_nonneg_left heta (by positivity)) (by positivity) (by positivity)
      _ = _ := by change _ = (400 * (1 + a⁻¹) * Real.sqrt C) * (L ^ 9 / (ε ^ 3 * S)); ring

private theorem sqrt_le_log {L : ℝ} (hL : 1 ≤ L) : Real.sqrt L ≤ L :=
  Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hL, le_self_pow₀ hL (by norm_num : 2 ≠ 0)⟩

/-- The trace part of the star-energy error tends to zero with cutoffs
`τ = L²/S`, `K = C₁L/ε`, `b = L⁻¹ᐟ²`, and the Q.5 gap. -/
theorem window_trace_scale_tendsto_zero_of_log_eighth (P : PsiTheory)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ 8 /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0))
    (a C₁ : ℝ) (ha : 0 < a) (hC₁ : 0 ≤ C₁) :
    Tendsto (fun g =>
      let L := Real.log ((n g : ℝ) + 2)
      let b := (Real.sqrt L)⁻¹
      let γ := a * (denseEpsilon g (n g) ^ 2 / L ^ 4)
      (L ^ 2 / denseS P g (n g)) * qWaistCutoff g (n g) C₁ / (b * γ))
      atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  have hL := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (2 : ℝ)
    (tendsto_natCast_atTop_atTop.comp (WP.V5.DenseShifts.dense_cusps_tendsto n hn)))
  have hu := (hw).const_mul (C₁ / a)
  rw [mul_zero] at hu
  apply squeeze_zero' ?_ ?_ hu
  · filter_upwards [hscale, hL.eventually_ge_atTop (1 : ℝ)] with g hs hLg
    dsimp [qWaistCutoff]
    have hLg₀ : 0 < Real.log ((n g : ℝ) + 2) := zero_lt_one.trans_le hLg
    have hε := hs.1
    have hS := hs.2.2.1
    positivity
  · filter_upwards [hscale, hL.eventually_ge_atTop (1 : ℝ)] with g hs hLg
    let L := Real.log ((n g : ℝ) + 2)
    let ε := denseEpsilon g (n g)
    let S := denseS P g (n g)
    have hε : 0 < ε := hs.1
    have hS : 0 < S := hs.2.2.1
    have hL₀ : 0 < L := zero_lt_one.trans_le hLg
    have hroot : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL₀
    change (L ^ 2 / S) * (C₁ * L / ε) / ((Real.sqrt L)⁻¹ * (a * (ε ^ 2 / L ^ 4))) ≤
      (C₁ / a) * (L ^ 8 / (ε ^ 3 * S))
    calc
      _ = (C₁ / a) * (L ^ 7 * Real.sqrt L / (ε ^ 3 * S)) := by
        field_simp [ha.ne', hε.ne', hS.ne', hL₀.ne', hroot.ne']
      _ ≤ _ := by
        rw [show L ^ 8 = L ^ 7 * L by ring]
        gcongr
        exact sqrt_le_log hLg

/-- The trace part of the star-energy error tends to zero with cutoffs
`τ = L²/S`, `K = C₁L/ε`, `b = L⁻¹ᐟ²`, and the Q.5 gap. -/
theorem persistence_window_trace_scale_tendsto_zero (P : PsiTheory)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (a C₁ : ℝ) (ha : 0 < a) (hC₁ : 0 ≤ C₁) :
    Tendsto (fun g =>
      let L := Real.log ((n g : ℝ) + 2)
      let b := (Real.sqrt L)⁻¹
      let γ := a * (denseEpsilon g (n g) ^ 2 / L ^ 4)
      (L ^ 2 / denseS P g (n g)) * qWaistCutoff g (n g) C₁ / (b * γ))
      atTop (𝓝 0) :=
  window_trace_scale_tendsto_zero_of_log_eighth P n hn
    (eventual_log_div_pow P n hn hw 8 (by norm_num)) a C₁ ha hC₁

private theorem comparison_mass_error_le (Λ b γ D τ K : ℝ)
    (hΛ : 0 ≤ Λ) (hb : 0 ≤ b) (hγ : 0 < γ) (hD : 0 ≤ D)
    (hτ : 0 < τ) (hK : 0 ≤ K) :
    |pruningComparisonMass Λ b γ D τ K - 1| ≤
      400 * (b + Λ / γ + D * Λ / τ + D * Λ * K / (b * γ)) := by
  have hden : 0 < 1 + 400 * b := by positivity
  have hrewrite : 1 - pruningComparisonMass Λ b γ D τ K =
      (400 * (b + Λ / γ)) / (1 + 400 * b) + 400 * (D * Λ / τ + D * Λ * K / (b * γ)) := by
    unfold pruningComparisonMass
    field_simp [hden.ne']
    <;> ring
  have hnonneg : 0 ≤ 1 - pruningComparisonMass Λ b γ D τ K := by rw [hrewrite]; positivity
  rw [abs_sub_comm, abs_of_nonneg hnonneg, hrewrite]
  have hterm : (400 * (b + Λ / γ)) / (1 + 400 * b) ≤ 400 * (b + Λ / γ) :=
    div_le_self (by positivity) (by linarith)
  linarith

/-- The mass coefficient tends to one uniformly over `[0,T/S]`,
with the same actual depth, pruning and gap parameters as (Q.14). -/
theorem window_mass_uniform_of_log_eighth (P : PsiTheory)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ 8 /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0))
    (a C₀ C₁ T : ℝ) (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hT : 0 ≤ T)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ g in atTop, let L := Real.log ((n g : ℝ) + 2)
      let b := (Real.sqrt L)⁻¹
      let S := denseS P g (n g)
      let γ := a * (denseEpsilon g (n g) ^ 2 / L ^ 4)
      let τ := L ^ 2 / S
      let K := qWaistCutoff g (n g) C₁
      ∀ Λ ∈ Set.Icc 0 (T / S), |pruningComparisonMass Λ b γ (C₀ * L) τ K - 1| < ζ := by
  obtain ⟨_, _, _, _, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  have hL := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (2 : ℝ)
    (tendsto_natCast_atTop_atTop.comp (WP.V5.DenseShifts.dense_cusps_tendsto n hn)))
  have hb := (Real.tendsto_sqrt_atTop.comp hL).inv_tendsto_atTop
  have h₁ := (eventual_log_div_pow_of_bound P n hn hw 4 (by norm_num)).const_mul (T / a)
  have h₂ := hL.inv_tendsto_atTop.const_mul (C₀ * T)
  have h₃ := (eventual_log_div_pow_of_bound P n hn hw 7 (by norm_num)).const_mul (C₀ * T * C₁ / a)
  have htotal := (((hb.add h₁).add h₂).add h₃).const_mul (400 : ℝ)
  simp only [mul_zero, add_zero] at htotal
  filter_upwards [htotal.eventually_lt_const hζ, hscale, hL.eventually_ge_atTop (1 : ℝ)]
    with g hεsum hs hLg
  let L := Real.log ((n g : ℝ) + 2)
  let ε := denseEpsilon g (n g)
  let S := denseS P g (n g)
  let b := (Real.sqrt L)⁻¹
  let γ := a * (ε ^ 2 / L ^ 4)
  let τ := L ^ 2 / S
  let K := C₁ * L / ε
  have hε : 0 < ε := hs.1
  have hS : 0 < S := hs.2.2.1
  have hL₀ : 0 < L := zero_lt_one.trans_le hLg
  have hroot : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL₀
  have hb₀ : 0 < b := inv_pos.mpr hroot
  have hγ₀ : 0 < γ := by dsimp [γ]; positivity
  have hτ₀ : 0 < τ := by dsimp [τ]; positivity
  have hD₀ : 0 ≤ C₀ * L := mul_nonneg hC₀ hL₀.le
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  dsimp only
  intro Λ hΛ
  have hX₁ : Λ / γ ≤ (T / a) * (L ^ 4 / (ε ^ 3 * S)) := by
    calc
      _ ≤ (T / S) / γ := div_le_div_of_nonneg_right hΛ.2 hγ₀.le
      _ = (T / a) * (L ^ 4 / (ε ^ 2 * S)) := by
        dsimp [γ]; field_simp [ha.ne', hε.ne', hS.ne', hL₀.ne']
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hT ha.le)
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hε.le hs.2.1 (by norm_num : 2 ≤ 3)) hS.le
  have hX₂ : (C₀ * L) * Λ / τ ≤ C₀ * T * L⁻¹ := by
    calc
      _ ≤ (C₀ * L) * (T / S) / τ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ.2 hD₀) hτ₀.le
      _ = _ := by dsimp [τ]; field_simp [hL₀.ne', hS.ne']
  have hX₃ : (C₀ * L) * Λ * K / (b * γ) ≤ (C₀ * T * C₁ / a) * (L ^ 7 / (ε ^ 3 * S)) := by
    calc
      _ ≤ (C₀ * L) * (T / S) * K / (b * γ) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ.2 hD₀) hK₀)
        (mul_pos hb₀ hγ₀).le
      _ = (C₀ * T * C₁ / a) * (L ^ 6 * Real.sqrt L / (ε ^ 3 * S)) := by
        dsimp [K, b, γ]; field_simp [hε.ne', hS.ne', ha.ne', hL₀.ne', hroot.ne']
      _ ≤ _ := by
        rw [show L ^ 7 = L ^ 6 * L by ring]
        gcongr
        exact sqrt_le_log hLg
  apply (comparison_mass_error_le Λ b γ (C₀ * L) τ K hΛ.1 hb₀.le hγ₀ hD₀ hτ₀ hK₀).trans_lt
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add le_rfl hX₁) hX₂) hX₃)
    (by norm_num)).trans_lt hεsum

/-- The mass coefficient tends to one uniformly over `[0,T/S]`,
with the same actual depth, pruning and gap parameters as (Q.14). -/
theorem persistence_window_mass_uniform (P : PsiTheory)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (a C₀ C₁ T : ℝ) (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hT : 0 ≤ T)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ g in atTop, let L := Real.log ((n g : ℝ) + 2)
      let b := (Real.sqrt L)⁻¹
      let S := denseS P g (n g)
      let γ := a * (denseEpsilon g (n g) ^ 2 / L ^ 4)
      let τ := L ^ 2 / S
      let K := qWaistCutoff g (n g) C₁
      ∀ Λ ∈ Set.Icc 0 (T / S), |pruningComparisonMass Λ b γ (C₀ * L) τ K - 1| < ζ :=
  window_mass_uniform_of_log_eighth P n hn (eventual_log_div_pow P n hn hw 8 (by norm_num))
    a C₀ C₁ T ha hC₀ hC₁ hT hζ

/-- Every eventually bounded source window is below the subquarter cutoff. -/
theorem window_subquarter_of_log_eighth (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hw : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ 8 /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0)) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ g in atTop, T / denseS P g (n g) < 1 / 4 := by
  have hbudget := (eventual_log_div_pow_of_bound P n hn hw 0 (by norm_num)).const_mul T
  simp only [pow_zero, mul_zero, one_div] at hbudget
  obtain ⟨_, _, _, _, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  filter_upwards [hscale, hbudget.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)]
    with g hs hsmall
  apply lt_of_le_of_lt _ hsmall
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hT
  apply (inv_le_inv₀ hs.2.2.1 (mul_pos (pow_pos hs.1 _) hs.2.2.1)).mpr
  exact mul_le_of_le_one_left hs.2.2.1.le (pow_le_one₀ hs.1.le hs.2.1)

/-- Every eventually bounded source window is below the subquarter cutoff. -/
theorem persistence_window_subquarter (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hw : PersistenceWindow P n) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ g in atTop, T / denseS P g (n g) < 1 / 4 :=
  window_subquarter_of_log_eighth P n hn (eventual_log_div_pow P n hn hw 8 (by norm_num)) T hT

/-- A fixed tolerance for the product `A L` controls the actual
energy coefficient uniformly on the entire window. -/
theorem window_energy_tolerance_of_log_eighth (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hw : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ 8 /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0)) (a C₁ : ℝ)
    (ha : 0 < a) (hC₁ : 0 ≤ C₁) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ g in atTop, let L := Real.log ((n g : ℝ) + 2)
      let b := (Real.sqrt L)⁻¹
      let δ := L⁻¹
      let γ := a * (denseEpsilon g (n g) ^ 2 / L ^ 4)
      let τ := L ^ 2 / denseS P g (n g)
      let K := qWaistCutoff g (n g) C₁
      ∀ norm : ℝ, 400 * (1 + δ / (b * γ)) * norm ≤ θ →
        |pruningComparisonEnergy δ b γ τ K norm - 1| < ζ := by
  let r := min ζ 1 / 16
  have hr : 0 < r := div_pos (lt_min hζ zero_lt_one) (by norm_num)
  have hr₁ : r ≤ 1 / 16 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hrζ : r ≤ ζ / 16 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  refine ⟨r ^ 2, sq_pos_of_pos hr, ?_⟩
  have htrace := (window_trace_scale_tendsto_zero_of_log_eighth P n hn hw a C₁ ha hC₁).const_mul 400
  rw [mul_zero] at htrace
  filter_upwards [htrace.eventually_lt_const (sq_pos_of_pos hr)] with g hg
  dsimp only
  intro norm hNorm
  let L := Real.log ((n g : ℝ) + 2)
  let b := (Real.sqrt L)⁻¹
  let γ := a * (denseEpsilon g (n g) ^ 2 / L ^ 4)
  let τ := L ^ 2 / denseS P g (n g)
  let K := qWaistCutoff g (n g) C₁
  let x := Real.sqrt (400 * τ * K / (b * γ))
  let y := Real.sqrt ((400 * (1 + L⁻¹ / (b * γ))) * norm)
  change |(1 + x + y) ^ 2 - 1| < ζ
  have hx : x ≤ r := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hr.le, ?_⟩
    change 400 * (τ * K / (b * γ)) < r ^ 2 at hg
    simpa only [mul_assoc, mul_div_assoc] using hg.le
  have hy : y ≤ r := Real.sqrt_le_iff.mpr ⟨hr.le, hNorm⟩
  have hx₀ : 0 ≤ x := Real.sqrt_nonneg _
  have hy₀ : 0 ≤ y := Real.sqrt_nonneg _
  have hn₀ : 0 ≤ (1 + x + y) ^ 2 - 1 := by nlinarith only [hx₀, hy₀, sq_nonneg (x + y)]
  have hsq : (1 + x + y) ^ 2 ≤ (1 + 2 * r) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hx, hy]
  rw [abs_of_nonneg hn₀]
  have hmul := mul_le_mul_of_nonneg_right hr₁ hr.le
  nlinarith only [hsq, hrζ, hζ, hmul]

/-- A fixed tolerance for the product `A L` controls the actual
energy coefficient uniformly on the entire window. -/
theorem persistence_window_energy_tolerance (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hw : PersistenceWindow P n) (a C₁ : ℝ)
    (ha : 0 < a) (hC₁ : 0 ≤ C₁) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ g in atTop, let L := Real.log ((n g : ℝ) + 2)
      let b := (Real.sqrt L)⁻¹
      let δ := L⁻¹
      let γ := a * (denseEpsilon g (n g) ^ 2 / L ^ 4)
      let τ := L ^ 2 / denseS P g (n g)
      let K := qWaistCutoff g (n g) C₁
      ∀ norm : ℝ, 400 * (1 + δ / (b * γ)) * norm ≤ θ →
        |pruningComparisonEnergy δ b γ τ K norm - 1| < ζ :=
  window_energy_tolerance_of_log_eighth P n hn (eventual_log_div_pow P n hn hw 8 (by norm_num))
    a C₁ ha hC₁ hζ

/-- A measurable WP majorant with the Q.7 mean scale has a negligible
tail after multiplication by the Q.12 energy factor. -/
theorem persistence_attachment_envelope_tail_tendsto_zero
    {P : PsiTheory} (G : WP.External.WeilPeterssonGeometry P)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (a C θ : ℝ) (ha : 0 < a) (_hC : 0 ≤ C) (hθ : 0 < θ)
    (envelope : ∀ g, G.Moduli g (n g) (fun _ => 0) → ℝ≥0∞)
    (hmeas : ∀ g, Measurable (envelope g))
    (hmean : ∀ᶠ g in atTop, let L := Real.log ((n g : ℝ) + 2)
      (∫⁻ X, envelope g X ∂WP.External.wpProbability G g (n g)) ≤
        ENNReal.ofReal (C * (L⁻¹ * (L ^ 2) ^ 3 * Real.sqrt (denseEta g (n g))))) :
    Tendsto (fun g =>
      let L := Real.log ((n g : ℝ) + 2)
      let b := (Real.sqrt L)⁻¹
      let γ := a * (denseEpsilon g (n g) ^ 2 / L ^ 4)
      let A := 400 * (1 + L⁻¹ / (b * γ))
      WP.External.wpProbability G g (n g) {X | ENNReal.ofReal θ ≤ ENNReal.ofReal A * envelope g X})
      atTop (𝓝 0) := by
  have hu := (persistence_attachment_energy_scale_tendsto_zero P n hn hw a ha).const_mul (C / θ)
  rw [mul_zero] at hu
  have hu' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hu
  rw [ENNReal.ofReal_zero] at hu'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu'
    (Eventually.of_forall fun _ => zero_le)
  obtain ⟨_, _, _, _, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  have hL := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (2 : ℝ)
    (tendsto_natCast_atTop_atTop.comp (WP.V5.DenseShifts.dense_cusps_tendsto n hn)))
  filter_upwards [hmean, hscale, hL.eventually_ge_atTop (1 : ℝ)] with g hi hs hLg
  let L := Real.log ((n g : ℝ) + 2)
  let b := (Real.sqrt L)⁻¹
  let γ := a * (denseEpsilon g (n g) ^ 2 / L ^ 4)
  let A := 400 * (1 + L⁻¹ / (b * γ))
  let d := L⁻¹ * (L ^ 2) ^ 3 * Real.sqrt (denseEta g (n g))
  have hLg₀ : 0 < L := zero_lt_one.trans_le hLg
  have hA : 0 ≤ A := by dsimp [A, b, γ]; have hε := hs.1; positivity
  have hCF : Measurable (fun X => ENNReal.ofReal A * envelope g X) :=
    measurable_const.mul (hmeas g)
  have hm := meas_ge_le_lintegral_div (μ := WP.External.wpProbability G g (n g)) hCF.aemeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hθ) ENNReal.ofReal_ne_top
  rw [lintegral_const_mul _ (hmeas g)] at hm
  refine hm.trans ?_
  change ENNReal.ofReal A * (∫⁻ X, envelope g X ∂WP.External.wpProbability G g (n g)) /
    ENNReal.ofReal θ ≤ ENNReal.ofReal ((C / θ) * (A * d))
  calc
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (C * d) / ENNReal.ofReal θ :=
      ENNReal.div_le_div_right (mul_le_mul' le_rfl hi) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_div_of_pos hθ]
      congr 1
      ring

end WP.V5.Stage1.PruningRetainedStarComparison
