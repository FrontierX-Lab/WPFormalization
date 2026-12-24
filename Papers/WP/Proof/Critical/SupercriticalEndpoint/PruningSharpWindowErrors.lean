import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentGramEnvelope

/-! Fractional logarithmic estimates in the paragraph after (Q.14). -/

noncomputable section
set_option autoImplicit false
universe u v w z

open Filter MeasureTheory
open scoped ENNReal Topology

namespace WP.V5.Stage1.PruningRetainedStarComparison

open WP WP.V5.DenseGeometry WP.V5.DenseScales WP.V5.DenseShifts
open WP.V5.Stage1.NestedPlanarOrbits

private lemma half_integer_power {L : ℝ} (hL : 0 < L) (j : ℕ) :
    L ^ ((j : ℝ) + 1 / 2) = L ^ j * Real.sqrt L := by
  rw [Real.rpow_add hL, Real.rpow_natCast, ← Real.sqrt_eq_rpow]

/-- The individual deterministic errors with the original half-integer powers. -/
theorem q14_deterministic_error_bounds (L ε S a C₀ C₁ T Λ D : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (hS : 0 < S) (ha : 0 < a)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hΛ₀ : 0 ≤ Λ) (hΛ : Λ ≤ T / S)
    (hD : D ≤ C₀ * L) :
    let b := (Real.sqrt L)⁻¹
    let δ := L⁻¹
    let γ := a * (ε ^ 2 / L ^ 4)
    let K := C₁ * L / ε
    let τ := L ^ 2 / S
    b + δ / b = 2 * L ^ (-(1 / 2) : ℝ) ∧
      Λ / γ ≤ (T / a) * (L ^ 4 / (ε ^ 2 * S)) ∧
      D * Λ / τ ≤ C₀ * T / L ∧
      D * Λ * K / (b * γ) ≤ (C₀ * T * C₁ / a) * (L ^ (13 / 2 : ℝ) / (ε ^ 3 * S)) ∧
      τ * K / (b * γ) = (C₁ / a) * (L ^ (15 / 2 : ℝ) / (ε ^ 3 * S)) := by
  dsimp only
  have hr := Real.sqrt_pos.mpr hL
  have hsq := Real.sq_sqrt hL.le
  have hDΛ : D * Λ ≤ (C₀ * L) * (T / S) :=
    (mul_le_mul_of_nonneg_right hD hΛ₀).trans (mul_le_mul_of_nonneg_left hΛ (by positivity))
  have h13 : L ^ (13 / 2 : ℝ) = L ^ 6 * Real.sqrt L := by
    rw [show (13 / 2 : ℝ) = (↑(6 : ℕ) : ℝ) + 1 / 2 by norm_num, half_integer_power hL]
  have h15 : L ^ (15 / 2 : ℝ) = L ^ 7 * Real.sqrt L := by
    rw [show (15 / 2 : ℝ) = (↑(7 : ℕ) : ℝ) + 1 / 2 by norm_num, half_integer_power hL]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.rpow_neg hL.le, ← Real.sqrt_eq_rpow, div_inv_eq_mul]
    have hdivide : L⁻¹ * Real.sqrt L = (Real.sqrt L)⁻¹ := by
      field_simp [hL.ne', hr.ne']
      nlinarith only [hsq]
    rw [hdivide]
    ring
  · calc
      _ ≤ (T / S) / (a * (ε ^ 2 / L ^ 4)) :=
        div_le_div_of_nonneg_right hΛ (by positivity)
      _ = _ := by field_simp [ha.ne', hL.ne', hε.ne', hS.ne']
  · calc
      _ ≤ (C₀ * L) * (T / S) / (L ^ 2 / S) :=
        div_le_div_of_nonneg_right hDΛ (by positivity)
      _ = _ := by field_simp [hL.ne', hS.ne']
  · rw [h13]
    calc
      _ ≤ (C₀ * L) * (T / S) * (C₁ * L / ε) /
          ((Real.sqrt L)⁻¹ * (a * (ε ^ 2 / L ^ 4))) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hDΛ (by positivity)) (by positivity)
      _ = _ := by field_simp [ha.ne', hL.ne', hε.ne', hS.ne', hr.ne']
  · rw [h15]
    field_simp [ha.ne', hL.ne', hε.ne', hS.ne', hr.ne']

private lemma pruning_log_tendsto_atTop (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (2 : ℝ)
    (tendsto_natCast_atTop_atTop.comp (dense_cusps_tendsto n hn)))

/-- The stated condition (18.6) implies the sharper error scale tends to zero. -/
theorem q14_sharp_error_scale_tendsto_zero_of_persistence (P : PsiTheory)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hwin : PersistenceWindow P n) :
    Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ (17 / 2 : ℝ) /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  have hL := (pruning_log_tendsto_atTop n hn).eventually_ge_atTop (1 : ℝ)
  apply squeeze_zero' ?_ ?_ hwin
  · filter_upwards [hscale, hL] with g hs hLg
    exact div_nonneg (Real.rpow_nonneg (zero_le_one.trans hLg) _)
      (mul_nonneg (pow_nonneg hs.1.le _) hs.2.2.1.le)
  · filter_upwards [hscale, hL] with g hs hLg
    apply div_le_div_of_nonneg_right _ (mul_nonneg (pow_nonneg hs.1.le _) hs.2.2.1.le)
    rw [← Real.rpow_natCast _ 10]
    exact Real.rpow_le_rpow_of_exponent_le hLg (by norm_num)

/-- The 17/2 condition controls the eighth-power scalar window scale. -/
theorem q14_log_eighth_div_scale_tendsto_zero_of_sharp_error_scale (P : PsiTheory)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hwin : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ (17 / 2 : ℝ) /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0)) :
    Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ 8 /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  have hL := (pruning_log_tendsto_atTop n hn).eventually_ge_atTop (1 : ℝ)
  apply squeeze_zero' ?_ ?_ hwin
  · filter_upwards [hscale, hL] with g hs hLg
    exact div_nonneg (pow_nonneg (zero_le_one.trans hLg) _)
      (mul_nonneg (pow_nonneg hs.1.le _) hs.2.2.1.le)
  · filter_upwards [hscale, hL] with g hs hLg
    apply div_le_div_of_nonneg_right _ (mul_nonneg (pow_nonneg hs.1.le _) hs.2.2.1.le)
    rw [← Real.rpow_natCast _ 8]
    exact Real.rpow_le_rpow_of_exponent_le hLg (by norm_num)

/-- Under the sharper logarithmic condition, all deterministic comparison
terms tend to zero uniformly over the bounded (1/S) window and depth budget. -/
theorem q14_deterministic_error_limits_of_sharp_error_scale (P : PsiTheory)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hwin : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ (17 / 2 : ℝ) /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0))
    (a C₀ C₁ T ζ : ℝ) (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hT : 0 ≤ T) (hζ : 0 < ζ) :
    ∀ᶠ g in atTop,
      let L := Real.log ((n g : ℝ) + 2)
      let ε := denseEpsilon g (n g)
      let S := denseS P g (n g)
      let b := (Real.sqrt L)⁻¹
      let δ := L⁻¹
      let γ := a * (ε ^ 2 / L ^ 4)
      let K := C₁ * L / ε
      let τ := L ^ 2 / S
      ∀ Λ ∈ Set.Icc 0 (T / S), ∀ D ∈ Set.Icc 0 (C₀ * L),
        b + δ / b < ζ ∧ Λ / γ < ζ ∧ D * Λ / τ < ζ ∧
          D * Λ * K / (b * γ) < ζ ∧ τ * K / (b * γ) < ζ := by
  obtain ⟨_, _, _, _, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  have hL := pruning_log_tendsto_atTop n hn
  let C := T / a + C₀ * T * C₁ / a + C₁ / a
  have hCₐ : T / a ≤ C := by
    have h₁ : 0 ≤ C₀ * T * C₁ / a := by positivity
    have h₂ : 0 ≤ C₁ / a := by positivity
    dsimp [C]; linarith only [h₁, h₂]
  have hCᵦ : C₀ * T * C₁ / a ≤ C := by
    have h₁ : 0 ≤ T / a := by positivity
    have h₂ : 0 ≤ C₁ / a := by positivity
    dsimp [C]; linarith only [h₁, h₂]
  have hCᵧ : C₁ / a ≤ C := by
    have h₁ : 0 ≤ T / a := by positivity
    have h₂ : 0 ≤ C₀ * T * C₁ / a := by positivity
    dsimp [C]; linarith only [h₁, h₂]
  have hb := ((Real.tendsto_sqrt_atTop.comp hL).inv_tendsto_atTop).const_mul (2 : ℝ)
  have hd := hL.inv_tendsto_atTop.const_mul (C₀ * T)
  have he := hwin.const_mul C
  simp only [mul_zero] at hb hd he
  filter_upwards [hscale, hL.eventually_ge_atTop (1 : ℝ), hb.eventually_lt_const hζ,
    hd.eventually_lt_const hζ, he.eventually_lt_const hζ] with g hs hLg hbs hds hes
  dsimp only
  intro Λ hΛ D hD
  let L := Real.log ((n g : ℝ) + 2)
  let ε := denseEpsilon g (n g)
  let S := denseS P g (n g)
  let rate := L ^ (17 / 2 : ℝ) / (ε ^ 3 * S)
  have hLg₀ : 0 < L := zero_lt_one.trans_le hLg
  have hε : 0 < ε := hs.1
  have hS : 0 < S := hs.2.2.1
  have hr : 0 ≤ rate := by positivity
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ :=
    q14_deterministic_error_bounds L ε S a C₀ C₁ T Λ D hLg₀ hε hS ha hC₀ hC₁ hΛ.1 hΛ.2 hD.2
  have hpow (r : ℝ) (hle : r ≤ 17 / 2) : L ^ r / (ε ^ 3 * S) ≤ rate :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hLg hle) (by positivity)
  have hfour : L ^ 4 / (ε ^ 2 * S) ≤ rate := by
    calc
      _ ≤ L ^ 4 / (ε ^ 3 * S) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hε.le hs.2.1 (by norm_num : 2 ≤ 3)) hS.le
      _ ≤ _ := by rw [← Real.rpow_natCast _ 4]; exact hpow _ (by norm_num)
  have hbound {c x : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ C) (hx : x ≤ rate) : c * x < ζ :=
    (mul_le_mul_of_nonneg_left hx hc₀).trans_lt
      ((mul_le_mul_of_nonneg_right hc hr).trans_lt hes)
  refine ⟨?_, h₂.trans_lt (hbound (by positivity) hCₐ hfour), ?_,
    h₄.trans_lt (hbound (by positivity) hCᵦ (hpow _ (by norm_num))), ?_⟩
  · rw [h₁, Real.rpow_neg hLg₀.le, ← Real.sqrt_eq_rpow]
    exact hbs
  · apply h₃.trans_lt
    rw [div_eq_mul_inv]
    exact hds
  · rw [h₅]
    exact hbound (by positivity) hCᵧ (hpow _ (by norm_num))

/-- The amplification from (Q.12) times the (Q.7) mean scale has the
precise power 17/2 in the original density parameter. -/
theorem q14_attachment_amplified_scale_le (P : PsiTheory)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      let L := Real.log ((n g : ℝ) + 2)
      let ε := denseEpsilon g (n g)
      let S := denseS P g (n g)
      let b := (Real.sqrt L)⁻¹
      let δ := L⁻¹
      let γ := a * (ε ^ 2 / L ^ 4)
      400 * (1 + δ / (b * γ)) * (δ * (L ^ 2) ^ 3 * Real.sqrt (denseEta g (n g))) ≤
        C * (L ^ (17 / 2 : ℝ) / (ε ^ 3 * S)) := by
  obtain ⟨_, C, _, hC, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  refine ⟨400 * (1 + a⁻¹) * Real.sqrt C, by positivity, ?_⟩
  filter_upwards [hscale, (pruning_log_tendsto_atTop n hn).eventually_ge_atTop 1,
    (dense_cusps_tendsto n hn).eventually_ge_atTop 1] with g hs hL hN
  let L := Real.log ((n g : ℝ) + 2)
  let ε := denseEpsilon g (n g)
  let S := denseS P g (n g)
  let N := (n g : ℝ)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hε : 0 < ε := hs.1
  have hS : 0 < S := hs.2.2.1
  have hN₀ : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n g by omega)
  have hroot := Real.sqrt_pos.mpr hL₀
  have hunit : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have h17 : L ^ (17 / 2 : ℝ) = L ^ 8 * Real.sqrt L := by
    rw [show (17 / 2 : ℝ) = (↑(8 : ℕ) : ℝ) + 1 / 2 by norm_num, half_integer_power hL₀]
  have hfactor : L⁻¹ / ((Real.sqrt L)⁻¹ * (a * (ε ^ 2 / L ^ 4))) =
      a⁻¹ * (L ^ 3 * Real.sqrt L / ε ^ 2) := by
    field_simp [ha.ne', hε.ne', hL₀.ne', hroot.ne']
  have hone : 1 ≤ L ^ 3 * Real.sqrt L / ε ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    rw [one_mul]
    exact (pow_le_one₀ hε.le hs.2.1).trans
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) hunit)
  have heta : Real.sqrt (denseEta g (n g)) ≤ Real.sqrt C / (S * ε) :=
    sqrt_denseEta_le N ε S C hN₀ hε hS hC.le hs.2.2.2.2
  change 400 * (1 + L⁻¹ / ((Real.sqrt L)⁻¹ * (a * (ε ^ 2 / L ^ 4)))) *
      (L⁻¹ * (L ^ 2) ^ 3 * Real.sqrt (denseEta g (n g))) ≤
    (400 * (1 + a⁻¹) * Real.sqrt C) * (L ^ (17 / 2 : ℝ) / (ε ^ 3 * S))
  rw [hfactor, h17, show L⁻¹ * (L ^ 2) ^ 3 = L ^ 5 by field_simp]
  calc
    _ ≤ (400 * ((1 + a⁻¹) * (L ^ 3 * Real.sqrt L / ε ^ 2))) *
        (L ^ 5 * (Real.sqrt C / (S * ε))) := by
      apply mul_le_mul _ (mul_le_mul_of_nonneg_left heta (by positivity))
        (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [add_mul, one_mul]
      exact add_le_add_left hone _
    _ = _ := by ring

private lemma q14_log_fourth_le (L : ℝ) (hL : 1 ≤ L) :
    L ^ 4 ≤ L ^ (17 / 2 : ℝ) := by
  have hroot : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  rw [show (17 / 2 : ℝ) = (↑(8 : ℕ) : ℝ) + 1 / 2 by norm_num,
    half_integer_power (zero_lt_one.trans_le hL) 8]
  exact (pow_le_pow_right₀ hL (by norm_num : 4 ≤ 8)).trans
    (le_mul_of_one_le_right (by positivity) hroot)

/-- Both auxiliary requirements of (Q.6) follow under the smaller
logarithmic power described after (Q.14). -/
theorem q14_auxiliary_limits_of_sharp_error_scale (P : PsiTheory)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hwin : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ (17 / 2 : ℝ) /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0)) :
    Tendsto (fun g : ℕ => denseEta g (n g) * Real.log ((n g : ℝ) + 2) ^ 8) atTop (𝓝 0) ∧
    Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ 4 / (g : ℝ)) atTop (𝓝 0) := by
  obtain ⟨_, C, _, hC, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  have hεN := (actual_epsilon_cusp_genus_ratio n hn).eventually
    (eventually_lt_nhds (show (5 / 2 : ℝ) < 3 by norm_num))
  have hL := (pruning_log_tendsto_atTop n hn).eventually_ge_atTop (1 : ℝ)
  have hN := (dense_cusps_tendsto n hn).eventually_ge_atTop 1
  have hη₀ : ∀ᶠ g in atTop, 0 ≤ denseEta g (n g) := by
    filter_upwards [hscale] with g hs
    exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hs.1.le _))
  constructor
  · have hupper := (hwin.pow 2).const_mul C
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hupper
    apply squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hη₀] with g hη
      exact mul_nonneg hη (by positivity)
    · filter_upwards [hscale, hη₀, hL, hN] with g hs hη hLg hng
      let ε := denseEpsilon g (n g)
      let S := denseS P g (n g)
      let L := Real.log ((n g : ℝ) + 2)
      let x := L ^ (17 / 2 : ℝ) / (ε ^ 3 * S)
      have hε : 0 < ε := hs.1
      have hS : 0 < S := hs.2.2.1
      have hLg₀ : 0 < L := zero_lt_one.trans_le hLg
      have hNg₀ : 0 < (n g : ℝ) := by exact_mod_cast (show 0 < n g by omega)
      have hηsqrt : Real.sqrt (denseEta g (n g)) ≤ Real.sqrt C / (S * ε) :=
        sqrt_denseEta_le (n g : ℝ) ε S C hNg₀ hε hS hC.le hs.2.2.2.2
      have hx : L ^ 4 / (S * ε) ≤ x := by
        calc
          _ ≤ L ^ 4 / (ε ^ 3 * S) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            rw [mul_comm S]
            exact mul_le_mul_of_nonneg_right
              (by simpa using pow_le_pow_of_le_one hε.le hs.2.1 (by norm_num : 1 ≤ 3)) hS.le
          _ ≤ _ := div_le_div_of_nonneg_right (q14_log_fourth_le L hLg) (by positivity)
      change denseEta g (n g) * L ^ 8 ≤ C * x ^ 2
      calc
        _ = (Real.sqrt (denseEta g (n g)) * L ^ 4) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hη]; ring
        _ ≤ (Real.sqrt C * x) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          calc
            _ ≤ (Real.sqrt C / (S * ε)) * L ^ 4 :=
              mul_le_mul_of_nonneg_right hηsqrt (by positivity)
            _ = Real.sqrt C * (L ^ 4 / (S * ε)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)
        _ = _ := by rw [mul_pow, Real.sq_sqrt hC.le]
  · have hupper := hwin.const_mul (Real.sqrt (3 * C))
    rw [mul_zero] at hupper
    apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ hupper
    filter_upwards [hscale, hL, hεN, eventually_ge_atTop (1 : ℕ)] with g hs hLg hεNg hg
    let ε := denseEpsilon g (n g)
    let S := denseS P g (n g)
    let L := Real.log ((n g : ℝ) + 2)
    let x := L ^ (17 / 2 : ℝ) / (ε ^ 3 * S)
    have hε : 0 < ε := hs.1
    have hS : 0 < S := hs.2.2.1
    have hg1 : 1 ≤ (g : ℝ) := by exact_mod_cast hg
    have hg₀ := zero_lt_one.trans_le hg1
    have hLg₀ : 0 < L := zero_lt_one.trans_le hLg
    have hεsqrt : ε ≤ Real.sqrt ε := by
      apply (Real.le_sqrt (show 0 ≤ ε from hε.le) hε.le).mpr
      simpa [pow_two] using mul_le_of_le_one_right hε.le hs.2.1
    have hεsix : ε ^ 6 ≤ ε * Real.sqrt ε :=
      (pow_le_pow_of_le_one hε.le hs.2.1 (by norm_num : 2 ≤ 6)).trans
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hεsqrt hε.le)
    have hεN₃ : ε * (n g : ℝ) ≤ 3 * (g : ℝ) :=
      (div_le_iff₀ hg₀).mp hεNg.le
    have hratio : ε ^ 3 * S / (g : ℝ) ≤ Real.sqrt (3 * C) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      rw [div_pow]
      apply (div_le_iff₀ (sq_pos_of_pos hg₀)).mpr
      calc
        _ = ε ^ 6 * S ^ 2 := by ring
        _ ≤ (ε * Real.sqrt ε) * S ^ 2 := mul_le_mul_of_nonneg_right hεsix (by positivity)
        _ = ε * (Real.sqrt ε * S ^ 2) := by ring
        _ ≤ ε * (C * (n g : ℝ)) := mul_le_mul_of_nonneg_left hs.2.2.2.2 hε.le
        _ = C * (ε * (n g : ℝ)) := by ring
        _ ≤ C * (3 * (g : ℝ)) := mul_le_mul_of_nonneg_left hεN₃ hC.le
        _ ≤ (3 * C) * (g : ℝ) ^ 2 := by
          have hgself : (g : ℝ) ≤ (g : ℝ) ^ 2 :=
            le_self_pow₀ hg1 (by norm_num : 2 ≠ 0)
          calc
            _ = (3 * C) * (g : ℝ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hgself (by positivity)
    change L ^ 4 / (g : ℝ) ≤ Real.sqrt (3 * C) * x
    calc
      _ ≤ L ^ (17 / 2 : ℝ) / (g : ℝ) :=
        div_le_div_of_nonneg_right (q14_log_fourth_le L hLg) hg₀.le
      _ = (ε ^ 3 * S / (g : ℝ)) * x := by
        dsimp only [x]; field_simp [hε.ne', hS.ne', hg₀.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)

/-- The logarithmic window fits inside the physical pruning scale,
and the dense sequence is subcubic as required in Lemma 18.2. -/
theorem q14_score_scale_and_subcubic_of_sharp_error_scale (P : PsiTheory)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hwin : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ (17 / 2 : ℝ) /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0)) :
    Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) /
      (denseEpsilon g (n g) * denseS P g (n g))) atTop (𝓝 0) ∧
    Tendsto (fun g : ℕ => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  have hL := (pruning_log_tendsto_atTop n hn).eventually_ge_atTop (1 : ℝ)
  have hscale₁ : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) /
      (denseEpsilon g (n g) * denseS P g (n g))) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hwin
    · filter_upwards [hscale, hL] with g hs hLg
      exact div_nonneg (zero_le_one.trans hLg) (mul_nonneg hs.1.le hs.2.2.1.le)
    · filter_upwards [hscale, hL] with g hs hLg
      let L := Real.log ((n g : ℝ) + 2)
      let ε := denseEpsilon g (n g)
      let S := denseS P g (n g)
      have hε : 0 < ε := hs.1
      have hS : 0 < S := hs.2.2.1
      change L / (ε * S) ≤ L ^ (17 / 2 : ℝ) / (ε ^ 3 * S)
      calc
        _ ≤ L / (ε ^ 3 * S) := by
          apply div_le_div_of_nonneg_left (zero_le_one.trans hLg) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (by simpa using pow_le_pow_of_le_one hε.le hs.2.1 (by norm_num : 1 ≤ 3)) hS.le
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (show 1 ≤ L from hLg)
              (show (1 : ℝ) ≤ 17 / 2 by norm_num)
  have hinv : Tendsto (fun g : ℕ => (denseEpsilon g (n g) * denseS P g (n g))⁻¹)
      atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hscale₁
    · filter_upwards [hscale] with g hs
      exact inv_nonneg.mpr (mul_nonneg hs.1.le hs.2.2.1.le)
    · filter_upwards [hscale, hL] with g hs hLg
      rw [← one_div]
      exact div_le_div_of_nonneg_right hLg (mul_nonneg hs.1.le hs.2.2.1.le)
  refine ⟨hscale₁, ?_⟩
  have hproduct := (normalized_epsilonS_fourth P n hn).mul (hinv.pow 4)
  simp only [zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero] at hproduct
  apply hproduct.congr'
  filter_upwards [hscale, eventually_ge_atTop (1 : ℕ)] with g hs hg
  let ε := denseEpsilon g (n g)
  let S := denseS P g (n g)
  have hε : 0 < ε := hs.1
  have hS : 0 < S := hs.2.2.1
  have hg₀ : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  change (ε * S) ^ 4 * ((n g : ℝ) / (g : ℝ) ^ 3) * ((ε * S)⁻¹) ^ 4 =
    (n g : ℝ) / (g : ℝ) ^ 3
  field_simp [hε.ne', hS.ne', hg₀.ne']

/-- The stated persistence hypothesis (18.6) supplies the subcubic
condition in Lemma 18.2 for the actual cusp count sequence. -/
theorem persistence_subcubic (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hw : PersistenceWindow P n) :
    Tendsto (fun g : ℕ => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0) :=
  (q14_score_scale_and_subcubic_of_sharp_error_scale P n hn
    (q14_sharp_error_scale_tendsto_zero_of_persistence P n hn hw)).2

end WP.V5.Stage1.PruningRetainedStarComparison

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.DenseGeometry
open WP.V5.Stage1.PruningRetainedGoodEvent WP.V5.Stage1.PruningRetainedStarComparison
open WP.V5.Stage1.NestedPlanarOrbits

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H)

/-- The expectation of the amplified Gram observable on the original WP
space has the precise (17/2) logarithmic bound of (Q.14). -/
theorem complete_pruning_attachment_amplified_mean_le
    (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain) (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (n : ℕ → ℕ) (hn : DenseGrowth n) (a : ℝ)
    (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ g in atTop,
      let L := Real.log ((n g : ℝ) + 2)
      let ε := denseEpsilon g (n g)
      let S := denseS P g (n g)
      let b := (Real.sqrt L)⁻¹
      let δ := L⁻¹
      let γ := a * (ε ^ 2 / L ^ 4)
      let A := 400 * (1 + δ / (b * γ))
      (∫⁻ X, ENNReal.ofReal A * completePruningAttachmentGram T δ b (L ^ 2 / S) X
        ∂wpProbability G g (n g)) ≤ ENNReal.ofReal (K * (L ^ (17 / 2 : ℝ) / (ε ^ 3 * S))) := by
  obtain ⟨K, hK, hmean⟩ := complete_pruning_attachment_gram_mean_le T A AC Cuts C MI n hn
  obtain ⟨B, hB, hbound⟩ := q14_attachment_amplified_scale_le P n hn a ha
  obtain ⟨_, _, _, _, hscale⟩ := dense_retained_pair_scale_bounds P n hn
  have hL := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (2 : ℝ)
    (tendsto_natCast_atTop_atTop.comp (WP.V5.DenseShifts.dense_cusps_tendsto n hn)))
  refine ⟨K * B, mul_pos hK hB, ?_⟩
  filter_upwards [hmean, hbound, hscale, hL.eventually_ge_atTop (1 : ℝ),
    eventually_pruning_trim_bounds n hn] with g hm hBnd hs hLg htrim
  dsimp only at hm hBnd htrim ⊢
  let L := Real.log ((n g : ℝ) + 2)
  let ε := denseEpsilon g (n g)
  let S := denseS P g (n g)
  let b := (Real.sqrt L)⁻¹
  let δ := L⁻¹
  let γ := a * (ε ^ 2 / L ^ 4)
  let A := 400 * (1 + δ / (b * γ))
  have hLg₀ : 0 < L := zero_lt_one.trans_le hLg
  have hε : 0 < ε := hs.1
  have hA : 0 ≤ A := by dsimp [A, b, δ, γ]; positivity
  have hδ : 0 ≤ δ := inv_nonneg.mpr hLg₀.le
  have hδ₁ : δ ≤ 1 := inv_le_one_of_one_le₀ hLg
  have hm' := hm (L ^ 2) δ b (sq_nonneg L) hδ hδ₁
    htrim.1 htrim.2.1 htrim.2.2.1 htrim.2.2.2.1 htrim.2.2.2.2
  let Q := completePruningAttachmentGram T (g := g) (n := n g) δ b (L ^ 2 / S)
  change (∫⁻ X, ENNReal.ofReal A * Q X ∂wpProbability G g (n g)) ≤ _
  rw [lintegral_const_mul _ (measurable_completePruningAttachmentGram T MI _ _ _)]
  calc
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (K * (δ * (L ^ 2) ^ 3 * Real.sqrt (denseEta g (n g)))) :=
      mul_le_mul' le_rfl hm'
    _ = ENNReal.ofReal (K * (A * (δ * (L ^ 2) ^ 3 * Real.sqrt (denseEta g (n g))))) := by
      rw [← ENNReal.ofReal_mul hA]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hBnd hK.le).trans_eq
      (by rw [mul_assoc]))

/-- The amplified Gram-window error vanishes in original WP probability
under the (17/2) logarithmic condition, by the exact quantitative mean. -/
theorem pruning_amplified_window_tendsto_zero_of_sharp_error_scale
    (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain) (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hwin : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ (17 / 2 : ℝ) /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0))
    (a θ : ℝ) (ha : 0 < a) (hθ : 0 < θ) :
    Tendsto (fun g =>
      let L := Real.log ((n g : ℝ) + 2)
      let b := (Real.sqrt L)⁻¹
      let γ := a * (denseEpsilon g (n g) ^ 2 / L ^ 4)
      let A := 400 * (1 + L⁻¹ / (b * γ))
      wpProbability G g (n g) {X | ENNReal.ofReal θ ≤ ENNReal.ofReal A *
        completePruningAttachmentGram T L⁻¹ b (L ^ 2 / denseS P g (n g)) X})
      atTop (𝓝 0) := by
  obtain ⟨K, _, hmean⟩ := complete_pruning_attachment_amplified_mean_le T A AC Cuts C MI n hn a ha
  have hu := (hwin.const_mul (K / θ))
  rw [mul_zero] at hu
  have hu' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hu
  rw [ENNReal.ofReal_zero] at hu'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu'
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hmean] with g hm
  let L := Real.log ((n g : ℝ) + 2)
  let b := (Real.sqrt L)⁻¹
  let γ := a * (denseEpsilon g (n g) ^ 2 / L ^ 4)
  let A := 400 * (1 + L⁻¹ / (b * γ))
  let Q := completePruningAttachmentGram T (g := g) (n := n g) L⁻¹ b (L ^ 2 / denseS P g (n g))
  have hMQ : Measurable fun X => ENNReal.ofReal A * Q X :=
    measurable_const.mul (measurable_completePruningAttachmentGram T MI _ _ _)
  have hMarkov := meas_ge_le_lintegral_div (μ := wpProbability G g (n g)) hMQ.aemeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hθ) ENNReal.ofReal_ne_top
  refine hMarkov.trans ((ENNReal.div_le_div_right hm _).trans_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos hθ]
  congr 1
  dsimp [L, Function.comp_def]
  ring

end WP.V5.Stage1.PruningAttachment
