import Papers.WP.Proof.RandomGeometry.V5Dense.ActualDenseScaleCompletion

/-! The original power and logarithmic form of the persistence window. -/
noncomputable section
open Filter Asymptotics
open scoped Topology
namespace WP.V5.DenseGeometry

private def persistenceWindowCoefficient : ℝ :=
  (5 / 2 : ℝ) ^ 3 * (Real.rpow (y₀ / 5) (1 / 4 : ℝ) / (2 * Real.pi))

private theorem persistenceLeadingS_pos :
    0 < Real.rpow (y₀ / 5) (1 / 4 : ℝ) / (2 * Real.pi) :=
  div_pos (Real.rpow_pos_of_pos (div_pos WP.y₀_pos (by norm_num)) _)
    (mul_pos (by norm_num) Real.pi_pos)

private theorem persistenceWindowCoefficient_pos : 0 < persistenceWindowCoefficient :=
  mul_pos (pow_pos (by norm_num) _) persistenceLeadingS_pos

/-- The exact scale condition (18.6) and its power-law expression are equivalent
along every original dense sequence. -/
theorem persistence_window_iff_power_log (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n) :
    PersistenceWindow P n ↔
      Tendsto (fun g : ℕ => Real.rpow (n g : ℝ) (9 / 4 : ℝ) *
        Real.log ((n g : ℝ) + 2) ^ 10 / Real.rpow (g : ℝ) (11 / 4 : ℝ)) atTop (𝓝 0) := by
  let fact (g : ℕ) := Real.log ((n g : ℝ) + 2) ^ 10
  let q (g : ℕ) := (n g : ℝ) ^ (9 / 4 : ℝ) * fact g / (g : ℝ) ^ (11 / 4 : ℝ)
  have hε := (DensePositiveMoments.dense_scales_proved P n hn).1
  have hS := (DensePositiveMoments.dense_scales_proved P n hn).2.2.1
  have hden := (hε.pow 3).mul hS
  have hratio := (IsEquivalent.refl (u := fact) (l := atTop)).div hden
  have hcp := persistenceWindowCoefficient_pos
  have hmain : (fun g : ℕ => fact g / (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) ~[atTop]
      (fun g => persistenceWindowCoefficient⁻¹ * q g) := by
    apply hratio.congr_right
    filter_upwards [eventually_ge_atTop (1 : ℕ), (DenseShifts.dense_cusps_tendsto n hn).eventually_ge_atTop 1]
      with g hg hn₁
    have hG : 0 < (g : ℝ) := by exact_mod_cast hg
    have hN : 0 < (n g : ℝ) := by exact_mod_cast hn₁
    let G := (g : ℝ)
    let N := (n g : ℝ)
    change 0 < G at hG
    change 0 < N at hN
    have hgpow : G ^ (11 / 4 : ℝ) = G ^ 3 * G ^ (-1 / 4 : ℝ) := by
      calc
        _ = G ^ ((3 : ℝ) + (-1 / 4)) := by norm_num
        _ = _ := by rw [Real.rpow_add hG, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hnpow : N ^ 3 = N ^ (3 / 4 : ℝ) * N ^ (9 / 4 : ℝ) := by
      calc
        _ = N ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast N 3).symm
        _ = N ^ ((3 / 4 : ℝ) + 9 / 4) := by norm_num
        _ = _ := Real.rpow_add hN _ _
    have hx := persistenceLeadingS_pos
    change fact g / ((5 * G / (2 * N)) ^ 3 *
      (Real.rpow (y₀ / 5) (1 / 4 : ℝ) / (2 * Real.pi) * N ^ (3 / 4 : ℝ) * G ^ (-1 / 4 : ℝ))) =
      persistenceWindowCoefficient⁻¹ *
        (N ^ (9 / 4 : ℝ) * fact g / G ^ (11 / 4 : ℝ))
    rw [hgpow]
    have hN34 : N ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
    have hGneg : G ^ (-1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hG _).ne'
    have hN3 : N ^ 3 ≠ 0 := pow_ne_zero _ hN.ne'
    unfold persistenceWindowCoefficient
    field_simp [hN.ne', hG.ne', hN34, hGneg, hx.ne', Real.pi_ne_zero]
    rw [hnpow]
    ring
  change Tendsto _ atTop (𝓝 0) ↔ Tendsto q atTop (𝓝 0)
  rw [hmain.tendsto_nhds_iff]
  constructor
  · intro h
    have h' := h.const_mul persistenceWindowCoefficient
    simpa only [← mul_assoc, mul_inv_cancel₀ hcp.ne', one_mul, mul_zero] using h'
  · intro h
    simpa only [mul_zero] using h.const_mul persistenceWindowCoefficient⁻¹

/-- The original persistence window holds throughout the stated range of
power-law cusp growth. The upper bound suffices once the sequence is dense. -/
theorem persistence_window_of_dense_power_upper (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (α C : ℝ) (hα : 0 < α) (hα' : α < 11 / 9)
    (hC : 0 < C) (hupper : ∀ᶠ g : ℕ in atTop, (n g : ℝ) ≤ C * (g : ℝ) ^ α) :
    PersistenceWindow P n := by
  apply (persistence_window_iff_power_log P n hn).mpr
  let δ : ℝ := (11 / 4 - α * (9 / 4)) / (20 * α)
  let κ : ℝ := α * (9 / 4) + α * (δ * 10) - 11 / 4
  let D : ℝ := C ^ (9 / 4 : ℝ) * (C + 2) ^ (δ * 10) / δ ^ 10
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hκ : κ < 0 := by
    have hEq : 20 * α * δ = 11 / 4 - α * (9 / 4) := by
      unfold δ
      field_simp [hα.ne']
    dsimp [κ]
    nlinarith
  have hlimit : Tendsto (fun g : ℕ => D * (g : ℝ) ^ κ) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (neg_pos.mpr hκ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [neg_neg, Function.comp_def, mul_zero] using hpow.const_mul D
  have hnonneg (g : ℕ) : 0 ≤ (n g : ℝ) ^ (9 / 4 : ℝ) *
      Real.log ((n g : ℝ) + 2) ^ 10 / (g : ℝ) ^ (11 / 4 : ℝ) := by
    have hlog : 0 ≤ Real.log ((n g : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n g)])
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hlog _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  apply squeeze_zero' (Eventually.of_forall hnonneg) ?_ hlimit
  filter_upwards [hupper, eventually_ge_atTop (1 : ℕ)] with g hg hG₁
  let N := (n g : ℝ)
  let G := (g : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hGone : 1 ≤ G := by
    change (1 : ℝ) ≤ (g : ℝ)
    exact_mod_cast hG₁
  have hG : 0 < G := zero_lt_one.trans_le hGone
  have hGα : 1 ≤ G ^ α := Real.one_le_rpow hGone hα.le
  have hCN : N + 2 ≤ (C + 2) * G ^ α := by
    calc
      _ ≤ C * G ^ α + 2 * G ^ α := add_le_add hg (by linarith)
      _ = _ := by ring
  have hlog : 0 ≤ Real.log (N + 2) := Real.log_nonneg (by linarith)
  have hpowN : N ^ (9 / 4 : ℝ) ≤ (C * G ^ α) ^ (9 / 4 : ℝ) :=
    Real.rpow_le_rpow hN hg (by norm_num)
  have hpowLog : Real.log (N + 2) ^ 10 ≤ (((C + 2) * G ^ α) ^ (δ * 10)) / δ ^ 10 := by
    have h1 := (Real.log_le_rpow_div (by linarith : 0 ≤ N + 2) hδ).trans
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith : 0 ≤ N + 2) hCN hδ.le) hδ.le)
    have hr := pow_le_pow_left₀ hlog h1 10
    rw [div_pow, ← Real.rpow_mul_natCast (by positivity :
      0 ≤ (C + 2) * G ^ α) δ 10] at hr
    exact hr
  change N ^ (9 / 4 : ℝ) * Real.log (N + 2) ^ 10 / G ^ (11 / 4 : ℝ) ≤ D * G ^ κ
  calc
    _ ≤ ((C * G ^ α) ^ (9 / 4 : ℝ) * (((C + 2) * G ^ α) ^ (δ * 10) / δ ^ 10)) /
        G ^ (11 / 4 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul hpowN hpowLog (pow_nonneg hlog _)
        (Real.rpow_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hG.le _)) _))
        (Real.rpow_nonneg hG.le _)
    _ = _ := by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg hG.le _),
        Real.mul_rpow (by linarith : 0 ≤ C + 2) (Real.rpow_nonneg hG.le _),
        ← Real.rpow_mul hG.le, ← Real.rpow_mul hG.le]
      calc
        _ = D * ((G ^ (α * (9 / 4 : ℝ)) * G ^ (α * (δ * 10))) / G ^ (11 / 4 : ℝ)) := by
          dsimp only [D]
          ring
        _ = _ := by rw [← Real.rpow_add hG, ← Real.rpow_sub hG]

/-- Two-sided comparability with g^α for 1 < α < 11/9 supplies both
the density and the original persistence condition. -/
theorem dense_and_persistence_of_power_comparable (P : PsiTheory) (n : ℕ → ℕ)
    (α c C : ℝ) (hα : 1 < α) (hα' : α < 11 / 9) (hc : 0 < c) (hC : 0 < C)
    (hcompare : ∀ᶠ g : ℕ in atTop,
      c * (g : ℝ) ^ α ≤ (n g : ℝ) ∧ (n g : ℝ) ≤ C * (g : ℝ) ^ α) :
    DenseGrowth n ∧ PersistenceWindow P n := by
  have hlo : Tendsto (fun g : ℕ => c * (g : ℝ) ^ (α - 1)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hα)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc
  have hn : DenseGrowth n := by
    apply tendsto_atTop_mono' _ _ hlo
    filter_upwards [hcompare, eventually_ge_atTop (1 : ℕ)] with g hg hg₁
    have hg0 : 0 < (g : ℝ) := by exact_mod_cast hg₁
    change c * (g : ℝ) ^ (α - 1) ≤ (n g : ℝ) / (g : ℝ)
    rw [Real.rpow_sub hg0, Real.rpow_one, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hg.1 hg0.le
  exact ⟨hn, persistence_window_of_dense_power_upper P n hn α C
    (zero_lt_one.trans hα) hα' hC (hcompare.mono fun _ h => h.2)⟩

end WP.V5.DenseGeometry
