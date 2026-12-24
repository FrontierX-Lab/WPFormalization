import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSaddleJumpIntegrable

/-! Square integrability of the true saddle density after removing the original half phase. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory Set PainleveKapaevActual
open PainleveSpectralActual PainleveInfinityActual
open scoped Topology Matrix.Norms.Elementwise

/-- The exact actual saddle jump written in the original phase-factored coordinates. -/
def actualDividedSaddleFactoredEntry (a : ℝ) (x : ℂ) (i j : Fin 2) (q : ℝ) : ℂ :=
  actualDividedSaddleAdditiveJump a x i j q / kapaevSaddleHalfPhase a q

theorem actualDividedSaddleFactoredEntry_restore (a : ℝ) (x : ℂ) (i j : Fin 2) (q : ℝ) :
    kapaevSaddleHalfPhase a q * actualDividedSaddleFactoredEntry a x i j q =
      actualDividedSaddleAdditiveJump a x i j q := by
  unfold actualDividedSaddleFactoredEntry kapaevSaddleHalfPhase
  field_simp [Complex.exp_ne_zero]

private theorem continuous_saddle_normalized_side {a : ℝ} (ha : 0 < a) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (k : ℤ) (i j : Fin 2) :
    Continuous (fun q : ℝ => (actualDividedSaddleBranch a x 0 (saddleContour a q) i j -
      actualDividedSaddleBranch a x k (saddleContour a q) i j) /
        kapaevSaddleHalfPhase a q) := by
  have hC (m : ℤ) : Continuous (fun q : ℝ => actualDividedSaddleBranch a x m (saddleContour a q) i j) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
      (actualDividedSaddleBranch_analyticAt hx m (saddleContour_shift_slit ha q)) i) j).continuousAt.comp
        (saddleContour_continuous a).continuousAt
  have hP : Continuous (kapaevSaddleHalfPhase a) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact ((kapaevG_hasDerivAt_saddle a (saddleContour_shift_slit ha q)).continuousAt.cexp).comp
      (saddleContour_continuous a).continuousAt
  exact ((hC 0).sub (hC k)).div hP fun q => Complex.exp_ne_zero _

private theorem saddle_factored_sq_locallyIntegrable {a : ℝ} (ha : 0 < a)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (i j : Fin 2) :
    LocallyIntegrable (fun q : ℝ => ‖actualDividedSaddleFactoredEntry a x i j q‖ ^ 2) := by
  let f (k : ℤ) (q : ℝ) := (actualDividedSaddleBranch a x 0 (saddleContour a q) i j -
      actualDividedSaddleBranch a x k (saddleContour a q) i j) / kapaevSaddleHalfPhase a q
  have hF (k : ℤ) : Continuous (f k) := continuous_saddle_normalized_side ha hx k i j
  let g := actualDividedSaddleFactoredEntry a x i j
  have hPiece : g = (Iio 0).piecewise (f (-1)) (f 2) := by
    funext q
    by_cases hq : q < 0 <;> simp [g, f, actualDividedSaddleFactoredEntry,
      actualDividedSaddleAdditiveJump, piecewise, hq]
  have hm : Measurable g := hPiece ▸ ((hF (-1)).measurable.piecewise measurableSet_Iio (hF 2).measurable)
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF (-1)).continuousOn
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (hF 2).continuousOn
  have hf : IntegrableOn (fun _ : ℝ => (max 0 (max C D)) ^ 2) K := by
    exact integrableOn_const hK.measure_lt_top.ne
  refine hf.mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with q hq
  have hB : ‖g q‖ ≤ max 0 (max C D) := by
    rw [hPiece]
    by_cases hq' : q < 0
    · rw [piecewise_eq_of_mem _ _ _ (show q ∈ Iio (0 : ℝ) from hq')]
      exact (hC q hq).trans ((le_max_left C D).trans (le_max_right 0 _))
    · rw [piecewise_eq_of_notMem _ _ _ (show q ∉ Iio (0 : ℝ) from hq')]
      exact (hD q hq).trans ((le_max_right C D).trans (le_max_right 0 _))
  change ‖‖g q‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hB 2

private theorem saddle_norm_tendsto_cocompact {a : ℝ} (ha : 0 < a) :
    Tendsto (fun q : ℝ => ‖saddleContour a q‖) (cocompact ℝ) atTop := by
  have hLower : Tendsto (fun q : ℝ => 6 * a * |q|) (cocompact ℝ) atTop := by
    have h := (tendsto_norm_cocompact_atTop (E := ℝ)).const_mul_atTop (show 0 < 6 * a by positivity)
    simpa only [Real.norm_eq_abs] using h
  exact tendsto_atTop_mono (saddleContour_norm_lower ha) hLower

private theorem eventual_square_exp_absorption :
    ∀ᶠ R : ℝ in atTop, R ^ 2 * Real.exp (-(R ^ 2) / 8) ≤ 1 := by
  have ht : Tendsto (fun R : ℝ => R ^ 2 / 8) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).atTop_div_const (by norm_num)
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul 8
  rw [mul_zero] at h
  have h' : Tendsto (fun R : ℝ => R ^ 2 * Real.exp (-(R ^ 2) / 8)) atTop (𝓝 0) := by
    apply h.congr
    intro R
    change 8 * ((R ^ 2 / 8) ^ 1 * Real.exp (-(R ^ 2 / 8))) = _
    rw [pow_one, neg_div]
    ring
  exact (h'.eventually_lt_const zero_lt_one).mono fun _ h => h.le

private theorem saddle_factored_exponential_majorant {a : ℝ} (ha : 0 < a)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    (i j : Fin 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℝ in cocompact ℝ,
      ‖actualDividedSaddleFactoredEntry a x i j q‖ ≤ C * Real.exp (-(6 * a) ^ 2 / 8 * q ^ 2) := by
  obtain ⟨D, hD, hColumn⟩ := physical_saddle_recessive_column_exponential_bound ha hx hZero
  let B := 2 * ‖infinityUnit‖ * (1 + 2 * a)
  let U := upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3)
  let S := ‖actualPhysicalSaddleMultiplier x‖ + ‖(I : ℂ)‖
  let K := S * (4 * ‖U‖ * D * B)
  have hK : 0 ≤ K := by dsimp [K, S, B]; positivity
  refine ⟨K, hK, ?_⟩
  have hN := saddle_norm_tendsto_cocompact ha
  filter_upwards [hColumn, hN.eventually_ge_atTop 1, hN.eventually eventual_square_exp_absorption]
    with q hQ hR hAbsorb
  let z := saddleContour a q
  let ξ := z + 2 * (a : ℂ)
  let R := ‖z‖
  let s := if q < 0 then actualPhysicalSaddleMultiplier x - I else actualPhysicalSaddleMultiplier x
  let P := actualCyclicUpperFrame 0 x z * saddleUpperEntry
  have hS : ‖s‖ ≤ S := by
    dsimp only [s, S]
    split_ifs
    · exact norm_sub_le _ _
    · exact le_add_of_nonneg_right (norm_nonneg _)
  have hShift : R ≤ ‖ξ‖ := by
    have hre := saddleContour_re_lower ha q
    change a ≤ z.re at hre
    rw [← sq_le_sq₀ (norm_nonneg z) (norm_nonneg ξ), Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, ξ, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
    nlinarith only [mul_nonneg ha.le (ha.le.trans hre), sq_nonneg a]
  have hInv : ‖branchGaugeInv ξ‖ ≤ B * R := by
    have h := norm_add_le z (2 * (a : ℂ))
    rw [norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos ha] at h
    have hξ : ‖ξ‖ ≤ (1 + 2 * a) * R := by
      change 1 ≤ R at hR
      nlinarith only [h, mul_nonneg ha.le (sub_nonneg.mpr hR)]
    exact (norm_branchGaugeInv_le_linear_radius (hR.trans hShift)).trans
      ((mul_le_mul_of_nonneg_left hξ (by positivity)).trans_eq (by dsimp [B]; ring))
  have hFact : actualDividedSaddleFactoredEntry a x i j q =
      (s • (U * P * branchGaugeInv ξ)) i j := by
    have h := actual_divided_saddle_additive_jump_recessive ha hx hZero q i j
    change _ = ((s * Complex.exp (kapaevG a z)) • (U * P * branchGaugeInv ξ)) i j at h
    rw [actualDividedSaddleFactoredEntry, h, kapaevSaddleHalfPhase]
    simp only [Matrix.smul_apply, smul_eq_mul, z]
    field_simp [Complex.exp_ne_zero]
  have ht : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr hR
  have hcubic : R ^ 2 ≤ (Real.sqrt R) ^ 5 := by
    calc
      _ = (Real.sqrt R) ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul,
        Real.sq_sqrt (norm_nonneg z)]
      _ ≤ (Real.sqrt R) ^ 4 * Real.sqrt R := le_mul_of_one_le_right (by positivity) ht
      _ = _ := by ring
  have hE : Real.exp (-(Real.sqrt R) ^ 5 / 4) ≤
      Real.exp (-(R ^ 2) / 8) * Real.exp (-(R ^ 2) / 8) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hcubic])
  have hStep : R ^ 2 * Real.exp (-(Real.sqrt R) ^ 5 / 4) ≤ Real.exp (-(R ^ 2) / 8) := by
    refine (mul_le_mul_of_nonneg_left hE (sq_nonneg R)).trans ?_
    rw [← mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hAbsorb (Real.exp_pos _).le
  have hEnd : Real.exp (-(R ^ 2) / 8) ≤ Real.exp (-(6 * a) ^ 2 / 8 * q ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hb := pow_le_pow_left₀ (mul_nonneg (by positivity : 0 ≤ 6 * a) (abs_nonneg q))
      (saddleContour_norm_lower ha q) 2
    rw [mul_pow, sq_abs] at hb
    change (6 * a) ^ 2 * q ^ 2 ≤ R ^ 2 at hb
    nlinarith only [hb]
  calc
    _ ≤ ‖s • (U * P * branchGaugeInv ξ)‖ := by
      rw [hFact]
      exact (norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)
    _ ≤ K * (R ^ 2 * Real.exp (-(Real.sqrt R) ^ 5 / 4)) := by
      rw [norm_smul]
      have hUP := mat2_norm_mul_le U P
      have hB := mat2_norm_mul_le (U * P) (branchGaugeInv ξ)
      change ‖P‖ ≤ D * R * Real.exp (-(Real.sqrt R) ^ 5 / 4) at hQ
      have hUP' : ‖U * P‖ ≤ 2 * ‖U‖ * (D * R * Real.exp (-(Real.sqrt R) ^ 5 / 4)) :=
        hUP.trans (mul_le_mul_of_nonneg_left hQ (by positivity))
      have hB' : ‖U * P * branchGaugeInv ξ‖ ≤
          2 * (2 * ‖U‖ * (D * R * Real.exp (-(Real.sqrt R) ^ 5 / 4))) * (B * R) :=
        hB.trans (by gcongr)
      calc
        _ ≤ S * (2 * (2 * ‖U‖ * (D * R * Real.exp (-(Real.sqrt R) ^ 5 / 4))) * (B * R)) := by
          gcongr
        _ = _ := by dsimp [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hStep.trans hEnd) hK

/-- The genuine divided Lax saddle jump belongs to the original
phase-factored square-integrable source space. -/
theorem memLp_actualDividedSaddleFactoredEntry {a : ℝ} (ha : 0 < a)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    (i j : Fin 2) : MemLp (actualDividedSaddleFactoredEntry a x i j) 2 (volume : Measure ℝ) := by
  have hLoc := saddle_factored_sq_locallyIntegrable ha hx i j
  have hF (k : ℤ) := continuous_saddle_normalized_side ha hx k i j
  have hm : Measurable (actualDividedSaddleFactoredEntry a x i j) := by
    have he : actualDividedSaddleFactoredEntry a x i j = (Iio 0).piecewise
      (fun q => (actualDividedSaddleBranch a x 0 (saddleContour a q) i j -
        actualDividedSaddleBranch a x (-1) (saddleContour a q) i j) / kapaevSaddleHalfPhase a q)
      (fun q => (actualDividedSaddleBranch a x 0 (saddleContour a q) i j -
        actualDividedSaddleBranch a x 2 (saddleContour a q) i j) / kapaevSaddleHalfPhase a q) := by
      funext q
      by_cases hq : q < 0 <;> simp [actualDividedSaddleFactoredEntry,
        actualDividedSaddleAdditiveJump, piecewise, hq]
    rw [he]
    exact (hF (-1)).measurable.piecewise measurableSet_Iio (hF 2).measurable
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  obtain ⟨C, hC, hTail⟩ := saddle_factored_exponential_majorant ha hx hZero i j
  let c := (6 * a) ^ 2 / 4
  have hc : 0 < c := by dsimp [c]; positivity
  let f (q : ℝ) := Real.exp (-c * q ^ 2)
  have hG : Integrable f := integrable_exp_neg_mul_sq hc
  apply hLoc.integrable_of_isBigO_cocompact (Asymptotics.isBigO_iff.mpr ?_) (hG.integrableAtFilter _)
  refine ⟨C ^ 2, hTail.mono fun q hq => ?_⟩
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (pow_le_pow_left₀ (norm_nonneg _) hq 2).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2
  dsimp only [c, f]
  push_cast
  ring

end WP.Analysis.PainleveKapaevSaddleActual
