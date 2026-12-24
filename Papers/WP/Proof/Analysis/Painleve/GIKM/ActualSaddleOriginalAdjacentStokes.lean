import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleCentralJoin
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicStokesWronskian
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualReflectedStokesPair

/-! The two original recessive columns have a vanishing Wronskian at the physical saddle. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveInfinityActual PainleveKapaevActual
open PainleveSpectralConeActual PainleveVerticalActual PainleveLowerActual
open scoped Topology Matrix.Norms.Elementwise

/-- The actual first columns, in the shifted gauge with their exact phase removed, stay bounded
up to the physical double saddle. -/
theorem exists_eventually_originalSaddleCentral_endpoint_bound {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ a : ℝ in atTop,
      ∀ i, ‖originalSaddleCentralMatrix a σ 1 i 0‖ ≤ M := by
  obtain ⟨Q, θ, R, hQ, hR, hθ, hθ', hc, hSqrt, hJoin⟩ := exists_original_saddle_radial_join
  obtain ⟨K, hK, hB⟩ := exists_eventually_originalSaddleCentral_residual_bound hσ
  let E := Real.exp (4 * K) * (64 ^ 2 + 64 ^ 2)
  refine ⟨Real.sqrt E, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hB, eventually_gt_atTop (0 : ℝ),
    eventually_originalSaddleCentral_initial_bound hQ.le hR hθ hθ' hc hSqrt hJoin hσ]
    with a hBounds ha hInitial i
  let N := originalSaddleCentralMatrix a σ
  let u (t : ℝ) := N t 0 0
  let v (t : ℝ) := N t 1 0
  let γ := originalSaddleCentralPhaseDerivative a σ
  let W := originalSaddleCentralResidual a σ
  have hU (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt u (W t 0 0 * u t + W t 0 1 * v t) t := by
    have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp
      (originalSaddleCentral_matrix_hasDerivAt (σ := σ) (t := t) ha) 0) 0
    simpa [u, v, N, W, γ, sigma3, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply] using h
  have hV (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt v (-2 * γ t * v t + W t 1 0 * u t + W t 1 1 * v t) t := by
    have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp
      (originalSaddleCentral_matrix_hasDerivAt (σ := σ) (t := t) ha) 1) 0
    apply h.congr_deriv
    simp [u, v, N, W, γ, sigma3, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply]
    ring
  have hEnergy := saddle_finite_damped_column_energy zero_le_one hK hU hV
    (fun _ ht => originalSaddleCentral_phase_derivative_nonneg ha hσ ht.2)
    (fun t ht => ⟨hBounds t ht 0 0, hBounds t ht 0 1, hBounds t ht 1 0, hBounds t ht 1 1⟩)
  have hE : ‖u 1‖ ^ 2 + ‖v 1‖ ^ 2 ≤ E := by
    refine hEnergy.trans ?_
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hInitial 0) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hInitial 1) 2)) (Real.exp_nonneg _)
  apply (Real.le_sqrt (norm_nonneg _) (by unfold E; positivity)).2
  fin_cases i
  · exact le_trans (le_add_of_nonneg_right (sq_nonneg (‖v 1‖))) hE
  · exact le_trans (le_add_of_nonneg_left (sq_nonneg (‖u 1‖))) hE

/-- The Wronskian comparison is made in the original shifted gauge of determinant one. -/
def originalSaddleWronskianGauge (a : ℝ) : Mat2 :=
  sigma3 * branchGaugeInv ((a : ℂ) + 2 * (a : ℂ))

theorem originalSaddleWronskianGauge_det {a : ℝ} (ha : 0 < a) :
    (originalSaddleWronskianGauge a).det = 1 := by
  let w := (a : ℂ) + 2 * (a : ℂ)
  have hw : w ≠ 0 := by
    change (a : ℂ) + 2 * (a : ℂ) ≠ 0
    rw [show (a : ℂ) + 2 * (a : ℂ) = ((3 * a : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have h := congrArg Matrix.det (branchGauge_inverse hw).1
  rw [Matrix.det_mul, branchGauge_det hw, Matrix.det_one] at h
  have hi : (branchGaugeInv w).det = -1 := by linear_combination -h
  change (sigma3 * branchGaugeInv w).det = 1
  rw [Matrix.det_mul, hi]
  norm_num [sigma3, Matrix.det_fin_two]

theorem tendsto_originalSaddleWronskian_first_column {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (i : Fin 2) :
    Tendsto (fun a : ℝ =>
      let x := -6 * (a : ℂ) ^ 2
      let F := if σ = 1 then actualEntireMatrix 0 x else actualLowerEntireMatrix 0 x
      (originalSaddleWronskianGauge a * F a) i 0) atTop (𝓝 0) := by
  obtain ⟨M, hM, hBound⟩ := exists_eventually_originalSaddleCentral_endpoint_bound hσ
  have hScale : Tendsto saddleScale atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_pow_atTop (by decide : 2 ≠ 0))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
    unfold saddleScale
    have h : 1 ≤ Real.sqrt (3 * a) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith)
    exact le_mul_of_one_le_right (by positivity) h
  have hExp : Tendsto (fun a : ℝ => Real.exp (-(24 / 5 : ℝ) * saddleScale a)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hScale.const_mul_atTop_of_neg (by norm_num))
  have hDecay : Tendsto (fun a : ℝ => Real.exp (-(24 / 5 : ℝ) * saddleScale a) * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using hExp.mul_const M
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hDecay
  filter_upwards [hBound, eventually_gt_atTop (0 : ℝ)] with a hN ha
  let x := -6 * (a : ℂ) ^ 2
  let F := if σ = 1 then actualEntireMatrix 0 x else actualLowerEntireMatrix 0 x
  let w := (a : ℂ) + 2 * (a : ℂ)
  let G := kapaevG a a
  let N := originalSaddleCentralMatrix a σ 1
  have hPath : saddleCentralPath a σ 1 = (a : ℂ) := by
    simp [saddleCentralPath, saddleContour_zero]
  have hN0 : N = exp (-G) • (branchGaugeInv w * F a) := by
    unfold N originalSaddleCentralMatrix
    rw [hPath]
  have hF : branchGaugeInv w * F a = exp G • N := by
    rw [hN0, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
  change ‖((sigma3 * branchGaugeInv w) * F a) i 0‖ ≤ _
  rw [mul_assoc, hF, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, norm_mul,
    Complex.norm_exp]
  have hFirst : ‖(sigma3 * N) i 0‖ = ‖N i 0‖ := by
    fin_cases i <;> simp [sigma3, Matrix.mul_apply, Fin.sum_univ_two]
  have hGRe : G.re = -(24 / 5 : ℝ) * saddleScale a := by
    change (kapaevG a a).re = _
    rw [kapaevG_saddle ha, ofReal_re]
  rw [hFirst, hGRe]
  exact mul_le_mul_of_nonneg_left (hN i) (Real.exp_nonneg _)

private theorem originalCyclicFrames_at_index_zero {x : ℂ} (z : ℂ) :
    actualCyclicUpperFrame 0 x z = actualEntireMatrix 0 x z ∧
      actualCyclicLowerFrame 0 x z = actualLowerEntireMatrix 0 x z := by
  have hD : kapaevRotationFrame 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kapaevRotationFrame, kapaevRotation]
  have hJ : kapaevEigenvectorRotation 0 = 1 := by
    rcases kapaevEigenvectorRotation_cases 0 with h | h
    · exact h.2
    · rw [kapaevPhaseSign_eq, zpow_zero] at h
      norm_num at h
  simp [actualCyclicUpperFrame, actualCyclicLowerFrame, rotateActualEntireFrame, hD, hJ,
    kapaevRotation, kapaevQuarterRotation, kapaevSpectralAngle]

/-- The original upper and lower adjacent Stokes jumps are the identity at every regular point. -/
theorem original_adjacent_stokes_jumps_eq_one {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) :
    actualCyclicStokesJump (-1) x = 1 ∧ actualCyclicStokesJump 0 x = 1 := by
  obtain ⟨C, hC, hRates⟩ := exists_actualSaddleSpectralData_uniform_rates
  let X (a : ℝ) := -6 * (a : ℂ) ^ 2
  let Z (a : ℝ) := (a : ℂ)
  let A := originalSaddleWronskianGauge
  have hReg : ∀ᶠ a : ℝ in atTop, X a ∈ actualKapaevRegularSet 0 :=
    hRates.mono fun _ h => h.1
  have hDet : ∀ᶠ a : ℝ in atTop, (A a).det = 1 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ h => originalSaddleWronskianGauge_det h
  have hL (i : Fin 2) :
      Tendsto (fun a : ℝ => (A a * actualCyclicUpperFrame 0 (X a) (Z a)) i 0) atTop (𝓝 0) := by
    apply (tendsto_originalSaddleWronskian_first_column (σ := 1) (Or.inl rfl) i).congr
    intro a
    change (A a * (if (1 : ℝ) = 1 then actualEntireMatrix 0 (X a) else
      actualLowerEntireMatrix 0 (X a)) (Z a)) i 0 = _
    rw [ite_eq_left rfl, (originalCyclicFrames_at_index_zero (x := X a) (Z a)).1]
  have hR (i : Fin 2) :
      Tendsto (fun a : ℝ => (A a * actualCyclicUpperFrame 1 (X a) (Z a)) i 0) atTop (𝓝 0) := by
    apply (tendsto_originalSaddleWronskian_first_column (σ := -1) (Or.inr rfl) i).congr'
    filter_upwards [hReg] with a ha
    have hf := congrFun (actualCyclicUpperFrame_eq_previousLower 1 ha) (Z a)
    norm_num at hf
    change (A a * (if (-1 : ℝ) = 1 then actualEntireMatrix 0 (X a) else
      actualLowerEntireMatrix 0 (X a)) (Z a)) i 0 = _
    rw [ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1), hf,
      (originalCyclicFrames_at_index_zero (x := X a) (Z a)).2]
  have h := actualCyclicStokesJump_zero_of_recessive_columns hx X Z A hReg hDet hL hR
  exact ⟨(original_adjacent_stokes_jumps_eq_one_iff hx).2 h, h⟩

end WP.Analysis.PainleveKapaevSaddleActual
