import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualInfinityBranchGauge

/-! Vanishing of bounded first-order errors after the actual spectral gauge conjugation. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveInfinityActual

open Complex Filter Matrix PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

private lemma branchGaugeInv_scaled_error {z : ℂ} (hz : z ≠ 0) (A : Mat2) :
    branchGaugeInv z * (z⁻¹ • A) * branchGauge z =
      infinityUnit *
        !![(z⁻¹ * A 0 0), (z⁻¹ * (branchRoot z)⁻¹ * A 0 1);
          ((branchRoot z)⁻¹ * A 1 0), (z⁻¹ * A 1 1)] *
        infinityUnit := by
  let q := branchQuarter z
  let s := branchRoot z
  have hq : q ≠ 0 := branchQuarter_ne_zero hz
  have hs : s ≠ 0 := branchRoot_ne_zero hz
  have hsq : q ^ 2 = s := branchQuarter_sq z
  have hquart : q ^ 4 = z := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq, branchRoot_sq]
  let D₀ : Mat2 := !![q⁻¹, 0; 0, q]
  let D₁ : Mat2 := !![q, 0; 0, q⁻¹]
  have h : D₀ * (z⁻¹ • A) * D₁ =
      !![(z⁻¹ * A 0 0), (z⁻¹ * s⁻¹ * A 0 1);
        (s⁻¹ * A 1 0), (z⁻¹ * A 1 1)] := by
    rw [← hsq, ← hquart]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D₀, D₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    all_goals field_simp [hq]
  change (infinityUnit * D₀) * (z⁻¹ • A) * (D₁ * infinityUnit) = _
  calc
    _ = infinityUnit * (D₀ * (z⁻¹ • A) * D₁) * infinityUnit := by simp only [mul_assoc]
    _ = _ := by rw [h]

lemma tendsto_branchRoot_inverse_of_tendsto_norm {X : Type*}
    {l : Filter X} {z : X → ℂ} (hNorm : Tendsto (fun x => ‖z x‖) l atTop) :
    Tendsto (fun x => (branchRoot (z x))⁻¹) l (𝓝 0) := by
  have hRootNorm (x : X) : ‖branchRoot (z x)‖ = Real.sqrt ‖z x‖ := by
    have hs : ‖branchRoot (z x)‖ ^ 2 = ‖z x‖ := by rw [← norm_pow, branchRoot_sq]
    rw [← hs, Real.sqrt_sq (norm_nonneg _)]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hNorm)
  simpa only [Function.comp_def, norm_inv, hRootNorm] using h

/-- A convergent original first coefficient gives a vanishing
perturbation after conjugation by the original quarter-root gauge. -/
theorem tendsto_branchGaugeInv_firstCoefficient_conjugate {X : Type*}
    {l : Filter X} {z : X → ℂ} {A : X → Mat2} {P : Mat2}
    (hNorm : Tendsto (fun x => ‖z x‖) l atTop)
    (hA : Tendsto (fun x => z x • (A x - 1)) l (𝓝 P)) :
    Tendsto (fun x => branchGaugeInv (z x) * A x * branchGauge (z x)) l (𝓝 1) := by
  let M (x : X) := z x • (A x - 1)
  let B (x : X) : Mat2 :=
    !![(z x)⁻¹ * M x 0 0, (z x)⁻¹ * (branchRoot (z x))⁻¹ * M x 0 1;
      (branchRoot (z x))⁻¹ * M x 1 0, (z x)⁻¹ * M x 1 1]
  have hInv : Tendsto (fun x => (z x)⁻¹) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hNorm
  have hRoot := tendsto_branchRoot_inverse_of_tendsto_norm hNorm
  have hEntry (i j : Fin 2) : Tendsto (fun x => M x i j) l (𝓝 (P i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i) j
  have hB : Tendsto B l (𝓝 (0 : Mat2)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases i <;> fin_cases j
    · change Tendsto (fun x => (z x)⁻¹ * M x 0 0) l (𝓝 0)
      simpa only [zero_mul] using hInv.mul (hEntry 0 0)
    · change Tendsto (fun x => (z x)⁻¹ * (branchRoot (z x))⁻¹ * M x 0 1) l (𝓝 0)
      simpa only [zero_mul] using (hInv.mul hRoot).mul (hEntry 0 1)
    · change Tendsto (fun x => (branchRoot (z x))⁻¹ * M x 1 0) l (𝓝 0)
      simpa only [zero_mul] using hRoot.mul (hEntry 1 0)
    · change Tendsto (fun x => (z x)⁻¹ * M x 1 1) l (𝓝 0)
      simpa only [zero_mul] using hInv.mul (hEntry 1 1)
  have hC := ((hB.const_mul infinityUnit).mul_const infinityUnit).const_add (1 : Mat2)
  rw [mul_zero, zero_mul, add_zero] at hC
  apply hC.congr'
  filter_upwards [hNorm.eventually_gt_atTop 0] with x hx
  have hz : z x ≠ 0 := norm_pos_iff.mp hx
  have hM : (z x)⁻¹ • M x = A x - 1 := by
    simp only [M, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have hGauge := branchGaugeInv_scaled_error hz (M x)
  rw [hM] at hGauge
  change (1 : Mat2) + infinityUnit * B x * infinityUnit =
    branchGaugeInv (z x) * A x * branchGauge (z x)
  rw [← hGauge, mul_sub, sub_mul, mul_one, (branchGauge_inverse hz).1]
  abel

end WP.Analysis.PainleveInfinityActual
