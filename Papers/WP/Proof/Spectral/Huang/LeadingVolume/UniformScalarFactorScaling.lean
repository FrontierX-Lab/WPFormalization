import Papers.WP.Proof.Spectral.Huang.LeadingVolume.ActualShiftedScalarExpansions
import Papers.WP.Proof.HigherOrder.FiniteRemainderAlgebra

/-! A common positive mark budget absorbs the entire cusp dependence of
the elementary scalar factors into the inverse scale. -/

noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External WP.HigherOrder WP.Analysis Filter PowerSeries

def physicalScalarFactorSeries (s : ℕ) (F : Series) : Series :=
  PowerSeries.rescale (((s : ℝ))⁻¹) F

private theorem marked_weight_scaled_factorial (s p J : ℕ) (M : ℝ)
    (hs : 1 ≤ s) (hp : p ≤ s) (hM : 0 ≤ M) :
    (((p : ℝ) + M * J) / s)^J ≤ (((1 + M) * Real.exp 1)^J) * (J.factorial : ℝ) := by
  have hS : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h0 : 0 < (s : ℝ) := by linarith
  have hP : (p : ℝ) ≤ s := by exact_mod_cast hp
  have hW : ((p : ℝ) + M * J) / s ≤ 1 + M * J := by
    apply (div_le_iff₀ h0).mpr
    nlinarith only [hP, mul_nonneg (show 0 ≤ (s : ℝ) - 1 by linarith)
      (mul_nonneg hM (Nat.cast_nonneg (α := ℝ) J))]
  cases J with
  | zero => norm_num
  | succ J =>
    exact (pow_le_pow_left₀ (by positivity) hW _).trans
      (Analysis.V5.fixed_marking_order_factorial_bound 1 M (by norm_num) hM (J+1) (by omega))

theorem actual_positive_marked_scaled_scalar_expansions {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ s p : ℕ, 1 ≤ p → p ≤ s →
      (∀ j : ℕ,
        |PowerSeries.coeff j (physicalScalarFactorSeries s (formalCusp P 0 p))| +
        |PowerSeries.coeff j (physicalScalarFactorSeries s (formalGenus P 0 p))| ≤
          C * B^j * (j.factorial : ℝ)) ∧
      (∀ g J : ℕ, 2 ≤ g → 1 ≤ J →
        let t := (s : ℝ) / (complexity g p : ℝ)
        |4 * Real.pi^2 * (complexity g p : ℝ) * cuspVolume G g p / cuspVolume G g (p + 1) -
          truncationValue (physicalScalarFactorSeries s (formalCusp P 0 p)) J t| +
        |cuspVolume G (g - 1) (p + 2) / cuspVolume G g p -
          truncationValue (physicalScalarFactorSeries s (formalGenus P 0 p)) J t| ≤
            C * B^J * (J.factorial : ℝ) * t^J) := by
  obtain ⟨_, _, hρ, _, _, _, _⟩ := V5.selected_actual_kernel_geometric_bounds
  have hσ : 0 < Real.log V5.mergerKernelRadius := Real.log_pos hρ
  obtain ⟨A, Ba, Ma, hA, hBa, hMa, _, hCoef⟩ :=
    V5.selected_actual_gevrey_coefficients P (Real.log V5.mergerKernelRadius / 2)
      (by linarith) (by linarith)
  obtain ⟨D, Bd, Md, hD, hBd, hMd, hRem⟩ := V5.actual_all_scalar_remainders_single_weight P
  let C := A + D
  let B := Ba * ((1 + Ma) * Real.exp 1) + Bd * ((1 + Md) * Real.exp 1)
  have hBaB : Ba * ((1 + Ma) * Real.exp 1) ≤ B := le_add_of_nonneg_right (by positivity)
  have hBdB : Bd * ((1 + Md) * Real.exp 1) ≤ B := le_add_of_nonneg_left (by positivity)
  refine ⟨C, B, by positivity, by positivity, ?_⟩
  intro s p hp hps
  have hs : 1 ≤ s := hp.trans hps
  have hS : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  constructor
  · intro j
    have hx := hCoef j p hp 0 ⟨le_rfl, y₀_pos.le⟩
    simp only [physicalScalarFactorSeries, PowerSeries.coeff_rescale, abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hS.le) j), formalCusp,
      formalGenus, PowerSeries.coeff_mk, ← mul_add]
    have hh := mul_le_mul_of_nonneg_left hx (pow_nonneg (inv_nonneg.mpr hS.le) j)
    apply hh.trans
    have hWeight := marked_weight_scaled_factorial s p j Ma hs hps hMa.le
    calc
      _ = A * Ba^j * (((p : ℝ) + Ma * j) / s)^j := by rw [div_pow, inv_pow]; ring
      _ ≤ A * Ba^j * ((((1 + Ma) * Real.exp 1)^j) * (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hWeight (by positivity)
      _ = A * (Ba * ((1 + Ma) * Real.exp 1))^j * (j.factorial : ℝ) := by simp only [mul_pow]; ring
      _ ≤ _ := by
        have hCA : A ≤ C := le_add_of_nonneg_right hD.le
        gcongr
  · intro g J hg hJ
    let t := (s : ℝ) / (complexity g p : ℝ)
    change _ ≤ C * B^J * (J.factorial : ℝ) * t^J
    have hgStable : Stable g p := by unfold Stable; omega
    have hG : 0 < (complexity g p : ℝ) := by
      exact_mod_cast (show 0 < complexity g p by unfold complexity; omega)
    have hT (F : Series) : truncationValue (physicalScalarFactorSeries s F) J t =
        ∑ j ∈ Finset.range J, PowerSeries.coeff j F / (complexity g p : ℝ)^j := by
      unfold truncationValue
      apply Finset.sum_congr rfl
      intro j _
      unfold physicalScalarFactorSeries t
      rw [PowerSeries.coeff_rescale]
      have h := (show ((s : ℝ))⁻¹ * ((s : ℝ) / (complexity g p : ℝ)) =
          1 / (complexity g p : ℝ) by field_simp [hS.ne', hG.ne'])
      calc
        _ = PowerSeries.coeff j F * (((s : ℝ))⁻¹ * ((s : ℝ) / (complexity g p : ℝ)))^j := by
          rw [mul_pow]
          ring
        _ = _ := by rw [h, div_pow, one_pow, mul_one_div]
    rw [← cuspCorrection_eq_cuspVolume_ratio G g p hg,
      ← genusCorrection_eq_cuspVolume_ratio G g p hg, hT, hT]
    simp only [formalCusp, formalGenus, PowerSeries.coeff_mk]
    have hx := hRem g p hp hgStable J hJ 0 ⟨le_rfl, y₀_pos.le⟩
    apply hx.trans
    have ht := marked_weight_scaled_factorial s p J Md hs hps hMd
    have he : (((p : ℝ) + Md * J) / s) * t =
        ((p : ℝ) + Md * J) / (complexity g p : ℝ) := by
      unfold t
      field_simp [hS.ne', hG.ne']
    calc
      _ = D * Bd^J * (((p : ℝ) + Md * J) / (complexity g p : ℝ))^J := by
        rw [div_pow, mul_div_assoc]
      _ = D * Bd^J * (((p : ℝ) + Md * J) / s)^J * t^J := by
        rw [mul_assoc (D * Bd^J), ← mul_pow, he]
      _ ≤ D * Bd^J * ((((1 + Md) * Real.exp 1)^J) * (J.factorial : ℝ)) * t^J :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)
      _ = D * (Bd * ((1 + Md) * Real.exp 1))^J * (J.factorial : ℝ) * t^J := by simp only [mul_pow]; ring
      _ ≤ _ := by
        have hCD : D ≤ C := le_add_of_nonneg_left hA.le
        gcongr

end WP.V5.Spectral.LeadingPantsVolumeProof
