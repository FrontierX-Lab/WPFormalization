import Papers.WP.Proof.Spectral.OperatorFormCore.SeparatedApproximateEigenvectors

/-! Normalization of orthogonal Weyl packets with quantitative mass and residual. -/

noncomputable section
set_option autoImplicit false
open Filter Set
open scoped Topology

namespace WP.V5.Spectral.OperatorFormCore

open WP.V5.Task2.CriticalMoving.PartialSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Orthogonal packets of mass proportional to their width and residual mass
inversely proportional to it have separated unit normalizations. -/
theorem mem_essentialRealSpectrum_of_orthogonal_packets
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hClosed : A.IsClosed)
    (hPos : ∀ u : A.domain, 0 ≤ (inner ℂ (u : H) (A u)).re)
    (value : ℝ) (u : ℕ → A.domain) (L : ℕ → ℝ) (B C : ℝ)
    (hL : ∀ n, 0 < L n) (hInf : Tendsto L atTop atTop) (hB : 0 < B)
    (hMass : ∀ n, ‖(u n : H)‖ ^ 2 = L n * B)
    (hOrth : ∀ n m, n ≠ m → inner ℂ (u n : H) (u m : H) = 0)
    (hErr : ∀ᶠ n in atTop, ‖A (u n) - (value : ℂ) • (u n : H)‖ ^ 2 ≤ C / L n) :
    value ∈ essentialRealSpectrum A := by
  let a (n : ℕ) : ℂ := ((‖(u n : H)‖⁻¹ : ℝ) : ℂ)
  let v (n : ℕ) : A.domain := a n • u n
  have hNormPos (n : ℕ) : 0 < ‖(u n : H)‖ := by
    by_contra! h
    have hZero : ‖(u n : H)‖ = 0 := le_antisymm h (norm_nonneg _)
    have hMassPos := mul_pos (hL n) hB
    rw [← hMass n, hZero] at hMassPos
    norm_num at hMassPos
  have hAabs (n : ℕ) : ‖a n‖ = ‖(u n : H)‖⁻¹ :=
    (Complex.norm_real _).trans (abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)))
  have hUnit (n : ℕ) : ‖(v n : H)‖ = 1 := by
    change ‖a n • (u n : H)‖ = 1
    rw [norm_smul, hAabs, inv_mul_cancel₀ (hNormPos n).ne']
  have hSep (n m : ℕ) (h : n ≠ m) : 1 ≤ dist (v n : H) (v m : H) := by
    have hIP : inner ℂ (v n : H) (v m : H) = 0 := by
      change inner ℂ (a n • (u n : H)) (a m • (u m : H)) = 0
      rw [inner_smul_left, inner_smul_right, hOrth n m h, mul_zero, mul_zero]
    have hd : dist (v n : H) (v m : H) ^ 2 = 2 := by
      rw [dist_eq_norm, @norm_sub_sq ℂ, hIP, hUnit, hUnit]
      norm_num
    nlinarith only [hd, dist_nonneg (x := (v n : H)) (y := (v m : H))]
  refine mem_essentialRealSpectrum_of_separated_approximate_eigenvectors A hA hClosed hPos
    value v hUnit zero_lt_one hSep ?_
  let e (n : ℕ) := A (v n) - (value : ℂ) • (v n : H)
  have hScale (n : ℕ) :
      e n = a n • (A (u n) - (value : ℂ) • (u n : H)) := by
    change A (a n • u n) - (value : ℂ) • a n • (u n : H) = _
    rw [show A (a n • u n) = a n • A (u n) from A.toFun.map_smul _ _,
      smul_sub, smul_comm (value : ℂ)]
  have hSmall : ∀ᶠ n in atTop, ‖e n‖ ^ 2 ≤ (C / B) * (L n)⁻¹ ^ 2 := by
    filter_upwards [hErr] with n hn
    rw [hScale, norm_smul, mul_pow, hAabs, inv_pow, hMass]
    calc
      (L n * B)⁻¹ * ‖A (u n) - (value : ℂ) • (u n : H)‖ ^ 2
          ≤ (L n * B)⁻¹ * (C / L n) :=
        mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr (mul_pos (hL n) hB).le)
      _ = _ := by field_simp [(hL n).ne', hB.ne']
  have hInv : Tendsto (fun n => (L n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hInf
  have hUpper : Tendsto (fun n => (C / B) * (L n)⁻¹ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa using (hInv.pow 2).const_mul (C / B)
  have hSq : Tendsto (fun n => ‖e n‖ ^ 2) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) hSmall hUpper
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  change Tendsto (fun n => ‖e n‖) atTop (𝓝 (0 : ℝ))
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hSqrt

end WP.V5.Spectral.OperatorFormCore
