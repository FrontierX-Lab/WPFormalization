import Papers.WP.Proof.Local.SourceRootFunctional.SublinearFixedPattern

/-! Adjacent parent normalization for the ordered separating kernel in (S.2). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace WP.V5.Spectral
open WP WP.External WP.Analysis WP.PositiveConvolution
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.GraphCoefficient
open WP.V5.Stage1.CriticalMovingNumerics WP.V5.CoefficientsVolume Set

universe u v

/-- At sublinear density the exact parent cusp-volume step costs at most a
constant times `g/n` after removing the extra label's factorial. -/
theorem sublinear_separating_parent_step :
    ∃ C K : ℝ, ∃ n₀ : ℕ, 1 ≤ C ∧ 0 < K ∧ 2 ≤ n₀ ∧
      ∀ (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (g n : ℕ),
        n₀ ≤ n → C * (n : ℝ) ≤ g →
        cuspVolume G g (n + 1) / (((n : ℝ) + 1) * cuspVolume G g n) ≤
          K * ((g : ℝ) / n) := by
  obtain ⟨B, C₁, n₁, hB, hC₁, hn₁, hRatio⟩ := sublinear_coefficient_ratio 1 zero_lt_one
  obtain ⟨c, C₂, n₂, x₀, y, hc, hC₂, hn₂, hx₀, hxy, hyc, hMass⟩ :=
    sublinear_parent_mass
  let C := max C₁ C₂
  let N := max n₁ n₂
  let p : ℝ := 2 * Real.pi ^ 2
  refine ⟨C, p * B * 16, N, hC₁.trans (le_max_left _ _), by positivity,
    hn₁.trans (le_max_left _ _), ?_⟩
  intro P G g n hn hgen
  have h₁ := (le_max_left n₁ n₂).trans hn
  have h₂ := (le_max_right n₁ n₂).trans hn
  have hn2 : 2 ≤ n := hn₁.trans h₁
  have hnpos : (0 : ℝ) < n := by positivity
  have hgen₁ := (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hnpos.le).trans hgen
  have hgen₂ := (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hnpos.le).trans hgen
  have hng : (n : ℝ) ≤ g := by have h := mul_le_mul_of_nonneg_right hC₁ hnpos.le; linarith
  have hg : 1 ≤ g := by exact_mod_cast (show (1 : ℝ) ≤ g by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2])
  have hgpos : (0 : ℝ) < g := hnpos.trans_le hng
  let x := WP.RandomGeometry.primitiveSaddleX g n
  obtain ⟨hx, heq⟩ := literal_parent_saddle_spec g n hg hn2
  change x ∈ Ioo 0 xCritical at hx
  have hxlower := (hMass P g n h₂ hgen₂ x hx heq).1
  have hs : Stable g 1 := by unfold Stable; omega
  let H := complexity g 1
  have hH : g ≤ H := by unfold H complexity; omega
  let R := convolutionR P g 1
  have hR : AnalyticOnNhd ℂ R (Metric.ball 0 xCritical) := by
    intro z hz
    apply convolutionR_analyticAt_disk
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hpos := (residual_positive_real P g 1 (by decide) x hx).1
  have h := hRatio P g n 1 0 H h₁ hgen₁ (by decide) (Nat.zero_le n)
    (hg.trans hH) (by simpa only [Nat.cast_one, mul_one, div_one] using (Nat.cast_le.mpr hH : (g : ℝ) ≤ H))
    x hx heq R hR ((convolutionR_positiveJets P g 1 (by decide) hs).coefficient_nonneg) hpos
  have hF : (fun z => universalV P z ^ H * R z) =ᶠ[nhds (0 : ℂ)] iteratedDeriv 1 (Phi P g) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) xCritical_pos_parameter] with z hz
    exact (marked_exact_factorization P g 1 z
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)).symm
  have hRF (j : ℕ) : realCoeff (fun z => universalV P z ^ H * R z) j =
      realCoeff (iteratedDeriv 1 (Phi P g)) j := by
    unfold realCoeff coeff
    rw [hF.iteratedDeriv_eq]
  have hFx : universalV P x ^ H * R x = iteratedDeriv 1 (Phi P g) x :=
    (marked_exact_factorization P g 1 x (by simpa only [Complex.norm_of_nonneg hx.1.le] using hx.2)).symm
  have hcoeff : realCoeff (iteratedDeriv 1 (Phi P g)) n /
        realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤ B * x⁻¹ := by
    dsimp only at h
    rw [Nat.sub_zero, hRF, hFx] at h
    have hm : 0 < markedF P g 1 x := marked_real_positive P g 1 (by decide) x hx
    change 0 < (iteratedDeriv 1 (Phi P g) (x : ℂ)).re at hm
    rw [show markedF P g 1 x = (iteratedDeriv 1 (Phi P g) (x : ℂ)).re from rfl,
      div_self hm.ne'] at h
    simpa only [Nat.cast_one, Int.natCast_zero, Real.sqrt_one, mul_one,
      zero_sub, zpow_neg_one] using h
  have hs₀ : Stable g n := by unfold Stable; omega
  have hs₁ : Stable g (n + 1) := by unfold Stable; omega
  have hV := actual_cusp_volume_positive P G g n hs₀ (by omega)
  have hpc : 0 < p := by dsimp [p]; positivity
  have hfact : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.factorial_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    push_cast
    rfl
  have hdim : dimension g (n + 1) = dimension g n + 1 := by unfold dimension; omega
  have hNorm :
      cuspVolume G g (n + 1) / (((n : ℝ) + 1) * cuspVolume G g n) =
        p * (realCoeff (iteratedDeriv 1 (Phi P g)) n /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1)) * ((n : ℝ) / (n + 1)) := by
    rw [parent_coefficient_geometric P G g n (by omega) hs₀]
    rw [show realCoeff (iteratedDeriv 1 (Phi P g)) n =
        cuspVolume G g (n + 1) / (p ^ dimension g (n + 1) * (n.factorial : ℝ)) from by
      simpa only [p, Nat.add_comm 1 n] using cusp_coefficient_geometric P G g 1 n
        (by simpa only [Nat.add_comm 1 n] using hs₁)]
    rw [hdim, pow_succ, hfact]
    field_simp [hV.ne', hpc.ne', hnpos.ne', show (n : ℝ) + 1 ≠ 0 by positivity,
      show ((n - 1).factorial : ℝ) ≠ 0 by positivity]
    <;> ring
  have hinv : x⁻¹ ≤ (16 * (g : ℝ)) / n := by
    have h := one_div_le_one_div_of_le (div_pos hnpos (by positivity : 0 < 16 * (g : ℝ))) hxlower
    simpa only [one_div, inv_div] using h
  have hf : (n : ℝ) / (n + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [hNorm]
  calc
    _ ≤ p * (B * x⁻¹) * ((n : ℝ) / (n + 1)) := by
      gcongr
    _ ≤ p * (B * x⁻¹) := mul_le_of_le_one_right (mul_nonneg hpc.le (mul_nonneg hB.le (inv_nonneg.mpr hx.1.le))) hf
    _ ≤ p * (B * ((16 * (g : ℝ)) / n)) := by gcongr
    _ = _ := by ring

end WP.V5.Spectral
