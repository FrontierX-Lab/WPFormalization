import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CrossoverTrialScales
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseScaleBridge
import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverSecondMoment

/-! The original (P.2) mean-zero budgets at the positive cubic
crossover, on the published physical area and opening scales. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Filter
open scoped Topology BigOperators

namespace WP.V5.DenseGeometry

open WP WP.V5.DenseShifts WP.V5.DenseCapCount WP.V5.DensePositiveMoments

/-- A fixed number of true cubic-window caps has room for the
support loss and centering correction with a common strictly
subthreshold Rayleigh bound tending to zero on the original A scale. -/
theorem crossover_centered_trial_budgets (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c) (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (b Cₐ Cₑ : ℝ) (hb : 0 < b) (hA : 0 ≤ Cₐ) (hE : 0 < Cₑ) (r : ℕ)
    (m : ℝ) (hm : 0 < m) :
    ∀ᶠ g in atTop,
      let K : ℝ := crossoverCutoffSize g
      let L := crossoverCapLength g
      let Y := crossoverTileThreshold g + 2 + b⁻¹
      let a := Cₐ * (Real.sqrt K + L)
      let e := Cₑ * ((Real.log K)⁻¹ + L^2 * Y)
      let t := 2*e/(Real.pi*K)
      let B := 2*Real.pi*(2*(g:ℝ)-2+(n g:ℝ))
      0 ≤ a ∧ 0 ≤ e ∧ 0 < t ∧ t < 1/4 ∧ supercriticalScale P g (n g)*t ≤ m ∧
        ∀ k : Fin r → ℕ, (∀ i, crossoverCutoffSize g ≤ k i ∧ k i ≤ 2*crossoverCutoffSize g) →
          let Bᵢ := fun i => 2*Real.pi*((k i:ℝ)-1)
          ∀ i, 0 < Bᵢ i ∧
            (1/2:ℝ)*Bᵢ i ≤ Bᵢ i-a-((∑ j, Bᵢ j)/B)*Bᵢ i ∧
            e ≤ t*((1/2:ℝ)*Bᵢ i) := by
  let K (g : ℕ) : ℝ := crossoverCutoffSize g
  let L := crossoverCapLength
  let Y g := crossoverTileThreshold g + 2 + b⁻¹
  let a g := Cₐ * (Real.sqrt (K g) + L g)
  let e g := Cₑ * ((Real.log (K g))⁻¹ + L g^2 * Y g)
  let t g := 2*e g/(Real.pi*K g)
  have hK : Tendsto K atTop atTop := crossover_cutoff_size_tendsto
  have hn₂ := (dense_cusps_tendsto n hn).eventually_ge_atTop 2
  have hScales := crossover_trial_scales_vanish P n hn c hc hCubic b hb
  have hLoss : Tendsto (fun g => a g / K g) atTop (𝓝 0) := by
    have hOpen : Tendsto (fun g => L g / K g) atTop (𝓝 0) := by
      have hInv : Tendsto (fun g => (K g)⁻¹) atTop (𝓝 0) := hK.inv_tendsto_atTop
      have h := crossover_cap_length_tendsto_zero.mul hInv
      simpa only [L,div_eq_mul_inv,mul_zero] using h
    have h := (hScales.2.1.add hOpen).const_mul Cₐ
    simp only [zero_add,mul_zero] at h
    apply h.congr
    intro g
    change Cₐ * (Real.sqrt (K g) / K g + L g / K g) =
      Cₐ * (Real.sqrt (K g) + L g) / K g
    rw [←add_div,mul_div_assoc]
  have ht : Tendsto t atTop (𝓝 0) := by
    have h := hScales.2.2.2.1.const_mul (2*Cₑ/Real.pi)
    rw [mul_zero] at h
    apply h.congr
    intro g
    change (2*Cₑ/Real.pi)*(((Real.log (K g))⁻¹ + L g^2*Y g)/K g) = t g
    unfold t e
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have htScaled : Tendsto (fun g => supercriticalScale P g (n g)*t g) atTop (𝓝 0) := by
    have h := (WP.V5.DenseCapCount.actual_scale_quotient_tendsto P n hn₂).mul
      (hScales.2.2.2.2.const_mul (2*Cₑ/Real.pi))
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ),hn₂] with g hg hN
    have hS := (dense_parameters_positive P g (n g) hg hN).2.2.2.2
    change supercriticalScale P g (n g)/denseS P g (n g) *
      ((2*Cₑ/Real.pi)*(denseS P g (n g)/K g*((Real.log (K g))⁻¹+L g^2*Y g))) =
        supercriticalScale P g (n g)*t g
    rw [show t g = (2*Cₑ/Real.pi)*(((Real.log (K g))⁻¹+L g^2*Y g)/K g) by
      unfold t e
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring]
    field_simp [hS.ne']
  have hFraction : Tendsto (fun g => 2*(r:ℝ)*(K g/(n g:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (crossover_cutoff_area_fraction_zero n c hc hCubic).const_mul (2*(r:ℝ))
  filter_upwards [hK.eventually_ge_atTop 2, eventually_ge_atTop (2:ℕ), hn₂,
    hLoss.eventually_lt_const (show 0 < Real.pi/4 by positivity),
    hFraction.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    ht.eventually_lt_const (by norm_num : (0:ℝ)<1/4), htScaled.eventually_lt_const hm]
    with g hKg hg hng ha hgFrac ht4 htM
  change 0 ≤ a g ∧ 0 ≤ e g ∧ 0 < t g ∧ t g < 1/4 ∧ supercriticalScale P g (n g)*t g ≤ m ∧ _
  have hKp : 0 < K g := by linarith
  have hLog : 0 < Real.log (K g) := Real.log_pos (by linarith)
  have hgR : (2:ℝ) ≤ g := by exact_mod_cast hg
  have hLogG := Real.log_nonneg (show (1:ℝ) ≤ g by linarith)
  have hAp : 0 ≤ a g := by
    dsimp only [a,L,crossoverCapLength]
    exact mul_nonneg hA (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hLogG _))
  have hEp : 0 < e g := by
    dsimp only [e,Y,crossoverTileThreshold]
    have hY : 0 ≤ Real.rpow (Real.log (g:ℝ)) (1/10) + 2 + b⁻¹ :=
      add_nonneg (add_nonneg (Real.rpow_nonneg hLogG _) (by norm_num)) (inv_nonneg.mpr hb.le)
    exact mul_pos hE (add_pos_of_pos_of_nonneg (inv_pos.mpr hLog) (mul_nonneg (sq_nonneg _) hY))
  have htp : 0 < t g := by
    dsimp only [t]
    positivity
  refine ⟨hAp,hEp.le,htp,ht4,htM.le,?_⟩
  intro k hk Bᵢ i
  let B := 2*Real.pi*(2*(g:ℝ)-2+(n g:ℝ))
  have hnR : (2:ℝ) ≤ n g := by exact_mod_cast hng
  have hnp : 0 < (n g:ℝ) := by linarith
  have hB₁ : 2*Real.pi*(n g:ℝ) ≤ B :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hBp : 0 < B := lt_of_lt_of_le (by positivity) hB₁
  have hBiL (j : Fin r) : Real.pi*K g ≤ Bᵢ j := by
    have h : K g ≤ (k j:ℝ) := by
      dsimp only [K]
      exact_mod_cast (hk j).1
    change Real.pi*K g ≤ 2*Real.pi*((k j:ℝ)-1)
    nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hKg Real.pi_pos.le]
  have hBiU (j : Fin r) : Bᵢ j ≤ 4*Real.pi*K g := by
    have h : (k j:ℝ) ≤ 2*K g := by
      dsimp only [K]
      exact_mod_cast (hk j).2
    change 2*Real.pi*((k j:ℝ)-1) ≤ 4*Real.pi*K g
    nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le, Real.pi_pos]
  have hBi : 0 < Bᵢ i := lt_of_lt_of_le (by positivity) (hBiL i)
  have hsum : (∑ j, Bᵢ j) ≤ (r:ℝ)*(4*Real.pi*K g) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hBiU j)
  have hcenter : (∑ j, Bᵢ j)/B ≤ 1/4 := by
    apply (div_le_iff₀ hBp).mpr
    calc
      _ ≤ (r:ℝ)*(4*Real.pi*K g) := hsum
      _ ≤ (2*Real.pi*(n g:ℝ))/4 := by
        have hFour : 2*(r:ℝ)*K g ≤ (n g:ℝ)/4 := by
          rw [← mul_div_assoc] at hgFrac
          linarith only [(div_lt_iff₀ hnp).mp hgFrac]
        nlinarith only [mul_le_mul_of_nonneg_left hFour (show 0 ≤ 2*Real.pi by positivity)]
      _ ≤ (1/4:ℝ)*B := by linarith only [hB₁]
  have haB : a g ≤ Bᵢ i/4 := by
    have h := (div_lt_iff₀ hKp).mp ha
    linarith only [h,hBiL i]
  have hHalf : (1/2:ℝ)*Bᵢ i ≤ Bᵢ i-a g-((∑ j, Bᵢ j)/B)*Bᵢ i := by
    have h := mul_le_mul_of_nonneg_right hcenter hBi.le
    linarith
  have hRay : e g ≤ t g*((1/2:ℝ)*Bᵢ i) := by
    have h := mul_le_mul_of_nonneg_left (hBiL i) (by positivity : (0:ℝ)≤t g/2)
    have he : (t g/2)*(Real.pi*K g) = e g := by
      unfold t
      field_simp [Real.pi_pos.ne',hKp.ne']
    rw [he] at h
    linarith only [h]
  exact ⟨hBi,hHalf,hRay⟩

end WP.V5.DenseGeometry
