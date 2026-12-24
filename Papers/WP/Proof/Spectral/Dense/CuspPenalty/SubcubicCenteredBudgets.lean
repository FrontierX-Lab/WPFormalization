import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SubcubicCollapseLogScale
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PhysicalCuspZeroScale

/-! The actual pre-sampling P.2 budgets for compact-mark caps in the
subcubic part of Theorem 18.1. -/

noncomputable section
set_option autoImplicit false
open Filter Set
open scoped Topology BigOperators

namespace WP.V5.DenseGeometry

open WP WP.V5.DenseShifts WP.V5.DenseCapCount WP.V5.DenseScales

/-- The closed compact mark band is equivalent to the exact cap-size
band relative to the real subcubic cutoff scale `ϵ⁻¹`. -/
theorem subcubic_cap_size_band (P : PsiTheory) {g n k : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (hmark : capMark g n k ∈ Icc (1:ℝ) 2) :
    let K := (denseCollapseCutoffs P g n).1
    K ≤ (k:ℝ)-1 ∧ (k:ℝ)-1 ≤ 2*K := by
  have hε := (dense_parameters_positive P g n hg hn).2.1
  change 1 ≤ denseEpsilon g n*((k:ℝ)-1) ∧ denseEpsilon g n*((k:ℝ)-1) ≤ 2 at hmark
  have hl := (div_le_iff₀ hε).mpr (by simpa only [mul_comm] using hmark.1)
  have hu := (le_div_iff₀ hε).mpr (by simpa only [mul_comm] using hmark.2)
  simpa only [denseCollapseCutoffs, one_div, div_eq_mul_inv, one_mul] using And.intro hl hu

/-- The support budget and the occupied area of a fixed family vanish
relative to the actual dot-product scales in the paper's subcubic trial. -/
theorem subcubic_centered_support_limits (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g : ℝ)/(g : ℝ)^3) atTop (𝓝 0)) (R C : ℝ) :
    let K g := (denseCollapseCutoffs P g (n g)).1
    let ℓ g := (denseCollapseCutoffs P g (n g)).2.1
    Tendsto (fun g => C*(Real.sqrt (K g)+2*R*ℓ g)/K g) atTop (𝓝 0) ∧
      Tendsto (fun g => K g/(n g : ℝ)) atTop (𝓝 0) := by
  let K g := (denseCollapseCutoffs P g (n g)).1
  let ℓ g := (denseCollapseCutoffs P g (n g)).2.1
  obtain ⟨hK,hℓ,_,_,_⟩ := subcubic_collapse_cutoff_scales P n hn hCollapse hsub 1
  have hRoot : Tendsto (fun g => Real.sqrt (K g) / K g) atTop (𝓝 0) := by
    apply ((Real.tendsto_sqrt_atTop.comp hK).inv_tendsto_atTop).congr'
    filter_upwards [hK.eventually_ge_atTop 1] with g hg
    have hg' : 0 < K g := zero_lt_one.trans_le hg
    have hrg := Real.sqrt_pos.mpr hg'
    change (Real.sqrt (K g))⁻¹ = Real.sqrt (K g) / K g
    rw [← Real.sq_sqrt hg'.le]
    field_simp [hrg.ne']
    rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  have hWaist := (hℓ.const_mul (2*R)).mul hK.inv_tendsto_atTop
  simp only [mul_zero] at hWaist
  constructor
  · have h := (hRoot.add hWaist).const_mul C
    simp only [add_zero,mul_zero] at h
    apply h.congr
    intro g
    change C * (Real.sqrt (K g)/K g + (2*R*ℓ g)*(K g)⁻¹) = _
    rw [← div_eq_mul_inv,← add_div,mul_div_assoc]
  · have hG := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    have h := (subcubic_collapse_K_asymptotic P n hn).mul hG
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
    have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
    change (K g * (g : ℝ) / (n g : ℝ)) * (g : ℝ)⁻¹ = K g/(n g : ℝ)
    field_simp [hg']

/-- For fixed score R the upper waist bound is 2R times the original
deterministic waist scale. Both terms in its opened-cutoff Rayleigh
budget vanish after multiplication by the original A scale. -/
theorem subcubic_centered_trial_energy_limits (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g : ℝ)/(g : ℝ)^3) atTop (𝓝 0))
    (R b C : ℝ) :
    let K g := (denseCollapseCutoffs P g (n g)).1
    let ℓ g := (denseCollapseCutoffs P g (n g)).2.1
    let Y g := (denseCollapseCutoffs P g (n g)).2.2 + 2 + b⁻¹
    let e g := C*((Real.log (K g))⁻¹+(2*R*ℓ g)^2*Y g)
    let t g := e g / (Real.pi*K g)
    Tendsto t atTop (𝓝 0) ∧ Tendsto (fun g => supercriticalScale P g (n g)*t g) atTop (𝓝 0) := by
  let S g := denseS P g (n g)
  let K g := (denseCollapseCutoffs P g (n g)).1
  let ℓ g := (denseCollapseCutoffs P g (n g)).2.1
  let Y g := (denseCollapseCutoffs P g (n g)).2.2 + 2 + b⁻¹
  let e g := C*((Real.log (K g))⁻¹+(2*R*ℓ g)^2*Y g)
  let t g := e g / (Real.pi*K g)
  obtain ⟨_,_,hLog,_,hLoss⟩ := subcubic_collapse_cutoff_scales P n hn hCollapse hsub b
  have hBudget := (hLog.inv_tendsto_atTop.add (hLoss.const_mul ((2*R)^2))).const_mul
    (C/Real.pi)
  simp only [mul_zero, add_zero] at hBudget
  have hS : Tendsto (fun g => S g*t g) atTop (𝓝 0) := by
    apply hBudget.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ),
      (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
    have hP := dense_parameters_positive P g (n g) hg hng
    have hK : K g ≠ 0 := (inv_pos.mpr hP.2.1).ne'
    have hS : S g ≠ 0 := hP.2.2.2.2.ne'
    have hℓ : ℓ g = K g / S g := rfl
    change C/Real.pi*((ℓ g*Real.log (K g))⁻¹ + (2*R)^2*(ℓ g*Y g)) = S g*t g
    unfold t e
    rw [hℓ]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    field_simp [Real.pi_ne_zero,hK,hS]
  have hT : Tendsto S atTop atTop := (actual_cusp_zero_microscopic_scale P n hn).1
  constructor
  · have h := hS.mul hT.inv_tendsto_atTop
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [hT.eventually_ge_atTop 1] with g hg
    change (S g * t g) * (S g)⁻¹ = t g
    field_simp [(zero_lt_one.trans_le hg).ne']
  · have h := (actual_scale_quotient_tendsto P n
      ((dense_cusps_tendsto n hn).eventually_ge_atTop 2)).mul hS
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hT.eventually_ge_atTop 1] with g hg
    change (supercriticalScale P g (n g)/S g)*(S g*t g) =
      supercriticalScale P g (n g)*t g
    field_simp [(zero_lt_one.trans_le hg).ne']

/-- On the literal mark interval [1,2], every trial retains at least
half its original cap area after support loss and mean subtraction.
The common Rayleigh bound lies below the quarter and has vanishing
original A scale. -/
theorem subcubic_centered_trial_budgets (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g : ℝ)/(g : ℝ)^3) atTop (𝓝 0))
    (R b Cₐ Cₑ : ℝ) (hR : 0 ≤ R) (hb : 0 < b) (hA : 0 ≤ Cₐ) (hE : 0 < Cₑ)
    (r : ℕ) (m : ℝ) (hm : 0 < m) :
    ∀ᶠ g in atTop,
      let K := (denseCollapseCutoffs P g (n g)).1
      let W := 2*R*(denseCollapseCutoffs P g (n g)).2.1
      let Y := (denseCollapseCutoffs P g (n g)).2.2 + 2 + b⁻¹
      let a := Cₐ * (Real.sqrt K + W)
      let e := Cₑ * ((Real.log K)⁻¹ + W^2 * Y)
      let t := e/(Real.pi*K)
      let B := 2*Real.pi*(2*(g:ℝ)-2+(n g:ℝ))
      0 ≤ a ∧ 0 ≤ e ∧ 0 < t ∧ t < 1/4 ∧ supercriticalScale P g (n g)*t ≤ m ∧
        ∀ k : Fin r → ℕ, (∀ i, capMark g (n g) (k i) ∈ Icc (1:ℝ) 2) →
          let Bᵢ := fun i => 2*Real.pi*((k i:ℝ)-1)
          ∀ i, 0 < Bᵢ i ∧
            (1/2:ℝ)*Bᵢ i ≤ Bᵢ i-a-((∑ j, Bᵢ j)/B)*Bᵢ i ∧
            e ≤ t*((1/2:ℝ)*Bᵢ i) := by
  let K g := (denseCollapseCutoffs P g (n g)).1
  let ℓ g := (denseCollapseCutoffs P g (n g)).2.1
  let W g := 2*R*ℓ g
  let Y g := (denseCollapseCutoffs P g (n g)).2.2 + 2 + b⁻¹
  let a g := Cₐ * (Real.sqrt (K g) + W g)
  let e g := Cₑ * ((Real.log (K g))⁻¹ + (W g)^2 * Y g)
  let t g := e g/(Real.pi*K g)
  have hn₂ := (dense_cusps_tendsto n hn).eventually_ge_atTop 2
  obtain ⟨hK,_,_,_,_⟩ := subcubic_collapse_cutoff_scales P n hn hCollapse hsub b
  obtain ⟨hSupp, hCentre⟩ := subcubic_centered_support_limits P n hn hCollapse hsub R Cₐ
  obtain ⟨ht,htA⟩ := subcubic_centered_trial_energy_limits P n hn hCollapse hsub R b Cₑ
  have hFrac := hCentre.const_mul (2*(r:ℝ))
  simp only [mul_zero] at hFrac
  filter_upwards [hK.eventually_ge_atTop 2, hn₂, eventually_ge_atTop (1:ℕ),
    hSupp.eventually_lt_const (show 0 < Real.pi/2 by positivity),
    hFrac.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    ht.eventually_lt_const (by norm_num : (0:ℝ)<1/4), htA.eventually_lt_const hm]
    with g hKg hng hg hA₀ hFrac₀ ht₀ htA₀
  change 0 ≤ a g ∧ 0 ≤ e g ∧ 0 < t g ∧ t g < 1/4 ∧
    supercriticalScale P g (n g)*t g ≤ m ∧ _
  have hKp : 0 < K g := by linarith
  have hS := (dense_parameters_positive P g (n g) hg hng).2.2.2.2
  have hℓp : 0 < ℓ g := div_pos hKp hS
  have hWp : 0 ≤ W g := by dsimp only [W]; positivity
  have hY : 0 ≤ Y g := by
    change 0 ≤ Real.rpow (ℓ g) (-1/2:ℝ) + 2 + b⁻¹
    exact add_nonneg (add_nonneg (Real.rpow_nonneg hℓp.le _) (by norm_num)) (inv_nonneg.mpr hb.le)
  have hAp : 0 ≤ a g := mul_nonneg hA (add_nonneg (Real.sqrt_nonneg _) hWp)
  have hLog : 0 < Real.log (K g) := Real.log_pos (by linarith)
  have hEp : 0 < e g := mul_pos hE (add_pos_of_pos_of_nonneg
    (inv_pos.mpr hLog) (mul_nonneg (sq_nonneg _) hY))
  have htp : 0 < t g := div_pos hEp (mul_pos Real.pi_pos hKp)
  refine ⟨hAp,hEp.le,htp,ht₀,htA₀.le,?_⟩
  intro k hk Bᵢ i
  let B := 2*Real.pi*(2*(g:ℝ)-2+(n g:ℝ))
  have hgR : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hnR : (2:ℝ) ≤ n g := by exact_mod_cast hng
  have hnp : 0 < (n g:ℝ) := by linarith
  have hB₁ : 2*Real.pi*(n g:ℝ) ≤ B := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hBp : 0 < B := lt_of_lt_of_le (by positivity) hB₁
  have hCap (j : Fin r) := subcubic_cap_size_band P hg hng (hk j)
  have hBiL (j : Fin r) : 2*Real.pi*K g ≤ Bᵢ j :=
    mul_le_mul_of_nonneg_left (hCap j).1 (by positivity)
  have hBiU (j : Fin r) : Bᵢ j ≤ 4*Real.pi*K g := by
    have h := mul_le_mul_of_nonneg_left (hCap j).2 (show 0 ≤ 2*Real.pi by positivity)
    change 2*Real.pi*((k j:ℝ)-1) ≤ _
    linarith only [h]
  have hBi : 0 < Bᵢ i := lt_of_lt_of_le (by positivity) (hBiL i)
  have hsum : (∑ j, Bᵢ j) ≤ (r:ℝ)*(4*Real.pi*K g) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hBiU j)
  have hcenter : (∑ j, Bᵢ j)/B ≤ 1/4 := by
    apply (div_le_iff₀ hBp).mpr
    calc
      _ ≤ (r:ℝ)*(4*Real.pi*K g) := hsum
      _ ≤ (2*Real.pi*(n g:ℝ))/4 := by
        change 2*(r:ℝ)*(K g/(n g:ℝ)) < 1/4 at hFrac₀
        rw [← mul_div_assoc] at hFrac₀
        nlinarith only [mul_le_mul_of_nonneg_left
          ((div_lt_iff₀ hnp).mp hFrac₀).le (show 0 ≤ 2*Real.pi by positivity)]
      _ ≤ (1/4:ℝ)*B := by linarith only [hB₁]
  have haB : a g ≤ Bᵢ i/4 := by
    change a g / K g < Real.pi/2 at hA₀
    have h := (div_lt_iff₀ hKp).mp hA₀
    linarith only [h,hBiL i]
  have hHalf : (1/2:ℝ)*Bᵢ i ≤ Bᵢ i-a g-((∑ j, Bᵢ j)/B)*Bᵢ i := by
    have h := mul_le_mul_of_nonneg_right hcenter hBi.le
    linarith
  have hRay : e g ≤ t g*((1/2:ℝ)*Bᵢ i) := by
    have h := mul_le_mul_of_nonneg_left (hBiL i) (by positivity : (0:ℝ)≤t g/2)
    have he : (t g/2)*(2*Real.pi*K g) = e g := by
      unfold t
      field_simp [Real.pi_pos.ne',hKp.ne']
    rw [he] at h
    linarith only [h]
  exact ⟨hBi,hHalf,hRay⟩

end WP.V5.DenseGeometry
