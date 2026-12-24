import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverCapMean
import Papers.WP.Proof.RandomGeometry.V5Dense.ActualDenseScaleCompletion

/-! The original cubic P.2 window and the precise two error powers after
the centered actual min–max. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Set Filter
open scoped Topology

namespace WP.V5.DenseGeometry
open WP WP.RandomGeometry WP.V5.DenseCapCount WP.V5.DensePositiveMoments

def crossoverCutoffSize (g : ℕ) : ℕ :=
  ⌊(g:ℝ)^2 * Real.rpow (Real.log (g:ℝ)) (-4/5)⌋₊

def crossoverTileThreshold (g : ℕ) : ℝ :=
  Real.rpow (Real.log (g:ℝ)) (1/10)

theorem crossover_cap_band_size {g j : ℕ} (h : j ∈ crossoverCapBand g) :
    crossoverCutoffSize g ≤ j+2 ∧ j+2 ≤ 2*crossoverCutoffSize g :=
  (Finset.mem_filter.mp h).2

private theorem log_genus_tendsto : Tendsto (fun g : ℕ => Real.log (g:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The literal floor in the cubic window retains a positive fraction
of the width. Its logarithm remains comparable to the original log g. -/
theorem crossover_cutoff_size_bounds :
    ∀ᶠ g : ℕ in atTop,
      (g:ℝ)/2 ≤ (crossoverCutoffSize g:ℝ) ∧
      ((g:ℝ)^2*(Real.log (g:ℝ))^(-4/5:ℝ))/2 ≤ (crossoverCutoffSize g:ℝ) ∧
      (crossoverCutoffSize g:ℝ) ≤ (g:ℝ)^2 ∧
      Real.log (g:ℝ)/2 ≤ Real.log (crossoverCutoffSize g:ℝ) := by
  filter_upwards [log_genus_tendsto.eventually_ge_atTop (max 1 (2*Real.log 2)),
    eventually_ge_atTop (4:ℕ)] with g hJg hg
  let J := Real.log (g:ℝ)
  let a := (g:ℝ)^2*J^(-4/5:ℝ)
  have hJ : 1 ≤ J := (le_max_left _ _).trans hJg
  have hJp : 0 < J := zero_lt_one.trans_le hJ
  have hg' : (4:ℝ) ≤ g := by exact_mod_cast hg
  have hg₀ : 0 < (g:ℝ) := by linarith
  have ha : (g:ℝ) ≤ a := by
    have hPow := Real.rpow_le_rpow_of_exponent_le hJ (by norm_num : (-1:ℝ) ≤ -4/5)
    rw [Real.rpow_neg_one] at hPow
    calc
      _ ≤ (g:ℝ)^2/J := by
        apply (le_div_iff₀ hJp).mpr
        nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hg₀) hg₀.le,hg₀]
      _ ≤ a := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hPow (sq_nonneg _)
  have hFloor : ((crossoverCutoffSize g:ℕ):ℝ) ≤ a :=
    Nat.floor_le (hg₀.le.trans ha)
  have hA : a/2 ≤ (crossoverCutoffSize g:ℝ) := by
    have hF : a < (crossoverCutoffSize g:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hF,ha,hg']
  have hK : (g:ℝ)/2 ≤ (crossoverCutoffSize g:ℝ) :=
    (div_le_div_of_nonneg_right ha (by norm_num)).trans hA
  have hU : a ≤ (g:ℝ)^2 := by
    dsimp only [a]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num))
  have hLog : Real.log ((g:ℝ)/2) ≤ Real.log (crossoverCutoffSize g:ℝ) :=
    Real.log_le_log (by positivity) hK
  rw [Real.log_div hg₀.ne' (by norm_num : (2:ℝ)≠0)] at hLog
  have hJ₂ : 2*Real.log 2 ≤ J := (le_max_right _ _).trans hJg
  exact ⟨hK,hA,hFloor.trans hU,by dsimp [J] at hJ₂; linarith only [hLog,hJ₂]⟩

theorem crossover_cutoff_size_tendsto : Tendsto (fun g => (crossoverCutoffSize g:ℝ)) atTop atTop :=
  tendsto_atTop_mono' atTop (crossover_cutoff_size_bounds.mono (fun _ h => h.1))
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<2))

/-- Uniform upper bound for the true (S/g^2) at the positive cubic
crossover, reusing the already proved physical fourth-power scale. -/
private theorem crossover_S_le_genus_sq (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop, denseS P g (n g) ≤ C * (g:ℝ)^2 := by
  let B := denseSLeadingConstant^4*c^3
  have hB₀ : 0 ≤ B := mul_nonneg (pow_nonneg denseSLeadingConstant_pos.le _) (pow_nonneg hc.le _)
  let C := Real.sqrt (Real.sqrt (B+1))
  have hc₀ : 0 < C := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hC4 : C^4=B+1 := by
    dsimp only [C]
    rw [show Real.sqrt (Real.sqrt (B+1))^4=(Real.sqrt (Real.sqrt (B+1))^2)^2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by linarith)]
  have h := (actual_S_fourth_scale P n hn).mul (hcubic.pow 3)
  refine ⟨C,hc₀,?_⟩
  filter_upwards [h.eventually_lt_const (show B<B+1 by linarith),
    eventually_ge_atTop (1:ℕ),(WP.V5.DenseShifts.dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hg hgen hcusps
  have hgR : 0 < (g:ℝ) := by exact_mod_cast (show 0<g by omega)
  have hnR : 0 < (n g:ℝ) := by exact_mod_cast (show 0<n g by omega)
  have he : (denseS P g (n g)^4*(g:ℝ)/(n g:ℝ)^3) * ((n g:ℝ)/(g:ℝ)^3)^3 =
      denseS P g (n g)^4 / ((g:ℝ)^2)^4 := by
    field_simp [hgR.ne',hnR.ne']
  change (denseS P g (n g)^4*(g:ℝ)/(n g:ℝ)^3) * ((n g:ℝ)/(g:ℝ)^3)^3 < B+1 at hg
  rw [he,div_lt_iff₀ (by positivity)] at hg
  have hgt : denseS P g (n g)^4 < (C*(g:ℝ)^2)^4 := by
    rw [mul_pow,hC4]
    exact hg
  by_contra hbad
  exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) (lt_of_not_ge hbad).le _)) hgt

/-- A fixed number of selected cubic-window caps occupy a vanishing
fraction of the surface, using the actual floor and the cubic rate. -/
theorem crossover_cutoff_area_fraction_zero (n : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c)) :
    Tendsto (fun g => (crossoverCutoffSize g:ℝ)/(n g:ℝ)) atTop (𝓝 0) := by
  have h1 := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have h2 := hcubic.inv₀ hc.ne'
  have ht := h1.mul h2
  rw [zero_mul] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [crossover_cutoff_size_bounds,eventually_ge_atTop (1:ℕ),
    (hcubic.eventually (eventually_gt_nhds hc))] with g hg hg₀ hN
  have hgR : 0 < (g:ℝ) := by exact_mod_cast (show 0<g by omega)
  have hnR : 0 < (n g:ℝ) := by
    by_contra! hn
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn (by positivity))) hN
  change (crossoverCutoffSize g:ℝ)/(n g:ℝ) ≤ (g:ℝ)⁻¹ * ((n g:ℝ)/(g:ℝ)^3)⁻¹
  have he : (g:ℝ)⁻¹ * ((n g:ℝ)/(g:ℝ)^3)⁻¹=(g:ℝ)^2/(n g:ℝ) := by
    field_simp [hgR.ne',hnR.ne']
  rw [he]
  exact div_le_div_of_nonneg_right hg.2.2.1 hnR.le

/-- The paper's exact cubic min–max schedule retains both named powers
after multiplying by (S/k_0), and controls the small opening scale. -/
theorem crossover_trial_energy_powers (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g : ℕ in atTop,
      let J := Real.log (g:ℝ)
      let L := crossoverCapLength g
      let Y := crossoverTileThreshold g+2+b⁻¹
      0 ≤ denseS P g (n g)/(crossoverCutoffSize g:ℝ) *
        ((Real.log (crossoverCutoffSize g:ℝ))⁻¹+ L^2*Y) ∧
      denseS P g (n g)/(crossoverCutoffSize g:ℝ) *
        ((Real.log (crossoverCutoffSize g:ℝ))⁻¹+ L^2*Y) ≤ C*(J^(-1/5:ℝ)+J^(-1/10:ℝ)) ∧
      0 ≤ L*Y ∧ L*Y ≤ (3+b⁻¹)*J^(-2/5:ℝ) := by
  obtain ⟨K,hK,hKS⟩ := crossover_S_le_genus_sq P n hn c hc hcubic
  let C := (4+2*(3+b⁻¹))*K
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [crossover_cutoff_size_bounds,hKS,log_genus_tendsto.eventually_ge_atTop 1,
    eventually_ge_atTop (4:ℕ)] with g hBand hS hJg hg
  let J := Real.log (g:ℝ)
  let L := crossoverCapLength g
  let H := crossoverTileThreshold g
  let Y := H+2+b⁻¹
  let k : ℝ := crossoverCutoffSize g
  let S := denseS P g (n g)
  have hJ : 1 ≤ J := hJg
  have hJp : 0 < J := zero_lt_one.trans_le hJ
  have hgR : 0 < (g:ℝ) := by exact_mod_cast (show 0<g by omega)
  have hk₀ : 0 < k := (half_pos hgR).trans_le hBand.1
  have hLog : J/2 ≤ Real.log k := hBand.2.2.2
  have hLog₀ : 0 < Real.log k := (half_pos hJp).trans_le hLog
  have hH : 1 ≤ H := Real.one_le_rpow hJ (by norm_num)
  have hLp : 0 < L := Real.rpow_pos_of_pos hJp _
  have hYp : 0 < Y := by dsimp [Y]; positivity
  have hY : Y ≤ (3+b⁻¹)*H := by
    have h := mul_le_mul_of_nonneg_left hH (show 0 ≤ 2+b⁻¹ by positivity)
    dsimp [Y]
    linarith
  have hDen : 0 < (g:ℝ)^2 * J^(-4/5:ℝ)/2 := by positivity
  have hRatio : S/k ≤ 2*K*J^(4/5:ℝ) := by
    have h := div_le_div_of_nonneg_right hS hk₀.le
    refine h.trans ((div_le_div_of_nonneg_left (by positivity : 0 ≤ K*(g:ℝ)^2) hDen hBand.2.1).trans_eq ?_)
    rw [show (-4/5:ℝ)= -(4/5) by ring,Real.rpow_neg hJp.le]
    field_simp [hgR.ne',(Real.rpow_pos_of_pos hJp (4/5)).ne']
  have hInv : (Real.log k)⁻¹ ≤ 2*J⁻¹ := by
    have h := one_div_le_one_div_of_le (half_pos hJp) hLog
    rw [one_div,one_div,inv_div] at h
    simpa only [div_eq_mul_inv] using h
  have hOpenSmall : L*Y ≤ (3+b⁻¹)*J^(-2/5:ℝ) := by
    apply (mul_le_mul_of_nonneg_left hY hLp.le).trans_eq
    change J^(-1/2:ℝ)*((3+b⁻¹)*J^(1/10:ℝ)) = _
    rw [show (-2/5:ℝ)=(-1/2)+(1/10) by ring,Real.rpow_add hJp]
    ring
  have hLsq : L^2 = J^(-1:ℝ) := by
    change (J^(-1/2:ℝ))^2 = J^(-1:ℝ)
    rw [←Real.rpow_natCast,←Real.rpow_mul hJp.le]
    norm_num
  have hE : L^2*Y ≤ (3+b⁻¹)*J^(-9/10:ℝ) := by
    rw [hLsq]
    apply (mul_le_mul_of_nonneg_left hY (Real.rpow_nonneg hJp.le _)).trans_eq
    change J^(-1:ℝ)*((3+b⁻¹)*J^(1/10:ℝ)) = _
    rw [show (-9/10:ℝ)=(-1)+(1/10) by ring,Real.rpow_add hJp]
    ring
  have hfirst : J^(4/5:ℝ)*J⁻¹ = J^(-1/5:ℝ) := by
    rw [←Real.rpow_neg_one,←Real.rpow_add hJp]
    norm_num
  have hsecond : J^(4/5:ℝ)*J^(-9/10:ℝ) = J^(-1/10:ℝ) := by
    rw [←Real.rpow_add hJp]
    norm_num
  change 0 ≤ S/k*((Real.log k)⁻¹+L^2*Y) ∧
    S/k*((Real.log k)⁻¹+L^2*Y) ≤ C*(J^(-1/5:ℝ)+J^(-1/10:ℝ)) ∧
    0 ≤ L*Y ∧ L*Y ≤ (3+b⁻¹)*J^(-2/5:ℝ)
  have hS₀ : 0 ≤ S := Real.sqrt_nonneg _
  have hEnergy₀ : 0 ≤ (Real.log k)⁻¹+L^2*Y := by positivity
  refine ⟨mul_nonneg (div_nonneg hS₀ hk₀.le) hEnergy₀,?_,by positivity,hOpenSmall⟩
  calc
    _ ≤ (2*K*J^(4/5:ℝ))*(2*J⁻¹+(3+b⁻¹)*J^(-9/10:ℝ)) :=
      mul_le_mul hRatio (add_le_add hInv hE) hEnergy₀ (by positivity)
    _ = 4*K*J^(-1/5:ℝ)+2*K*(3+b⁻¹)*J^(-1/10:ℝ) := by
      rw [←hfirst,←hsecond]
      ring
    _ ≤ _ := by
      have ha := mul_nonneg (show 0≤2*K*(3+b⁻¹) by positivity) (Real.rpow_nonneg hJp.le (-1/5))
      have hb' := mul_nonneg (show 0≤4*K by positivity) (Real.rpow_nonneg hJp.le (-1/10))
      dsimp only [C]
      nlinarith only [ha,hb']

/-- Every deterministic term used in the original cubic selection and
min–max goes to zero at the physical window, including the two named
scaled energies. -/
theorem crossover_trial_scales_vanish (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (b : ℝ) (hb : 0 < b) :
    let K := fun g => (crossoverCutoffSize g:ℝ)
    let L := crossoverCapLength
    let Y := fun g => crossoverTileThreshold g+2+b⁻¹
    Tendsto (fun g => K g^(-1/6:ℝ)*Real.log (K g)) atTop (𝓝 0) ∧
      Tendsto (fun g => Real.sqrt (K g)/K g) atTop (𝓝 0) ∧
      Tendsto (fun g => L g*Y g) atTop (𝓝 0) ∧
      Tendsto (fun g => ((Real.log (K g))⁻¹+L g^2*Y g)/K g) atTop (𝓝 0) ∧
      Tendsto (fun g => denseS P g (n g)/K g*((Real.log (K g))⁻¹+L g^2*Y g)) atTop (𝓝 0) := by
  let K := fun g => (crossoverCutoffSize g:ℝ)
  let L := crossoverCapLength
  let Y := fun g => crossoverTileThreshold g+2+b⁻¹
  obtain ⟨C,_,hC⟩ := crossover_trial_energy_powers P n hn c hc hcubic b hb
  have hK : Tendsto K atTop atTop := crossover_cutoff_size_tendsto
  have hFail : Tendsto (fun g => K g^(-1/6:ℝ)*Real.log (K g)) atTop (𝓝 0) := by
    apply ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/6)).tendsto_div_nhds_zero.comp hK).congr'
    filter_upwards [hK.eventually_ge_atTop 1] with g hg
    simp only [Function.comp_apply,show (-1/6:ℝ)= -(1/6) by ring,Real.rpow_neg (zero_le_one.trans hg),
      div_eq_mul_inv,mul_comm]
  have hArea : Tendsto (fun g => Real.sqrt (K g)/K g) atTop (𝓝 0) := by
    apply (Real.tendsto_sqrt_atTop.comp hK).inv_tendsto_atTop.congr'
    filter_upwards [hK.eventually_ge_atTop 1] with g hg
    change (Real.sqrt (K g))⁻¹=Real.sqrt (K g)/K g
    symm
    have hp := zero_lt_one.trans_le hg
    apply (div_eq_iff hp.ne').mpr
    have he : Real.sqrt (K g) = (Real.sqrt (K g))⁻¹*(Real.sqrt (K g))^2 := by
      field_simp [(Real.sqrt_pos.mpr hp).ne']
    simpa only [Real.sq_sqrt hp.le] using he
  have hz (r : ℝ) (hr : 0<r) :
      Tendsto (fun g : ℕ => (Real.log (g:ℝ))^(-r)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hr).comp log_genus_tendsto
  have hUpperOpen := (hz (2/5) (by norm_num)).const_mul (3+b⁻¹)
  rw [mul_zero,show (-(2/5):ℝ)= -2/5 by ring] at hUpperOpen
  have hLY : Tendsto (fun g => L g*Y g) atTop (𝓝 0) :=
    squeeze_zero' (hC.mono fun _ h => h.2.2.1) (hC.mono fun _ h => h.2.2.2) hUpperOpen
  have hL : Tendsto L atTop (𝓝 0) := by
    have hh := hz (1/2) (by norm_num)
    rw [show (-(1/2):ℝ)= -1/2 by ring] at hh
    exact hh
  have hOpen := hL.mul hLY
  have hOpen' : Tendsto (fun g=>L g^2*Y g) atTop (𝓝 0) := by
    rw [zero_mul] at hOpen
    simpa only [pow_two,mul_assoc] using hOpen
  have hLocal := ((Real.tendsto_log_atTop.comp hK).inv_tendsto_atTop.add hOpen').mul hK.inv_tendsto_atTop
  have hLocal' : Tendsto (fun g => ((Real.log (K g))⁻¹+L g^2*Y g)/K g) atTop (𝓝 0) := by
    simpa only [zero_add,zero_mul,div_eq_mul_inv,Pi.inv_apply,Function.comp_apply] using hLocal
  have hUpper := ((hz (1/5) (by norm_num)).add (hz (1/10) (by norm_num))).const_mul C
  rw [zero_add,mul_zero,show (-(1/5):ℝ)= -1/5 by ring,
    show (-(1/10):ℝ)= -1/10 by ring] at hUpper
  have hScaled : Tendsto (fun g => denseS P g (n g)/K g*((Real.log (K g))⁻¹+L g^2*Y g))
      atTop (𝓝 0) := squeeze_zero' (hC.mono fun _ h => h.1) (hC.mono fun _ h => h.2.1) hUpper
  exact ⟨hFail,hArea,hLY,hLocal',hScaled⟩

end WP.V5.DenseGeometry
