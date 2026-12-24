import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapPhysicalMoments
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SpherePositiveBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The original one-cap expectation of (P.4) in the shrinking cubic
crossover band. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

namespace WP.V5.DenseCapCount
open WP WP.External WP.Analysis WP.RandomGeometry
open WP.V5.DenseGeometry WP.V5.DenseGeometry.SphereVolume
open WP.V5.DenseShifts WP.V5.DenseScales WP.V5.EndpointWaists

/-- The two-sided power law of the actual critical genus-zero cap weights.
The coefficient is the original real inverse Bessel coefficient. -/
theorem critical_cap_weight_power_bounds (P : PsiTheory) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j : ℕ,
      c * (((j:ℝ)+1)^(-5/2:ℝ)) ≤ generalPlanarTypeWeight P (j+2) xCritical ∧
      generalPlanarTypeWeight P (j+2) xCritical ≤ C * (((j:ℝ)+1)^(-5/2:ℝ)) := by
  have hx : 0 < xCritical := critical_x_pos
  let f := fun j : ℕ => realCoeff (PositiveConvolution.planarInverse P) (j+1) *
    xCritical^(j+1) / Real.rpow ((j:ℝ)+1) (-3/2)
  have hf : Tendsto f atTop (𝓝 (Real.pi^2*WP.V5.Brownian.coefficientConstant)) := by
    simpa only [f,Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (planar_coefficient_limit P).comp (tendsto_add_atTop_nat 1)
  have hfp (j : ℕ) : 0 < f j := by
    have hq : 0 < volumeModel P 0 (j+3) :=
      diagonal_volume_pos_nonempty P 0 _ (by omega) (by unfold Stable; omega)
    rw [planar_volume_coefficient] at hq
    have hp : 0 < physicalP := by unfold physicalP; positivity
    have hc := pos_of_mul_pos_right hq (by positivity : 0 ≤ physicalP^j*((j+1).factorial:ℝ))
    dsimp only [f]
    exact div_pos (mul_pos hc (pow_pos hx _)) (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨c,C,hc,hC,hfB⟩ := positive_sequence_bounds f _
    (mul_pos (by positivity) WP.V5.Brownian.BC.CoefficientRoot.coefficientConstant_positive) hfp hf
  refine ⟨c/xCritical,2*C/xCritical,div_pos hc hx,by positivity,?_⟩
  intro j
  let u := (j:ℝ)+1
  let v := (j:ℝ)+2
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hm : u^(-3/2:ℝ) = u*(u^(-5/2:ℝ)) := by
    calc
      _ = u^((1:ℝ)+(-5/2)) := by norm_num
      _ = _ := by rw [Real.rpow_add hu, Real.rpow_one]
  have hWeight : generalPlanarTypeWeight P (j+2) xCritical =
      (2/xCritical)*f j*(u/v)*(u^(-5/2:ℝ)) := by
    rw [general_planar_type_weight_formula P _ (by omega),
      show j+2+1=j+3 by omega,planar_volume_coefficient]
    have hF : ((j+2).factorial:ℝ) = v*((j+1).factorial:ℝ) := by
      rw [show j+2=j+1+1 by omega,Nat.factorial_succ,Nat.cast_mul]
      congr 1
      dsimp only [v]
      push_cast
      ring
    have hP : physicalP ≠ 0 := by unfold physicalP; positivity
    have hfac : ((j+1).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (j+1)
    rw [hF,show j+2-2=j by omega,← physicalP]
    have heq : f j*(u^(-3/2:ℝ)) =
        realCoeff (PositiveConvolution.planarInverse P) (j+1)*xCritical^(j+1) :=
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hu _).ne'
    rw [hm] at heq
    calc
      _ = (2/xCritical) *
          (realCoeff (PositiveConvolution.planarInverse P) (j+1)*xCritical^(j+1))/v := by
        rw [pow_succ, div_pow]
        field_simp [hP,hx.ne',hv.ne',hfac]
      _ = _ := by rw [← heq]; ring
  have huLo : (1/2:ℝ) ≤ u/v := by
    apply (le_div_iff₀ hv).mpr
    dsimp only [u,v]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have huHi : u/v ≤ 1 := (div_le_one hv).mpr (by dsimp [u,v]; linarith)
  have hp := (Real.rpow_pos_of_pos hu (-5/2:ℝ)).le
  obtain ⟨hLo,hHi⟩ := hfB j
  rw [hWeight]
  change _ * (u^(-5/2:ℝ)) ≤ _ ∧ _ ≤ _ * (u^(-5/2:ℝ))
  constructor
  · apply mul_le_mul_of_nonneg_right _ hp
    calc
      _ = (2/xCritical)*c*(1/2) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hLo (by positivity)) huLo
        (by norm_num) (mul_nonneg (div_nonneg (by norm_num) hx.le) (hfp j).le)
  · apply mul_le_mul_of_nonneg_right _ hp
    calc
      _ ≤ (2/xCritical)*C*1 := mul_le_mul (mul_le_mul_of_nonneg_left hHi (by positivity)) huHi
        (div_nonneg hu.le hv.le) (mul_nonneg (div_nonneg (by norm_num) hx.le) hC.le)
      _ = _ := by ring

private def crossoverScale (g : ℕ) : ℝ :=
  (g:ℝ)^2 * Real.rpow (Real.log (g:ℝ)) (-4/5)

private theorem crossover_log_atTop :
    Tendsto (fun g : ℕ => Real.log (g:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem crossoverScale_eventually :
    ∀ᶠ g in atTop, 4 ≤ crossoverScale g := by
  filter_upwards [crossover_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (4:ℕ)] with g hLg hg
  have hgR : (4:ℝ) ≤ g := by exact_mod_cast hg
  have hg₀ : (0:ℝ) < g := by linarith
  have hL₀ : 0 < Real.log (g:ℝ) := by linarith
  have hPower := Real.rpow_le_rpow_of_exponent_le hLg (by norm_num : (-1:ℝ) ≤ -4/5)
  rw [Real.rpow_neg_one] at hPower
  have hDiv : (g:ℝ) ≤ (g:ℝ)^2/(Real.log (g:ℝ)) := by
    rw [le_div_iff₀ hL₀]
    nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hg₀) hg₀.le]
  exact hgR.trans (hDiv.trans (by
    simpa only [crossoverScale,div_eq_mul_inv,Real.rpow_eq_pow] using
      mul_le_mul_of_nonneg_left hPower (sq_nonneg (g:ℝ))))

private theorem epsilon_crossoverScale_zero (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c)) :
    Tendsto (fun g => denseEpsilon g (n g)*crossoverScale g) atTop (𝓝 0) := by
  have hε := (actual_epsilon_cusp_genus_ratio n hn).div hCubic hc.ne'
  have hε' : Tendsto (fun g => denseEpsilon g (n g)*(g:ℝ)^2)
      atTop (𝓝 ((5/2:ℝ)/c)) := by
    apply hε.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
      with g hg hng
    have hgR : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
    have hnR : (0:ℝ)<n g := by exact_mod_cast (show 0<n g by omega)
    simp only [Pi.div_apply]
    field_simp [hgR.ne',hnR.ne']
  have hLogPow := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<4/5)).comp crossover_log_atTop
  have h := hε'.mul hLogPow
  simpa only [Function.comp_def,crossoverScale,mul_zero,mul_assoc,neg_div,Real.rpow_eq_pow] using h

private theorem crossover_band_card (g : ℕ) (hA : 4 ≤ crossoverScale g) :
    (crossoverCapBand g).card = ⌊crossoverScale g⌋₊+1 := by
  let K := ⌊crossoverScale g⌋₊
  have hK : 2 ≤ K := by
    have h := Nat.lt_floor_add_one (crossoverScale g)
    by_contra! hn
    have hC : (K:ℝ) < 2 := by exact_mod_cast hn
    change crossoverScale g < (K:ℝ)+1 at h
    linarith
  have h : crossoverCapBand g = Finset.Icc (K-2) (2*K-2) := by
    ext j
    simp only [crossoverCapBand,Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    change (j < 2*K+1 ∧ K ≤ j+2 ∧ j+2 ≤ 2*K) ↔ _
    omega
  rw [h,Nat.card_Icc]
  change 2*K-2+1-(K-2)=K+1
  omega

private theorem crossover_band_weight_sum (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ g in atTop,
        a * (crossoverScale g)^(-3/2:ℝ) ≤
          ∑ j ∈ crossoverCapBand g, generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g)) ∧
        (∑ j ∈ crossoverCapBand g, generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g))) ≤
          b * (crossoverScale g)^(-3/2:ℝ) := by
  obtain ⟨a,b,ha,hb,hWeight⟩ := critical_cap_weight_power_bounds P
  let a' := (a/2)*((2:ℝ)^(-5/2:ℝ))
  let b' := b*((1/4:ℝ)^(-5/2:ℝ))
  have ha' : 0 < a' := by dsimp only [a']; positivity
  have hb' : 0 < b' := by dsimp only [b']; positivity
  refine ⟨a'/2,2*b',by positivity,by positivity,?_⟩
  filter_upwards [crossoverScale_eventually,
    (epsilon_crossoverScale_zero n hn c hc hCubic).eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hA hEA hg hn₂
  let A := crossoverScale g
  let K := ⌊A⌋₊
  let ε := denseEpsilon g (n g)
  have hA₀ : 0 < A := by dsimp [A]; linarith
  have hKle : (K:ℝ) ≤ A := Nat.floor_le hA₀.le
  have hKadd : A < (K:ℝ)+1 := Nat.lt_floor_add_one A
  have hε := (dense_parameters_positive P g (n g) hg hn₂).2.1
  have he₁ : ε ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ A by dsimp [A]; linarith) hε.le
    change ε * A < 1/4 at hEA
    linarith
  have hTilt : primitiveSaddleX g (n g) = xCritical*(1-ε) := by
    dsimp only [ε,denseEpsilon]
    field_simp [critical_x_pos.ne']
    ring
  have hEach (j : ℕ) (hj : j ∈ crossoverCapBand g) :
      a' * A^(-5/2:ℝ) ≤ generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g)) ∧
      generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g)) ≤ b' * A^(-5/2:ℝ) := by
    obtain ⟨_,hjK,hKj⟩ := Finset.mem_filter.mp hj
    change K ≤ j+2 at hjK
    change j+2 ≤ 2*K at hKj
    have hJK : (K:ℝ) ≤ (j:ℝ)+2 := by exact_mod_cast hjK
    have hKJ : (j:ℝ)+2 ≤ 2*(K:ℝ) := by exact_mod_cast hKj
    have hLow : (1/4:ℝ)*A ≤ (j:ℝ)+1 := by dsimp [A] at *; linarith
    have hHigh : (j:ℝ)+1 ≤ 2*A := by linarith
    have hE : (j:ℝ)*ε ≤ 1/2 := by
      have hh := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ 2*A by linarith) hε.le
      change ε * A < 1/4 at hEA
      nlinarith only [hh,hEA]
    have hBern := one_add_mul_le_pow (show (-2:ℝ)≤ -ε by linarith) j
    have hLoTilt : (1/2:ℝ) ≤ (1-ε)^j := by rw [sub_eq_add_neg]; nlinarith only [hE,hBern]
    have hHiTilt : (1-ε)^j ≤ 1 := pow_le_one₀ (sub_nonneg.mpr he₁)
      (by have := hε.le; change 0 ≤ ε at this; linarith)
    have hW_eq : generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g)) =
        generalPlanarTypeWeight P (j+2) xCritical*(1-ε)^j := by
      rw [general_planar_type_weight_add_two,general_planar_type_weight_add_two,hTilt,mul_pow]
      ring
    have hPowLo := Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<(j:ℝ)+1 by positivity)
      hHigh (by norm_num : (-5/2:ℝ) ≤ 0)
    have hPowHi := Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<(1/4:ℝ)*A by positivity)
      hLow (by norm_num : (-5/2:ℝ) ≤ 0)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hA₀.le] at hPowLo
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤1/4) hA₀.le] at hPowHi
    obtain ⟨hW₁,hW₂⟩ := hWeight j
    have hp : 0 < ((j:ℝ)+1)^(-5/2:ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have hW₀ := (mul_pos ha hp).le.trans hW₁
    rw [hW_eq]
    constructor
    · calc
        _ = (a/2)*((2:ℝ)^(-5/2:ℝ)*A^(-5/2:ℝ)) := by dsimp [a']; ring
        _ ≤ (a/2)*((j:ℝ)+1)^(-5/2:ℝ) := mul_le_mul_of_nonneg_left hPowLo (by positivity)
        _ = (a*(((j:ℝ)+1)^(-5/2:ℝ)))*(1/2) := by ring
        _ ≤ _ := mul_le_mul hW₁ hLoTilt (by norm_num) hW₀
    · calc
        _ ≤ (b*(((j:ℝ)+1)^(-5/2:ℝ)))*1 := mul_le_mul hW₂ hHiTilt
          (by positivity) (mul_nonneg hb.le hp.le)
        _ ≤ b*((1/4:ℝ)^(-5/2:ℝ)*A^(-5/2:ℝ)) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left hPowHi hb.le
        _ = _ := by dsimp [b']; ring
  have hCard : ((crossoverCapBand g).card:ℝ) = (K:ℝ)+1 := by
    rw [crossover_band_card g hA,Nat.cast_add,Nat.cast_one]
  have hA₄ : 4 ≤ A := hA
  have hScale : A*A^(-5/2:ℝ) = A^(-3/2:ℝ) := by
    calc
      _ = A^((1:ℝ)+(-5/2)) := by rw [Real.rpow_add hA₀,Real.rpow_one]
      _ = _ := by norm_num
  constructor
  · calc
      _ = (A/2)*(a'*A^(-5/2:ℝ)) := by rw [←hScale]; ring
      _ ≤ ((crossoverCapBand g).card:ℝ)*(a'*A^(-5/2:ℝ)) :=
        mul_le_mul_of_nonneg_right (by rw [hCard]; linarith) (by positivity)
      _ = ∑ _j ∈ crossoverCapBand g, a'*A^(-5/2:ℝ) := by
        rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj => (hEach j hj).1
  · calc
      _ ≤ ∑ _j ∈ crossoverCapBand g, b'*A^(-5/2:ℝ) :=
        Finset.sum_le_sum fun j hj => (hEach j hj).2
      _ = ((crossoverCapBand g).card:ℝ)*(b'*A^(-5/2:ℝ)) := by
        rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (2*A)*(b'*A^(-5/2:ℝ)) :=
        mul_le_mul_of_nonneg_right (by rw [hCard]; linarith) (by positivity)
      _ = _ := by rw [←hScale]; ring

/-- The finite intensity in the relative first and second moment formulas. -/
def crossoverCapIntensity (P : PsiTheory) (g n : ℕ) : ℝ :=
  ∑ j ∈ crossoverCapBand g, denseQ g n*(crossoverCapLength g)^2*
    generalPlanarTypeWeight P (j+2) (primitiveSaddleX g n)

private theorem crossover_factorization (g n : ℕ) (hg : (0:ℝ)<g)
    (hL : 0 < Real.log (g:ℝ)) :
    denseQ g n*(crossoverCapLength g)^2*(crossoverScale g)^(-3/2:ℝ) =
      (denseQ g n/(g:ℝ)^3)*(Real.log (g:ℝ))^(1/5:ℝ) := by
  let J := Real.log (g:ℝ)
  change denseQ g n*(Real.rpow J (-1/2))^2*
      ((g:ℝ)^2 * Real.rpow J (-4/5))^(-3/2:ℝ) =
    (denseQ g n/(g:ℝ)^3)*J^(1/5:ℝ)
  simp only [Real.rpow_eq_pow]
  have hJ : 0 < J := hL
  have hSq : (J^(-1/2:ℝ))^2 = J⁻¹ := by
    rw [← Real.rpow_mul_natCast hJ.le]
    norm_num [Real.rpow_neg_one]
  have hGenus : ((g:ℝ)^2)^(-3/2:ℝ) = ((g:ℝ)^3)⁻¹ := by
    rw [← Real.rpow_natCast_mul hg.le]
    push_cast
    rw [show (2:ℝ)*(-3/2) = -3 by norm_num,Real.rpow_neg hg.le]
    change (((g:ℝ)^((3:ℕ):ℝ)))⁻¹ = ((g:ℝ)^3)⁻¹
    rw [Real.rpow_natCast]
  have hLogPower : (J^(-4/5:ℝ))^(-3/2:ℝ) = J^(6/5:ℝ) := by
    rw [← Real.rpow_mul hJ.le]
    congr 1
    norm_num
  have hCombine : J⁻¹ * J^(6/5:ℝ) = J^(1/5:ℝ) := by
    rw [← Real.rpow_neg_one J,← Real.rpow_add hJ]
    congr 1
    norm_num
  rw [hSq,Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hJ.le _),hGenus,hLogPower]
  rw [div_eq_mul_inv,←hCombine]
  ring

/-- The original (P.4) model intensity has order `(log g)^(1/5)` at
positive finite cubic density, using the genuine planar WP coefficients. -/
theorem original_crossover_caps_intensity_growth (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ g : ℕ in atTop, a*(Real.log (g:ℝ))^(1/5:ℝ) ≤ crossoverCapIntensity P g (n g) ∧
        crossoverCapIntensity P g (n g) ≤ b*(Real.log (g:ℝ))^(1/5:ℝ) := by
  obtain ⟨a,b,ha,hb,hW⟩ := crossover_band_weight_sum P n hn c hc hCubic
  let D := (xCritical/(4*physicalP))*c
  have hD : 0 < D := by
    have hp : 0 < physicalP := by unfold physicalP; positivity
    exact mul_pos (div_pos critical_x_pos (by positivity)) hc
  have hQ := (actual_Q_cusp_ratio n hn).mul hCubic
  have hQ' : Tendsto (fun g => denseQ g (n g)/(g:ℝ)^3) atTop (𝓝 D) := by
    apply hQ.congr'
    filter_upwards [(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hng
    have hnR : (n g:ℝ) ≠ 0 := by exact_mod_cast (show n g≠0 by omega)
    change denseQ g (n g)/(n g:ℝ)*((n g:ℝ)/(g:ℝ)^3) = _
    field_simp
  refine ⟨a*(D/2),b*(2*D),by positivity,by positivity,?_⟩
  filter_upwards [hW,crossover_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2,
    hQ'.eventually_const_lt (show D/2<D by linarith),
    hQ'.eventually_lt_const (show D<2*D by linarith)]
    with g hWg hJ hg hng hQlo hQhi
  have hg₀ : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hJ₀ : 0 < Real.log (g:ℝ) := by linarith
  have hQ₀ := (dense_parameters_positive P g (n g) hg hng).2.2.1
  have hPow : 0 ≤ (Real.log (g:ℝ))^(1/5:ℝ) := Real.rpow_nonneg hJ₀.le _
  have hFac := crossover_factorization g (n g) hg₀ hJ₀
  let QL := denseQ g (n g)*(crossoverCapLength g)^2
  have hQL : 0 ≤ QL := mul_nonneg hQ₀.le (sq_nonneg _)
  have hsum : crossoverCapIntensity P g (n g) = QL *
      ∑ j ∈ crossoverCapBand g, generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g)) := by
    rw [crossoverCapIntensity,Finset.mul_sum]
  rw [hsum]
  constructor
  · calc
      _ ≤ (a*(denseQ g (n g)/(g:ℝ)^3))*(Real.log (g:ℝ))^(1/5:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQlo.le ha.le) hPow
      _ = QL*(a * (crossoverScale g)^(-3/2:ℝ)) := by
        rw [mul_assoc,←hFac]
        dsimp only [QL]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWg.1 hQL
  · calc
      _ ≤ QL*(b * (crossoverScale g)^(-3/2:ℝ)) := mul_le_mul_of_nonneg_left hWg.2 hQL
      _ = b*(denseQ g (n g)*(crossoverCapLength g)^2*(crossoverScale g)^(-3/2:ℝ)) := by
        dsimp only [QL]
        ring
      _ = (b*(denseQ g (n g)/(g:ℝ)^3))*(Real.log (g:ℝ))^(1/5:ℝ) := by
        rw [hFac]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQhi.le hb.le) hPow

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

/-- The literal number of eligible planar caps in (P.4). -/
def originalCrossoverCapCount {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) : ℕ :=
  ∑ j ∈ crossoverCapBand g, H.planarCount X (j+2) (crossoverCapLength g)

include T MI in
/-- The exact one-cap ratio formula for the actual count in (P.4). -/
theorem original_crossover_cap_count_mean_relative (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (e : ℝ) (he : 0 < e) (he₁ : e ≤ 1) :
    ∀ᶠ g in atTop,
      let μ := ∫ X : G.Moduli g (n g) (fun _ => 0), (originalCrossoverCapCount H X : ℝ)
        ∂wpProbability G g (n g)
      (1-e)*crossoverCapIntensity P g (n g) ≤ μ ∧
        μ ≤ (1+e)^2*crossoverCapIntensity P g (n g) := by
  have hL : Tendsto crossoverCapLength atTop (𝓝 0) := by
    change Tendsto (fun g : ℕ => Real.rpow (Real.log (g:ℝ)) (-1/2)) atTop (𝓝 0)
    simpa only [Function.comp_def,Real.rpow_eq_pow,neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp crossover_log_atTop
  have hExp : Tendsto (fun g => Real.exp (crossoverCapLength g)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hL
  filter_upwards [crossover_log_atTop.eventually_ge_atTop 1,crossoverScale_eventually,
    (epsilon_crossoverScale_zero n hn c hc hCubic).eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    dense_window_data n hn 1,dense_shifts_uniform P n hn 1 e he,
    eventually_ge_atTop (2:ℕ),hExp.eventually_lt_const (show 1<1+e by linarith)]
    with g hLg hA hEA hWindow hShifts hg hExpG
  obtain ⟨hg₁,hng,hε,_,hWindow⟩ := hWindow
  let L := crossoverCapLength g
  have hL₀ : 0 ≤ L := Real.rpow_nonneg (zero_le_one.trans hLg) _
  obtain ⟨hx,_,hQ,hM,hS⟩ := dense_parameters_positive P g (n g) hg₁ hng
  let A := crossoverScale g
  let K := ⌊A⌋₊
  have hKle : (K:ℝ) ≤ A := Nat.floor_le (by dsimp [A]; linarith)
  have hSsq : denseS P g (n g)^2 =
      denseQ g (n g)*areaMoment P 2 (primitiveSaddleX g (n g)) :=
    Real.sq_sqrt (mul_pos hQ hM).le
  let w := fun j : ℕ => denseQ g (n g)*L^2*
    generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g))
  let m := fun j : ℕ => ∫ X : G.Moduli g (n g) (fun _ => 0),
    (H.planarCount X (j+2) L : ℝ) ∂wpProbability G g (n g)
  have hEach (j : ℕ) (hj : j ∈ crossoverCapBand g) :
      (1-e)*w j ≤ m j ∧ m j ≤ (1+e)^2*w j := by
    have hJ : j+2 ≤ 2*K := (Finset.mem_filter.mp hj).2.2
    have hJ' : (j:ℝ)+2 ≤ 2*A := (show (j:ℝ)+2 ≤ 2*(K:ℝ) by exact_mod_cast hJ).trans (by linarith)
    have hBound : (j:ℝ)+2 ≤ 1/denseEpsilon g (n g) := by
      apply (le_div_iff₀ hε).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hJ' hε.le,hEA]
    have hjN : j+2 ≤ n g :=
      (hWindow (j+2) (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hBound)).trans (Nat.sub_le _ _)
    have hSh := hShifts (j+1) (by push_cast; linarith)
    have hW : 0 ≤ w j := by
      change 0 ≤ denseQ g (n g)*L^2*generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g))
      apply mul_nonneg (mul_nonneg hQ.le (sq_nonneg _))
      exact general_planar_type_weight_nonneg P _ _ hx.1.le
    let t := L*denseS P g (n g)/((j:ℝ)+1)
    have ht : 0 ≤ t := div_nonneg (mul_nonneg hL₀ hS.le) (by positivity)
    have h1 : 0 < (j:ℝ)+1 := by positivity
    have hRadius : capScoreRadius P g (n g) (j+2) t = L := by
      dsimp only [capScoreRadius,t]
      push_cast
      field_simp [h1.ne',hS.ne']
      ring
    have hNorm : t^2 * denseCapMarkWeight P (primitiveSaddleX g (n g)) j = w j := by
      simp only [t,w,div_pow,mul_pow,hSsq,denseCapMarkWeight]
      field_simp [h1.ne',hM.ne']
    have hMean := original_cap_one_mean_between H T MI g (n g) j hg hjN t ht
    dsimp only at hMean
    rw [hRadius,hNorm] at hMean
    change shiftedRatio P g (n g) (j+1) * w j ≤ m j ∧
      m j ≤ Real.exp L * (shiftedRatio P g (n g) (j+1) * w j) at hMean
    obtain ⟨hShL,hShR⟩ := abs_le.mp hSh
    constructor
    · exact (mul_le_mul_of_nonneg_right (by linarith) hW).trans hMean.1
    · refine hMean.2.trans (show _ ≤ (1+e)*((1+e)*w j) from ?_) |>.trans_eq (by ring)
      exact mul_le_mul hExpG.le (mul_le_mul_of_nonneg_right (by linarith) hW)
        (mul_nonneg (by linarith) hW) (by linarith)
  dsimp only
  have hsum : (∫ X : G.Moduli g (n g) (fun _ => 0), (originalCrossoverCapCount H X : ℝ)
      ∂wpProbability G g (n g)) = ∑ j ∈ crossoverCapBand g, m j := by
    simp_rw [originalCrossoverCapCount,Nat.cast_sum]
    exact integral_finsetSum _ (fun j _ => WP.V5.Stage1.SinglePlanar.single_planar_integrable G T MI hg (j+2) L)
  rw [hsum]
  change (1-e)*(∑ j ∈ crossoverCapBand g, w j) ≤ _ ∧
    _ ≤ (1+e)^2*(∑ j ∈ crossoverCapBand g, w j)
  simp only [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun j hj => (hEach j hj).1),
    Finset.sum_le_sum (fun j hj => (hEach j hj).2)⟩

include T MI in
/-- Original (P.4): the actual mean number of short physical caps in the
original shrinking cubic window grows like `(log g)^(1/5)`. -/
theorem original_crossover_cap_count_mean_growth (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ g in atTop,
        let μ := ∫ X : G.Moduli g (n g) (fun _ => 0), (originalCrossoverCapCount H X : ℝ)
          ∂wpProbability G g (n g)
        a*(Real.log (g:ℝ))^(1/5:ℝ) ≤ μ ∧ μ ≤ b*(Real.log (g:ℝ))^(1/5:ℝ) := by
  obtain ⟨a,b,ha,hb,hW⟩ := original_crossover_caps_intensity_growth P n hn c hc hCubic
  refine ⟨a/2,(3/2)^2*b,by positivity,by positivity,?_⟩
  filter_upwards [hW,original_crossover_cap_count_mean_relative H T MI n hn c hc hCubic
    (1/2) (by norm_num) (by norm_num)] with g hg hμ
  exact ⟨le_trans (by
      convert mul_le_mul_of_nonneg_left hg.1 (by norm_num : 0 ≤ 1-(1/2:ℝ)) using 1
      ring) hμ.1,
    le_trans hμ.2 (by
      convert mul_le_mul_of_nonneg_left hg.2 (by norm_num : 0 ≤ (1+(1/2:ℝ))^2) using 1
      ring)⟩

include T MI in
theorem original_crossover_cap_count_mean_tendsto_atTop (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c)) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0), (originalCrossoverCapCount H X : ℝ)
      ∂wpProbability G g (n g)) atTop atTop := by
  obtain ⟨a,b,ha,hb,hμ⟩ := original_crossover_cap_count_mean_growth H T MI n hn c hc hCubic
  exact tendsto_atTop_mono' _ (hμ.mono (fun g h => h.1))
    (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp crossover_log_atTop).const_mul_atTop ha)

end WP.V5.DenseCapCount
