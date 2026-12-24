import Papers.WP.Proof.Spectral.Chebyshev.Definitions

/-! Coefficient decay and reconstruction for the actual shifted cosine convention. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.Chebyshev.Classical

open MeasureTheory Set
open WP.V5.Task2.CriticalMoving
open scoped Interval

local notation "π" => Real.pi

private theorem negPi_lt_pi : -π < π := by linarith [Real.pi_pos]

private theorem iteratedDeriv_periodic (F : ℝ → ℂ) {T : ℝ}
    (hF : Function.Periodic F T) (r : ℕ) :
    Function.Periodic (iteratedDeriv r F) T := by
  have hshift : (fun x => F (x + T)) = F := funext hF
  intro x
  exact (congrFun (iteratedDeriv_comp_add_const r F T) x).symm.trans
    (congrArg (fun f => iteratedDeriv r f x) hshift)

/-- Integration by parts on a full period, so the two boundary values cancel. -/
private theorem periodic_fourierCoeff_deriv (F : ℝ → ℂ)
    (hF : Function.Periodic F (2 * π)) (hDiff : Differentiable ℝ F)
    (hCont : Continuous (deriv F)) (j : ℕ) (hj : 0 < j) :
    fourierCoeffOn negPi_lt_pi (deriv F) (j : ℤ) =
      (Complex.I * (j : ℂ)) * fourierCoeffOn negPi_lt_pi F (j : ℤ) := by
  have hjZ : (j : ℤ) ≠ 0 := by exact_mod_cast hj.ne'
  have hjC : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have hπC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hEnds := hF (-π)
  rw [show -π + 2 * π = π by ring] at hEnds
  have hParts := fourierCoeffOn_of_hasDerivAt negPi_lt_pi hjZ
    (fun x _ => (hDiff x).hasDerivAt) (hCont.intervalIntegrable (-π) π)
  rw [hParts, hEnds, sub_self, mul_zero, zero_sub]
  push_cast
  field_simp [hπC, hjC, Complex.I_ne_zero] <;> ring

/-- Repeated integration by parts gives one inverse power of frequency per derivative. -/
theorem periodic_fourierCoeff_iteratedDeriv_norm (F : ℝ → ℂ)
    (hF : Function.Periodic F (2 * π)) (hSmooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (r j : ℕ) (hj : 0 < j) :
    (j : ℝ) ^ r * ‖fourierCoeffOn negPi_lt_pi F (j : ℤ)‖ =
      ‖fourierCoeffOn negPi_lt_pi (iteratedDeriv r F) (j : ℤ)‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hDiff := hSmooth.differentiable_iteratedDeriv r (mod_cast ENat.natCast_lt_top r)
    have hCont : Continuous (deriv (iteratedDeriv r F)) := by
      rw [← iteratedDeriv_succ]
      exact hSmooth.continuous_iteratedDeriv (r + 1) (by simp)
    rw [iteratedDeriv_succ,
      periodic_fourierCoeff_deriv _ (iteratedDeriv_periodic F hF r) hDiff hCont j hj,
      Complex.norm_mul, Complex.norm_mul, Complex.norm_I, Complex.norm_natCast, one_mul,
      ← ih, pow_succ]
    ring

private theorem fourierCoeff_norm_le (F : ℝ → ℂ) (j : ℤ) (B : ℝ)
    (hB : ∀ x ∈ Icc (-π) π, ‖F x‖ ≤ B) :
    ‖fourierCoeffOn negPi_lt_pi F j‖ ≤ B := by
  let G : ℝ → ℂ := fun x => fourier (-j) (x : AddCircle (π - -π)) • F x
  have hG (x : ℝ) (hx : x ∈ Ι (-π) π) : ‖G x‖ ≤ B := by
    rw [uIoc_of_le negPi_lt_pi.le] at hx
    have hUnit : ‖fourier (-j) (x : AddCircle (π - -π))‖ = 1 := by
      rw [fourier_apply]
      exact Circle.norm_coe _
    simpa only [G, norm_smul, hUnit, one_mul] using hB x ⟨hx.1.le, hx.2⟩
  have hLen := sub_pos.mpr negPi_lt_pi
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const hG
  rw [abs_of_pos hLen] at hInt
  rw [fourierCoeffOn_eq_integral, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  change (1 / (π - -π)) * ‖∫ x in -π..π, G x‖ ≤ B
  calc
    _ ≤ (1 / (π - -π)) * (B * (π - -π)) :=
      mul_le_mul_of_nonneg_left hInt (by positivity)
    _ = B := by field_simp [hLen.ne'] <;> ring

private theorem fourier_two_pi (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (π - -π)) =
      Complex.exp ((((n : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  have hScale : ((π - -π : ℝ) : ℂ) = 2 * (π : ℂ) := by push_cast; ring
  have hπC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hScale]
  push_cast
  field_simp [hπC] <;> ring

private theorem fourier_re (j : ℕ) (x : ℝ) :
    (fourier (-(j : ℤ)) (x : AddCircle (π - -π))).re =
      Real.cos ((j : ℝ) * x) := by
  rw [fourier_two_pi, Complex.exp_re]
  simp [Complex.mul_re, Complex.mul_im, Real.cos_neg]

/-- The real part over a symmetric full period equals the normalized half-period cosine integral. -/
theorem even_cosine_integral_eq_fourierCoeff_re (g : ℝ → ℝ)
    (hg : Continuous g) (hEven : Function.Even g) (j : ℕ) :
    (fourierCoeffOn negPi_lt_pi (fun x => (g x : ℂ)) (j : ℤ)).re =
      (1 / π) * ∫ x in 0..π, g x * Real.cos ((j : ℝ) * x) := by
  let G : ℝ → ℂ := fun x =>
    fourier (-(j : ℤ)) (x : AddCircle (π - -π)) • (g x : ℂ)
  let H : ℝ → ℝ := fun x => g x * Real.cos ((j : ℝ) * x)
  have hgCont : Continuous G :=
    ((map_continuous (fourier (T := π - -π) (-(j : ℤ)))).comp
      (AddCircle.continuous_mk' _)).smul (Complex.continuous_ofReal.comp hg)
  have hH : Continuous H := hg.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hReflect : (∫ x in -π..(0 : ℝ), H x) = ∫ x in (0 : ℝ)..π, H x := by
    have hEvenH : (fun x => H (-x)) = H := by
      funext x
      simp only [H, hEven x, mul_neg, Real.cos_neg]
    simpa only [hEvenH, neg_zero, neg_neg] using
      (intervalIntegral.integral_comp_neg (f := H) (a := (0 : ℝ)) (b := π)).symm
  have hFull := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hH.intervalIntegrable (-π) 0) (hH.intervalIntegrable 0 π)
  have hRe : (∫ x in -π..π, G x).re = ∫ x in -π..π, (G x).re :=
    (intervalIntegral.intervalIntegral_re (hgCont.intervalIntegrable (-π) π)).symm
  have hPointwise : (fun x => (G x).re) = H := by
    funext x
    change ((fourier (-(j : ℤ)) (x : AddCircle (π - -π))) • (g x : ℂ)).re =
      g x * Real.cos ((j : ℝ) * x)
    rw [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, fourier_re, mul_comm]
  rw [fourierCoeffOn_eq_integral]
  change ((1 / (π - -π)) • (∫ x in -π..π, G x)).re = _
  rw [Complex.smul_re, hRe, hPointwise, ← hFull, hReflect, smul_eq_mul]
  field_simp [Real.pi_ne_zero] <;> ring

private def shiftedCos (a : ℝ) (x : ℝ) : ℝ := a * (1 + Real.cos x) / 2

private theorem shiftedCos_contDiff (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (shiftedCos a) :=
  (contDiff_const.mul (contDiff_const.add Real.contDiff_cos)).div_const 2

private theorem shiftedCos_mem (a : ℝ) (ha : 0 < a) (x : ℝ) :
    shiftedCos a x ∈ Icc 0 a := by
  dsimp only [shiftedCos]
  constructor
  · exact div_nonneg (mul_nonneg ha.le (by linarith [Real.neg_one_le_cos x])) (by norm_num)
  · nlinarith [mul_nonneg ha.le (sub_nonneg.mpr (Real.cos_le_one x))]

theorem compactDerivativeNorm_ge (a : ℝ) (r : ℕ) (ξ : ℝ → ℝ)
    (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) {i : ℕ} (hi : i ≤ r) {x : ℝ} (hx : x ∈ Icc 0 a) :
    |iteratedDeriv i ξ x| ≤ compactDerivativeNorm a r ξ := by
  let S : ℕ → Set ℝ := fun i => (fun x => |iteratedDeriv i ξ x|) '' Icc 0 a
  have hSets :
      {v : ℝ | ∃ j : ℕ, j ≤ r ∧ ∃ y ∈ Icc 0 a, v = |iteratedDeriv j ξ y|} =
        ⋃ j ∈ (↑(Finset.range (r + 1)) : Set ℕ), S j := by
    ext v
    constructor
    · rintro ⟨j, hj, y, hy, rfl⟩
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj), y, hy, rfl⟩
    · intro hv
      rcases mem_iUnion₂.mp hv with ⟨j, hj, y, hy, rfl⟩
      exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), y, hy, rfl⟩
  rw [compactDerivativeNorm, hSets]
  exact le_csSup ((Finset.finite_toSet _).bddAbove_biUnion.mpr fun j _ =>
    isCompact_Icc.bddAbove_image (hξ.continuous_iteratedDeriv j (by simp)).abs.continuousOn)
    (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi), x, hx, rfl⟩)

private theorem shiftedCos_deriv_le (a : ℝ) (ha : 0 < a) {i : ℕ} (hi : 1 ≤ i) (x : ℝ) :
    ‖iteratedDeriv i (shiftedCos a) x‖ ≤ max 1 (a / 2) ^ i := by
  have hDeriv : iteratedDeriv i (shiftedCos a) x = a / 2 * iteratedDeriv i Real.cos x := by
    have hEq : shiftedCos a = fun x => (a / 2) * (1 + Real.cos x) := by
      funext x
      dsimp only [shiftedCos]
      ring
    rw [hEq, iteratedDeriv_const_mul_field, iteratedDeriv_const_add (f := Real.cos) hi 1]
  rw [hDeriv, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < a / 2)]
  calc
    _ ≤ a / 2 := mul_le_of_le_one_right (by positivity) (Real.abs_iteratedDeriv_cos_le_one i x)
    _ ≤ max 1 (a / 2) := le_max_right _ _
    _ ≤ max 1 (a / 2) ^ i := le_self_pow₀ (le_max_left _ _) (by omega)

private theorem shiftedCos_comp_deriv_le (a : ℝ) (ha : 0 < a) (r : ℕ) (ξ : ℝ → ℝ)
    (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (x : ℝ) :
    ‖iteratedDeriv r (ξ ∘ shiftedCos a) x‖ ≤
      (r.factorial : ℝ) * compactDerivativeNorm a r ξ * max 1 (a / 2) ^ r := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  apply norm_iteratedFDeriv_comp_le hξ (shiftedCos_contDiff a) (by simp) x
  · intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact compactDerivativeNorm_ge a r ξ hξ hi (shiftedCos_mem a ha x)
  · intro i hi _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact shiftedCos_deriv_le a ha hi x

/-- Rapid decay for the literal nonzero shifted Chebyshev coefficients. -/
theorem shiftedChebyshevCoefficient_decay (a : ℝ) (ha : 0 < a) (r : ℕ)
    (ξ : ℝ → ℝ) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (j : ℕ) (hj : 0 < j) :
    (j : ℝ) ^ r * |shiftedChebyshevCoefficient a ξ j| ≤
      2 * ((r.factorial : ℝ) * compactDerivativeNorm a r ξ * max 1 (a / 2) ^ r) := by
  let g : ℝ → ℝ := ξ ∘ shiftedCos a
  let F : ℝ → ℂ := fun x => (g x : ℂ)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hξ.comp (shiftedCos_contDiff a)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := Complex.ofRealCLM.contDiff.comp hg
  have hPeriod : Function.Periodic F (2 * π) := by
    intro x
    simp [F, g, shiftedCos, Real.cos_add_two_pi]
  have hEven : Function.Even g := by
    intro x
    simp [g, shiftedCos]
  have hCoeff : shiftedChebyshevCoefficient a ξ j =
      2 * (fourierCoeffOn negPi_lt_pi F (j : ℤ)).re := by
    rw [even_cosine_integral_eq_fourierCoeff_re g hg.continuous hEven]
    rw [shiftedChebyshevCoefficient, if_neg hj.ne']
    change (2 / π) * (∫ x in 0..π, g x * Real.cos ((j : ℝ) * x)) = _
    ring
  have hBound (x : ℝ) (_ : x ∈ Icc (-π) π) :
      ‖iteratedDeriv r F x‖ ≤
        (r.factorial : ℝ) * compactDerivativeNorm a r ξ * max 1 (a / 2) ^ r := by
    have hIso := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (x := x)
      hg.contDiffAt (i := r) (by simp)
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hIso
    change ‖iteratedDeriv r (Complex.ofRealLI ∘ g) x‖ ≤ _
    rw [hIso]
    exact shiftedCos_comp_deriv_le a ha r ξ hξ x
  have hDecay := periodic_fourierCoeff_iteratedDeriv_norm F hPeriod hF r j hj
  have hFourier := fourierCoeff_norm_le (iteratedDeriv r F) (j : ℤ) _ hBound
  rw [← hDecay] at hFourier
  rw [hCoeff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans hFourier)
    (by norm_num)

private theorem even_fourierCoeff (F : ℝ → ℂ) (hEven : Function.Even F) (n : ℤ) :
    fourierCoeffOn negPi_lt_pi F (-n) = fourierCoeffOn negPi_lt_pi F n := by
  let G : ℝ → ℂ := fun x => fourier (-n) (x : AddCircle (π - -π)) • F x
  have hReflection (x : ℝ) :
      fourier (-(-n)) (x : AddCircle (π - -π)) • F x = G (-x) := by
    dsimp only [G]
    rw [hEven x, fourier_two_pi, fourier_two_pi]
    simp
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  congr 1
  calc
    (∫ x in -π..π, fourier (-(-n)) (x : AddCircle (π - -π)) • F x) =
        ∫ x in -π..π, G (-x) :=
      intervalIntegral.integral_congr fun x _ => hReflection x
    _ = ∫ x in -π..π, G x := by
      simpa only [neg_neg] using (intervalIntegral.integral_comp_neg (f := G)
        (a := -π) (b := π))

private theorem summable_periodic_even_fourierCoeff (F : ℝ → ℂ)
    (hF : Function.Periodic F (2 * π)) (hEven : Function.Even F)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) F) :
    Summable (fun n : ℤ => fourierCoeffOn negPi_lt_pi F n) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (-π) π)).bddAbove_image
    (hSmooth.continuous_iteratedDeriv 2 (by simp)).norm.continuousOn
  have hNat : Summable fun j : ℕ => fourierCoeffOn negPi_lt_pi F (j : ℤ) := by
    apply Summable.of_norm_bounded_eventually_nat
      (((Real.summable_one_div_nat_pow (p := 2)).mpr (by omega)).mul_left B)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with j hj
    have hBound := fourierCoeff_norm_le (iteratedDeriv 2 F) (j : ℤ) B
      (fun x hx => hB ⟨x, hx, rfl⟩)
    rw [← periodic_fourierCoeff_iteratedDeriv_norm F hF hSmooth 2 j (by omega)] at hBound
    have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    rw [mul_one_div]
    exact (le_div_iff₀ (pow_pos hj' 2)).mpr (by simpa only [mul_comm] using hBound)
  exact Summable.of_nat_of_neg hNat
    (hNat.congr (fun j => (even_fourierCoeff F hEven (j : ℤ)).symm))

private theorem fourier_eval_pair_re (z : ℂ) (j : ℤ) (x : ℝ) :
    (z * fourier j (x : AddCircle (π - -π))).re +
      (z * fourier (-j) (x : AddCircle (π - -π))).re =
        2 * z.re * Real.cos ((j : ℝ) * x) := by
  rw [fourier_two_pi, fourier_two_pi]
  simp only [Complex.mul_re, Complex.exp_re, Complex.exp_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    sub_zero, zero_add, mul_one, add_zero, Real.exp_zero, one_mul,
    Int.cast_neg, neg_mul, Real.cos_neg, Real.sin_neg]
  ring

/-- The literal coefficients reconstruct the cosine pullback on the normalized half-period. -/
theorem shiftedChebyshevCoefficient_hasSum_cosine (a : ℝ) (ξ : ℝ → ℝ)
    (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    HasSum (fun j : ℕ => shiftedChebyshevCoefficient a ξ j * Real.cos ((j : ℝ) * θ))
      (ξ (a * (1 + Real.cos θ) / 2)) := by
  let T : ℝ := π - -π
  letI : Fact (0 < T) := ⟨sub_pos.mpr negPi_lt_pi⟩
  let g : ℝ → ℝ := ξ ∘ shiftedCos a
  let F : ℝ → ℂ := fun x => (g x : ℂ)
  let c : ℤ → ℂ := fun n => fourierCoeffOn negPi_lt_pi F n
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hξ.comp (shiftedCos_contDiff a)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := Complex.ofRealCLM.contDiff.comp hg
  have hEven : Function.Even g := by intro x; simp [g, shiftedCos]
  have hEvenF : Function.Even F := fun x => congrArg Complex.ofReal (hEven x)
  have hPeriod : Function.Periodic F (2 * π) := by
    intro x
    simp [F, g, shiftedCos, Real.cos_add_two_pi]
  have hEnd : F (-π) = F (-π + T) := by
    change F (-π) = F (-π + (π - -π))
    rw [show π - -π = 2 * π by ring]
    exact (hPeriod (-π)).symm
  let Fc : C(AddCircle T, ℂ) :=
    ⟨AddCircle.liftIoc T (-π) F,
      AddCircle.liftIoc_continuous hEnd hF.continuous.continuousOn⟩
  have hc (n : ℤ) : fourierCoeff Fc n = c n := rfl
  have hcSummable : Summable (fun n => fourierCoeff Fc n) := by
    simpa only [hc] using summable_periodic_even_fourierCoeff F hPeriod hEvenF hF
  have hL : Fc (θ : AddCircle T) = F θ := by
    change AddCircle.liftIoc T (-π) F (θ : AddCircle T) = F θ
    apply AddCircle.liftIoc_coe_apply
    exact ⟨by linarith [hθ.1, Real.pi_pos], by simpa [T] using hθ.2⟩
  let u : ℤ → ℂ := fun n => c n * fourier n (θ : AddCircle T)
  have hU : HasSum u (F θ) := by
    simpa only [u, hc, hL, smul_eq_mul, mul_comm] using
      (has_pointwise_sum_fourier_series_of_summable (f := Fc) hcSummable (θ : AddCircle T))
  let v : ℤ → ℝ := fun n => (u n).re
  have hV : HasSum v (g θ) := by
    simpa only [v, F, Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hU
  have hCoeff (j : ℕ) :
      shiftedChebyshevCoefficient a ξ j = (if j = 0 then 1 else 2) * (c (j : ℤ)).re := by
    change shiftedChebyshevCoefficient a ξ j =
      (if j = 0 then 1 else 2) * (fourierCoeffOn negPi_lt_pi F (j : ℤ)).re
    rw [even_cosine_integral_eq_fourierCoeff_re g hg.continuous hEven]
    rw [shiftedChebyshevCoefficient]
    change (if j = 0 then 1 / π else 2 / π) *
      (∫ x in 0..π, g x * Real.cos ((j : ℝ) * x)) = _
    split_ifs <;> ring
  let w : ℕ → ℝ := fun j => shiftedChebyshevCoefficient a ξ j * Real.cos ((j : ℝ) * θ)
  have hZero : v 0 = w 0 := by
    dsimp only [v, u, w]
    rw [fourier_zero, mul_one, hCoeff]
    simp
  have hPair (j : ℕ) :
      v (j + 1 : ℕ) + v (-((j + 1 : ℕ) : ℤ)) = w (j + 1) := by
    dsimp only [v, u, w]
    rw [show c (-((j + 1 : ℕ) : ℤ)) = c (j + 1 : ℕ) from even_fourierCoeff F hEvenF _]
    rw [fourier_eval_pair_re, hCoeff, if_neg (Nat.succ_ne_zero j)] <;> push_cast <;> ring
  have hPos : Summable (fun j : ℕ => v ((j + 1 : ℕ) : ℤ)) :=
    hV.summable.comp_injective (fun _ _ h => Nat.add_right_cancel (Int.ofNat.inj h))
  have hNeg : Summable (fun j : ℕ => v (-((j + 1 : ℕ) : ℤ))) :=
    hV.summable.comp_injective
      (fun _ _ h => Nat.add_right_cancel (Int.ofNat.inj (neg_injective h)))
  have hS : Summable w := (summable_nat_add_iff 1).mp ((hPos.add hNeg).congr hPair)
  have hSplit := tsum_int_eq_zero_add_tsum_pnat hV.summable
  change (∑' n : ℤ, v n) = v 0 + (∑' j : ℕ+, v ((j : ℕ) : ℤ)) +
    (∑' j : ℕ+, v (-((j : ℕ) : ℤ))) at hSplit
  rw [hV.tsum_eq,
    tsum_pnat_eq_tsum_succ (f := fun j : ℕ => v (j : ℤ)),
    tsum_pnat_eq_tsum_succ (f := fun j : ℕ => v (-(j : ℤ))),
    add_assoc, ← hPos.tsum_add hNeg] at hSplit
  simp_rw [hPair, hZero] at hSplit
  have hEq : (∑' j, w j) = g θ := hS.tsum_eq_zero_add.trans hSplit.symm
  simpa only [hEq, w, g, shiftedCos, Function.comp_apply] using hS.hasSum

/-- The cosine reconstruction reparametrizes to the literal shifted polynomial basis on [0,a]. -/
theorem shiftedChebyshevCoefficient_hasSum_basis (a : ℝ) (ha : 0 < a) (ξ : ℝ → ℝ)
    (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) {x : ℝ} (hx : x ∈ Icc 0 a) :
    HasSum (fun j : ℕ => shiftedChebyshevCoefficient a ξ j *
      (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (2 * x / a - 1)) (ξ x) := by
  let y := 2 * x / a - 1
  have hy₁ : -1 ≤ y := by
    dsimp only [y]
    linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hx.1) ha.le]
  have hy₂ : y ≤ 1 := by
    dsimp only [y]
    have h : 2 * x / a ≤ 2 := (div_le_iff₀ ha).mpr (by linarith [hx.2])
    linarith
  let θ := Real.arccos y
  have hcos : Real.cos θ = y := Real.cos_arccos hy₁ hy₂
  have harg : a * (1 + Real.cos θ) / 2 = x := by
    rw [hcos]
    dsimp only [y]
    field_simp [ha.ne'] <;> ring
  have hSum := shiftedChebyshevCoefficient_hasSum_cosine a ξ hξ
    (θ := θ) ⟨Real.arccos_nonneg y, Real.arccos_le_pi y⟩
  rw [harg] at hSum
  exact hSum.congr_fun (fun j => by
    rw [← show Real.cos θ = 2 * x / a - 1 from hcos,
      Polynomial.Chebyshev.T_real_cos] <;> push_cast <;> rfl)

end WP.V5.Spectral.Chebyshev.Classical
