import Papers.WP.Proof.Analysis.Painleve.GIKM.CircleBoundaryCauchy
import Mathlib.Analysis.SpecificLimits.Normed

/-! Literal radial Cauchy integrals on the normalized angular parametrization. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex Filter MeasureTheory AddCircle
open scoped Topology ENNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- The normalized angular kernel for evaluation at an interior radius. -/
def insideCircleKernel (r : ℝ) (x y : AddCircle (1 : ℝ)) : ℂ :=
  (1 - (r : ℂ) * fourier 1 x * fourier (-1) y)⁻¹

private lemma norm_fourier_value (j : ℤ) (x : AddCircle (1 : ℝ)) : ‖fourier j x‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private lemma fourier_nat_pow (j : ℤ) (n : ℕ) (x : AddCircle (1 : ℝ)) :
    fourier j x ^ n = fourier ((n : ℤ) * j) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← fourier_add, Nat.cast_succ, add_mul, one_mul]

/-- The literal interior angular kernel expands in the actual nonnegative Fourier modes. -/
theorem hasSum_insideCircleKernel {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (x y : AddCircle (1 : ℝ)) :
    HasSum (fun n : ℕ => ((r ^ n : ℝ) : ℂ) * fourier (n : ℤ) x * fourier (-(n : ℤ)) y)
      (insideCircleKernel r x y) := by
  let Q := (r : ℂ) * fourier 1 x * fourier (-1) y
  have hQ : ‖Q‖ < 1 := by
    change ‖(r : ℂ) * fourier 1 x * fourier (-1) y‖ < 1
    rwa [norm_mul, norm_mul, norm_fourier_value, norm_fourier_value, mul_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₀]
  have h := hasSum_geometric_of_norm_lt_one hQ
  convert h using 1
  · funext n
    change ((r ^ n : ℝ) : ℂ) * fourier (n : ℤ) x * fourier (-(n : ℤ)) y =
      ((r : ℂ) * fourier 1 x * fourier (-1) y) ^ n
    rw [mul_pow, mul_pow, fourier_nat_pow, fourier_nat_pow, mul_one, mul_neg_one, ofReal_pow]
  · rfl

private lemma circleIntegral_eq_tsum_of_expansion {K : AddCircle (1 : ℝ) → ℂ}
    (j : ℕ → ℤ) (A : ℕ → ℂ) (hA : Summable fun n => ‖A n‖)
    (hK : ∀ y, HasSum (fun n => A n * fourier (-(j n)) y) (K y))
    {f : AddCircle (1 : ℝ) → ℂ} (hf : Integrable f haarAddCircle) :
    (∫ y, K y * f y ∂haarAddCircle) = ∑' n, A n * fourierCoeff f (j n) := by
  let F (n : ℕ) (y : AddCircle (1 : ℝ)) := A n * (fourier (-(j n)) y * f y)
  have hF (n : ℕ) : Integrable (F n) haarAddCircle := by
    have h := (hf.fourier_smul (-(j n))).const_mul (A n)
    simpa only [F, smul_eq_mul] using h
  have hFnorm (n : ℕ) (y : AddCircle (1 : ℝ)) : ‖F n y‖ = ‖A n‖ * ‖f y‖ := by
    change ‖A n * (fourier (-(j n)) y * f y)‖ = ‖A n‖ * ‖f y‖
    rw [norm_mul, norm_mul, norm_fourier_value, one_mul]
  have hSum : Summable fun n : ℕ => ∫ y, ‖F n y‖ ∂haarAddCircle := by
    simp_rw [hFnorm, integral_const_mul]
    exact hA.mul_right _
  have hDensity (y : AddCircle (1 : ℝ)) : K y * f y = ∑' n : ℕ, F n y := by
    have h := (hK y).mul_right (f y)
    simpa only [F, mul_assoc] using h.tsum_eq.symm
  calc
    _ = ∫ y, (∑' n : ℕ, F n y) ∂haarAddCircle := by simp_rw [hDensity]
    _ = ∑' n : ℕ, ∫ y, F n y ∂haarAddCircle :=
      (integral_tsum_of_summable_integral_norm hF hSum).symm
    _ = _ := by
      apply tsum_congr
      intro n
      simp only [F, fourierCoeff, smul_eq_mul, integral_const_mul]

/-- The literal inside radial integral has the nonnegative Fourier coefficient expansion
for every integrable circle density. -/
theorem insideCircleIntegral_eq_tsum {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (x : AddCircle (1 : ℝ))
    {f : AddCircle (1 : ℝ) → ℂ} (hf : Integrable f haarAddCircle) :
    (∫ y, insideCircleKernel r x y * f y ∂haarAddCircle) =
      ∑' n : ℕ, ((r ^ n : ℝ) : ℂ) * fourier (n : ℤ) x * fourierCoeff f (n : ℤ) := by
  apply circleIntegral_eq_tsum_of_expansion (fun n => (n : ℤ)) _ _ _ hf
  · simpa only [norm_mul, norm_fourier_value, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hr₀ _)] using summable_geometric_of_lt_one hr₀ hr₁
  · exact hasSum_insideCircleKernel hr₀ hr₁ x

/-- The normalized angular kernel for the reciprocal exterior radius. -/
def outsideCircleKernel (r : ℝ) (x y : AddCircle (1 : ℝ)) : ℂ :=
  (1 - (r : ℂ)⁻¹ * fourier 1 x * fourier (-1) y)⁻¹

private lemma fourier_neg_argument (j : ℤ) (x : AddCircle (1 : ℝ)) :
    fourier j (-x) = fourier (-j) x := by
  rw [fourier_apply, fourier_apply, zsmul_neg, neg_zsmul]

private lemma fourier_mul_neg_index (j : ℤ) (x : AddCircle (1 : ℝ)) :
    fourier j x * fourier (-j) x = 1 := by
  rw [← fourier_add, add_neg_cancel, fourier_zero]

private lemma outsideCircleKernel_eq_inside {r : ℝ} (hr : 0 < r) (x y : AddCircle (1 : ℝ)) :
    outsideCircleKernel r x y =
      (-((r : ℂ) * fourier (-1) x * fourier 1 y)) * insideCircleKernel r (-x) (-y) := by
  let Z := (r : ℂ) * fourier (-1) x * fourier 1 y
  let W := (r : ℂ)⁻¹ * fourier 1 x * fourier (-1) y
  have hrz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hWZ : W * Z = 1 := calc
    _ = ((r : ℂ)⁻¹ * r) * (fourier 1 x * fourier (-1) x) *
        (fourier 1 y * fourier (-1) y) := by dsimp only [W, Z]; ring
    _ = _ := by
      rw [inv_mul_cancel₀ hrz, fourier_mul_neg_index, fourier_mul_neg_index, mul_one, mul_one]
  have hW : W = Z⁻¹ := eq_inv_of_mul_eq_one_left hWZ
  have hZ : Z ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hWZ
    exact zero_ne_one hWZ
  have hD : 1 - Z⁻¹ = -(Z⁻¹ * (1 - Z)) := by
    rw [mul_sub, inv_mul_cancel₀ hZ, mul_one, neg_sub]
  have hInside : insideCircleKernel r (-x) (-y) = (1 - Z)⁻¹ := by
    unfold insideCircleKernel Z
    rw [fourier_neg_argument, fourier_neg_argument, neg_neg]
  change (1 - W)⁻¹ = (-Z) * insideCircleKernel r (-x) (-y)
  rw [hInside, hW, hD, inv_neg, mul_inv, inv_inv, neg_mul]

/-- The literal exterior kernel expands in the strictly negative Fourier modes,
with the sign determined by the same oriented circle. -/
theorem hasSum_outsideCircleKernel {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (x y : AddCircle (1 : ℝ)) :
    HasSum (fun n : ℕ => -((r ^ (n + 1) : ℝ) : ℂ) *
        fourier (-((n + 1 : ℕ) : ℤ)) x * fourier ((n + 1 : ℕ) : ℤ) y)
      (outsideCircleKernel r x y) := by
  rw [outsideCircleKernel_eq_inside hr₀]
  have h := (hasSum_insideCircleKernel hr₀.le hr₁ (-x) (-y)).mul_left
    (-(r : ℂ) * fourier (-1) x * fourier 1 y)
  convert h using 1
  · funext n
    change -((r ^ (n + 1) : ℝ) : ℂ) * fourier (-((n + 1 : ℕ) : ℤ)) x *
        fourier ((n + 1 : ℕ) : ℤ) y =
      (-(r : ℂ) * fourier (-1) x * fourier 1 y) *
        (((r ^ n : ℝ) : ℂ) * fourier (n : ℤ) (-x) * fourier (-(n : ℤ)) (-y))
    rw [fourier_neg_argument, fourier_neg_argument, neg_neg, Nat.cast_succ, neg_add,
      fourier_add, fourier_add, pow_succ, ofReal_mul]
    ring
  · ring

/-- The literal exterior radial integral has the strictly negative Fourier coefficient expansion. -/
theorem outsideCircleIntegral_eq_tsum {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (x : AddCircle (1 : ℝ))
    {f : AddCircle (1 : ℝ) → ℂ} (hf : Integrable f haarAddCircle) :
    (∫ y, outsideCircleKernel r x y * f y ∂haarAddCircle) =
      ∑' n : ℕ, -((r ^ (n + 1) : ℝ) : ℂ) * fourier (-((n + 1 : ℕ) : ℤ)) x *
        fourierCoeff f (-((n + 1 : ℕ) : ℤ)) := by
  apply circleIntegral_eq_tsum_of_expansion (fun n => -((n + 1 : ℕ) : ℤ)) _ _ _ hf
  · have h := (summable_geometric_of_lt_one hr₀.le hr₁).mul_right r
    simpa only [norm_mul, norm_neg, norm_fourier_value, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr₀.le _), abs_of_nonneg hr₀.le, pow_succ] using h
  · intro y
    simpa only [neg_neg] using hasSum_outsideCircleKernel hr₀ hr₁ x y

private lemma norm_fourierCoeff_le {f : AddCircle (1 : ℝ) → ℂ} (hf : Integrable f haarAddCircle)
    (n : ℤ) : ‖fourierCoeff f n‖ ≤ ∫ x, ‖f x‖ ∂haarAddCircle := by
  unfold fourierCoeff
  apply norm_integral_le_of_norm_le hf.norm
  exact .of_forall fun x => by rw [norm_smul, norm_fourier_value, one_mul]

private lemma fourierCoeff_monomial_tsum (j : ℕ → ℤ) {c : ℕ → ℂ} (hc : Summable fun n => ‖c n‖)
    (n : ℤ) :
    fourierCoeff ((∑' k : ℕ, c k • fourier (j k)) : C(AddCircle (1 : ℝ), ℂ)) n =
      ∑' k : ℕ, if n = j k then c k else 0 := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let E := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n
  let W := (fourierBasis (T := (1 : ℝ))).repr.toLinearIsometry.toContinuousLinearMap
  let L : C(AddCircle (1 : ℝ), ℂ) →L[ℂ] CircleCauchyL2 :=
    ContinuousMap.toLp 2 haarAddCircle ℂ
  let M : C(AddCircle (1 : ℝ), ℂ) →L[ℂ] ℂ := E.comp (W.comp L)
  have hM (F : C(AddCircle (1 : ℝ), ℂ)) : M F = fourierCoeff F n := by
    change (fourierBasis.repr ((ContinuousMap.toLp 2 haarAddCircle ℂ) F)) n = _
    rw [fourierBasis_repr, fourierCoeff_toLp]
  have hSum : Summable (fun k : ℕ => (c k • fourier (j k) : C(AddCircle (1 : ℝ), ℂ))) := by
    apply Summable.of_norm
    simp_rw [norm_smul, fourier_norm, mul_one]
    exact hc
  have hTerm (k : ℕ) : fourierCoeff ((c k • fourier (j k)) : C(AddCircle (1 : ℝ), ℂ)) n =
      if n = j k then c k else 0 := by
    change fourierCoeff (c k • (fourier (j k) : AddCircle (1 : ℝ) → ℂ)) n = _
    rw [fourierCoeff.const_smul, fourierCoeff_fourier]
    by_cases hk : n = j k
    · simp [hk]
    · simp [hk]
  have h := (M.hasSum hSum.hasSum).tsum_eq
  simp only [hM, hTerm] at h
  exact h.symm

private lemma eval_monomial_tsum (j : ℕ → ℤ) {c : ℕ → ℂ} (hc : Summable fun n => ‖c n‖)
    (x : AddCircle (1 : ℝ)) :
    ((∑' k : ℕ, c k • fourier (j k)) : C(AddCircle (1 : ℝ), ℂ)) x =
      ∑' k : ℕ, c k * fourier (j k) x := by
  have hSum : Summable (fun k : ℕ => (c k • fourier (j k) : C(AddCircle (1 : ℝ), ℂ))) := by
    apply Summable.of_norm
    simp_rw [norm_smul, fourier_norm, mul_one]
    exact hc
  have h := (ContinuousMap.evalCLM ℂ x).hasSum hSum.hasSum
  have hT := h.tsum_eq.symm
  change ((∑' k : ℕ, c k • fourier (j k)) : C(AddCircle (1 : ℝ), ℂ)) x =
    ∑' k : ℕ, c k * fourier (j k) x at hT
  exact hT

/-- Interior radial evaluation in L² is represented by the original circle integral. -/
theorem insideCircleCauchyAtRadius_ae_eq_integral {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (f : CircleCauchyL2) :
    (insideCircleCauchyAtRadius r f : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle]
      fun x => ∫ y, insideCircleKernel r x y * f y ∂haarAddCircle := by
  have hf : Integrable (f : AddCircle (1 : ℝ) → ℂ) haarAddCircle :=
    (Lp.memLp f).integrable (by norm_num)
  let c := fun n : ℕ => ((r ^ n : ℝ) : ℂ) * fourierCoeff f (n : ℤ)
  have hc : Summable fun n => ‖c n‖ := by
    refine ((summable_geometric_of_lt_one hr₀ hr₁).mul_right
      (∫ x, ‖f x‖ ∂haarAddCircle)).of_norm_bounded ?_
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (c n))]
    change ‖(((r ^ n : ℝ) : ℂ) * fourierCoeff f (n : ℤ))‖ ≤ r ^ n * ∫ x, ‖f x‖ ∂haarAddCircle
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr₀ _)]
    exact mul_le_mul_of_nonneg_left (norm_fourierCoeff_le hf _) (pow_nonneg hr₀ _)
  let F : C(AddCircle (1 : ℝ), ℂ) := ∑' k : ℕ, c k • fourier (k : ℤ)
  let g : CircleCauchyL2 := ContinuousMap.toLp 2 haarAddCircle ℂ F
  have hLp : insideCircleCauchyAtRadius r f = g := by
    apply fourierBasis.repr.injective
    apply lp.ext
    funext n
    rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_insideCircleCauchyAtRadius hr₀ hr₁.le,
      show fourierCoeff g n = fourierCoeff F n from fourierCoeff_toLp _ _,
      show fourierCoeff F n = ∑' k : ℕ, (if n = (k : ℤ) then c k else 0) from
        fourierCoeff_monomial_tsum (fun k => (k : ℤ)) hc n]
    by_cases hn : 0 ≤ n
    · rw [ite_eq_left hn, tsum_eq_single n.toNat]
      · rw [ite_eq_left (Int.toNat_of_nonneg hn).symm]
        have hNat : n.natAbs = n.toNat := by omega
        simp [c, hNat, Int.toNat_of_nonneg hn]
      · intro k hk
        have hk' : n ≠ (k : ℤ) := by
          intro he
          exact hk (by simpa using (congrArg Int.toNat he).symm)
        exact ite_eq_right hk'
    · rw [ite_eq_right hn]
      have hZero : (fun k : ℕ => if n = (k : ℤ) then c k else 0) = fun _ => 0 := by
        funext k
        exact ite_eq_right (fun h => hn (by rw [h]; positivity))
      rw [hZero, tsum_zero]
  rw [hLp]
  filter_upwards [ContinuousMap.coeFn_toAEEqFun haarAddCircle F] with x hx
  change g x = _ at hx
  rw [hx, insideCircleIntegral_eq_tsum hr₀ hr₁ x hf]
  have h := eval_monomial_tsum (fun k => (k : ℤ)) hc x
  change F x = _ at h
  rw [h]
  apply tsum_congr
  intro n
  dsimp only [c]
  ring

/-- Exterior radial evaluation in L² is represented by the original circle integral. -/
theorem outsideCircleCauchyAtInverseRadius_ae_eq_integral {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (f : CircleCauchyL2) :
    (outsideCircleCauchyAtInverseRadius r f : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle]
      fun x => ∫ y, outsideCircleKernel r x y * f y ∂haarAddCircle := by
  have hf : Integrable (f : AddCircle (1 : ℝ) → ℂ) haarAddCircle :=
    (Lp.memLp f).integrable (by norm_num)
  let j := fun k : ℕ => -((k + 1 : ℕ) : ℤ)
  let c := fun k : ℕ => -((r ^ (k + 1) : ℝ) : ℂ) * fourierCoeff f (j k)
  have hGeom : Summable fun k : ℕ => r ^ (k + 1) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one hr₀.le hr₁).mul_right r
  have hc : Summable fun k => ‖c k‖ := by
    refine (hGeom.mul_right (∫ x, ‖f x‖ ∂haarAddCircle)).of_norm_bounded ?_
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (c k))]
    change ‖-((r ^ (k + 1) : ℝ) : ℂ) * fourierCoeff f (j k)‖ ≤
      r ^ (k + 1) * ∫ x, ‖f x‖ ∂haarAddCircle
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hr₀.le _)]
    exact mul_le_mul_of_nonneg_left (norm_fourierCoeff_le hf _) (pow_nonneg hr₀.le _)
  let F : C(AddCircle (1 : ℝ), ℂ) := ∑' k : ℕ, c k • fourier (j k)
  let g : CircleCauchyL2 := ContinuousMap.toLp 2 haarAddCircle ℂ F
  have hLp : outsideCircleCauchyAtInverseRadius r f = g := by
    apply fourierBasis.repr.injective
    apply lp.ext
    funext n
    rw [fourierBasis_repr, fourierBasis_repr,
      fourierCoeff_outsideCircleCauchyAtInverseRadius hr₀.le hr₁.le,
      show fourierCoeff g n = fourierCoeff F n from fourierCoeff_toLp _ _,
      show fourierCoeff F n = ∑' k : ℕ, (if n = j k then c k else 0) from
        fourierCoeff_monomial_tsum j hc n]
    by_cases hn : n < 0
    · let m := n.natAbs - 1
      have hnAbs : m + 1 = n.natAbs := by dsimp [m]; omega
      have hm : j m = n := by
        change -((m + 1 : ℕ) : ℤ) = n
        rw [hnAbs]
        omega
      rw [ite_eq_left hn, tsum_eq_single m]
      · rw [ite_eq_left hm.symm]
        simp [c, hnAbs, hm]
      · intro k hk
        refine ite_eq_right (fun he => hk ?_)
        have heq : j k = j m := he.symm.trans hm.symm
        dsimp [j] at heq
        omega
    · rw [ite_eq_right hn]
      have hZero : (fun k : ℕ => if n = j k then c k else 0) = fun _ => 0 := by
        funext k
        exact ite_eq_right (fun h => hn (by rw [h]; dsimp [j]; omega))
      rw [hZero, tsum_zero]
  rw [hLp]
  filter_upwards [ContinuousMap.coeFn_toAEEqFun haarAddCircle F] with x hx
  change g x = _ at hx
  rw [hx, outsideCircleIntegral_eq_tsum hr₀ hr₁ x hf]
  have h := eval_monomial_tsum j hc x
  change F x = _ at h
  rw [h]
  apply tsum_congr
  intro k
  dsimp only [c, j]
  ring

end WP.Analysis.PainleveCauchyActual
