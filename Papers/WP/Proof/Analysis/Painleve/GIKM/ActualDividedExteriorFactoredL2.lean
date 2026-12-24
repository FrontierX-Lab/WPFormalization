import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedExteriorJumpIntegrable

/-! The true exterior densities in the original phase-factored spaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory Set PainleveKapaevActual
open PainleveSpectralActual PainleveInfinityActual
open scoped Topology Matrix.Norms.Elementwise

private abbrev exteriorRay (a : ℝ) (upper : Bool) (t : ℝ) : ℂ :=
  if upper then kapaevPhysicalUpperRay a t else kapaevPhysicalLowerRay a t

private abbrev exteriorAdditiveJump (a : ℝ) (x : ℂ) (upper : Bool) (t : ℝ) : Mat2 :=
  if upper then actualDividedUpperExteriorAdditiveJump a x t
  else actualDividedLowerExteriorAdditiveJump a x t

/-- The actual exterior density after dividing by its original complex half phase. -/
def actualDividedExteriorFactoredEntry (a : ℝ) (x : ℂ) (upper : Bool) (i j : Fin 2) (t : ℝ) : ℂ :=
  exteriorAdditiveJump a x upper t i j / exp (-(kapaevG a (exteriorRay a upper t)))

theorem actualDividedExteriorFactoredEntry_restore (a : ℝ) (x : ℂ)
    (upper : Bool) (i j : Fin 2) (t : ℝ) :
    exp (-(kapaevG a (exteriorRay a upper t))) *
      actualDividedExteriorFactoredEntry a x upper i j t = exteriorAdditiveJump a x upper t i j := by
  unfold actualDividedExteriorFactoredEntry
  field_simp [Complex.exp_ne_zero]

private theorem continuousOn_actualDividedExteriorFactoredEntry {a r : ℝ} (hr : 0 < r)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (upper : Bool) (i j : Fin 2) :
    ContinuousOn (actualDividedExteriorFactoredEntry a x upper i j) (Ici r) := by
  let Z := exteriorRay a upper
  have hZ : Continuous Z := by
    let ε : ℝ := if upper then 1 else -1
    have hCoord (t : ℝ) : Z t = ((-2 * a - t : ℝ) : ℂ) +
        ((ε * (Real.sqrt 3 * t) : ℝ) : ℂ) * I := by
      cases upper <;> apply Complex.ext <;> simp [Z, exteriorRay, ε, kapaevPhysicalLowerRay,
        kapaevPhysicalUpperRay, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    rw [funext hCoord]
    fun_prop
  have hS (t : ℝ) (ht : t ∈ Ici r) : Z t + 2 * (a : ℂ) ∈ slitPlane := by
    right
    rw [(actualExterior_displacement_coordinates a t upper).2]
    have ht₀ := mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) (hr.trans_le ht)
    cases upper <;> simp [ht₀.ne']
  have hB (k : ℤ) : ContinuousOn (fun t => actualDividedSaddleBranch a x k (Z t) i j) (Ici r) := by
    intro t ht
    have h := (actualDividedSaddleBranch_analyticAt hx k (hS t ht)).continuousAt.comp hZ.continuousAt
    exact (((continuous_apply j).comp (continuous_apply i)).continuousAt.comp h).continuousWithinAt
  have hDenom : ContinuousOn (fun t => exp (-(kapaevG a (Z t)))) (Ici r) := by
    intro t ht
    exact (((kapaevG_hasDerivAt_saddle a (hS t ht)).continuousAt.neg.cexp).comp
      hZ.continuousAt).continuousWithinAt
  have hNum : ContinuousOn (fun t => exteriorAdditiveJump a x upper t i j) (Ici r) := by
    cases upper
    · exact (hB 2).sub (hB 3)
    · exact (hB (-2)).sub (hB (-1))
  exact hNum.div hDenom fun _ _ => exp_ne_zero _

private theorem exterior_factored_gaussian_bound {a : ℝ} (ha : 0 < a) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    (upper : Bool) (i j : Fin 2) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧ ∀ᶠ t : ℝ in atTop,
      ‖actualDividedExteriorFactoredEntry a x upper i j t‖ ≤ C * t ^ 2 * Real.exp (-d * t ^ 2) := by
  let Z := exteriorRay a upper
  let F (t : ℝ) := actualCyclicUpperFrame (if upper then -1 else 2) x (Z t) * exteriorLowerEntry
  have hCol : ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧ ∀ᶠ t : ℝ in atTop,
      ‖F t‖ ≤ C * ‖Z t‖ * Real.exp (-d * (Real.sqrt ‖Z t‖) ^ 5) := by
    cases upper
    · exact original_lower_exterior_recessive_column_exponential ha hx
    · exact original_upper_exterior_recessive_column_exponential ha hx
  obtain ⟨D, d, hD, hd, hCol⟩ := hCol
  let U := upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3)
  let A := D * (3 + 2 * a)
  let B := 6 * ‖infinityUnit‖
  refine ⟨4 * ‖U‖ * A * B, d, by dsimp [A, B]; positivity, hd, ?_⟩
  filter_upwards [hCol, eventually_ge_atTop (1 : ℝ)] with t hF ht
  let z := Z t
  let ξ := z + 2 * (a : ℂ)
  have hCoordinates := actualExterior_displacement_coordinates a t upper
  change ξ.re = -t ∧ ξ.im = (if upper then 1 else -1 : ℝ) * (Real.sqrt 3 * t) at hCoordinates
  have hξ₁ : t ≤ ‖ξ‖ := by
    have hn := re_le_norm (-ξ)
    rw [neg_re, norm_neg, hCoordinates.1, neg_neg] at hn
    exact hn
  have hξ₂ : ‖ξ‖ ≤ 3 * t := by
    have hn := norm_le_abs_re_add_abs_im ξ
    rw [hCoordinates.1, hCoordinates.2, abs_mul, abs_neg, abs_of_nonneg (zero_le_one.trans ht),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans ht))] at hn
    have hS : |(if upper then 1 else -1 : ℝ)| = 1 := by cases upper <;> norm_num
    rw [hS, one_mul] at hn
    have hS₂ : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
    exact hn.trans (by nlinarith [mul_le_mul_of_nonneg_right hS₂ (zero_le_one.trans ht)])
  have hUpper : ‖z‖ ≤ (3 + 2 * a) * t := by
    have hn := norm_sub_le ξ (2 * (a : ℂ))
    rw [show ξ - 2 * (a : ℂ) = z by dsimp [ξ]; ring, norm_mul, norm_real,
      Real.norm_of_nonneg ha.le, show ‖(2 : ℂ)‖ = 2 by norm_num] at hn
    nlinarith only [hn, hξ₂, mul_nonneg ha.le (sub_nonneg.mpr ht)]
  have hLower : t ≤ ‖z‖ := by
    have hn := re_le_norm (-z)
    rw [neg_re, norm_neg] at hn
    have hh := hCoordinates.1
    norm_num [ξ, add_re, mul_re] at hh
    linarith [ha]
  have hg : ‖branchGaugeInv ξ‖ ≤ B * t :=
    (norm_branchGaugeInv_le_linear_radius (ht.trans hξ₁)).trans
      ((mul_le_mul_of_nonneg_left hξ₂ (by positivity)).trans_eq (by dsimp [B]; ring))
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hSqrt : 1 ≤ Real.sqrt ‖z‖ := Real.one_le_sqrt.mpr (ht.trans hLower)
  have hExp : Real.exp (-d * (Real.sqrt ‖z‖) ^ 5) ≤ Real.exp (-d * t ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hb : t ^ 2 ≤ (Real.sqrt ‖z‖) ^ 5 := calc
      _ ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ ht₀ hLower _
      _ = (Real.sqrt ‖z‖) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (norm_nonneg z)]
      _ ≤ (Real.sqrt ‖z‖) ^ 4 * Real.sqrt ‖z‖ := le_mul_of_one_le_right (by positivity) hSqrt
      _ = _ := by ring
    exact mul_le_mul_of_nonpos_left hb (neg_nonpos.mpr hd.le)
  have hF' : ‖F t‖ ≤ A * t * Real.exp (-d * t ^ 2) := by
    refine hF.trans ?_
    have hMul := mul_le_mul_of_nonneg_left hUpper hD
    change D * ‖z‖ * Real.exp (-d * (Real.sqrt ‖z‖) ^ 5) ≤ _
    rw [show A * t = D * ((3 + 2 * a) * t) by dsimp [A]; ring]
    exact mul_le_mul hMul hExp (Real.exp_pos _).le (by positivity)
  have hG : exteriorAdditiveJump a x upper t =
      (I * exp (-(kapaevG a z))) • (U * F t * branchGaugeInv ξ) := by
    cases upper
    · exact actual_divided_lower_exterior_jump_second_column (zero_lt_one.trans_le ht) hx hZero
    · exact actual_divided_upper_exterior_jump_second_column (zero_lt_one.trans_le ht) hx hZero
  have he : actualDividedExteriorFactoredEntry a x upper i j t =
      (I • (U * F t * branchGaugeInv ξ)) i j := by
    rw [actualDividedExteriorFactoredEntry, hG]
    simp only [Matrix.smul_apply, smul_eq_mul, z, Z]
    field_simp [Complex.exp_ne_zero]
  have hProd : ‖U * F t * branchGaugeInv ξ‖ ≤
      2 * (2 * ‖U‖ * (A * t * Real.exp (-d * t ^ 2))) * (B * t) := by
    have h₁ := (mat2_norm_mul_le U (F t)).trans (mul_le_mul_of_nonneg_left hF' (by positivity))
    exact (mat2_norm_mul_le (U * F t) (branchGaugeInv ξ)).trans (by gcongr)
  calc
    _ ≤ ‖I • (U * F t * branchGaugeInv ξ)‖ := by
      rw [he]
      exact (norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)
    _ = ‖U * F t * branchGaugeInv ξ‖ := by rw [norm_smul, norm_I, one_mul]
    _ ≤ _ := hProd.trans_eq (by ring)

/-- The actual exterior factored density is square integrable on each
original physical arm starting at any positive parameter. -/
theorem memLpOn_actualDividedExteriorFactoredEntry {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    (upper : Bool) (i j : Fin 2) :
    MemLp (actualDividedExteriorFactoredEntry a x upper i j) 2 (volume.restrict (Ici r)) := by
  let f := actualDividedExteriorFactoredEntry a x upper i j
  have hF := continuousOn_actualDividedExteriorFactoredEntry (a := a) hr hx upper i j
  have hm : AEStronglyMeasurable f (volume.restrict (Ici r)) :=
    (hF.locallyIntegrableOn measurableSet_Ici).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  obtain ⟨C, d, hC, hd, hTail⟩ := exterior_factored_gaussian_bound ha hx hZero upper i j
  let g (t : ℝ) := t ^ 4 * Real.exp (-(2 * d) * t ^ 2)
  have hg : Integrable g := by
    simpa only [g, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq (show 0 < 2 * d by positivity) (show (-1 : ℝ) < 4 by norm_num)
  apply ((hF.norm.pow 2).locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop _
    (hg.integrableAtFilter _)
  refine Asymptotics.isBigO_iff.mpr ⟨C ^ 2, hTail.mono fun t ht => ?_⟩
  change ‖‖f t‖ ^ 2‖ ≤ C ^ 2 * ‖g t‖
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity : 0 ≤ g t)]
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq ?_
  rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
  have hExponent : (↑(2 : ℕ) : ℝ) * (-d * t ^ 2) = -(2 * d) * t ^ 2 := by
    norm_num
    ring
  rw [hExponent]
  dsimp only [g]
  ring

end WP.Analysis.PainleveKapaevSaddleActual
