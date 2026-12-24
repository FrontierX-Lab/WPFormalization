import Papers.WP.Proof.Volumes.FixedGenusPuiseux
import Papers.WP.Proof.Intersection.PrimitiveGenusTwo

/-! The first two critical amplitude terms of the exact genus-two cusp series. -/

noncomputable section
open Set Filter
open scoped Topology
namespace WP.FixedGenus
open WP.Analysis

private lemma genusTwo_background :
    backgroundVectors 4 4 3 = {![3, 0, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0]} := by
  classical
  ext l
  rw [mem_backgroundVectors_iff 4 4 3 (by decide)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Finset.mem_insert, Finset.mem_singleton]
  have hs1 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := by decide
  have hs2 : ((Fin.succ (0 : Fin 2)).succ : Fin 4) = 2 := by decide
  have hs3 : ((Fin.succ (0 : Fin 1)).succ.succ : Fin 4) = 3 := by decide
  simp only [hs1, hs2, hs3]
  have h0 : (0 : Fin 4).val = 0 := by decide
  have h1 : (1 : Fin 4).val = 1 := by decide
  have h2 : (2 : Fin 4).val = 2 := by decide
  have h3 : (3 : Fin 4).val = 3 := by decide
  simp only [h0, h1, h2, h3, Nat.reduceAdd, one_mul]
  have hvec (a b c d : ℕ) (ha : l 0 = a) (hb : l 1 = b) (hc : l 2 = c) (hd : l 3 = d) :
      l = ![a, b, c, d] := by
    funext i
    fin_cases i <;> simp_all
  constructor
  · intro h
    have hd : l 3 = 0 := by omega
    have hs : (l 0 = 3 ∧ l 1 = 0 ∧ l 2 = 0) ∨ (l 0 = 1 ∧ l 1 = 1 ∧ l 2 = 0) ∨
        (l 0 = 0 ∧ l 1 = 0 ∧ l 2 = 1) := by omega
    rcases hs with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · exact Or.inl (hvec _ _ _ _ ha hb hc hd)
    · exact Or.inr (Or.inl (hvec _ _ _ _ ha hb hc hd))
    · exact Or.inr (Or.inr (hvec _ _ _ _ ha hb hc hd))
  · rintro (rfl | rfl | rfl) <;> decide

lemma genusTwo_cusp_numerator (P : PsiTheory) (z : ℂ) :
    numerator P 2 0 z =
      (7 / 240 : ℂ) * (-iteratedDeriv 2 X z)^3 / 6 +
      (29 / 5760 : ℂ) * iteratedDeriv 2 X z * iteratedDeriv 3 X z * deriv X z -
      (1 / 1152 : ℂ) * iteratedDeriv 4 X z * (deriv X z)^2 := by
  have hn : dimension 2 0 = 3 := by decide
  unfold numerator
  rw [hn, genusTwo_background]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [List.replicate_zero, List.nil_append]
  have h3 : backgroundDegrees (![3, 0, 0, 0] : Fin 4 → ℕ) = [2, 2, 2] := by decide
  have h12 : backgroundDegrees (![1, 1, 0, 0] : Fin 4 → ℕ) = [2, 3] := by decide
  have h4 : backgroundDegrees (![0, 0, 1, 0] : Fin 4 → ℕ) = [4] := by decide
  rw [h3, h12, h4]
  norm_num [Fin.prod_univ_succ, Fin.sum_univ_succ, psi_2_2_2_2, psi_2_2_3, psi_2_4]
  <;> ring

/-- The first correction of the inverse derivative is determined by the
third derivative of the actual Bessel coordinate. -/
lemma CriticalFoldData.Xi_deriv_at_zero (d : CriticalFoldData) :
    deriv d.Ξ 0 =
      iteratedDeriv 3 X (y₀ : ℂ) * deriv d.D 0 / (3 * iteratedDeriv 2 X (y₀ : ℂ)) := by
  let a := deriv d.D 0
  let B := iteratedDeriv 2 X (y₀ : ℂ)
  let C := iteratedDeriv 3 X (y₀ : ℂ)
  let V : ℂ → ℂ := fun t => (y₀ : ℂ) - d.D t
  let U : ℂ → ℂ := fun t => deriv X (V t)
  have ha : a ≠ 0 := by
    dsimp [a]
    rw [d.D_deriv]
    exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr d.b_pos).ne'
  have hB : B ≠ 0 := by
    dsimp [B]
    rw [X_second_critical_value]
    exact_mod_cast (neg_ne_zero.mpr criticalB_pos.ne')
  have hV : AnalyticAt ℂ V 0 := analyticAt_const.sub d.D_analytic
  have hU : AnalyticAt ℂ U 0 := ((X_differentiable.analyticAt _).deriv).comp hV
  have hV0 : V 0 = (y₀ : ℂ) := by simp [V, d.D_zero]
  have hV1 : deriv V 0 = -a := by
    exact (hasDerivAt_const (0 : ℂ) (y₀ : ℂ) |>.sub d.D_analytic.differentiableAt.hasDerivAt).deriv.trans
      (zero_sub _)
  have hU0 : U 0 = 0 := by dsimp [U]; rw [hV0, derivX_y₀_zero]
  have hU1 : deriv U 0 = B * (-a) := by
    have hX := (((X_differentiable.analyticAt (V 0)).deriv).differentiableAt.hasDerivAt).comp 0
      hV.differentiableAt.hasDerivAt
    rw [hV1, hV0] at hX
    have hb : deriv (deriv X) (y₀ : ℂ) = B := by simp [B, iteratedDeriv_succ]
    rw [hb] at hX
    exact hX.deriv
  have hfold3 : iteratedDeriv 3 (fun t => X (V t)) 0 = 0 := by
    have he : (fun t => X (V t)) =ᶠ[𝓝 0] fun t => (xCritical : ℂ) * (1 - t ^ 2) :=
      d.fold_identity
    have h := he.iteratedDeriv_eq 3
    rw [h, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_sub (by fun_prop) (by fun_prop)]
    norm_num [iteratedDeriv_fun_pow_zero, iteratedDeriv_const]
  have hchain3 := iteratedDeriv_comp_three (g := X) (f := V) (x := (0 : ℂ))
    (X_differentiable.analyticAt _).contDiffAt hV.contDiffAt
  rw [Function.comp_def, hfold3, hV0, hV1, derivX_y₀_zero, zero_mul, add_zero] at hchain3
  change (0 : ℂ) = C * (-a) ^ 3 + 3 * B * iteratedDeriv 2 V 0 * (-a) at hchain3
  have hV2 : iteratedDeriv 2 V 0 = -C * a^2 / (3 * B) := by
    field_simp [hB]
    apply mul_left_cancel₀ ha
    linear_combination hchain3
  have hchain2 := iteratedDeriv_comp_two (g := deriv X) (f := V) (x := (0 : ℂ))
    ((X_differentiable.analyticAt _).deriv).contDiffAt hV.contDiffAt
  have hU2 : iteratedDeriv 2 U 0 = (2 / 3 : ℂ) * C * a^2 := by
    change iteratedDeriv 2 U 0 = _ at hchain2
    rw [hV0, hV1, hV2] at hchain2
    have hX2 : deriv (deriv X) (y₀ : ℂ) = B := by
      simp [B, iteratedDeriv_succ, iteratedDeriv_one]
    have hX3 : iteratedDeriv 2 (deriv X) (y₀ : ℂ) = C := by
      simp [C, iteratedDeriv_eq_iterate, Function.iterate_succ_apply']
    rw [hX2, hX3] at hchain2
    rw [hchain2]
    field_simp [hB]
    ring
  have hc : (d.c : ℂ) ≠ 0 := by exact_mod_cast d.c_pos.ne'
  have hres : (fun t => U t * d.Ξ t) =ᶠ[𝓝 0] fun t => (d.c : ℂ) * t := by
    filter_upwards [d.residue_identity] with t ht
    by_cases hn : t = 0
    · subst t
      simp [hU0]
    · have hi := ht hn
      change U t * ((d.c : ℂ)⁻¹ * d.Ξ t / t) = 1 at hi
      field_simp [hn, hc] at hi
      simpa [mul_comm] using hi
  have hres2 := hres.iteratedDeriv_eq 2
  rw [iteratedDeriv_fun_mul hU.contDiffAt d.Xi_analytic.contDiffAt,
    iteratedDeriv_const_mul_field] at hres2
  have hid : iteratedDeriv 2 (fun t : ℂ => t) 0 = 0 := by
    change iteratedDeriv 2 (id : ℂ → ℂ) 0 = 0
    simp [iteratedDeriv_id]
  norm_num [Finset.sum_range_succ, hid, iteratedDeriv_zero, iteratedDeriv_one,
    hU0, hU1, hU2, d.Xi_zero] at hres2
  change deriv d.Ξ 0 = C * a / (3 * B)
  field_simp [hB]
  apply mul_left_cancel₀ ha
  linear_combination -(3 / 2 : ℂ) * hres2

lemma genusTwo_cusp_numerator_deriv (P : PsiTheory) :
    deriv (numerator P 2 0) (y₀ : ℂ) =
      -(55 / 5760 : ℂ) * (iteratedDeriv 2 X (y₀ : ℂ)) ^ 2 * iteratedDeriv 3 X (y₀ : ℂ) := by
  let y : ℂ := y₀
  let F := fun z : ℂ => (7 / 240 : ℂ) * (-iteratedDeriv 2 X z)^3 / 6 +
    (29 / 5760 : ℂ) * iteratedDeriv 2 X z * iteratedDeriv 3 X z * deriv X z -
    (1 / 1152 : ℂ) * iteratedDeriv 4 X z * (deriv X z)^2
  have he : numerator P 2 0 = F := funext (genusTwo_cusp_numerator P)
  have hjet (k : ℕ) :
      HasDerivAt (iteratedDeriv k X) (iteratedDeriv (k + 1) X y) y := by
    rw [iteratedDeriv_succ]
    exact (iteratedDeriv_X_differentiable k y).hasDerivAt
  have h₁ : HasDerivAt (deriv X) (iteratedDeriv 2 X y) y := by
    simpa only [iteratedDeriv_one] using hjet 1
  have hF := ((((hjet 2).neg.pow 3).const_mul (7 / 240 : ℂ)).div_const 6).add
    ((((hjet 2).const_mul (29 / 5760 : ℂ)).mul (hjet 3)).mul h₁)
  have h := hF.sub (((hjet 4).const_mul (1 / 1152 : ℂ)).mul (h₁.pow 2))
  change HasDerivAt F _ y at h
  rw [he, h.deriv]
  change _ = -(55 / 5760 : ℂ) * (iteratedDeriv 2 X y)^2 * iteratedDeriv 3 X y
  have hy : deriv X y = 0 := derivX_y₀_zero
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, Nat.reduceAdd, Nat.reduceSub, hy]
  ring

lemma genusTwo_cusp_numerator_value (P : PsiTheory) :
    numerator P 2 0 (y₀ : ℂ) = -(7 / 1440 : ℂ) * (iteratedDeriv 2 X (y₀ : ℂ)) ^ 3 := by
  rw [genusTwo_cusp_numerator, derivX_y₀_zero]
  ring

private lemma derivative_composed_power_product {F V Q : ℂ → ℂ} {f v q : ℂ}
    (hF : HasDerivAt F f (V 0)) (hV : HasDerivAt V v 0) (hQ : HasDerivAt Q q 0) :
    deriv (fun t => F (V t) * Q t ^ 5) 0 =
      f * v * Q 0 ^ 5 + F (V 0) * (5 * Q 0 ^ 4 * q) := by
  have hd := ((HasDerivAt.comp (h := V) (h₂ := F) (x := (0 : ℂ)) hF hV).fun_mul
    (hQ.fun_pow 5)).deriv
  simpa only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub] using hd

/-- The first correction in the original genus-two generating function. -/
theorem genusTwo_criticalAmplitude_derivative (d : CriticalFoldData) (P : PsiTheory) :
    deriv (criticalAmplitude d P 2 0) 0 =
      (5 / 3456 : ℂ) * (iteratedDeriv 2 X (y₀ : ℂ)) ^ 2 *
        iteratedDeriv 3 X (y₀ : ℂ) * deriv d.D 0 * (d.c : ℂ)⁻¹ ^ 5 := by
  let B := iteratedDeriv 2 X (y₀ : ℂ)
  let C := iteratedDeriv 3 X (y₀ : ℂ)
  let a := deriv d.D 0
  have hB : B ≠ 0 := by
    dsimp [B]
    rw [X_second_critical_value]
    exact_mod_cast (neg_ne_zero.mpr criticalB_pos.ne')
  let V : ℂ → ℂ := fun t => (y₀ : ℂ) - d.D t
  have hV0 : V 0 = (y₀ : ℂ) := by simp [V, d.D_zero]
  have hV1 : HasDerivAt V (-a) 0 := by
    have h := (hasDerivAt_const (0 : ℂ) (y₀ : ℂ)).sub d.D_analytic.differentiableAt.hasDerivAt
    change HasDerivAt V (0 - a) 0 at h
    simpa only [zero_sub] using h
  have hN : HasDerivAt (numerator P 2 0)
      (-(55 / 5760 : ℂ) * B^2 * C) (V 0) := by
    rw [hV0, ← genusTwo_cusp_numerator_deriv P]
    exact (numerator_analytic P 2 0 _).differentiableAt.hasDerivAt
  have hXi : HasDerivAt d.Ξ (C * a / (3 * B)) 0 := by
    rw [← CriticalFoldData.Xi_deriv_at_zero d]
    exact d.Xi_analytic.differentiableAt.hasDerivAt
  let Q : ℂ → ℂ := fun t => (d.c : ℂ)⁻¹ * d.Ξ t
  have hQ' : HasDerivAt Q ((d.c : ℂ)⁻¹ * (C * a / (3 * B))) 0 :=
    hXi.const_mul (d.c : ℂ)⁻¹
  have hk : complexity 2 0 + dimension 2 0 = 5 := by decide
  have ha : criticalAmplitude d P 2 0 = (fun t => numerator P 2 0 (V t) * (Q t)^5) := by
    funext t
    rw [criticalAmplitude, hk]
  have hN0 : numerator P 2 0 (V 0) = -(7 / 1440 : ℂ) * B^3 := by
    rw [hV0, genusTwo_cusp_numerator_value]
  have hQ0 : Q 0 = (d.c : ℂ)⁻¹ := by simp [Q, d.Xi_zero]
  rw [ha, derivative_composed_power_product hN hV1 hQ', hN0, hQ0]
  have halgebra (a b c e : ℂ) (hb : b ≠ 0) :
      -(55 / 5760 : ℂ) * b^2 * c * (-a) * e^5 +
          (-(7 / 1440 : ℂ) * b^3) * (5 * e^4 * (e * (c * a / (3 * b)))) =
        (5 / 3456 : ℂ) * b^2 * c * a * e^5 := by
    field_simp [hb]
    ring
  exact halgebra a B C (d.c : ℂ)⁻¹ hB

/-- The correction survives at the real physical branch of the fold. -/
theorem genusTwo_criticalAmplitude_derivative_re_pos (d : CriticalFoldData) (P : PsiTheory) :
    0 < (deriv (criticalAmplitude d P 2 0) 0).re := by
  have hC : 0 < (iteratedDeriv 3 X (y₀ : ℂ)).re :=
    third_X_pos_interval _ ⟨y₀_pos.le, by linarith [y₀_lt_three_halves]⟩
  have hCr : iteratedDeriv 3 X (y₀ : ℂ) = ((iteratedDeriv 3 X (y₀ : ℂ)).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simp [iteratedDeriv_X_im_ofReal]
  rw [genusTwo_criticalAmplitude_derivative, X_second_critical_value, hCr, d.D_deriv]
  have hcoeff : (5 / 3456 : ℂ) = ((5 / 3456 : ℝ) : ℂ) := by simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [hcoeff]
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  have hB : 0 < (-criticalB)^2 := sq_pos_of_ne_zero (neg_ne_zero.mpr criticalB_pos.ne')
  have hD : 0 < (Real.sqrt d.b)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr d.b_pos)
  have hc : 0 < d.c⁻¹ := inv_pos.mpr d.c_pos
  positivity

end WP.FixedGenus
