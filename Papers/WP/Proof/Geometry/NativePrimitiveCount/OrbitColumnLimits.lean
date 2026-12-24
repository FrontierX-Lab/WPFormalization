import Papers.WP.Proof.Geometry.HyperbolicMoebiusBoundaryLimits
import Papers.WP.Proof.Geometry.HyperbolicAxisDeformation

/-! Limits of literal positive and negative deck iterates in the column
coordinates of the classified axis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicBoundary

open HyperbolicModel.Axial HyperbolicModel.Axial.Classification
open HyperbolicModel.Axial.Deformation

private theorem orbit_conjugator_pow (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (z : ℍ) (positive : Bool) (n : ℕ) :
    (if positive then A else A⁻¹) ^ n • (conjugator A hA • z) =
      conjugator A hA •
        diagonal ((n : ℝ) * (if positive then traceLength A else -traceLength A)) • z := by
  let P := conjugator A hA
  let t := traceLength A
  let u := if positive then t else -t
  let g := if positive then A else A⁻¹
  change g ^ n • (P • z) = P • diagonal ((n : ℝ) * u) • z
  have hAdd (l m : ℝ) (x : ℍ) :
      diagonal l • (diagonal m • x) = diagonal (l + m) • x := by
    apply UpperHalfPlane.ext_re_im
    · simp only [diagonal_smul, UpperHalfPlane.pos_real_re, Real.exp_add, mul_assoc]
    · simp only [diagonal_smul_im, Real.exp_add, mul_assoc]
  have h0 (x : ℍ) : diagonal 0 • x = x := by
    apply UpperHalfPlane.ext_re_im
    · simp [diagonal_smul, UpperHalfPlane.pos_real_re]
    · simp
  have hAct (x : ℍ) : g • (P • x) = P • diagonal u • x := by
    cases positive
    · dsimp only [g, u, Bool.false_eq_true, ↓reduceIte]
      apply (isometry_smul ℍ A).injective
      change A • A⁻¹ • P • x = A • P • diagonal (-t) • x
      rw [smul_inv_smul, action_via_conjugator, hAdd, add_neg_cancel, h0]
    · exact action_via_conjugator A hA x
  induction n with
  | zero => simp only [pow_zero, one_smul, Nat.cast_zero, zero_mul, h0]
  | succ n ih =>
    rw [pow_succ', mul_smul, ih, hAct, hAdd, Nat.cast_succ, add_mul, one_mul, add_comm u]

private theorem column_top_ne_zero_of_bottom_zero (A : SL(2, ℝ)) (j : Fin 2)
    (hj : A 1 j = 0) : A 0 j ≠ 0 := by
  intro he
  have h := columnDenominator_ne_zero A j
  exact h (by rw [hj, he]; simp)

private theorem scaled_orbit_coefficients (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (z : ℍ) (positive : Bool) :
    ∃ u v : ℕ → ℂ,
      (∀ n, (((if positive then A else A⁻¹) ^ n • z : ℍ) : ℂ) = u n / v n) ∧
      Tendsto u atTop (𝓝 (conjugator A hA 0 (if positive then 0 else 1) : ℂ)) ∧
      Tendsto v atTop (𝓝 (conjugator A hA 1 (if positive then 0 else 1) : ℂ)) := by
  let P := conjugator A hA
  let t := traceLength A
  let y := P⁻¹ • z
  let f (b : Bool) (n : ℕ) := diagonal ((n : ℝ) * (if b then t else -t)) • y
  have ht : 0 < t := by
    change 0 < traceLength A
    rw [← translationLength_eq_traceLength A hA]
    exact translationLength_pos A hA
  have hRep (b : Bool) (n : ℕ) : (if b then A else A⁻¹) ^ n • z = P • f b n := by
    have hh := orbit_conjugator_pow A hA y b n
    rw [show P • y = z from smul_inv_smul P z] at hh
    exact hh
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  cases positive
  · have hh : Tendsto (fun n : ℕ => (n : ℝ) * -t) atTop atBot :=
      Tendsto.atTop_mul_neg (neg_lt_zero.mpr ht) hN tendsto_const_nhds
    have hExp : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * -t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hh
    have hZ : Tendsto (fun n => (f false n : ℂ)) atTop (𝓝 0) := by
      have hv := (Complex.continuous_ofReal.continuousAt.tendsto.comp hExp).mul_const (y : ℂ)
      simpa only [f, Bool.false_eq_true, ↓reduceIte, diagonal_smul,
        UpperHalfPlane.coe_pos_real_smul, Complex.real_smul, Complex.ofReal_zero, zero_mul,
        Function.comp_def] using hv
    refine ⟨fun n => (P 0 0 : ℂ) * (f false n : ℂ) + P 0 1,
      fun n => (P 1 0 : ℂ) * (f false n : ℂ) + P 1 1, ?_, ?_, ?_⟩
    · intro n
      rw [hRep false n]
      exact UpperHalfPlane.coe_specialLinearGroup_apply P (f false n)
    · change Tendsto _ _ (𝓝 (P 0 1 : ℂ))
      simpa only [mul_zero, zero_add] using (hZ.const_mul (P 0 0 : ℂ)).add_const (P 0 1 : ℂ)
    · change Tendsto _ _ (𝓝 (P 1 1 : ℂ))
      simpa only [mul_zero, zero_add] using (hZ.const_mul (P 1 0 : ℂ)).add_const (P 1 1 : ℂ)
  · have hh : Tendsto (fun n : ℕ => (n : ℝ) * t) atTop atTop := hN.atTop_mul_const ht
    have hExp : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp hh
    have hIm : Tendsto (fun n => (f true n).im) atTop atTop := by
      simpa only [f, ↓reduceIte, diagonal_smul_im] using hExp.atTop_mul_const y.im_pos
    have hZ := inv_coe_tendsto_zero_of_im_atTop _ hIm
    refine ⟨fun n => (P 0 0 : ℂ) + (P 0 1 : ℂ) * (f true n : ℂ)⁻¹,
      fun n => (P 1 0 : ℂ) + (P 1 1 : ℂ) * (f true n : ℂ)⁻¹, ?_, ?_, ?_⟩
    · intro n
      rw [hRep true n, UpperHalfPlane.coe_specialLinearGroup_apply]
      change ((P 0 0 : ℂ) * (f true n : ℂ) + P 0 1) /
        ((P 1 0 : ℂ) * (f true n : ℂ) + P 1 1) = _
      have hz := (f true n).ne_zero
      have hdv (u v : ℂ) : (u * (f true n : ℂ) + v) / (f true n : ℂ) =
          u + v * (f true n : ℂ)⁻¹ := by
        rw [add_div, mul_div_cancel_right₀ _ hz]
        rfl
      calc
        _ = (((P 0 0 : ℂ) * (f true n : ℂ) + P 0 1) / (f true n : ℂ)) /
            (((P 1 0 : ℂ) * (f true n : ℂ) + P 1 1) / (f true n : ℂ)) :=
          (div_div_div_cancel_right₀ hz _ _).symm
        _ = _ := by rw [hdv, hdv]
    · change Tendsto _ _ (𝓝 (P 0 0 : ℂ))
      simpa only [mul_zero, add_zero] using (hZ.const_mul (P 0 1 : ℂ)).const_add (P 0 0 : ℂ)
    · change Tendsto _ _ (𝓝 (P 1 0 : ℂ))
      simpa only [mul_zero, add_zero] using (hZ.const_mul (P 1 1 : ℂ)).const_add (P 1 0 : ℂ)

/-- A finite column of the actual conjugator is the Euclidean limit of
the corresponding actual forward or backward deck orbit. -/
theorem orbit_tendsto_column_ratio (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (z : ℍ) (positive : Bool)
    (h : conjugator A hA 1 (if positive then 0 else 1) ≠ 0) :
    Tendsto (fun n : ℕ => (((if positive then A else A⁻¹) ^ n • z : ℍ) : ℂ)) atTop
      (𝓝 ((conjugator A hA 0 (if positive then 0 else 1) /
        conjugator A hA 1 (if positive then 0 else 1) : ℝ) : ℂ)) := by
  obtain ⟨u, v, hF, hu, hv⟩ := scaled_orbit_coefficients A hA z positive
  push_cast
  simpa only [hF, Pi.div_def] using hu.div hv (Complex.ofReal_ne_zero.mpr h)

/-- A projectively infinite column makes the reciprocal of the actual
complex orbit point tend to zero. -/
theorem orbit_inv_tendsto_zero_of_column_infinite (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (z : ℍ) (positive : Bool)
    (h : conjugator A hA 1 (if positive then 0 else 1) = 0) :
    Tendsto (fun n : ℕ => (((if positive then A else A⁻¹) ^ n • z : ℍ) : ℂ)⁻¹) atTop
      (𝓝 0) := by
  obtain ⟨u, v, hF, hu, hv⟩ := scaled_orbit_coefficients A hA z positive
  have hne := column_top_ne_zero_of_bottom_zero _ _ h
  simpa only [hF, Pi.div_def, inv_div, h, Complex.ofReal_zero, zero_div] using
    hv.div hu (Complex.ofReal_ne_zero.mpr hne)

end WP.Geometry.HyperbolicBoundary
