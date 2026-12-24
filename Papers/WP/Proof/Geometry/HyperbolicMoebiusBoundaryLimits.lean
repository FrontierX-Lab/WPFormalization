import Papers.WP.Proof.Geometry.HyperbolicCayleyLimits
import Papers.WP.Proof.Geometry.HyperbolicAxisEndpoints

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Complex Set Filter

namespace WP.Geometry.HyperbolicBoundary

/-- Neither actual real SL column represents the zero projective vector. -/
theorem columnDenominator_ne_zero (A : SL(2, ℝ)) (j : Fin 2) :
    (A 0 j : ℂ) + I * A 1 j ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im, mul_zero, zero_mul, one_mul,
    sub_zero, add_zero, zero_add] at hr hi
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.property
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hr hi
  · rw [hr, hi] at hd
    norm_num at hd
  · rw [hr, hi] at hd
    norm_num at hd

theorem axisCurve_zero_fraction (A : SL(2, ℝ)) :
    axisCurve A 0 = ((A 0 1 : ℂ) - I * A 1 1) / ((A 0 1 : ℂ) + I * A 1 1) := by
  unfold axisCurve
  congr 1 <;> apply Complex.ext <;> simp [axisNumerator, axisDenominator]

theorem axisCurve_one_fraction (A : SL(2, ℝ)) :
    axisCurve A 1 = ((A 0 0 : ℂ) - I * A 1 0) / ((A 0 0 : ℂ) + I * A 1 0) := by
  have hn : axisNumerator A (1 : unitInterval) = ((A 0 0 : ℂ) - I * A 1 0) * I := by
    apply Complex.ext <;> simp [axisNumerator]
  have hd : axisDenominator A (1 : unitInterval) = ((A 0 0 : ℂ) + I * A 1 0) * I := by
    apply Complex.ext <;> simp [axisDenominator]
  rw [axisCurve, hn, hd, mul_div_mul_right _ _ I_ne_zero]

/-- Any actual curve tending to the real origin has, after any actual SL
transformation, the negative endpoint of that same transformed geodesic. -/
theorem cayley_smul_tendsto_of_coe_zero (A : SL(2, ℝ)) {α : Type*} {l : Filter α}
    (f : α → ℍ) (hf : Tendsto (fun x => ((f x : ℍ) : ℂ)) l (𝓝 0)) :
    Tendsto (fun x => cayley (A • f x)) l (𝓝 (axisCurve A 0)) := by
  let a : ℂ := (A 0 0 : ℂ) - I * A 1 0
  let b : ℂ := (A 0 1 : ℂ) - I * A 1 1
  let c : ℂ := (A 0 0 : ℂ) + I * A 1 0
  let d : ℂ := (A 0 1 : ℂ) + I * A 1 1
  have hd : d ≠ 0 := columnDenominator_ne_zero A 1
  have ht : Tendsto (fun x => (a * (f x : ℂ) + b) / (c * (f x : ℂ) + d)) l
      (𝓝 (b / d)) := by
    convert ((hf.const_mul a).add_const b).div ((hf.const_mul c).add_const d)
      (show c * 0 + d ≠ 0 by simpa using hd) using 1; simp
  convert ht using 1
  · funext x
    exact cayley_smul A (f x)
  · rw [axisCurve_zero_fraction]

theorem inv_coe_tendsto_zero_of_im_atTop {α : Type*} {l : Filter α} (f : α → ℍ)
    (hf : Tendsto (fun x => (f x).im) l atTop) :
    Tendsto (fun x => ((f x : ℍ) : ℂ)⁻¹) l (𝓝 0) := by
  have hn : Tendsto (fun x => ‖((f x : ℍ) : ℂ)‖) l atTop :=
    tendsto_atTop_mono (fun x => Complex.im_le_norm (f x)) hf
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp hn

/-- Height infinity determines the actual other projective endpoint even
after an arbitrary real SL transformation; no bounded real part is required. -/
theorem cayley_smul_tendsto_of_im_atTop (A : SL(2, ℝ)) {α : Type*} {l : Filter α}
    (f : α → ℍ) (hf : Tendsto (fun x => (f x).im) l atTop) :
    Tendsto (fun x => cayley (A • f x)) l (𝓝 (axisCurve A 1)) := by
  let a : ℂ := (A 0 0 : ℂ) - I * A 1 0
  let b : ℂ := (A 0 1 : ℂ) - I * A 1 1
  let c : ℂ := (A 0 0 : ℂ) + I * A 1 0
  let d : ℂ := (A 0 1 : ℂ) + I * A 1 1
  have hfi := inv_coe_tendsto_zero_of_im_atTop f hf
  have hc : c ≠ 0 := columnDenominator_ne_zero A 0
  have ht : Tendsto (fun x => (a + b * (f x : ℂ)⁻¹) / (c + d * (f x : ℂ)⁻¹)) l
      (𝓝 (a / c)) := by
    convert ((hfi.const_mul b).const_add a).div ((hfi.const_mul d).const_add c)
      (show c + d * 0 ≠ 0 by simpa using hc) using 1; simp
  convert ht using 1
  · funext x
    rw [cayley_smul]
    change (a * (f x : ℂ) + b) / (c * (f x : ℂ) + d) = _
    have hz : (f x : ℂ) ≠ 0 := (f x).ne_zero
    calc
      _ = ((a * (f x : ℂ) + b) / (f x : ℂ)) /
          ((c * (f x : ℂ) + d) / (f x : ℂ)) := (div_div_div_cancel_right₀ hz _ _).symm
      _ = _ := by
        have hdv (u v : ℂ) : (u * (f x : ℂ) + v) / (f x : ℂ) = u + v * (f x : ℂ)⁻¹ := by
          rw [add_div, mul_div_cancel_right₀ _ hz]
          rfl
        rw [hdv, hdv]
  · rw [axisCurve_one_fraction]

end WP.Geometry.HyperbolicBoundary
