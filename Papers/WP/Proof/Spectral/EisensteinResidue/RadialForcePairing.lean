import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticActualCuspForce

/-! The radial pairing between a decaying real cusp mode and the original
compact cutoff error contributes its exact Wronskian scalar. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Set Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinResidue

open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

private def originalResidueCutoff (T y : ℝ) : ℝ := Real.smoothTransition (y-T)

private theorem complex_power_cusp_radial_pairing_integrand
    (σ : ℂ) (T : ℝ) {y : ℝ} (hy : 0<y) :
    conj ((y:ℂ)^(1-conj σ)) * incomingCuspRadialDefect σ T y * ((1/y^2:ℝ) : ℂ) =
      -((y:ℂ)*((deriv (deriv (originalResidueCutoff T)) y : ℝ) : ℂ)+2*σ*((deriv (originalResidueCutoff T) y : ℝ) : ℂ)) := by
  have hY : (y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hp (s : ℂ) : (y:ℂ)^s = Complex.exp (s*(Real.log y : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hY,←Complex.ofReal_log hy.le,mul_comm]
  have hR : conj ((y:ℂ)^(1-conj σ)) = (y:ℂ)^(1-σ) := by
    rw [hp (1-conj σ),hp (1-σ),←Complex.exp_conj,map_mul,map_sub,map_one,
      Complex.conj_ofReal,Complex.conj_conj]
  have hM : (y:ℂ)^(1-σ)*complexLogHeightWave σ y=(y:ℂ) := by
    rw [hp,complexLogHeightWave,←Complex.exp_add,←add_mul,sub_add_cancel,one_mul,←Complex.ofReal_exp,
      Real.exp_log hy]
  rw [hR,incomingCuspRadialDefect]
  let d := incomingCuspDefectConstant T y+σ*incomingCuspDefectLinear T y
  change (y:ℂ)^(1-σ) * (d*complexLogHeightWave σ y) * _ = _
  rw [show (y:ℂ)^(1-σ) * (d*complexLogHeightWave σ y) =
      d*((y:ℂ)^(1-σ)*complexLogHeightWave σ y) by ring,hM]
  unfold d
  simp only [incomingCuspDefectConstant,incomingCuspDefectLinear,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_ofNat]
  field_simp [hY]
  <;> ring_nf
  <;> rfl

/-- Pairing against the literal physical measure on an interval containing
the original cutoff transition yields the exact scalar of the residue Gram. -/
theorem original_complex_radial_force_pairing
    (σ : ℂ) (T a b : ℝ) (ha : 0<a) (haT : a<T) (hTb : T+1<b) :
    (∫ y in a..b, conj ((y:ℂ)^(1-conj σ)) * incomingCuspRadialDefect σ T y * ((1/y^2:ℝ) : ℂ)) =
      -(2*σ-1) := by
  let χ := originalResidueCutoff T
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hdχ : ContDiff ℝ (⊤ : ℕ∞) (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  let H (y : ℝ) : ℂ := (y:ℂ)*((deriv χ y : ℝ) : ℂ) + (2*σ-1)*((χ y : ℝ) : ℂ)
  let J (y : ℝ) : ℂ := -((y:ℂ)*((deriv (deriv χ) y : ℝ) : ℂ)+2*σ*((deriv χ y : ℝ) : ℂ))
  have hd (y : ℝ) : HasDerivAt (fun t => -H t) (J y) y := by
    have h₁ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
      (((hχ.differentiable (by simp)) y).hasDerivAt)
    have h₂ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
      (((hdχ.differentiable (by simp)) y).hasDerivAt)
    have hX := Complex.ofRealCLM.hasDerivAt (x := y)
    have h := ((hX.mul h₂).add (h₁.const_mul (2*σ-1))).neg
    convert h using 1
    · rfl
    · simp only [J,Function.comp_apply,Complex.ofRealCLM_apply,Complex.ofReal_one]
      ring
  have hJ : Continuous J := by
    have hDD := (contDiff_infty_iff_deriv.mp hdχ).2.continuous
    have hD := hdχ.continuous
    unfold J
    fun_prop
  have hab : a≤b := by linarith
  have hInt : (∫ y in a..b, conj ((y:ℂ)^(1-conj σ)) * incomingCuspRadialDefect σ T y * ((1/y^2:ℝ) : ℂ)) =
      ∫ y in a..b, J y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hab] at hy
    exact complex_power_cusp_radial_pairing_integrand σ T (ha.trans_le hy.1)
  have ha0 : χ =ᶠ[𝓝 a] (fun _ => 0) := by
    filter_upwards [Iio_mem_nhds haT] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by linarith [show y<T from hy])
  have hb1 : χ =ᶠ[𝓝 b] (fun _ => 1) := by
    filter_upwards [Ioi_mem_nhds hTb] with y hy
    exact Real.smoothTransition.one_of_one_le (by linarith [show T+1<y from hy])
  have hDa : deriv χ a=0 := by rw [ha0.deriv_eq,deriv_const]
  have hDb : deriv χ b=0 := by rw [hb1.deriv_eq,deriv_const]
  rw [hInt,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hJ.intervalIntegrable _ _)]
  simp [H,hDa,hDb,ha0.eq_of_nhds,hb1.eq_of_nhds]

/-- Real specialization used by the original residue Gram pairings. -/
theorem original_radial_force_pairing
    (σ T a b : ℝ) (ha : 0<a) (haT : a<T) (hTb : T+1<b) :
    (∫ y in a..b, conj ((y:ℂ)^(1-(σ:ℂ))) * incomingCuspRadialDefect (σ:ℂ) T y * ((1/y^2:ℝ) : ℂ)) =
      -((2*σ-1 : ℝ) : ℂ) := by
  simpa only [Complex.conj_ofReal,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_one] using original_complex_radial_force_pairing (σ:ℂ) T a b ha haT hTb

#print axioms original_radial_force_pairing

end WP.V5.Stage1.RegularizedHeat.EisensteinResidue
