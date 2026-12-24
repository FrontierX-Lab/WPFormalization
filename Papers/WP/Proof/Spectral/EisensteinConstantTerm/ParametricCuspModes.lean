import Papers.WP.Proof.Spectral.Funnel.Energy.CuspModes
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.CuspAtlasCount
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The actual full Fourier equation at a complex spectral parameter and
the exact two-wave constant mode away from the repeated indicial root. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

open Set Filter MeasureTheory
open scoped Topology ContDiff MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelModes
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.RegularizedHeat.CuspAtlasCount

theorem hasDerivAt_complex_exp_height (a : ℂ) (r : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (a*(t : ℂ))) (a*Complex.exp (a*(r : ℂ))) r := by
  have hLin : HasDerivAt (fun t : ℝ => a*(t : ℂ)) a r := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one] using
      (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul a
  exact (Complex.hasDerivAt_exp (a*(r : ℂ))).scomp r hLin

private theorem complex_first_order_exp_solution_on (a : ℂ) (f : ℝ → ℂ)
    (S : Set ℝ) (hS : IsOpen S) (hConn : IsPreconnected S)
    (hf : ∀ r ∈ S, HasDerivAt f (a*f r) r) :
    ∃ A : ℂ, ∀ r ∈ S, f r = A * Complex.exp (a*(r : ℂ)) := by
  let g (t : ℝ) := Complex.exp (-a*(t : ℂ))*f t
  have hg (x : ℝ) (hx : x ∈ S) : HasDerivAt g 0 x := by
    have h := (hasDerivAt_complex_exp_height (-a) x).mul (hf x hx)
    convert h using 1
    ring
  obtain ⟨A,hA⟩ := hS.exists_is_const_of_deriv_eq_zero hConn
    (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hg x hx).deriv)
  refine ⟨A,fun r hr => ?_⟩
  have hEq : Complex.exp (-a*(r : ℂ))*f r = A := hA r hr
  calc
    f r = (Complex.exp (a*(r : ℂ))*Complex.exp (-a*(r : ℂ)))*f r := by
      rw [←Complex.exp_add,show a*(r : ℂ)+ -a*(r : ℂ)=0 by ring,Complex.exp_zero,one_mul]
    _ = A*Complex.exp (a*(r : ℂ)) := by rw [mul_assoc,hEq,mul_comm]

/-- A constant-mode solution vanishing on an open tail vanishes at all
heights, including at the repeated indicial root. -/
theorem complex_constant_mode_zero_of_open_tail (s : ℂ) (f : ℝ → ℂ)
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hODE : ∀ r, deriv (deriv f) r - deriv f r = -(s * (1 - s)) * f r)
    (hTail : ∀ r, 0 < r → f r = 0) : ∀ r, f r = 0 := by
  let g (r : ℝ) := deriv f r - (1 - s) * f r
  have hg (r : ℝ) : HasDerivAt g (s * g r) r := by
    have h := (hf' r).hasDerivAt.sub ((hf r).hasDerivAt.const_mul (1 - s))
    have hEq : deriv (deriv f) r - (1 - s) * deriv f r = s * g r := by
      unfold g
      linear_combination hODE r
    change HasDerivAt (fun x => deriv f x - (1 - s) * f x)
      (deriv (deriv f) r - (1 - s) * deriv f r) r at h
    rw [hEq] at h
    exact h
  obtain ⟨A,hA⟩ := complex_first_order_exp_solution_on s g univ isOpen_univ
    isPreconnected_univ (fun r _ => hg r)
  have hNear : ∀ᶠ r in 𝓝 (1 : ℝ), r ∈ Ioi (0 : ℝ) :=
    isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Ioi 0 by norm_num)
  have hLoc : f =ᶠ[𝓝 (1 : ℝ)] (fun _ => 0) := hNear.mono fun r hr => hTail r hr
  have hDeriv : deriv f 1 = 0 := by rw [hLoc.deriv_eq]; simp
  have hVal : g 1 = 0 := by simp [g, hDeriv, hTail 1 zero_lt_one]
  have hA₀ : A = 0 :=
    (mul_eq_zero.mp ((hA 1 (mem_univ _)).symm.trans hVal)).resolve_right (Complex.exp_ne_zero _)
  have hFirst (r : ℝ) : HasDerivAt f ((1 - s) * f r) r := by
    have he : g r = 0 := by rw [hA r (mem_univ _), hA₀, zero_mul]
    exact (sub_eq_zero.mp he) ▸ (hf r).hasDerivAt
  obtain ⟨B,hB⟩ := complex_first_order_exp_solution_on (1 - s) f univ isOpen_univ
    isPreconnected_univ (fun r _ => hFirst r)
  have hB₀ : B = 0 :=
    (mul_eq_zero.mp ((hB 1 (mem_univ _)).symm.trans (hTail 1 zero_lt_one))).resolve_right
      (Complex.exp_ne_zero _)
  intro r
  rw [hB r (mem_univ _), hB₀, zero_mul]

/-- The two complex indicial roots describe the original constant-mode
profile on any connected open height interval on which the equation holds. -/
theorem complex_two_wave_constant_mode_on (s : ℂ) (hs : s ≠ 1/2) (f : ℝ → ℂ)
    (S : Set ℝ) (hS : IsOpen S) (hConn : IsPreconnected S)
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hODE : ∀ r ∈ S, deriv (deriv f) r - deriv f r = -(s*(1-s))* f r) :
    ∃ A B : ℂ, ∀ r ∈ S,
      f r = A * Complex.exp (s*(r : ℂ)) + B * Complex.exp ((1-s)*(r : ℂ)) := by
  let g (r : ℝ) := deriv f r - (1-s)*f r
  have hg (r : ℝ) (hr : r ∈ S) : HasDerivAt g (s*g r) r := by
    have hd := (hf' r).hasDerivAt.sub ((hf r).hasDerivAt.const_mul (1-s))
    convert hd using 1
    dsimp [g]
    linear_combination -(hODE r hr)
  obtain ⟨D,hD⟩ := complex_first_order_exp_solution_on s g S hS hConn hg
  let A := D/(s-(1-s))
  have hNe : s-(1-s) ≠ 0 := by
    intro h
    apply hs
    linear_combination (1/2:ℂ)*h
  have hA : (s-(1-s))*A = D := by
    dsimp [A]
    field_simp [hNe]
  let w (r : ℝ) := f r - A*Complex.exp (s*(r : ℂ))
  have hw (r : ℝ) (hr : r ∈ S) : HasDerivAt w ((1-s)*w r) r := by
    have hd := (hf r).hasDerivAt.sub ((hasDerivAt_complex_exp_height s r).const_mul A)
    convert hd using 1
    have h : g r = D*Complex.exp (s*(r : ℂ)) := hD r hr
    change deriv f r - (1-s)*f r = _ at h
    rw [←hA] at h
    dsimp [w]
    linear_combination -h
  obtain ⟨B,hB⟩ := complex_first_order_exp_solution_on (1-s) w S hS hConn hw
  refine ⟨A,B,fun r hr => ?_⟩
  exact sub_eq_iff_eq_add.mp (hB r hr) |>.trans (add_comm _ _)

/-- The two complex indicial roots give the precise solution of the original
constant-mode differential equation on the full logarithmic height line. -/
theorem complex_two_wave_constant_mode (s : ℂ) (hs : s ≠ 1/2) (f : ℝ → ℂ)
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hODE : ∀ r, deriv (deriv f) r - deriv f r = -(s*(1-s))* f r) :
    ∃ A B : ℂ, ∀ r : ℝ, f r = A * Complex.exp (s*(r : ℂ)) + B * Complex.exp ((1-s)*(r : ℂ)) := by
  obtain ⟨A,B,h⟩ := complex_two_wave_constant_mode_on s hs f univ isOpen_univ
    isPreconnected_univ hf hf' (fun r _ => hODE r)
  exact ⟨A,B,fun r => h r (mem_univ r)⟩

/-- Square integrability of the two waves in the conjugated half-line
measure removes the coefficient of the exponentially increasing wave. -/
theorem complex_conjugated_incoming_coefficient_zero (s A B : ℂ) (hs : 1/2 < s.re)
    (hL2 : IntegrableOn (fun r : ℝ => ‖A*Complex.exp ((s-1/2)*(r : ℂ)) +
      B*Complex.exp ((1/2-s)*(r : ℂ))‖^2) (Ioi 0)) : A = 0 := by
  let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let f (r : ℝ) := A*Complex.exp ((s-1/2)*(r : ℂ))
  let g (r : ℝ) := B*Complex.exp ((1/2-s)*(r : ℂ))
  have hf : Continuous f := continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hg : Continuous g := continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hOut : Integrable (fun r => ‖g r‖^2) μ := by
    have hHalf : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
    have hNorm (r : ℝ) : ‖g r‖^2 = Real.exp ((2*(1/2-s.re))*r)*‖B‖^2 := by
      have hRe : ((1/2-s)*(r : ℂ)).re = (1/2-s.re)*r := by
        rw [hHalf]
        simp [Complex.mul_re,Complex.sub_re]
      have hE : Real.exp ((1/2-s.re)*r)^2 = Real.exp ((2*(1/2-s.re))*r) := by
        rw [pow_two,←Real.exp_add]
        congr 1
        ring
      simp only [g,norm_mul,Complex.norm_exp,hRe,mul_pow,hE]
      exact mul_comm _ _
    simpa only [hNorm] using (integrableOn_exp_mul_Ioi (show 2*(1/2-s.re)<0 by linarith) 0).mul_const (‖B‖^2)
  have hBoth : MemLp (f+g) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hf.add hg).aestronglyMeasurable).mpr hL2
  have hG : MemLp g 2 μ := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr hOut
  have hIn : Integrable (fun r => ‖f r‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp (by simpa using hBoth.sub hG)
  by_contra hA
  have hC : Integrable (fun _ : ℝ => ‖A‖^2) μ := by
    apply hIn.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hE : ‖A‖ ≤ ‖f r‖ := by
      change ‖A‖ ≤ ‖A*Complex.exp ((s-1/2)*(r : ℂ))‖
      rw [norm_mul,Complex.norm_exp]
      apply le_mul_of_one_le_right (norm_nonneg _)
      rw [Real.one_le_exp_iff]
      have hRe : ((s-1/2)*(r : ℂ)).re = (s.re-1/2) * r := by
        have hHalf : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
        rw [hHalf]
        simp [Complex.mul_re,Complex.sub_re]
      rw [hRe]
      exact mul_nonneg (by linarith) (le_of_lt hr)
    exact pow_le_pow_left₀ (norm_nonneg _) hE 2
  have hFin := (integrable_const_iff_isFiniteMeasure (pow_ne_zero 2 (norm_ne_zero_iff.mpr hA))).mp hC
  have hTop := hFin.measure_univ_lt_top
  simp [μ,Real.volume_Ioi] at hTop

variable (Γ : Subgroup SL(2,ℝ)) (C : Cusps.CuspAtlas Γ)

/-- The complete actual period-one Fourier equation for any original smooth
wave at a complex spectral parameter on the heights where it is homogeneous. -/
theorem actual_complex_log_cusp_fourier_equation_on (u : ActualPDE.Surface Γ → ℂ) (i : Fin C.count)
    (Y : ℝ) (hY : 0 < Y) (eigenvalue : ℂ)
    (hu : ContDiffOn ℝ 2 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (S : Set ℝ)
    (hPDE : ∀ r ∈ S, ∀ t : ℝ,
      let z := C.scaling i • logarithmicCuspPoint Y hY (r,t)
      ActualPDE.positiveHyperbolicExpression Γ u z = eigenvalue * u (OrbitSurface.projection Γ z))
    (m : ℤ) :
    let a := actualRadialCoefficient (actualLogCuspPullback Γ u (C.scaling i) Y hY) m
    Differentiable ℝ a ∧ Differentiable ℝ (deriv a) ∧ ∀ r ∈ S,
      deriv (deriv a) r - deriv a r = (((4*Real.pi^2*(m:ℝ)^2*(Y*Real.exp r)^2 : ℝ) : ℂ)-eigenvalue) • a r := by
  let f := actualLogCuspPullback Γ u (C.scaling i) Y hY
  obtain ⟨hF,hEq⟩ := actual_log_cusp_complex_eigen_equation_on Γ (by rfl : (2 : WithTop ℕ∞) ≤ 2)
    u (C.scaling i) Y hY eigenvalue hu S hPDE
  have hf₁ : ContDiff ℝ 1 (radialPartial f) := by
    exact (hF.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hD : deriv (actualRadialCoefficient f m) = actualRadialCoefficient (radialPartial f) m := by
    funext r
    exact (hasDerivAt_actualRadialCoefficient f (hF.of_le (by norm_num)) m r).deriv
  refine ⟨(contDiff_actualRadialCoefficient f (hF.of_le (by norm_num)) m).differentiable (by simp),
    hD ▸ (contDiff_actualRadialCoefficient _ hf₁ m).differentiable (by simp), fun r hr => ?_⟩
  exact cusp_mode_projection_c2_complex Y eigenvalue f hF m r
    (actual_log_cusp_periodic Γ u (C.scaling i) Y hY (C.generator i) (generator_inFrame Γ C i) r) (hEq r hr)

/-- The complete actual period-one Fourier equation for any original smooth
wave at a complex spectral parameter. No global L² condition is needed. -/
theorem actual_complex_log_cusp_fourier_equation (u : ActualPDE.Surface Γ → ℂ) (i : Fin C.count)
    (Y : ℝ) (hY : 0 < Y) (eigenvalue : ℂ)
    (hu : ContDiffOn ℝ 2 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hPDE : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z =
      eigenvalue*u (OrbitSurface.projection Γ z)) (m : ℤ) :
    let a := actualRadialCoefficient (actualLogCuspPullback Γ u (C.scaling i) Y hY) m
    Differentiable ℝ a ∧ Differentiable ℝ (deriv a) ∧ ∀ r,
      deriv (deriv a) r - deriv a r = (((4*Real.pi^2*(m:ℝ)^2*(Y*Real.exp r)^2 : ℝ) : ℂ)-eigenvalue) • a r := by
  obtain ⟨ha,ha',h⟩ := actual_complex_log_cusp_fourier_equation_on Γ C u i Y hY eigenvalue hu
    univ (fun r _ t => hPDE (C.scaling i • logarithmicCuspPoint Y hY (r,t))) m
  exact ⟨ha,ha',fun r => h r (mem_univ r)⟩

/-- The original constant Fourier coefficient is exactly a two-wave
combination in its prescribed physical logarithmic cusp coordinate. -/
theorem actual_complex_cusp_constant_mode_two_waves (u : ActualPDE.Surface Γ → ℂ) (i : Fin C.count)
    (Y : ℝ) (hY : 0 < Y) (s : ℂ) (hs : s ≠ 1/2)
    (hu : ContDiffOn ℝ 2 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hPDE : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z =
      s*(1-s)*u (OrbitSurface.projection Γ z)) :
    ∃ A B : ℂ, ∀ r : ℝ, actualRadialCoefficient (actualLogCuspPullback Γ u (C.scaling i) Y hY) 0 r =
      A*Complex.exp (s*(r : ℂ)) + B*Complex.exp ((1-s)*(r : ℂ)) := by
  obtain ⟨ha,ha',hEq⟩ := actual_complex_log_cusp_fourier_equation Γ C u i Y hY (s*(1-s)) hu hPDE 0
  refine complex_two_wave_constant_mode s hs _ ha ha' fun r => ?_
  simpa only [Int.cast_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,zero_mul,
    Complex.ofReal_zero,zero_sub,smul_eq_mul] using hEq r

#print axioms complex_two_wave_constant_mode
#print axioms complex_conjugated_incoming_coefficient_zero
#print axioms actual_complex_log_cusp_fourier_equation
#print axioms actual_complex_cusp_constant_mode_two_waves

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
