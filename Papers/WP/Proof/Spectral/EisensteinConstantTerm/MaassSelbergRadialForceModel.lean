import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticActualCuspForce
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MaassSelbergRadialBoundary

/-! The exact physical force difference in the smooth chart has only the
first-cutoff-derivative Wronskian term. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open scoped ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

/-- Two width-one constant modes in the actual physical height. -/
def maassSelbergHeightWaves (s a b : ℂ) (y : ℝ) : ℂ :=
  a*complexLogHeightWave s y+b*complexLogHeightWave (1-s) y

/-- The literal height derivative of the two constant modes. -/
def maassSelbergHeightWavesDerivative (s a b : ℂ) (y : ℝ) : ℂ :=
  a*((s/(y:ℂ))*complexLogHeightWave s y)+
    b*(((1-s)/(y:ℂ))*complexLogHeightWave (1-s) y)

private theorem hasDerivAt_maass_height_wave (s : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (complexLogHeightWave s) ((s/(y : ℂ))*complexLogHeightWave s y) y := by
  have hLog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((y : ℂ)⁻¹) y := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (Real.hasDerivAt_log hy.ne')
    change HasDerivAt (Complex.ofRealCLM ∘ Real.log) ((y : ℂ)⁻¹) y
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_inv] using h
  have h := (Complex.hasDerivAt_exp (s*(Real.log y : ℂ))).scomp y (hLog.const_mul s)
  change HasDerivAt (Complex.exp ∘ (fun t : ℝ => s*(Real.log t : ℂ))) _ y
  simpa only [complexLogHeightWave,smul_eq_mul,div_eq_mul_inv] using h

private theorem hasDerivAt_exponent_over_height (s : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => s/(t : ℂ)) (-s/(y : ℂ)^2) y := by
  have hZ := Complex.ofReal_ne_zero.mpr hy.ne'
  have h := (hasDerivAt_inv hZ).scomp y (Complex.ofRealCLM.hasDerivAt (x := y))
  convert h.const_mul s using 1
  · funext x
    simp [div_eq_mul_inv]
  · simp [div_eq_mul_inv]

private theorem scaled_cutoff_radial_defect
    (s : ℂ) (T : ℝ) {y : ℝ} (hy : 0<y) :
    incomingCuspRadialDefect s T y*((1/y^2:ℝ):ℂ) =
      -(↑(deriv (deriv (fun r : ℝ => Real.smoothTransition (r-T))) y) : ℂ) *
        complexLogHeightWave s y -
      2*(↑(deriv (fun r : ℝ => Real.smoothTransition (r-T)) y) : ℂ) *
        ((s/(y:ℂ))*complexLogHeightWave s y) := by
  have hY : (y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hy.ne'
  unfold incomingCuspRadialDefect incomingCuspDefectConstant incomingCuspDefectLinear
  let χ (r : ℝ) := Real.smoothTransition (r-T)
  change (-(↑(y^2*deriv (deriv χ) y):ℂ)+
      s*(-(↑(2*y*deriv χ y):ℂ))) * complexLogHeightWave s y * ((1/y^2:ℝ):ℂ) = _
  push_cast
  field_simp [hY]
  ring

/-- In the two physical forcing terms the second cutoff derivatives
cancel exactly, leaving the literal radial Wronskian. -/
theorem maass_selberg_radial_force_difference
    (s t a b c d : ℂ) (T : ℝ) {y : ℝ} (hy : 0<y) :
    let ξ := 1-Real.smoothTransition (y-T)
    let ξ₁ := -deriv (fun v : ℝ => Real.smoothTransition (v-T)) y
    let M := maassSelbergHeightWaves s a b y
    let N := maassSelbergHeightWaves t c d y
    let M₁ := maassSelbergHeightWavesDerivative s a b y
    let N₁ := maassSelbergHeightWavesDerivative t c d y
    let F := a*incomingCuspRadialDefect s T y+b*incomingCuspRadialDefect (1-s) T y
    let G := c*incomingCuspRadialDefect t T y+d*incomingCuspRadialDefect (1-t) T y
    (conj ((ξ:ℂ)*N)*F-conj G*((ξ:ℂ)*M))*((1/y^2:ℝ):ℂ) =
      ((2*ξ*ξ₁:ℝ):ℂ)*(conj N*M₁-conj N₁*M) := by
  dsimp only
  let ξ : ℝ := 1-Real.smoothTransition (y-T)
  let ξ₁ : ℝ := -deriv (fun v : ℝ => Real.smoothTransition (v-T)) y
  let B₂ : ℝ := deriv (deriv (fun v : ℝ => Real.smoothTransition (v-T))) y
  let M := maassSelbergHeightWaves s a b y
  let N := maassSelbergHeightWaves t c d y
  let M₁ := maassSelbergHeightWavesDerivative s a b y
  let N₁ := maassSelbergHeightWavesDerivative t c d y
  let F := a*incomingCuspRadialDefect s T y+b*incomingCuspRadialDefect (1-s) T y
  let G := c*incomingCuspRadialDefect t T y+d*incomingCuspRadialDefect (1-t) T y
  let ω : ℝ := 1/y^2
  change (conj ((ξ:ℂ)*N)*F-conj G*((ξ:ℂ)*M))*(ω:ℂ)=
    ((2*ξ*ξ₁:ℝ):ℂ)*(conj N*M₁-conj N₁*M)
  have hForm (z A B : ℂ) :
      (A*incomingCuspRadialDefect z T y+B*incomingCuspRadialDefect (1-z) T y)*(ω:ℂ) =
        -(B₂:ℂ)*maassSelbergHeightWaves z A B y+
          2*(ξ₁:ℂ)*maassSelbergHeightWavesDerivative z A B y := by
    rw [add_mul,mul_assoc,mul_assoc,scaled_cutoff_radial_defect z T hy,
      scaled_cutoff_radial_defect (1-z) T hy]
    dsimp only [ξ₁,B₂,maassSelbergHeightWaves,maassSelbergHeightWavesDerivative]
    push_cast
    ring
  calc
    _ = conj ((ξ:ℂ)*N)*(F*(ω:ℂ))-conj (G*(ω:ℂ))*((ξ:ℂ)*M) := by
      simp only [map_mul,Complex.conj_ofReal]
      ring
    _ = _ := by
      rw [show F*(ω:ℂ)=-(B₂:ℂ)*M+2*(ξ₁:ℂ)*M₁ from hForm s a b,
        show G*(ω:ℂ)=-(B₂:ℂ)*N+2*(ξ₁:ℂ)*N₁ from hForm t c d]
      simp only [map_mul,map_add,map_neg,map_ofNat,Complex.conj_ofReal]
      push_cast
      ring

/-- The width-one plane height waves solve the literal positive
Laplacian eigen-equation in their physical height coordinate. -/
theorem maass_selberg_height_waves_derivative
    (s a b : ℂ) {y : ℝ} (hy : 0<y) :
    HasDerivAt (maassSelbergHeightWaves s a b)
      (maassSelbergHeightWavesDerivative s a b y) y ∧
    HasDerivAt (maassSelbergHeightWavesDerivative s a b)
      (-(s*(1-s))/(y:ℂ)^2*maassSelbergHeightWaves s a b y) y := by
  have h₁ (z : ℂ) := hasDerivAt_maass_height_wave z hy
  constructor
  · exact ((h₁ s).const_mul a).add ((h₁ (1-s)).const_mul b)
  · have h₂ (z : ℂ) := (hasDerivAt_exponent_over_height z hy).mul (h₁ z)
    have h := ((h₂ s).const_mul a).add ((h₂ (1-s)).const_mul b)
    convert h using 1
    · funext x
      rfl
    · simp only [maassSelbergHeightWaves]
      have hY : (y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hy.ne'
      field_simp [hY]
      ring

/-- The actual two-wave Wronskian has exactly the eigenvalue difference
times the radial cross mass in the original hyperbolic area density. -/
theorem maass_selberg_wronskian_height_derivative
    (s t a b c d : ℂ) {y : ℝ} (hy : 0<y) :
    let M := maassSelbergHeightWaves s a b
    let N := maassSelbergHeightWaves t c d
    let M₁ := maassSelbergHeightWavesDerivative s a b
    let N₁ := maassSelbergHeightWavesDerivative t c d
    HasDerivAt (fun x => conj (N x)*M₁ x-conj (N₁ x)*M x)
      ((conj (t*(1-t))-s*(1-s))*conj (N y)*M y*((1/y^2:ℝ):ℂ)) y := by
  dsimp only
  obtain ⟨hM,hM₁⟩ := maass_selberg_height_waves_derivative s a b hy
  obtain ⟨hN,hN₁⟩ := maass_selberg_height_waves_derivative t c d hy
  have hN' := (Complex.conjCLE : ℂ→L[ℝ]ℂ).hasFDerivAt.comp_hasDerivAt y hN
  have hN₁' := (Complex.conjCLE : ℂ→L[ℝ]ℂ).hasFDerivAt.comp_hasDerivAt y hN₁
  convert (hN'.mul hM₁).sub (hN₁'.mul hM) using 1
  · funext x
    rfl
  · simp only [Function.comp_apply,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply]
    change _ = (conj (maassSelbergHeightWavesDerivative t c d y) *
        maassSelbergHeightWavesDerivative s a b y +
      conj (maassSelbergHeightWaves t c d y) *
        (-(s*(1-s))/(y:ℂ)^2*maassSelbergHeightWaves s a b y)) -
      (conj (-(t*(1-t))/(y:ℂ)^2*maassSelbergHeightWaves t c d y) *
        maassSelbergHeightWaves s a b y +
      conj (maassSelbergHeightWavesDerivative t c d y) *
        maassSelbergHeightWavesDerivative s a b y)
    simp only [map_div₀,map_neg,map_pow,Complex.conj_ofReal,map_mul]
    push_cast
    have hY : (y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hy.ne'
    field_simp [hY]
    ring

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
