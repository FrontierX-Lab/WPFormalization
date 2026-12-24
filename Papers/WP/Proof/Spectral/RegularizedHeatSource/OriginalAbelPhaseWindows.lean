import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalCompactAbelTrace
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelDiagonalFourier
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalScaledPositiveAbelTest
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalPointTestDomination
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalDigammaPolynomialBound
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ActualDigammaGaussian
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ScaledPhaseWindow

/-! A physically compressed positive Abel test bounds the accumulated
original scattering phase on every growing critical-frequency window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.AmbientSpectral WP.Geometry.HyperbolicModel WP.V5.Spectral.DetectorProof
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Spectral.HuangContinuous WP.V5.Spectral.MultiplierExistence WP.V5.Spectral.MultiplierProperties
open ActualOperator PartialSpectral

/-- The real digamma density on the unchanged critical coordinate. -/
def originalDigammaWeight (r : ℝ) := (Complex.digamma (1+Complex.I*(r:ℂ))).re+Real.log 2

theorem measurable_originalDigammaWeight : Measurable originalDigammaWeight := by
  let a (r : ℝ) : ℂ := 1+(r:ℂ)*Complex.I
  have hAc : Continuous a := by fun_prop
  have ha := hAc.measurable
  have hg : Continuous (fun r : ℝ => Complex.Gamma (a r)) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    apply ContinuousAt.comp (Complex.continuousAt_Gamma _ ?_) hAc.continuousAt
    intro n hn
    have h := congrArg Complex.re hn
    simp [a,Complex.mul_re] at h
    linarith only [h,Nat.cast_nonneg (α:=ℝ) n]
  have h := ((Complex.continuous_re.measurable.comp
    (((measurable_deriv Complex.Gamma).comp ha).div
      hg.measurable)).add_const (Real.log 2))
  convert h using 1
  funext r
  simp [a,originalDigammaWeight,Complex.digamma,logDeriv,mul_comm]

private theorem scaled_positive_fourier_moment
    (w : ℝ→ℝ) (h₀ : ∀ r,0≤w r) (hI : Integrable w)
    (hI₂ : Integrable (fun r => w r*r^2)) (R : ℝ) (hR : 1≤R) :
    (∫ r,w (r/R)*(1+r^2)) ≤ R^3*(∫ r,w r+w r*r^2) := by
  have hRp : 0<R := zero_lt_one.trans_le hR
  let F (r : ℝ) := w r*(1+(R*r)^2)
  have he : (fun r => w (r/R)*(1+r^2))=fun r => F (R⁻¹*r) := by
    funext r
    dsimp [F]
    rw [div_eq_inv_mul,←mul_assoc,mul_inv_cancel₀ hRp.ne',one_mul]
  rw [he,Measure.integral_comp_inv_mul_left,abs_of_pos hRp,smul_eq_mul]
  have hFI : Integrable F := by
    apply (hI.add (hI₂.const_mul (R^2))).congr
    exact ae_of_all _ fun r => by change w r+R^2*(w r*r^2)=F r; dsimp [F]; ring
  have hT : (∫ r,F r)≤R^2*(∫ r,w r+w r*r^2) := by
    rw [←integral_const_mul]
    apply integral_mono hFI ((hI.add hI₂).const_mul _)
    intro r
    have hRs : 1≤R^2 := one_le_pow₀ hR
    have h := mul_le_mul_of_nonneg_right hRs (h₀ r)
    change F r≤R^2*(w r+w r*r^2)
    dsimp [F]
    nlinarith only [h]
  exact (mul_le_mul_of_nonneg_left hT hRp.le).trans_eq (by ring)

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local notation "D" => C.lift.group
local notation "Q" => ActualPDE.Surface D
local notation "μ" => ActualPDE.surfaceArea D

/-- The fixed phase density in the actual compact trace has polynomial
window mass. The bound includes every critical frequency and zero cusps. -/
theorem original_abel_phase_window_polynomial
    (hG : GraphSingleValued (closedDifferentialGraph D)) (hArea : μ univ≠⊤)
    (E : Fin C.atlas.count→ℂ→Q→ℂ) (S P : ℝ→ℝ)
    (hS : Continuous S) (hS₀ : ∀ r,0≤S r) (hP : Continuous P)
    (A : ℝ) (hA : 0≤A) (hPB : ∀ r,|P r|≤A)
    (hTrace : OriginalCompactPositiveAbelTrace C hG E S P) :
    ∃ B : ℝ,0≤B ∧ ∀ R : ℝ,0≤R → ∫ r in Icc (-R) R,S r ≤ B*(R+1)^3 := by
  obtain ⟨b⟩ := huang_multiplier_nonempty
  let w := originalAbelFourierReal b.h
  obtain ⟨hw,hwI,hwMom,hwInv,hwHalf,hwDecay⟩ := original_even_abel_fourier_data b.h
    (multiplier_h_smooth b) (multiplier_h_compact b) (multiplier_h_even b)
  have hw₀ (r : ℝ) : 0≤w r := f_real_nonneg b r
  have hwZero : w 0=1 := by
    unfold w originalAbelFourierReal
    simp only [Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,integral_complex_ofReal,Complex.ofReal_re]
    exact b.integral_h
  have hw2 : Integrable (fun r => w r*r^2) := by
    apply (hwMom 2).congr
    exact ae_of_all _ fun r => by
      change ‖w r‖*‖r‖^2=w r*r^2
      rw [Real.norm_of_nonneg (hw₀ r),Real.norm_eq_abs,sq_abs]
  let Q₀ := ∫ r,w r+w r*r^2
  have hQ₀ : 0≤Q₀ := integral_nonneg (fun r => add_nonneg (hw₀ r) (mul_nonneg (hw₀ r) (sq_nonneg r)))
  obtain ⟨J,hJ,hJB⟩ := original_digamma_polynomial_bound
  obtain ⟨V,hV,hVB⟩ := original_abel_primitive_gaussian_majorant D hArea 1 zero_lt_one
  obtain ⟨M,hM⟩ := (multiplier_h_compact b).exists_bound_of_continuous (multiplier_h_smooth b).continuous
  have hM₀ : 0≤M := (norm_nonneg _).trans (hM 0)
  let U := M*Real.exp (b.L^2/4)
  let L := ((n:ℝ)-(scatteringMatrix D C.atlas E (1/2)).trace.re)/4
  let K := 4*Real.pi*(Measure.real μ univ*(1/(4*Real.pi))*Q₀+U*V+|L|)+
    ((2*(n:ℝ))*J+A)*Q₀
  have hK : 0≤K := by dsimp [K,U]; positivity
  apply phase_window_bound_of_scaled_test S w hS hS₀ hw hw₀ (by rw [hwZero]; norm_num) K hK 3
  intro R hR
  have hRp : 0<R := zero_lt_one.trans_le hR
  let f := originalScaledPositiveAbelTest b R
  let H := originalAbelFourierReal f
  let q (ell : ℝ) := originalAbelEnergyMultiplier f (max 0 ell)
  obtain ⟨hf,hfc,hEven,hf₀,hfCut,hq,hqBD,hqf,hqW⟩ := original_scaled_abel_test_properties b R hR
  have hH (r : ℝ) : H r=w (r/R) := by
    change (∫ x : ℝ,(originalScaledPositiveAbelTest b R x:ℂ)*Complex.exp (-Complex.I*(r:ℂ)*x)).re=_
    rw [original_scaled_abel_transform b R hRp,←Complex.ofReal_div]
    rfl
  obtain ⟨hHC,hHI,hMom,hInv,hHalf,hDecay⟩ := original_even_abel_fourier_data f hf hfc hEven
  have hH₀ (r : ℝ) : 0≤H r := (hH r).symm ▸ hw₀ (r/R)
  have hH₂ : Integrable (fun r => ‖H r‖*r^2) := by simpa only [Real.norm_eq_abs,sq_abs] using hMom 2
  have hH₂' : Integrable (fun r => H r*r^2) := hH₂.congr (ae_of_all _ fun r => by
    change ‖H r‖*r^2=H r*r^2
    rw [Real.norm_of_nonneg (hH₀ r)])
  have hHIm : Integrable (fun r => H r*(1+r^2)) := by
    apply (hHI.add hH₂').congr
    exact ae_of_all _ fun r => by change H r+H r*r^2=H r*(1+r^2); ring
  have hQ : Integrable q (pointSpectralMeasure (laplacian D hG)) := by
    obtain ⟨B₀,hB₀,hB₀'⟩ := hDecay 0
    obtain ⟨B₂,hB₂,hB₂'⟩ := hDecay 28
    let c := max 1 b.endpoint+B₀+B₂
    have hc : 0≤c := by dsimp [c]; positivity
    have he (r : ℝ) : q (1/4+r^2)=H r := (hqW r).trans (hH r).symm
    obtain ⟨M,hM,hbound⟩ := original_point_compact_multiplier_dominated D hG hArea
      (fun _ => q) (fun _ => H) (fun _ => he) c hc
      (fun _ x _ _ => by rw [Real.norm_of_nonneg (hqBD x).1]; dsimp [c]; linarith [(hqBD x).2])
      (fun _ r => by
        change ‖H r‖≤c
        have hh : ‖r‖^0*‖H r‖≤B₀ := hB₀' r
        simp only [pow_zero,one_mul] at hh
        dsimp only [c]
        have hA : 0 ≤ max 1 b.endpoint := zero_le_one.trans (le_max_left _ _)
        linarith only [hh,hA,hB₂])
      (fun _ r => by
        change |r|^28*‖H r‖≤c
        have hh : ‖r‖^28*‖H r‖≤B₂ := hB₂' r
        rw [Real.norm_eq_abs r] at hh
        dsimp only [c]
        have hA : 0 ≤ max 1 b.endpoint := zero_le_one.trans (le_max_left _ _)
        linarith only [hh,hA,hB₀])
    exact hM.mono' hq.aestronglyMeasurable (hbound.mono fun _ h => h 0)
  have hT : 0<b.L/R+1 := add_pos (div_pos b.L_pos hRp) zero_lt_one
  obtain ⟨hSI,hEq⟩ := hTrace f H q hf hfc hEven (b.L/R+1) hT
    (fun u hu => hfCut u (lt_add_one _ |>.trans hu)) hHC hHI hH₀ hH₂ hInv hHalf hq.measurable
    ⟨max 1 b.endpoint,hqBD⟩ hqf (fun r => (hqW r).trans (hH r).symm) hQ
  refine ⟨hSI.congr (ae_of_all _ fun r => congrArg (fun x : ℝ => x*S r) (hH r)),?_⟩
  have hHImB : (∫ r,H r*(1+r^2))≤R^3*Q₀ := by
    simp_rw [hH]
    exact scaled_positive_fourier_moment w hw₀ hwI hw2 R hR
  have hBoundDig (r : ℝ) : ‖H r*originalDigammaWeight r‖≤J*(H r*(1+r^2)) := by
    rw [norm_mul,Real.norm_of_nonneg (hH₀ r),Real.norm_eq_abs]
    calc
      _ ≤ H r*(J*(1+r^2)) := mul_le_mul_of_nonneg_left (hJB r) (hH₀ r)
      _ = _ := by ring
  have hDigI : Integrable (fun r => H r*originalDigammaWeight r) := by
    apply (hHIm.const_mul J).mono' (hHC.measurable.mul measurable_originalDigammaWeight).aestronglyMeasurable
    exact ae_of_all _ hBoundDig
  have hDig : |∫ r,H r*originalDigammaWeight r|≤J*(R^3*Q₀) := by
    rw [←Real.norm_eq_abs]
    calc
      _ ≤ ∫ r,‖H r*originalDigammaWeight r‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ r,J*(H r*(1+r^2)) := integral_mono hDigI.norm (hHIm.const_mul J) hBoundDig
      _ = J*(∫ r,H r*(1+r^2)) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hHImB hJ
  have hPointP (r : ℝ) : ‖H r*P r‖≤A*H r := by
    rw [norm_mul,Real.norm_of_nonneg (hH₀ r),Real.norm_eq_abs,mul_comm A]
    exact mul_le_mul_of_nonneg_left (hPB r) (hH₀ r)
  have hPI : Integrable (fun r => H r*P r) := by
    apply (hHI.const_mul A).mono' (hHC.mul hP).aestronglyMeasurable
    exact ae_of_all _ hPointP
  have hPInt : |∫ r,H r*P r|≤A*(R^3*Q₀) := by
    rw [←Real.norm_eq_abs]
    calc
      _ ≤ ∫ r,‖H r*P r‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ r,A*(H r*(1+r^2)) := by
        apply integral_mono hPI.norm (hHIm.const_mul A)
        intro r
        change ‖H r*P r‖≤A*(H r*(1+r^2))
        exact (hPointP r).trans (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (hH₀ r) (by nlinarith)) hA)
      _ = A*(∫ r,H r*(1+r^2)) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hHImB hA
  have hOrb : |originalAbelPrimitiveTrace D f|≤R*U*V := by
    apply hVB f (R*U) (by dsimp [U]; positivity)
    intro x hx
    rw [abs_of_nonneg (hf₀ x)]
    by_cases hxL : b.L/R<x
    · rw [hfCut x hxL]
      dsimp [U]
      positivity
    · have hxB : x≤b.L := (le_of_not_gt hxL).trans (div_le_self b.L_pos.le hR)
      have hE : 1≤Real.exp (b.L^2/4)*Real.exp (-x^2/4) := by
        rw [←Real.exp_add,Real.one_le_exp_iff]
        nlinarith only [mul_le_mul hxB hxB hx.le b.L_pos.le]
      have hB : f x≤R*M := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM _)) hRp.le
      refine hB.trans ?_
      dsimp only [U]
      simpa only [mul_assoc,mul_one] using mul_le_mul_of_nonneg_left hE (mul_nonneg hRp.le hM₀)
  have hPlane : radialKernel f 0≤(1/(4*Real.pi))*(R^3*Q₀) := by
    rw [original_abel_diagonal_fourier f H hf hHI hH₂ hInv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hRHS : (∫ r,H r*r*Real.tanh (Real.pi*r))≤∫ r,H r*(1+r^2) := by
      have hB (r : ℝ) : ‖r*Real.tanh (Real.pi*r)‖≤1+r^2 := by
        rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
        refine (mul_le_of_le_one_right (abs_nonneg r) (abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le,
          (Real.tanh_lt_one _).le⟩)).trans ?_
        nlinarith only [sq_nonneg (|r|-1),sq_abs r]
      have hI : Integrable (fun r => H r*r*Real.tanh (Real.pi*r)) := by
        have hTan : Continuous (fun r : ℝ => Real.tanh (Real.pi*r)) := by
          simp only [Real.tanh_eq_sinh_div_cosh]
          exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => (Real.cosh_pos _).ne')
        apply hHIm.mono' ((hHC.mul continuous_id).mul hTan).aestronglyMeasurable
        exact ae_of_all _ fun r => by
          change ‖H r*r*Real.tanh (Real.pi*r)‖≤H r*(1+r^2)
          rw [mul_assoc,norm_mul,Real.norm_of_nonneg (hH₀ r)]
          exact mul_le_mul_of_nonneg_left (hB r) (hH₀ r)
      apply integral_mono hI hHIm
      intro r
      change H r*r*Real.tanh (Real.pi*r)≤H r*(1+r^2)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB r)) (hH₀ r)
    exact hRHS.trans hHImB
  have hNorm : H 0=1 := by simp [hH,hwZero]
  have hPoint₀ : 0≤∫ x,q x ∂pointSpectralMeasure (laplacian D hG) :=
    integral_nonneg (fun x => (hqBD x).1)
  have hSmall : (∫ r,H r*S r)≤K*(R+1)^3 := by
    rw [show (∫ r,H r*(S r+P r))=(∫ r,H r*S r)+(∫ r,H r*P r) by
      simp_rw [mul_add]
      exact integral_add hSI hPI] at hEq
    rw [hNorm] at hEq
    have hE : (∫ r,H r*S r)=4*Real.pi*(Measure.real μ univ*radialKernel f 0+
        originalAbelPrimitiveTrace D f+L-(∫ x,q x ∂pointSpectralMeasure (laplacian D hG)))-
        (2*(n:ℝ))*(∫ r,H r*originalDigammaWeight r)-(∫ r,H r*P r) := by
      dsimp only [L,originalDigammaWeight]
      dsimp only at hEq
      simp only [Complex.ofReal_zero,zero_mul,add_zero,mul_one] at hEq
      field_simp [Real.pi_ne_zero] at hEq ⊢
      nlinarith only [hEq]
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hPlane (show 0≤Measure.real μ univ from ENNReal.toReal_nonneg)
    have h2 := (le_abs_self _).trans hOrb
    have h3 := le_abs_self L
    have h4 := (neg_le_abs _).trans hDig
    have h5 := (neg_le_abs _).trans hPInt
    have hR₁ : 1≤(R+1)^3 := one_le_pow₀ (by linarith)
    have hR₂ : R≤(R+1)^3 := by
      have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hR : 1≤R^2) hRp.le
      have h₃ := pow_le_pow_left₀ hRp.le (by linarith : R≤R+1) 3
      nlinarith only [h,h₃]
    have hR₃ : R^3≤(R+1)^3 := pow_le_pow_left₀ hRp.le (by linarith) _
    have hG₁ := mul_le_mul_of_nonneg_right hR₃ (show 0≤Measure.real μ univ*(1/(4*Real.pi))*Q₀ by positivity)
    have hG₂ := mul_le_mul_of_nonneg_right hR₂ (show 0≤U*V by dsimp [U]; positivity)
    have hG₃ := mul_le_mul_of_nonneg_right hR₁ (abs_nonneg L)
    have hG₄ := mul_le_mul_of_nonneg_left h4 (show 0≤2*(n:ℝ) by positivity)
    have hG₅ := mul_le_mul_of_nonneg_right hR₃ (show 0≤((2*(n:ℝ))*J+A)*Q₀ by positivity)
    have hAux := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) (show 0≤4*Real.pi by positivity)
    have hAux' := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hG₁ hG₂) hG₃) (show 0≤4*Real.pi by positivity)
    have hPoint' := mul_nonneg (show 0≤4*Real.pi by positivity) hPoint₀
    dsimp only [K]
    nlinarith only [hAux,hAux',hG₄,hG₅,h5,hPoint']
  simpa only [hH] using hSmall

end WP.V5.Stage1.RegularizedHeat
