import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelPhaseWindows
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalCompactGaussianSpectralTests
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalGaussianPhaseDomination
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PhaseWindowHeat
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneDensity

/-! The positive real heat formula on the literal original surface, from
one sequence of compact Abel tests on all four parts of the trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.AmbientSpectral WP.Geometry.HyperbolicModel WP.V5.Spectral.DetectorProof
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.OrbitalGaussian WP.Task2.CoefficientsWindows
open WP.V5.Spectral.HuangContinuous
open ActualOperator PartialSpectral

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local notation "D" => C.lift.group
local notation "Q" => ActualPDE.Surface D
local notation "μ" => ActualPDE.surfaceArea D

private theorem exists_positive_extent {f : ℝ→ℝ} (hf : HasCompactSupport f) :
    ∃ T>0,∀ x>T,f x=0 := by
  obtain ⟨U,hU⟩ := hf.isBounded.subset_closedBall (0:ℝ)
  refine ⟨max 1 U,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx
  by_contra! hn
  have hIn : x∈Metric.closedBall (0:ℝ) U := hU (subset_tsupport _ hn)
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_pos (zero_lt_one.trans_le (le_max_left _ _) |>.trans hx)] at hIn
  exact (not_le_of_gt ((le_max_right _ _).trans_lt hx)) hIn

/-- The actual real Gaussian limit of the compact positive trace, with
absolute weighted scattering integrability and the original real terms. -/
theorem original_labelled_selberg_positive_real
    (hG : GraphSingleValued (closedDifferentialGraph D)) (hArea : μ univ≠⊤)
    (E : Fin C.atlas.count→ℂ→Q→ℂ) (hE : EisensteinIdentification D C.atlas E)
    (t : ℝ) (ht : 0<t) :
    let W (r : ℝ) := (actualScatteringLogDerivativeDensity D C.atlas E r).re
    let G (r : ℝ) := Real.exp (-t*((1/4:ℝ)+r^2))
    Integrable (fun r => G r*W r) ∧
      (∫ x,Real.exp (-t*x) ∂pointSpectralMeasure (laplacian D hG))-
        (1/(4*Real.pi))*(∫ r,G r*W r)+
        (n:ℝ)/(2*Real.pi)*(∫ r,G r*originalDigammaWeight r)-
        ((n:ℝ)-(scatteringMatrix D C.atlas E (1/2)).trace.re)*Real.exp (-t/4)/4 =
        Measure.real μ univ*(1/(4*Real.pi))*(∫ r,G r*(r*Real.tanh (Real.pi*r)))+
        (actualHeatOrbitalTail D (fun _ => 0) (t:ℂ)).re := by
  classical
  intro W G
  obtain ⟨S,P,hS,hS₀,hP,⟨A,hA,hAB⟩,hW,hTrace⟩ := exists_original_compact_positive_abel_trace C hG hArea E hE
  obtain ⟨B,hB,hWin⟩ := original_abel_phase_window_polynomial C hG hArea E S P hS hS₀ hP A hA hAB hTrace
  let V (r : ℝ) := S r+P r
  obtain ⟨hVW,hGV⟩ := original_gaussian_phase_domination S P hS hS₀ hP A B hA hAB hB hWin t ht
  have hWV (r : ℝ) : W r= -V r := by
    have h : -W r=V r := hW r
    exact neg_eq_iff_eq_neg.mp h
  have hGWI : Integrable (fun r => G r*W r) := by
    apply hGV.neg.congr
    exact ae_of_all _ fun r => by change -(G r*V r)=G r*W r; rw [hWV,mul_neg]
  refine ⟨hGWI,?_⟩
  obtain ⟨b,hf,hOrb,⟨D₀,hD₀,hOrbB⟩,hq,hqH,hHZero,hqLim,hDecay,⟨L,hLow⟩,hf₀⟩ :=
    exists_original_compact_gaussian_spectral_tests_and_nonneg t ht
  let f (m : ℕ) (x : ℝ) := Real.exp (-t/4)*selfConvolution (b m) x
  let H (m : ℕ) := originalAbelFourierReal (f m)
  let q (m : ℕ) (x : ℝ) := originalAbelEnergyMultiplier (f m) (max 0 x)
  change (∀ m r,q m (1/4+r^2)=H m r) at hqH
  change (∀ m,H m 0=Real.exp (-t/4)) at hHZero
  obtain ⟨B₀,hB₀,h₀⟩ := hDecay 0
  obtain ⟨B₅,hB₅,h₅⟩ := hDecay 5
  obtain ⟨B₂,hB₂,h₂⟩ := hDecay 28
  have hL₀ : 0≤L := ((hq 0).2 0).trans (hLow 0 0 le_rfl (by norm_num))
  let M := L+B₀+B₅+B₂
  have hM : 0≤M := by dsimp [M]; positivity
  have hHM (m r) : |H m r|≤M := by have h := h₀ m r; simp only [pow_zero,one_mul] at h; dsimp [M]; linarith only [h,hL₀,hB₅,hB₂]
  have hH5 (m r) : |r|^5*|H m r|≤M := by dsimp [M]; linarith only [h₅ m r,hL₀,hB₀,hB₂]
  have hH28 (m r) : |r|^28*|H m r|≤M := by dsimp [M]; linarith only [h₂ m r,hL₀,hB₀,hB₅]
  have hHLim (r : ℝ) : Tendsto (fun m => H m r) atTop (𝓝 (G r)) :=
    (hqLim ((1/4:ℝ)+r^2) (by positivity)).congr (fun m => hqH m r)
  obtain ⟨hqI,hPointLim⟩ := original_point_compact_multiplier_heat_limit D hG hArea q H hqH M hM
    (fun m x hx hx' => by rw [Real.norm_of_nonneg ((hq m).2 x)]; dsimp [M]; linarith only [hLow m x hx hx',hB₀,hB₅,hB₂])
    (fun m r => by rw [Real.norm_eq_abs]; exact hHM m r)
    (fun m r => by rw [Real.norm_eq_abs]; exact hH28 m r)
    (fun m => (hq m).1.measurable) t hqLim
  let ν := pointSpectralMeasure (laplacian D hG)
  have hF (m : ℕ) := original_even_abel_fourier_data (f m) (hf m).1 (hf m).2.1 (hf m).2.2
  have hHMom (m : ℕ) : Integrable (fun r => ‖H m r‖*r^2) := by
    simpa only [Real.norm_eq_abs,sq_abs] using (hF m).2.2.1 2
  have hH₀ (m r) : 0≤H m r := by
    rw [←hqH m r]
    exact (hq m).2 _
  have hHMeas (m : ℕ) : Measurable (H m) := (hF m).1.measurable
  let A₀ (r : ℝ) := r*Real.tanh (Real.pi*r)
  have hA₀ : Measurable A₀ := by
    unfold A₀
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (by fun_prop : Continuous (fun r : ℝ => r)).measurable.mul
      ((by fun_prop : Continuous fun r : ℝ => Real.sinh (Real.pi*r)).measurable.div
        ((by fun_prop : Continuous fun r : ℝ => Real.cosh (Real.pi*r)).measurable))
  have hAW : Integrable (fun r => criticalFourierWeight r*‖A₀ r‖) := by
    apply critical_fourier_weight_mul_of_quadratic_bound A₀ hA₀ 1 zero_le_one
    intro r
    dsimp only [A₀]
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,one_mul]
    refine (mul_le_of_le_one_right (abs_nonneg r) (Real.abs_tanh_lt_one (Real.pi*r)).le).trans ?_
    nlinarith only [sq_nonneg (|r|-1),sq_abs r]
  obtain ⟨J,hJ,hJB⟩ := original_digamma_polynomial_bound
  have hDW : Integrable (fun r => criticalFourierWeight r*‖originalDigammaWeight r‖) :=
    critical_fourier_weight_mul_of_quadratic_bound originalDigammaWeight measurable_originalDigammaWeight J hJ
      (fun r => by rw [Real.norm_eq_abs]; exact hJB r)
  have hPhaseLim := original_weighted_fourier_integral_limit H G V hHMeas (hS.add hP).measurable hHLim M hM hHM hH5 hVW
  have hDigLim := original_weighted_fourier_integral_limit H G originalDigammaWeight hHMeas
    measurable_originalDigammaWeight hHLim M hM hHM hH5 hDW
  have hPlaneLim := original_weighted_fourier_integral_limit H G A₀ hHMeas hA₀ hHLim M hM hHM hH5 hAW
  have hOrbLim := original_abel_primitive_gaussian_limit D hArea t ht f hOrb D₀ hD₀.le hf₀ hOrbB
  let T₀ := ((n:ℝ)-(scatteringMatrix D C.atlas E (1/2)).trace.re)*Real.exp (-t/4)/4
  have hTest (m : ℕ) : (∫ x,q m x ∂ν)+(1/(4*Real.pi))*(∫ r,H m r*V r)+
      (n:ℝ)/(2*Real.pi)*(∫ r,H m r*originalDigammaWeight r)-T₀ =
      (Measure.real μ univ*(1/(4*Real.pi)))*(∫ r,H m r*A₀ r)+originalAbelPrimitiveTrace D (f m) := by
    obtain ⟨T,hT,hSupp⟩ := exists_positive_extent (hf m).2.1
    have hBD (x : ℝ) : 0≤q m x ∧ q m x≤M := by
      refine ⟨(hq m).2 x,?_⟩
      by_cases hx₀ : x<0
      · have hEq : q m x=q m 0 := by simp [q,max_eq_left hx₀.le]
        rw [hEq]
        dsimp [M]
        linarith only [hLow m 0 le_rfl (by norm_num),hB₀,hB₅,hB₂]
      by_cases hx₁ : x≤1/4
      · dsimp [M]
        linarith only [hLow m x (le_of_not_gt hx₀) hx₁,hB₀,hB₅,hB₂]
      let r := Real.sqrt (x-1/4)
      have hr : (1/4:ℝ)+r^2=x := by dsimp [r]; rw [Real.sq_sqrt (by linarith)]; ring
      rw [←hr,hqH m r]
      exact (le_abs_self _).trans (hHM m r)
    have hqf (x : ℝ) (hx : 0≤x) : q m x=originalAbelEnergyMultiplier (f m) x := by simp [q,max_eq_right hx]
    obtain ⟨_,h⟩ := hTrace (f m) (H m) (q m) (hf m).1 (hf m).2.1 (hf m).2.2 T hT hSupp
      (hF m).1 (hF m).2.1 (hH₀ m) (hHMom m) (hF m).2.2.2.1 (hF m).2.2.2.2.1 (hq m).1.measurable
      ⟨M,hBD⟩ hqf (hqH m) (hqI m)
    rw [original_abel_diagonal_fourier (f m) (H m) (hf m).1 (hF m).2.1 (hHMom m) (hF m).2.2.2.1,
      hHZero m] at h
    dsimp only at h
    simpa [T₀,V,A₀,originalDigammaWeight,mul_assoc] using h
  have hLeft := ((hPointLim.add (hPhaseLim.const_mul (1/(4*Real.pi)))).add
    (hDigLim.const_mul ((n:ℝ)/(2*Real.pi)))).sub_const T₀
  have hRight := (hPlaneLim.const_mul (Measure.real μ univ*(1/(4*Real.pi)))).add hOrbLim
  have h := tendsto_nhds_unique (hLeft.congr (fun m => hTest m)) hRight
  have hI : (∫ r,G r*W r)=-(∫ r,G r*V r) := by
    simp_rw [hWV,mul_neg,integral_neg]
  rw [hI,mul_neg,sub_neg_eq_add]
  exact h

end WP.V5.Stage1.RegularizedHeat
