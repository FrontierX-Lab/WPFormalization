import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalEndCutoffProduct
import Papers.WP.Proof.Spectral.ActualLaplacian.GlobalEnergy.SmoothGraphEnergy
import Papers.WP.Proof.Spectral.OriginalWeakForm.ActualNormalizedGradient

/-! The exact original global energy bounds the original measured end
commutator in the graph norm. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set InnerProductSpace
open scoped MatrixGroups UpperHalfPlane ContDiff

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Stage1.FermiCollar

variable (H G : Subgroup SL(2,ℝ)) (hHG : H ≤ G)
  [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]

/-- Physical first and second derivative bounds for the actual cutoff
give the pointwise graph defect estimate with the true original energy. -/
theorem original_end_cutoff_defect_pointwise_bound
    (u v : ActualPDE.Surface G → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable G u)
    (hΔ : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression G u z = v (OrbitSurface.projection G z))
    (χ : ActualPDE.Surface H → ℂ)
    (hχ : ContDiffOn ℝ 2 (ActualPDE.zeroExtendedLift H χ) ActualPDE.upperHalfPlaneSet)
    (z : ℍ) (L D : ℝ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hLap : ‖ActualPDE.positiveHyperbolicExpression H χ z‖ ≤ L)
    (hχX : z.im * ‖chartDirectionalDerivative 1 (ActualPDE.zeroExtendedLift H χ) (z : ℂ)‖ ≤ D)
    (hχY : z.im * ‖chartDirectionalDerivative Complex.I
      (ActualPDE.zeroExtendedLift H χ) (z : ℂ)‖ ≤ D) :
    let f (p : ActualPDE.Surface H) := χ p * u (SubgroupLoops.inclusion H G hHG p)
    ‖ActualPDE.positiveHyperbolicExpression H f z -
      χ (OrbitSurface.projection H z) * v (OrbitSurface.projection G z)‖^2 ≤
      (2*L^2+16*D^2) * (‖u (OrbitSurface.projection G z)‖^2 +
        complexSurfaceGradientDensity G u (hu.1.of_le (by simp)) (OrbitSurface.projection G z)) := by
  dsimp only
  let c := ActualPDE.zeroExtendedLift H χ
  let U := ActualPDE.zeroExtendedLift G u
  let t := z.im
  let a := t * ‖chartDirectionalDerivative 1 U (z : ℂ)‖
  let b := t * ‖chartDirectionalDerivative Complex.I U (z : ℂ)‖
  let m := ‖u (OrbitSurface.projection G z)‖
  have ht : 0 < t := z.im_pos
  have ha : 0 ≤ a := mul_nonneg ht.le (norm_nonneg _)
  have hb : 0 ≤ b := mul_nonneg ht.le (norm_nonneg _)
  have hCx : z.im * ‖chartDirectionalDerivative 1 c (z : ℂ)‖ ≤ D := hχX
  have hCy : z.im * ‖chartDirectionalDerivative Complex.I c (z : ℂ)‖ ≤ D := hχY
  let F := ActualPDE.positiveHyperbolicExpression H χ z * u (OrbitSurface.projection G z)
  let J := chartDirectionalDerivative 1 c (z : ℂ) * chartDirectionalDerivative 1 U (z : ℂ) +
    chartDirectionalDerivative Complex.I c (z : ℂ) * chartDirectionalDerivative Complex.I U (z : ℂ)
  have hF : ‖F‖ ≤ L*m := by
    change ‖ActualPDE.positiveHyperbolicExpression H χ z *
      u (OrbitSurface.projection G z)‖ ≤ L*m
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hLap (norm_nonneg _)
  have hJ : ‖2 * ((z.im : ℂ)^2) * J‖ ≤ 2*D*(a+b) := by
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos z.im_pos,
      show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    simp only [norm_mul]
    have hx := mul_le_mul_of_nonneg_right hCx ha
    have hy := mul_le_mul_of_nonneg_right hCy hb
    dsimp only [a,b,t] at hx hy ⊢
    nlinarith only [hx,hy]
  rw [original_end_cutoff_graph_product H G hHG u v hu hΔ χ hχ z]
  change ‖F - (2 * ((z.im : ℂ)^2) * J)‖^2 ≤ _
  have hNorm := (norm_sub_le F _).trans (add_le_add hF hJ)
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  have hGrad : complexSurfaceGradientDensity G u (hu.1.of_le (by simp))
      (OrbitSurface.projection G z) = a^2+b^2 := by
    rw [complexSurfaceGradientDensity_projection]
    change t^2 * (‖chartDirectionalDerivative 1 U (z : ℂ)‖^2 +
      ‖chartDirectionalDerivative Complex.I U (z : ℂ)‖^2) = _
    dsimp only [a,b]
    ring
  rw [hGrad]
  have hB : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith only [sq_nonneg (a-b)]
  have hm : 0 ≤ m := norm_nonneg _
  change _ ≤ (2*L^2+16*D^2) * (m^2 + (a^2+b^2))
  apply hSq.trans
  have hB' := mul_le_mul_of_nonneg_left hB (show 0 ≤ 8*D^2 by positivity)
  nlinarith only [sq_nonneg (L*m-2*D*(a+b)),hB',mul_nonneg (sq_nonneg D) (sq_nonneg m),
    mul_nonneg (sq_nonneg L) (add_nonneg (sq_nonneg a) (sq_nonneg b))]

/-- Once the original cutoff derivatives yield a pointwise relative
energy bound, the actual closed-end geometry gives the commutator graph
norm estimate. No common Hilbert space is needed. -/
theorem original_measured_end_defect_graph_bound
    (B : Set (ActualPDE.Surface H)) (C : Set (ActualPDE.Surface G)) (hB : MeasurableSet B)
    (he : MeasurePreserving (SubgroupLoops.inclusion H G hHG)
      ((ActualPDE.surfaceArea H).restrict B) ((ActualPDE.surfaceArea G).restrict C))
    (u v : ActualPDE.Surface G → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable G u)
    (hv : MemLp v 2 (ActualPDE.surfaceArea G))
    (hΔ : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression G u z = v (OrbitSurface.projection G z))
    (d : ActualPDE.Surface H → ℂ) (hd : AEStronglyMeasurable d (ActualPDE.surfaceArea H))
    (hOff : ∀ x ∉ B, d x = 0) (M : ℝ) (hM : 0 ≤ M)
    (hDom : ∀ x ∈ B, let y := SubgroupLoops.inclusion H G hHG x
      ‖d x‖^2 ≤ M * (‖u y‖^2 + complexSurfaceGradientDensity G u
        (hu.1.of_le (by simp)) y)) :
    ∃ h : MemLp d 2 (ActualPDE.surfaceArea H),
      ‖h.toLp d‖^2 ≤ M * (‖hu.2.toLp u‖^2 + ‖hu.2.toLp u‖ * ‖hv.toLp v‖) := by
  let μ := ActualPDE.surfaceArea H
  let ν := ActualPDE.surfaceArea G
  let e := SubgroupLoops.inclusion H G hHG
  let E (y : ActualPDE.Surface G) := complexSurfaceGradientDensity G u (hu.1.of_le (by simp)) y
  let f (y : ActualPDE.Surface G) := M * (‖u y‖^2 + E y)
  let δ (x : ActualPDE.Surface H) := ‖d x‖^2
  obtain ⟨hEI,hEN⟩ := actual_smooth_graph_gradient_energy_le G u v hu hv hΔ
  have hE₀ (y : ActualPDE.Surface G) : 0 ≤ E y := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective G y
    change 0 ≤ complexSurfaceGradientDensity G u _ (OrbitSurface.projection G z)
    rw [complexSurfaceGradientDensity_projection]
    positivity
  have hIu := (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
  have hI : Integrable f ν := (hIu.add hEI).const_mul M
  have hF₀ (y : ActualPDE.Surface G) : 0 ≤ f y :=
    mul_nonneg hM (add_nonneg (sq_nonneg _) (hE₀ y))
  have hR : Integrable f (ν.restrict C) := hI.mono_measure Measure.restrict_le_self
  have hL : Integrable (f ∘ e) (μ.restrict B) := he.integrable_comp_of_integrable hR
  have hPt : ∀ᵐ x ∂μ.restrict B, δ x ≤ f (e x) := by
    filter_upwards [ae_restrict_mem hB] with x hx
    exact hDom x hx
  have hIR : Integrable δ (μ.restrict B) := hL.mono'
    (by exact ((hd.norm.pow 2).mono_measure Measure.restrict_le_self))
    (by
      filter_upwards [hPt] with x hx
      exact (Real.norm_of_nonneg (sq_nonneg ‖d x‖)).trans_le hx)
  have hEq : B.indicator δ = δ := by
    funext x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      simp [δ,hOff x hx]
  have hIδ : Integrable δ μ := hEq ▸ (integrable_indicator_iff hB).mpr hIR
  have hD := (memLp_two_iff_integrable_sq_norm hd).mpr hIδ
  refine ⟨hD,?_⟩
  have hMass : (∫ y, ‖u y‖^2 ∂ν) = ‖hu.2.toLp u‖^2 :=
    (WP.V5.Spectral.OriginalWeakForm.norm_toLp_sq_eq_integral hu.2).symm
  have hN : (∫ y, E y ∂ν) ≤ ‖hu.2.toLp u‖ * ‖hv.toLp v‖ :=
    hEN.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  calc
    ‖hD.toLp d‖^2 = ∫ x, δ x ∂μ :=
      WP.V5.Spectral.OriginalWeakForm.norm_toLp_sq_eq_integral hD
    _ = ∫ x in B, δ x ∂μ := by
      rw [← integral_indicator hB,hEq]
    _ ≤ ∫ x in B, f (e x) ∂μ := integral_mono_ae hIR hL hPt
    _ = ∫ y in C, f y ∂ν := by
      rw [← he.map_eq]
      exact (integral_map he.measurable.aemeasurable
        (he.map_eq.symm ▸ hR.aestronglyMeasurable)).symm
    _ ≤ ∫ y, f y ∂ν := integral_mono_measure Measure.restrict_le_self (ae_of_all _ hF₀) hI
    _ = M * ((∫ y, ‖u y‖^2 ∂ν) + ∫ y, E y ∂ν) := by
      rw [show f = fun y => M * (‖u y‖^2 + E y) from rfl,integral_const_mul,integral_add hIu hEI]
    _ ≤ _ := by rw [hMass]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hN) hM

end WP.V5.Spectral.SchulzeExact
