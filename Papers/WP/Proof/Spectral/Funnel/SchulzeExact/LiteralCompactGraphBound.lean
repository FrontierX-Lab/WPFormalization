import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompactCutoffLaplacian
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralCutoffChartEnergy
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CompactGraphL2Bound

/-! A fixed literal chart has a uniform `L²` bound for the elliptic
readout of every smooth vector in the original operator graph. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace Complex
open scoped MatrixGroups UpperHalfPlane ContDiff ENNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel

/-- In the actual smooth graph, `η u + k Δ(η u)` is bounded in the same
unweighted chart by the original global graph norm. Its constants use
only the physical height and the chosen fixed cutoff. -/
theorem literal_cutoff_elliptic_graph_bound (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {K : Set ℂ} (hK : MeasurableSet K)
    (B M : ℝ) (hB : 0 ≤ B) (hUpper : ∀ z ∈ K, 0 < z.im) (hHeight : ∀ z ∈ K, z.im ≤ B)
    (hInj : InjOn (OrbitSurface.projection Γ) (UpperHalfPlane.coe ⁻¹' K))
    (u v : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hv : MemLp v 2 (ActualPDE.surfaceArea Γ))
    (hΔ : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = v (OrbitSurface.projection Γ z))
    (η : ℂ → ℂ) (hη : ContDiffOn ℝ 2 η ActualPDE.upperHalfPlaneSet) (k : ℂ)
    (hCutoff : ∀ z ∈ K, ‖η z + k * Laplacian.laplacian η z‖ ≤ M ∧
      ‖-(k * η z * ((z.im : ℂ) ^ 2)⁻¹)‖ ≤ M ∧
      ‖(2 * k) * chartDirectionalDerivative 1 η z‖ ≤ M ∧
      ‖(2 * k) * chartDirectionalDerivative I η z‖ ≤ M)
    (hReadout : AEStronglyMeasurable (fun z => η z * ActualPDE.zeroExtendedLift Γ u z +
        k * Laplacian.laplacian (η * ActualPDE.zeroExtendedLift Γ u) z) (volume.restrict K)) :
    let f := ActualPDE.zeroExtendedLift Γ u
    let F (z : ℂ) := η z * f z + k * Laplacian.laplacian (η * f) z
    ∃ h : MemLp F 2 (volume.restrict K), ‖h.toLp F‖ ^ 2 ≤
      4 * M ^ 2 * (B ^ 2 + 1) * (‖hu.2.toLp u‖ ^ 2 + ‖hv.toLp v‖ ^ 2) := by
  let f := ActualPDE.zeroExtendedLift Γ u
  let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
  let U := u ∘ q
  let V := v ∘ q
  let μ : Measure ℂ := volume.restrict K
  let F (z : ℂ) := η z * f z + k * Laplacian.laplacian (η * f) z
  let d₁ := chartDirectionalDerivative 1 f
  let d₂ := chartDirectionalDerivative I f
  have hFlat (p : ActualPDE.Surface Γ → ℂ) (hp : MemLp p 2 (ActualPDE.surfaceArea Γ)) :
      ∃ hp' : MemLp (p ∘ q) 2 μ, ‖hp'.toLp (p ∘ q)‖ ≤ B * ‖hp.toLp p‖ := by
    obtain ⟨hp',hP⟩ := literal_cutoff_chart_flat_lp_bound Γ hK B hB hUpper hHeight hInj p hp
    refine ⟨hp',?_⟩
    rw [Lp.norm_toLp,Lp.norm_toLp]
    have hTop : ENNReal.ofReal B * eLpNorm p 2 (ActualPDE.surfaceArea Γ) ≠ (⊤ : ℝ≥0∞) :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.eLpNorm_ne_top
    have h := ENNReal.toReal_mono hTop hP
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hB] at h
  obtain ⟨hu',hU⟩ := hFlat u hu.2
  obtain ⟨hv',hV⟩ := hFlat v hv
  obtain ⟨hGrad,hGradBound⟩ := literal_cutoff_chart_flat_gradient_energy Γ hK hUpper hInj u v hu hv hΔ
  let a (z : ℂ) := η z + k * Laplacian.laplacian η z
  let b (z : ℂ) := -(k * η z * ((z.im : ℂ) ^ 2)⁻¹)
  let c (z : ℂ) := (2 * k) * chartDirectionalDerivative 1 η z
  let d (z : ℂ) := (2 * k) * chartDirectionalDerivative I η z
  have hF : ∀ᵐ z ∂μ, F z = a z * U z + b z * V z + (c z * d₁ z + d z * d₂ z) := by
    filter_upwards [ae_restrict_mem hK] with z hz
    let w : ℍ := ⟨z,hUpper z hz⟩
    have hq : q z = OrbitSurface.projection Γ w :=
      congrArg (OrbitSurface.projection Γ) (UpperHalfPlane.ofComplex_apply_of_im_pos (hUpper z hz))
    have huEq : U z = f z := by
      change u (q z) = ActualPDE.zeroExtendedLift Γ u z
      rw [hq]
      simp [ActualPDE.zeroExtendedLift,hUpper z hz,w]
    have hvEq : V z = v (OrbitSurface.projection Γ w) := congrArg v hq
    have hLap := actual_compact_cutoff_euclidean_laplacian Γ u v hu hΔ η hη w
    change Laplacian.laplacian (η * f) z = Laplacian.laplacian η z * f z -
      η z * ((z.im : ℂ) ^ 2)⁻¹ * v (OrbitSurface.projection Γ w) +
      2 * (chartDirectionalDerivative 1 η z * d₁ z + chartDirectionalDerivative I η z * d₂ z) at hLap
    change η z * f z + k * Laplacian.laplacian (η * f) z = _
    rw [hLap,huEq,hvEq]
    dsimp only [a,b,c,d,d₁,d₂,w]
    ring
  have hCoef : ∀ᵐ z ∂μ, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M ∧ ‖c z‖ ≤ M ∧ ‖d z‖ ≤ M := by
    filter_upwards [ae_restrict_mem hK] with z hz
    exact hCutoff z hz
  let A := ‖hu.2.toLp u‖
  let C := ‖hv.toLp v‖
  have hU₂ : ‖hu'.toLp U‖ ^ 2 ≤ B ^ 2 * A ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hU 2
  have hV₂ : ‖hv'.toLp V‖ ^ 2 ≤ B ^ 2 * C ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hV 2
  obtain ⟨h,hEst⟩ := compact_graph_four_term_l2_bound μ U V d₁ d₂ a b c d F M
    (B ^ 2 * A ^ 2) (B ^ 2 * C ^ 2) (A * C) hu' hv' hReadout ⟨hU₂,hV₂⟩
    hGrad hGradBound hCoef hF
  refine ⟨h,hEst.trans ?_⟩
  change 4 * M ^ 2 * (B ^ 2 * A ^ 2 + B ^ 2 * C ^ 2 + A * C) ≤
    4 * M ^ 2 * (B ^ 2 + 1) * (A ^ 2 + C ^ 2)
  have hQuad : B ^ 2 * A ^ 2 + B ^ 2 * C ^ 2 + A * C ≤ (B ^ 2 + 1) * (A ^ 2 + C ^ 2) := by
    nlinarith only [sq_nonneg (A - C),sq_nonneg A,sq_nonneg C]
  calc
    _ ≤ 4 * M ^ 2 * ((B ^ 2 + 1) * (A ^ 2 + C ^ 2)) :=
      mul_le_mul_of_nonneg_left hQuad (by positivity)
    _ = _ := by ring

end WP.V5.Spectral.SchulzeExact
