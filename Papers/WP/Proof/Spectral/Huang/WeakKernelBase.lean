import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SpectralIntegration
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.DarbouxWeak
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SphericalContinuity

/-! Native matrix coefficients on the coherent lift, before choosing WP data. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped InnerProductSpace MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Spectral WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.HuangContinuous
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral

namespace WP.V5.AmbientSpectral

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
  [IsFiniteMeasure (ActualPDE.surfaceArea l.group)]
  (hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface l.group)))

local notation "Q" => ActualPDE.Surface l.group
local notation "μ" => ActualPDE.surfaceArea l.group
local notation "H" => ActualPDE.L2Space l.group
local notation "S" => originalNativeSphericalAverage Γ l
local notation "L" => ActualOperator.laplacian l.group hG
local notation "Core" => ActualOperator.compactCoreGraph l.group

/-- The actual bounded continuous spectral multiplier has the full
periodized Abel kernel on the original coherent-lift physical quotient. -/
theorem originalNativeHuangPolynomial_inner_eq_full_Abel_kernel
    (b : HuangBump) (p : Polynomial ℝ)
    (u v : Q → ℂ) (hu : Continuous u) (hv : Continuous v)
    (M N : ℝ) (hMu : ∀ q : Q, ‖u q‖ ≤ M) (hNv : ∀ q : Q, ‖v q‖ ≤ N)
    (hU : MemLp u 2 μ) (hV : MemLp v 2 μ) :
    let f := huangPolynomialTest b (Polynomial.X * p)
    inner ℂ (hV.toLp v)
      (Polynomial.aeval (nativeHuangMultiplier l.group hG hNC (traceMovingMultiplier b))
        (Polynomial.X * p) (hU.toLp u)) =
      ∫ q : Q, inner ℂ (v q) (∫ q' : Q, (orbitAbelKernel l.group f q q' : ℂ) * u q' ∂μ) ∂μ := by
  have hS (x : H) : ContinuousOn (fun t => S t x) (Ici 0) :=
    (originalNativeSphericalAverage_continuous Γ l x).continuousOn
  have hGraph (t : ℝ) (ht : 0 ≤ t) (x : H × H) (hx : x ∈ Core) :
      (S t x.1, S t x.2) ∈ (L).graph := by
    rw [ActualOperator.laplacian_graph]
    apply (ActualOperator.compactCoreGraph l.group).le_topologicalClosure
    rcases eq_or_lt_of_le ht with hZero | hPos
    · rw [← hZero, originalNativeSphericalAverage_zero, originalNativeSphericalAverage_zero]
      exact hx
    · exact originalNativeSphericalAverage_core_commutes Γ l hPos x hx
  have hVolterra := nativeDarboux_core_volterra_of_matrix_divergence l.group S hS
    (originalNativeSphericalAverage_zero Γ l) (by
      intro x hx y hy
      let q (t : ℝ) := inner ℂ x.1 (S t y.1)
      have h := originalNativeSphericalAverage_weak_darboux_path Γ l x y hx hy
      exact ⟨deriv q, h.1.continuousOn, fun t _ => h.2.1 t, h.2.2⟩)
  exact originalNativeHuangPolynomial_inner_eq_full_Abel_kernel_of_core Γ l hG hNC hS
    hGraph hVolterra b p u v hu hv M N hMu hNv hU hV

end WP.V5.AmbientSpectral
