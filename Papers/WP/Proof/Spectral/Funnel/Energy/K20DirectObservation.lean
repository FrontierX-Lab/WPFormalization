import Papers.WP.Proof.Spectral.Funnel.Energy.K20HarnackActual
import Papers.WP.Proof.Spectral.Funnel.Energy.K20K22NormalizedObservation

/-! The original K.20 observations and the K.22 average for the same physical annulus. -/

noncomputable section
set_option autoImplicit false

universe u v w
namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.CuspFourier WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Stage1.CuspObservation
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open scoped MatrixGroups UpperHalfPlane ENNReal
variable {Pψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Pψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}

/-- The unnormalized annular mean in K.20. -/
theorem actual_model_cusp_observation_K20_direct
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∀ (s : Waist), 3 ≤ 2 * Real.cosh (s.val / 4) →
      let Γ := actualFunnelGroup s
      let := F.discrete s
      let := F.free s
      let β := actualFunnelEnergy F s
      let k := Real.sqrt (1 / 4 - β)
      let w := 2 * Real.cosh (s.val / 4)
      let A := physicalCuspAnnulus Γ (firstCuspFrame w) 4 (4 * Real.exp 1)
      ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u),
        ‖hu.1.2.toLp u‖ = 1 ∧
        hu.1.2.toLp u ∈ PartialSpectral.eigenspace (ActualOperator.laplacian Γ (F.graph s)) β ∧
        (∀ p, (u p).im = 0 ∧ 0 < (u p).re) ∧
        C₀ * Real.sqrt (k / (1 + s.val)) * w ^ (-C) ≤
          (∫ p in A, (u p).re ∂ActualPDE.surfaceArea Γ) /
                (ActualPDE.surfaceArea Γ A).toReal := by
  exact actual_model_cusp_observation_K20 D M N F hs
    positive_hyperbolic_eigenfunction_harnack

/-- The normalized characteristic and the positive eigenfunction in K.20. -/
theorem actual_model_cusp_observation_L2_K20_direct
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∀ (s : Waist), 3 ≤ 2 * Real.cosh (s.val / 4) →
      let Γ := actualFunnelGroup s
      let := F.discrete s
      let := F.free s
      let β := actualFunnelEnergy F s
      let k := Real.sqrt (1 / 4 - β)
      let w := 2 * Real.cosh (s.val / 4)
      let A := physicalCuspAnnulus Γ (firstCuspFrame w) 4 (4 * Real.exp 1)
      ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
        (hA : MeasurableSet A) (hfin : ActualPDE.surfaceArea Γ A ≠ ⊤),
        let h := normalizedObservationL2 Γ A hA hfin
        ‖hu.1.2.toLp u‖ = 1 ∧
        hu.1.2.toLp u ∈ PartialSpectral.eigenspace (ActualOperator.laplacian Γ (F.graph s)) β ∧
        (∀ p, (u p).im = 0 ∧ 0 < (u p).re) ∧ ‖h‖ = 1 ∧
          C₀ * Real.sqrt (k / (1 + s.val)) * w ^ (-C) ≤ (inner ℂ (hu.1.2.toLp u) h).re := by
  exact actual_model_cusp_observation_L2_K20 D M N F hs
    positive_hyperbolic_eigenfunction_harnack

/-- The physical average on the rescaled deficit window in K.22. -/
theorem actual_model_cusp_observation_deficit_window_K22_direct
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) :
    ∃ j : ℝ, 0 < j ∧ ∀ a b : ℝ, 0 < a → a < b →
      ∃ c₀ K : ℝ, 0 < c₀ ∧ 0 < K ∧
      ∀ (c : ℝ) (s : Waist), 0 < c → c < c₀ →
        let Γ := actualFunnelGroup s
        let := F.discrete s
        let := F.free s
        let β := actualFunnelEnergy F s
        let k := Real.sqrt (1 / 4 - β)
        let w := 2 * Real.cosh (s.val / 4)
        a ≤ k ^ 2 / c ^ 2 → k ^ 2 / c ^ 2 ≤ b →
          let A := physicalCuspAnnulus Γ (firstCuspFrame w) 4 (4 * Real.exp 1)
          ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u),
            ‖hu.1.2.toLp u‖ = 1 ∧
            hu.1.2.toLp u ∈ PartialSpectral.eigenspace (ActualOperator.laplacian Γ (F.graph s)) β ∧
            (∀ p, (u p).im = 0 ∧ 0 < (u p).re) ∧
            K * c ^ j ≤
              (∫ p in A, (u p).re ∂ActualPDE.surfaceArea Γ) /
                (ActualPDE.surfaceArea Γ A).toReal := by
  exact actual_model_cusp_observation_deficit_window_K22 D M N F hs
    positive_hyperbolic_eigenfunction_harnack

end WP.V5.Spectral.FunnelModes
