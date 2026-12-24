import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCompactAreaLocalization
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalContourFluxIntegral

/-! The finite weighted patch contributions assemble into exactly one
signed flux integral per original contour. -/

noncomputable section
set_option autoImplicit false
open Function MeasureTheory Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

/-- The original compact area localization and the actual local
boundary formulas assemble without any loss or error term. -/
theorem area_change_from_original_weighted_flux_patches
    {X ι κ : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fintype ι] [Fintype κ] (μ : Measure X) [IsFiniteMeasure μ]
    (A : X ≃ₜ X) (D K : Set X) (hD : MeasurableSet D)
    (hFix : ∀ x ∉ K, A x = x)
    (w R : κ → X → ℝ)
    (hUnity : ∀ x ∈ K, ∑ j : κ, w j x = 1)
    (hW : ∀ j, Integrable (w j) μ)
    (hMovedW : ∀ j, Integrable (w j ∘ A.symm) μ)
    (hR : ∀ j, Integrable (R j) μ)
    (hCancel : ∀ x, ∑ j : κ, R j x = 0)
    (sign boundary : ι → ℝ) (flux : κ → ι → ℝ)
    (hLocal : ∀ j : κ,
      (∫ x in A '' D, w j (A.symm x) ∂μ) - (∫ x in D, w j x ∂μ) =
        (∑ i : ι, sign i * flux j i) - ∫ x in D, R j x ∂μ)
    (hBoundary : ∀ i : ι, ∑ j : κ, flux j i = boundary i) :
    μ.real (A '' D) - μ.real D = ∑ i : ι, sign i * boundary i := by
  rw [area_change_eq_sum_original_localized_integrals μ A D K hD hFix w hUnity hW hMovedW]
  simp_rw [hLocal]
  rw [Finset.sum_sub_distrib,← integral_finsetSum _ (fun j _ => (hR j).integrableOn)]
  simp_rw [hCancel,integral_zero,sub_zero,Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i => sign i * flux j i),← Finset.mul_sum,hBoundary]

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- Reconstruct the original full contour integral by summing a finite
partition which equals one on the actual motion support. -/
theorem CompactCutIsotopy.sum_weighted_original_contour_flux
    {κ : Type*} [Fintype κ] (A : CompactCutIsotopy Γ C)
    (L : C(ℝ × (ℝ × ℝ),ℍ)) (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (hFix : ∀ z : ℍ, (∀ t, A.map t (OrbitSurface.projection Γ z) = OrbitSurface.projection Γ z) →
      ∀ t, L (t,originalLogHeightChart z) = z)
    (K : Set (OrbitSurface Γ)) (hOutside : ∀ t z, z ∉ K → A.map t z = z)
    (w : κ → OrbitSurface Γ → ℝ) (hw : ∀ j, Continuous (w j))
    (hUnity : ∀ z ∈ K, ∑ j : κ, w j z = 1)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun s => (q s : ℂ))) :
    (∑ j : κ, ∫ s in (0 : ℝ)..1, weightedOriginalContourFlux L q (w j) s) =
      ∫ s in (0 : ℝ)..1, weightedOriginalContourFlux (Γ := Γ) L q (fun _ => 1) s := by
  have hI (j : κ) : IntervalIntegrable (weightedOriginalContourFlux L q (w j)) volume 0 1 :=
    (continuous_weightedOriginalContourFlux L hL q hq (w j) (hw j)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_finsetSum (fun j _ => hI j)]
  apply intervalIntegral.integral_congr
  intro t _
  let p := originalLogHeightChart (q t)
  let v := deriv (fun s => originalLogHeightChart (q s)) t
  let π := OrbitSurface.projection Γ
  let x (z : ℝ × (ℝ × ℝ)) := (L z).re
  let y (z : ℝ × (ℝ × ℝ)) := (L z).im
  change (∑ j : κ, w j (π (q t)) * integratedPoincareFlux x y v p) =
    1 * integratedPoincareFlux x y v p
  rw [← Finset.sum_mul]
  by_cases ht : π (q t) ∈ K
  · rw [hUnity _ ht]
  · have h0 (s : ℝ) : L (s,p) = q t := hFix (q t) (fun t' => hOutside t' _ ht) s
    have hx : Differentiable ℝ x := (Complex.reCLM.contDiff.comp hL).differentiable (by simp)
    have hy : Differentiable ℝ y := (Complex.imCLM.contDiff.comp hL).differentiable (by simp)
    have hFlux := integrated_poincare_flux_eq_zero_of_stationary x y hx hy p v
      (fun s => congrArg UpperHalfPlane.re ((h0 s).trans (h0 0).symm))
      (fun s => congrArg UpperHalfPlane.im ((h0 s).trans (h0 0).symm))
    rw [hFlux,mul_zero,one_mul]

end WP.Spectral.RelativeGeodesic
