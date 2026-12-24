import Papers.WP.Proof.Spectral.Huang.NonseparatingFirst.NonseparatingFirstObjects
import Papers.WP.Proof.Spectral.Huang.NonseparatingFirst.BoundaryPairFirstLimit
import Papers.WP.Proof.Spectral.Huang.NonseparatingFirst.BoundaryPairCoefficient

/-! The first nonseparating correction on the original numerical WP kernel,
as in Huang's formula (3.47). -/
noncomputable section
namespace WP.V5.Spectral.NonseparatingFirstProof
open WP Filter
open scoped _root_.Topology
set_option autoImplicit false

/-- Pointwise numerical consequence of the independently published exact
first coefficient and its genuine fixed-parameter expansion. -/
theorem numerical_nonseparating_first_residual_limit (P:PsiTheory)(n:ℕ)
    (x:ℝ)(hx:0 ≤ x) :
    Tendsto (fun g:ℕ => (g:ℝ)*
      (numericalNonseparatingKernel P g n x-firstBoundaryProfile x^2))
      atTop (𝓝 (firstNonseparatingValue n x)) := by
  have _ := hx
  have hF : boundaryFactor 0 x = firstBoundaryProfile x := (boundary_factor_endpoints x).1
  let B : ℕ → ℝ := fun g => firstBoundaryPairQuotient P (g - 1) n x
  let H : ℕ → ℝ := fun g => volumeModel P (g - 1) (n + 2) / volumeModel P g n
  have hh := large_handle_first P n
  have hb := first_residual_after_predecessor (first_boundary_pair_limit P n x)
  have hB := first_residual_tendsto hb
  have h := (hh.mul hB).add hb
  rw [boundary_pair_combined_first_coefficient, hF, ← firstNonseparatingValue] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with g hg
  have hnum : volumeModel P (g - 1) (n + 2) ≠ 0 :=
    (WP.Critical.cut_volumeModel_pos P (g - 1) (n + 2) (by omega)
      (by unfold Stable; omega)).ne'
  have he : numericalNonseparatingKernel P g n x = H g * B g := by
    unfold numericalNonseparatingKernel H B firstBoundaryPairQuotient
    field_simp [hnum]
  change (g : ℝ) * (H g - 1) * B g + (g : ℝ) * (B g - firstBoundaryProfile x ^ 2) = _
  rw [he]
  ring

end WP.V5.Spectral.NonseparatingFirstProof
