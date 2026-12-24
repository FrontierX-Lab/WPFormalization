import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGateFirst

/-! The integer grid has strict gaps and stays above the distinguished endpoint. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open FiniteLabelledContour

open Boltzmann.Width.Flux

theorem gate_grid_spacing {d j B : ℕ} (h : (B : ℝ) + 2 ≤ stride d j) (i : ℕ) :
    atDepth d j i + B < atDepth d j (i + 1) := by
  have h₁ := (atDepth_bounds d j i).1
  have h₂ := (atDepth_bounds d j (i + 1)).2
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h₂
  have he : (atDepth d j i : ℝ) + B < atDepth d j (i + 1) := by linarith only [h, h₁, h₂]
  exact_mod_cast he

theorem gate_grid_before {d j B i : ℕ} (h : (B : ℝ) + 2 ≤ stride d j)
    (hi : i ≤ 2 ^ j) : atDepth d j i < d := by
  have h₁ := atDepth_le d j (i + 1) (by omega)
  have h₂ := gate_grid_spacing h i
  omega

theorem cover_index_bound {l i j : ℕ} (h : 0 < l) (hi : i < 2 ^ j - l) :
    i + 2 ≤ 2 ^ j := by omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
