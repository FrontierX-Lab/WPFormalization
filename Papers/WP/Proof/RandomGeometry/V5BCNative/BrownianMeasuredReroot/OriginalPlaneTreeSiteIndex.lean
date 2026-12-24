import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSiteConstants

/-! Every selected grid level is high enough to contain the entire family of tests. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open Filter Boltzmann Boltzmann.Width Boltzmann.Width.Flux

variable {A K k j N g i n B s d t : ℕ} {U z : ℤ}
    {y : Input n}

theorem site_index {x : ℝ} (hA : 0 < A) (hg : g ∈ gridSet A k j N)
    (hK : 1 ≤ t) (hs : s ≤ t)
    (hh : gridFactor A k * (4 * t) ≤ N) (hc : 2 * gridFactor A k ≤ (x : ℝ)) :
    (N : ℝ) ≤ x * (↑(gridLevel A j N g - s : ℤ) : ℝ) ∧
      (t : ℤ) ≤ gridLevel A j N g - s := by
  have h₁ : 0 < gridFactor A k := by unfold gridFactor; positivity
  have h₂ : (N : ℝ) ≤ gridFactor A k * ((gridLevel A j N g : ℝ) + 1) :=
    (Finset.mem_filter.mp hg).2
  have h₃ := le_of_mul_le_mul_left (hh.trans h₂) h₁
  have h₄ : 4 * (t : ℤ) ≤ gridLevel A j N g + 1 := by exact_mod_cast h₃
  have h₅ : (gridLevel A j N g : ℝ) + 1 ≤ 2 * (↑(gridLevel A j N g - s : ℤ) : ℝ) := by
    exact_mod_cast (show gridLevel A j N g + 1 ≤ 2 * (gridLevel A j N g - s) by omega)
  have hz : (0 : ℝ) ≤ (↑(gridLevel A j N g - s : ℤ) : ℝ) := by
    exact_mod_cast (show 0 ≤ gridLevel A j N g - s by omega)
  refine ⟨h₂.trans ?_, by omega⟩
  apply (mul_le_mul_of_nonneg_left h₅ h₁.le).trans
  rw [← mul_assoc, mul_comm (gridFactor A k) 2]
  exact mul_le_mul_of_nonneg_right hc hz

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
