import Papers.WP.Proof.Coefficients.V5LeadingFixedDensity.Parameters
import Papers.WP.Proof.Marked.ExternalBoundaryContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
namespace WP.V5.Stage1.LeadingLimit
open Set Filter

/-- Actual boundary profile products can freeze their density parameter
while their full physical length array varies arbitrarily in the box. -/
theorem moving_boundary_product_difference (p : ℕ) (L0 : ℝ)
    (Ls : ℕ → Fin p → ℝ) (hL : ∀ j i, Ls j i∈Icc (0 : ℝ) L0)
    (Ys : ℕ → ℝ) (Y0 : ℝ) (hY : ∀ j, Ys j∈Icc (0 : ℝ) y₀)
    (hY0 : Y0∈Icc (0 : ℝ) y₀) (hlim : Tendsto Ys atTop (𝓝 Y0)) :
    Tendsto (fun j => (∏ i, boundaryFactor (Ys j) (Ls j i))-
      (∏ i, boundaryFactor Y0 (Ls j i))) atTop (𝓝 (0 : ℝ)) := by
  have hr : Tendsto (fun j => (∏ i, boundaryFactor (Ys j) (Ls j i))/
      (∏ i, boundaryFactor Y0 (Ls j i))) atTop (𝓝 (1 : ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hclose⟩ := boundaryFactor_product_uniform_relative_continuity p L0 (ε/2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.mp hlim δ hδ] with j hj
    have hd : |Ys j-Y0|<δ := by simpa only [Real.dist_eq] using hj
    rw [Real.dist_eq]
    exact (hclose _ (hY j) _ hY0 (Ls j) (hL j) hd).trans_lt (half_lt_self hε)
  obtain ⟨B,_hB,hbound⟩ := boundaryFactor_product_uniform_compact_bound p L0
  have hb : ∀ᶠ j in atTop, |∏ i, boundaryFactor Y0 (Ls j i)|≤B := by
    apply Eventually.of_forall
    intro j
    rw [abs_of_pos (Finset.prod_pos (fun i _ => boundaryFactor_pos _ _))]
    exact hbound Y0 hY0 (Ls j) (hL j)
  have hz := hr.sub_const 1
  simp only [sub_self] at hz
  have ht := bdd_le_mul_tendsto_zero' B hb hz
  apply ht.congr'
  apply Eventually.of_forall
  intro j
  have hne : (∏ i, boundaryFactor Y0 (Ls j i))≠0 :=
    (zero_lt_one.trans_le (one_le_boundaryFactor_product _ _)).ne'
  field_simp [hne]

end WP.V5.Stage1.LeadingLimit
