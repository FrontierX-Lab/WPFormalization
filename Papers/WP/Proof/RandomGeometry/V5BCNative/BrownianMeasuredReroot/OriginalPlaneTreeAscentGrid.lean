import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeAscentShift
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeStoppedMinimum

/-! Every tested mesh position reaches its integer test level strictly
before the distinguished vertex. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open Boltzmann Boltzmann.Width

variable {A k j N i n : ℕ} {x : Input n}

theorem root_graph_depth (n : ℕ) (x : Input n) :
    graphD n x (readVertex n x 0) none / scale (n + 1) =
      1 - ((originalPlaneLabelledTreeContour (Nat.succ_pos n) x.1.1).contour.minimum : ℝ) := by
  let hm := Nat.succ_pos n
  let c := (originalPlaneLabelledTreeContour hm x.1.1).contour
  let v := vertex hm x.1.1 0
  have h : (slot (n + 1) 0).val = 0 := by
    change ⌊((2 * (n + 1) : ℕ) : ℝ) * 0⌋₊ = 0
    rw [mul_zero, Nat.floor_zero]
  have h₀ : c.label v = 0 := by
    have ht := (tracks_contour hm x.1.1 0 (by rw [Width.sites_size]; omega)).1
    rw [Nat.zero_add, Width.sites_first] at ht
    unfold v vertex
    rw [h]
    exact ht
  have he : ((c.successorGraph.dist (some v) none : ℕ) : ℝ) =
      (c.label v : ℝ) - c.minimum + 1 := by
    exact_mod_cast c.successorGraph_dist_point v
  change scale (n + 1) * (c.successorGraph.dist (some v) none : ℝ) / scale (n + 1) = _
  rw [mul_div_cancel_left₀ _ (scale_pos _).ne', he, h₀, Int.cast_zero]
  change 0 - (c.minimum : ℝ) + 1 = 1 - c.minimum
  ring

theorem grid_reached (ha : 0 < A) (hn : 0 < N)
    (hm : n + 1 ∈ window N) (he : rayEvent A k j i n x) :
    (originalPlaneLabelledTreeContour (Nat.succ_pos n) x.1.1).contour.minimum +
      gridLevel A j N (gridIndex A j N n x i) ≤ 0 := by
  obtain ⟨_, hi, _, a, _, ε, h₀, hσ, hε, h₁, h₂, _, hd, _⟩ := he
  obtain ⟨hd₀, hd₁, hd₂, _⟩ := ray_window h₀ hε h₁ h₂ hd
  let q := gridSlope j n x
  have hw : gridWidth A j N ≤ q := (mesh_window ha hn hm hd₀ hd₁).1
  have hq : 1 ≤ q := by
    unfold q gridSlope
    rw [le_div_iff₀ (scale_pos _)]
    linarith
  have h₃ : (i : ℝ) + 2 ≤ 2 ^ j := by
    have hpow : 0 < 2 ^ (j - k) := by positivity
    exact_mod_cast (show i + 2 ≤ 2 ^ j by omega)
  have h₄ := mul_le_mul_of_nonneg_right h₃ (zero_le_one.trans hq)
  have h₅ := (site_bounds (gridWidth_pos ha hn j) hw i).2
  have he : (2 ^ j + 1) * q =
      1 - ((originalPlaneLabelledTreeContour (Nat.succ_pos n) x.1.1).contour.minimum : ℝ) := by
    rw [← root_graph_depth]
    unfold q gridSlope
    field_simp
  have ht : ((originalPlaneLabelledTreeContour (Nat.succ_pos n) x.1.1).contour.minimum : ℝ) +
      (siteAt (gridWidth A j N) (indexAt (gridWidth A j N) q i) : ℝ) ≤ 0 := by
    linarith only [h₄, h₅, hw, hq, he]
  exact_mod_cast ht

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
