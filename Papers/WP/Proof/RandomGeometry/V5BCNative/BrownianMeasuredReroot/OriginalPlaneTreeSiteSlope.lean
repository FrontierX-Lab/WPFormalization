import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGateEmulation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeStoppedWindow

/-! Relate the deterministic test level to the actual stride and pointed label. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open Filter Boltzmann Boltzmann.Width Boltzmann.Width.Flux

variable {A K k j N g i n B s d t : ℕ} {U z : ℤ}
    {y : Input n}

theorem site_slope (n j : ℕ) (y : Input n) :
    gridSlope j n y = stride (rootSteps n y) j := by
  rw [gridSlope, graphD_eq, stride, rootSteps]
  have hs := scale_pos (n + 1)
  field_simp

theorem remote_stride (hA : 0 < A) (hN : 0 < N) (hm : n + 1 ∈ window N)
    (hf : remoteFailure A k j B i n y) :
    gridWidth A j N ≤ stride (rootSteps n y) j ∧
      stride (rootSteps n y) j ≤ 4 * A * N / 2 ^ j := by
  rw [← site_slope]
  exact mesh_window hA hN hm hf.1 hf.2.1

theorem remote_site (hA : 0 < A) (hN : 0 < N) (hm : n + 1 ∈ window N)
    (hf : remoteFailure A k j B i n y) (hg : gridIndex A j N n y i = g)
    (hW : 1 ≤ gridWidth A j N) :
    |((i : ℝ) + 1) * stride (rootSteps n y) j - gridLevel A j N g| ≤ gridWidth A j N := by
  subst g
  have ht := (remote_stride hA hN hm hf).1
  unfold gridIndex gridLevel
  rw [site_slope]
  obtain ⟨h₁, h₂⟩ := site_bounds (gridWidth_pos hA hN j) ht i
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, hW]

theorem label_offset (n j : ℕ) (y : Input n) :
    let c := originalPlaneLabelledTreeContour (Nat.succ_pos n) y.1.1
    offsetLabel n y j = -(c.contour.pointedLabel y.2.1 : ℝ) / stride (rootSteps n y) j := by
  intro c
  unfold offsetLabel
  congr 1
  have hx : (stepDist n y y.2.1 none : ℤ) = c.contour.pointedLabel y.2.1 -
      c.contour.minimum + 1 := pointed_dist c.contour _
  have hh : (rootSteps n y : ℤ) = 1 - c.contour.minimum := depth_min n y
  have he : (rootSteps n y : ℤ) - stepDist n y y.2.1 none = -c.contour.pointedLabel y.2.1 := by
    omega
  exact_mod_cast he

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
