import Papers.WP.Proof.Geometry.ActualCuspDisk.ShallowRoot
import Papers.WP.Proof.Geometry.ActualCuspDisk.ExteriorLength
import Papers.WP.Proof.Geometry.ActualFilledNormal.BallBuffer

/-! The quantitative locality window in N.2. A shallow root's filled
metric buffer lies in one calculable old ball with physical caps attached. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.CuspDisk
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.PlanarCutoffs WP.V5.Spectral.SourceCuspFilling
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ActualFilledNormal
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Geometry.ConformalNormal
open WP.V5.MeasuredGeometry
open WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Retain the actual old ball and the complete disks attached to its
visible closed cusp tails. -/
def oldWindowFilledCarrier (p : OrbitSurface C.lift.group) (s : ℝ) :
    Set (FilledPoint C.lift.group) :=
  oldPoint C.lift.group '' ball p s ∪ ⋃ j : Fin C.atlas.count,
    ⋃ _ : (ball p s ∩ closure (cuspRegion C.lift.group normInnerCut
      (C.atlas.generator j))).Nonempty, n1ClosedFilledCuspDisk C j

/-- For a shallow old root the original `3R+1` filled buffer is visible
inside an old ball of radius `τ+C₁*(R+D+1)` with its actual attached disks.
Both constants are chosen before the surface and before the original root. -/
theorem actual_filled_buffer_inside_shallow_old_window :
    ∃ D C₁ : ℝ, 0 < D ∧ 0 < C₁ ∧ ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      ∀ (p : OrbitSurface C.lift.group) (τ R : ℝ), 0 ≤ τ → 0 ≤ R → p ∈ rootDepthCore C τ →
        let X := sourcePointed C (oldPoint C.lift.group p)
        letI : MetricSpace X := X.metric
        ball X.root (3 * R + 1) ⊆ oldWindowFilledCarrier C p (τ + C₁ * (R + D + 1)) := by
  obtain ⟨r,hr,hRadius⟩ := actual_closed_cusp_filled_radius
  obtain ⟨L,hL,hCore⟩ := actual_old_core_dist_le_filled_distance
  refine ⟨2*r,3*L,by positivity,by positivity,?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  intro p τ R hτ hR hp X
  let := X.metric
  let G := sourceGeometry C (oldPoint C.lift.group p)
  have hcusp (j : Fin C.atlas.count) (q : OrbitSurface C.lift.group)
      (hq : q ∈ closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))) :
      dist (newPoint C.lift.group (sourceCuspEquiv C j)) (oldPoint C.lift.group q) ≤ r := by
    have h := (G.metric_eq (newPoint C.lift.group (sourceCuspEquiv C j))
      (oldPoint C.lift.group q)).trans_le (hRadius Γ n C j q hq)
    have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    simpa only [ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal hr.le] using hR
  obtain ⟨p₀,hp₀,hOld,hCases⟩ := actual_shallow_old_root_has_core_point C p hτ hp
  have hMove : dist (oldPoint C.lift.group p₀) (oldPoint C.lift.group p) ≤ 2 * r := by
    rcases hCases with rfl | ⟨j,hpJ,hp₀J⟩
    · rw [dist_self]
      positivity
    · have hh := dist_triangle (oldPoint C.lift.group p₀)
        (newPoint C.lift.group (sourceCuspEquiv C j)) (oldPoint C.lift.group p)
      rw [dist_comm (oldPoint C.lift.group p₀)
        (newPoint C.lift.group (sourceCuspEquiv C j))] at hh
      linarith [hcusp j p hpJ,hcusp j p₀ hp₀J]
  intro y hy
  have hyDist : dist y (oldPoint C.lift.group p) < 3 * R + 1 := mem_ball.mp hy
  have hDestination : ∃ q : OrbitSurface C.lift.group,
      (∀ j, oldPoint C.lift.group q ∉ filledCapInteriorSet C j) ∧
      dist y (oldPoint C.lift.group q) ≤ 2*r ∧
      (y = oldPoint C.lift.group q ∨ ∃ j, y ∈ n1ClosedFilledCuspDisk C j ∧
        q ∈ closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))) := by
    by_cases hY : ∃ j, y ∈ filledCapInteriorSet C j
    · obtain ⟨j,hj⟩ := hY
      let q := actualCapBoundaryPoint C j 0
      have hClosed := interior_cap_subset_closed C j hj
      have hQ := actualCapBoundaryPoint_closed C j 0
      refine ⟨q,actualCapBoundaryPoint_outside C j 0,?_,Or.inr ⟨j,hClosed,hQ⟩⟩
      rcases hClosed with ⟨z,hz,rfl⟩ | hCenter
      · have hh := dist_triangle (oldPoint C.lift.group z)
          (newPoint C.lift.group (sourceCuspEquiv C j)) (oldPoint C.lift.group q)
        rw [dist_comm (oldPoint C.lift.group z)
          (newPoint C.lift.group (sourceCuspEquiv C j))] at hh
        linarith [hcusp j z hz,hcusp j q hQ]
      · obtain rfl : y = newPoint C.lift.group (sourceCuspEquiv C j) := hCenter
        linarith [hcusp j q hQ]
    · have hyOut : ∀ j, y ∉ filledCapInteriorSet C j := fun j h => hY ⟨j,h⟩
      let q := (oldInclusionPartial C.lift.group).symm y
      have hyOld : y = oldPoint C.lift.group q := out_of_actual_caps_is_old C y hyOut
      refine ⟨q,by simpa only [← hyOld] using hyOut,?_,Or.inl hyOld⟩
      rw [← hyOld,dist_self]
      positivity
  obtain ⟨q,hq,hClose,hqCases⟩ := hDestination
  have hCoreNew := hCore Γ n C p₀ q hp₀ hq
  rw [edist_dist,← G.metric_eq,← ENNReal.ofReal_mul hL.le] at hCoreNew
  have hCoreOld : dist p₀ q ≤ L * dist (oldPoint C.lift.group p₀) (oldPoint C.lift.group q) := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hCoreNew
    simpa only [ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_ofReal (mul_nonneg hL.le dist_nonneg)] using hh
  have hDistNew : dist (oldPoint C.lift.group p₀) (oldPoint C.lift.group q) <
      3*R+1+4*r := by
    have hA := dist_triangle (oldPoint C.lift.group p₀) (oldPoint C.lift.group p)
      (oldPoint C.lift.group q)
    have hB := dist_triangle (oldPoint C.lift.group p) y (oldPoint C.lift.group q)
    rw [dist_comm (oldPoint C.lift.group p) y] at hB
    linarith
  have hDistOld : dist q p < τ + 3 * L * (R + 2 * r + 1) := by
    have hA := dist_triangle p p₀ q
    rw [dist_comm p q] at hA
    have hB := mul_lt_mul_of_pos_left hDistNew hL
    nlinarith
  have hqBall : q ∈ ball p (τ + 3 * L * (R + 2 * r + 1)) := mem_ball.mpr hDistOld
  rcases hqCases with rfl | ⟨j,hyJ,hqJ⟩
  · exact Or.inl ⟨q,hqBall,rfl⟩
  · exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨⟨q,hqBall,hqJ⟩,hyJ⟩⟩)

/-- On the same actual filled surface the shallow old window preserves
the entire closed new ball, its ambient pair distances and its new area
when its path infimum is evaluated on the retained carrier. -/
theorem actual_new_ball_exact_in_shallow_old_window :
    ∃ D C₁ : ℝ, 0 < D ∧ 0 < C₁ ∧ ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      ∀ (p : OrbitSurface C.lift.group) (τ R : ℝ), 0 ≤ τ → 0 ≤ R → p ∈ rootDepthCore C τ →
        let X := sourcePointed C (oldPoint C.lift.group p)
        let G := sourceGeometry C (oldPoint C.lift.group p)
        letI : MetricSpace X := X.metric
        letI := G.charts
        let U := oldWindowFilledCarrier C p (τ + C₁ * (R + D + 1))
        let B := {x | intrinsicEDistWithin G.weight U X.root x ≤ ENNReal.ofReal R}
        B = closedBall X.root R ∧
          (∀ x ∈ B, ∀ y ∈ B, intrinsicEDistWithin G.weight U x y = ENNReal.ofReal (dist x y)) ∧
          (X.measure.restrict U).restrict B = X.measure.restrict (closedBall X.root R) := by
  obtain ⟨D,C₁,hD,hC₁,hWindow⟩ := actual_filled_buffer_inside_shallow_old_window
  refine ⟨D,C₁,hD,hC₁,?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  intro p τ R hτ hR hp
  exact actual_filled_ball_preserved_in_buffer C (oldPoint C.lift.group p) hR
    (ρ := 1) zero_lt_one _ (hWindow Γ n C p τ R hτ hR hp)

end WP.V5.Spectral.CuspDisk
