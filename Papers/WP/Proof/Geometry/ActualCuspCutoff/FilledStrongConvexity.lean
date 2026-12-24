import Papers.WP.Proof.Geometry.ActualCuspCutoff.FilledBallComparison
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.Global

/-! The radius comparison required for the triangulation in Appendix N.3.
A short minimizing segment initially lies in a threefold enlargement of
the ball. Hessian comparison on that enlargement gives the desired strong
convexity at the original radius. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.PlanarCutoffs

open WP.Geometry.HyperbolicModel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.ModifiedLocalModels WP.V5.Spectral.UniformInjectivity
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry

/-- A constant-speed minimizing segment on the unit interval, recorded
by a continuous real-parameter extension as needed by the affine pasting
and graph-ball arguments. -/
def IsN1MinimizingSegment {X : Type*} [MetricSpace X] (x y : X) (γ : ℝ → X) : Prop :=
  Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = dist x y * |s-t|

/-- Uniqueness here is on the unit interval, where the segment has its
prescribed endpoints. This is the strong convexity required by Bowditch. -/
def IsN1StronglyConvexBall {X : Type*} [MetricSpace X] (o : X) (r : ℝ) : Prop :=
  ∀ x ∈ ball o r, ∀ y ∈ ball o r, ∃ γ : ℝ → X,
    IsN1MinimizingSegment x y γ ∧ MapsTo γ (Icc (0 : ℝ) 1) (ball o r) ∧
      ∀ η, IsN1MinimizingSegment x y η → EqOn η γ (Icc (0 : ℝ) 1)

/-- The small-radius implication is a metric argument plus ordinary real
convexity. Its Hessian input concerns squared distance to the genuine
center, and only along a segment already inside the comparison ball. -/
theorem strongly_convex_small_ball_of_squared_distance_deriv2 {X : Type*} [MetricSpace X]
    (ε R : ℝ)
    (hMin : ∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ ∧
      (dist x y < ε → ∀ η, IsN1MinimizingSegment x y η → EqOn η γ (Icc (0 : ℝ) 1)))
    (hDist : ∀ (o x y : X) (γ : ℝ → X), IsN1MinimizingSegment x y γ →
      MapsTo γ (Icc (0 : ℝ) 1) (ball o R) →
      let f := fun t => dist (γ t) o ^ 2
      DifferentiableOn ℝ f (Ioo (0 : ℝ) 1) ∧
      DifferentiableOn ℝ (deriv f) (Ioo (0 : ℝ) 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ deriv (deriv f) t) :
    ∀ (o : X) (r : ℝ), 0 < r → r < min ε R/3 → IsN1StronglyConvexBall o r := by
  intro o r hr hsmall x hx y hy
  obtain ⟨γ,hγ,hUnique⟩ := hMin x y
  have hxy : dist x y < ε := by
    have hx' : dist x o < r := mem_ball.mp hx
    have hy' : dist y o < r := mem_ball.mp hy
    have hEx := (lt_of_lt_of_le (by linarith : 3*r < min ε R) (min_le_left _ _))
    have hT := dist_triangle x o y
    rw [dist_comm o y] at hT
    linarith
  refine ⟨γ,hγ,?_,hUnique hxy⟩
  obtain ⟨hc,h0,h1,hMetric⟩ := hγ
  have hWide : MapsTo γ (Icc (0 : ℝ) 1) (ball o R) := by
    intro t ht
    have hx' : dist x o < r := mem_ball.mp hx
    have hy' : dist y o < r := mem_ball.mp hy
    have hT := dist_triangle x o y
    rw [dist_comm o y] at hT
    have hdt := hMetric t ht 0 (by simp)
    rw [h0,sub_zero,abs_of_nonneg ht.1] at hdt
    have ht' : dist (γ t) x ≤ dist x y := hdt.le.trans
      (mul_le_of_le_one_right dist_nonneg ht.2)
    have hR' := (lt_of_lt_of_le (by linarith : 3*r < min ε R) (min_le_right _ _))
    have hDistT := dist_triangle (γ t) x o
    exact mem_ball.mpr (by linarith)
  let f := fun t => dist (γ t) o ^ 2
  have hf : Continuous f := (hc.dist continuous_const).pow 2
  obtain ⟨hF,hD,hD2⟩ := hDist o x y γ ⟨hc,h0,h1,hMetric⟩ hWide
  have hConvex : ConvexOn ℝ (Icc (0 : ℝ) 1) f := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _) hf.continuousOn
    · rwa [interior_Icc]
    · rwa [interior_Icc]
    · rw [interior_Icc]
      exact hD2
  have hfa : f 0 < r^2 := by
    dsimp only [f]
    rw [h0,sq_lt_sq₀ dist_nonneg hr.le]
    exact mem_ball.mp hx
  have hfb : f 1 < r^2 := by
    dsimp only [f]
    rw [h1,sq_lt_sq₀ dist_nonneg hr.le]
    exact mem_ball.mp hy
  intro t ht
  have hC := hConvex.2 (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp)
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp) (sub_nonneg.mpr ht.2) ht.1
    (show (1-t)+t = 1 by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at hC
  have hmax : max (f 0) (f 1) < r^2 := max_lt hfa hfb
  have hlin : (1-t)*f 0+t*f 1 ≤ max (f 0) (f 1) := by
    calc
      _ ≤ (1-t)*max (f 0) (f 1)+t*max (f 0) (f 1) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
      _ = _ := by ring
  exact mem_ball.mpr ((sq_lt_sq₀ dist_nonneg hr.le).mp ((hC.trans hlin).trans_lt hmax))

/-- The ordinary existence of minimizing segments and their uniqueness
below the global injectivity radius, on the specified smooth metric. -/
def NormalMinimizingSegmentComparison : Prop :=
  ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
    letI := g.charts
    IsConnected (univ : Set X) → ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal ε ≤ globalInjectivityRadius g.weight →
      ∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ ∧
        (dist x y < ε → ∀ η, IsN1MinimizingSegment x y η → EqOn η γ (Icc (0 : ℝ) 1))

/-- The ordinary Hessian comparison restricted to the squared distance
along a constant-speed segment already inside the comparison ball. -/
def SquaredDistanceHessianComparison : Prop :=
  ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
    letI := g.charts
    IsConnected (univ : Set X) → ∀ (K ε : ℝ), 0 < K → 0 < ε →
    (∀ p : X, gaussianCurvature g.weight p ≤ K) →
    ENNReal.ofReal ε ≤ globalInjectivityRadius g.weight →
    ∀ (o x y : X) (γ : ℝ → X), IsN1MinimizingSegment x y γ →
    MapsTo γ (Icc (0 : ℝ) 1) (ball o (min ε (Real.pi/(2*Real.sqrt K)))) →
    let f := fun t => dist (γ t) o ^ 2
    DifferentiableOn ℝ f (Ioo (0 : ℝ) 1) ∧
    DifferentiableOn ℝ (deriv f) (Ioo (0 : ℝ) 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ deriv (deriv f) t

/-- Ordinary minimizing segment comparison and squared-distance Hessian
comparison, applied to the actual same normalized filled geometry. The
verified curvature and injectivity bounds of (N.4) supply all constants. -/
theorem actual_filled_uniform_strong_convexity
    (hMin : NormalMinimizingSegmentComparison)
    (hHessian : SquaredDistanceHessianComparison) :
    ∃ K χ : ℝ, 0 < K ∧ 0 < χ ∧ ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      ∀ (root : FilledPoint C.lift.group),
        let X := sourcePointed C root
        letI : MetricSpace X := X.metric
        (∀ p : X, |gaussianCurvature (actualWeight C) p| ≤ K) ∧
        (∀ o : X, ∀ r : ℝ, 0 < r → r < χ → IsN1StronglyConvexBall o r) ∧
        (∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ) := by
  obtain ⟨K,hK,hCurv⟩ := actual_filled_gaussian_curvature_uniform
  obtain ⟨ε,hε,hInj⟩ := actual_uniform_global_injectivity
  let R := min ε (Real.pi/(2*Real.sqrt K))
  have hR : 0 < R := lt_min hε (by positivity)
  refine ⟨K,R/3,hK,by positivity,?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  intro root
  dsimp only
  let X := sourcePointed C root
  let : MetricSpace X := X.metric
  let g := sourceGeometry C root
  have hConn : IsConnected (univ : Set X) := by
    change IsConnected (univ : Set (FilledPoint C.lift.group))
    exact isConnected_univ
  have hC (p : X) := hCurv Γ n C p
  have hI : ENNReal.ofReal ε ≤ globalInjectivityRadius (actualWeight C) := (hInj Γ n C).le
  have hM := hMin X g hConn ε hε hI
  have hh := hHessian X g hConn K ε hK hε (fun p => (abs_le.mp (hC p)).2) hI
  refine ⟨hC,?_,fun x y => (hM x y).imp (fun _ h => h.1)⟩
  have he : min ε R = R := min_eq_right (min_le_left _ _)
  simpa only [he] using strongly_convex_small_ball_of_squared_distance_deriv2 ε R hM hh

end WP.V5.Spectral.PlanarCutoffs
