import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativeQuadratic

/-! The holomorphic remainder and small circle integral of the marked fibre differential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Fibre Metric Set
namespace Drop.Genus

variable {g n : ℕ} {hr : 2 < 2 * g + n} {i : Index (families hr)}
    {x : Model (WP.dimension g n)}
local notation "d₄" => WP.dimension g n
local notation "Y" => Pieces.curve (domains hr) i x
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size)

def fibre_regular_part (u : Model d₄) : ℂ → ℂ :=
  dslope (fibre_extension hx S k u) 0

theorem fibre_regular_part_analytic (t : Fin n)
    (ht : (S.disk k).point 0 = (Y).prestable.marks t) (u : Model d₄) :
    AnalyticOnNhd ℂ (fibre_regular_part hx S k u) (ball 0 (S.disk k).small.r) := by
  have ha := fibre_extension_analytic hx S k t ht u
  have hd := (Complex.differentiableOn_dslope (ball_mem_nhds 0 (S.disk k).small.pos)).mpr
    ha.differentiableOn
  exact fun _ hz => hd.analyticAt (isOpen_ball.mem_nhds hz)

theorem fibre_quadratic_split (u : Model d₄) {z : ℂ} (hz : z ≠ 0) :
    fibre_quadratic hx S k u z =
      fibre_residue hx S k u / z + fibre_regular_part hx S k u z := by
  have he := sub_smul_dslope (fibre_extension hx S k u) 0 z
  rw [sub_zero,smul_eq_mul,fibre_extension_ne hx S k u hz,fibre_extension_zero] at he
  unfold fibre_regular_part
  field_simp
  linear_combination -he

theorem fibre_quadratic_circle (t : Fin n) (ht : (S.disk k).point 0 = (Y).prestable.marks t)
    (u : Model d₄) {r : ℝ} (hr' : 0 < r) (hs : r < (S.disk k).small.r) :
    circleIntegral (fibre_quadratic hx S k u) 0 r =
      (2 * π * Complex.I : ℂ) * fibre_residue hx S k u := by
  have hd := (fibre_extension_analytic hx S k t ht u).differentiableOn.mono
    (closedBall_subset_ball hs)
  rw [← fibre_extension_zero hx S k u,← smul_eq_mul]
  refine Eq.trans ?_ (hd.circleIntegral_sub_inv_smul (mem_ball_self hr'))
  apply circleIntegral.integral_congr hr'.le
  intro z hz
  have hn : z ≠ 0 := by
    intro he
    rw [mem_sphere,he,dist_self] at hz
    exact hr'.ne hz
  simp only [sub_zero,smul_eq_mul,fibre_extension_ne hx S k u hn,inv_mul_cancel_left₀ hn]

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
