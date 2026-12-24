import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinSpeed

/-! Represent the marking residue by a contour against any holomorphic extension of its velocity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

attribute [local instance] finiteType
open scoped Real ComplexConjugate
open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric Surface.Variation

local notation "h₄" => stable_succ hr
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedMetric h₄)
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g (n + 1)
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (stable_succ hr))}
    {x : Model (WP.dimension g (n + 1))}
    (hx : x ∈ (source hr i).coordinates.domain)
    [Smooth ((domains (stable_succ hr)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (stable_succ hr))
      ((domains (stable_succ hr)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "h₀" => spin_domain hr hx
local notation "D" => System.patch S k
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ h₀ D₄ (atlas h₄) (atlas h₅)
local notation "J₄" => Hermitian.J d₄
local notation "Z₄" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)
local notation "φ₄" => leafLog N₄ h₀ S k
local notation "Δ" => Liouville.mirror ((1, Complex.I) : ℂ × ℂ)

theorem spin_loop (ht : (S.disk k).point 0 = (Y).prestable.marks 0)
    (u v : Model d₄) {b : ℂ → ℂ} (hb : b 0 = spinSpeed hr hx S k u)
    {r : ℝ} (hr' : 0 < r) (hs : r < (S.disk k).small.r)
    (ha : DifferentiableOn ℂ b (closedBall 0 r)) :
    circleIntegral (fun z => b z * fibre_quadratic h₀ S k v z) 0 r =
      (2 * π * Complex.I : ℂ) * spinChartResidue hr hx S k u v := by
  have hd := ha.mul ((fibre_extension_analytic h₀ S k 0 ht v).differentiableOn.mono
    (closedBall_subset_ball hs))
  rw [spinChartResidue,ite_eq_left ht,← hb,← fibre_extension_zero h₀ S k v,← smul_eq_mul]
  refine Eq.trans ?_ (hd.circleIntegral_sub_inv_smul (mem_ball_self hr'))
  apply circleIntegral.integral_congr hr'.le
  intro z hz
  have hn : z ≠ 0 := by
    intro he
    rw [mem_sphere,he,dist_self] at hz
    exact hr'.ne hz
  simp only [sub_zero,smul_eq_mul,Pi.mul_apply,fibre_extension_ne h₀ S k v hn]
  field_simp

theorem spin_loop_pair (ht : (S.disk k).point 0 = (Y).prestable.marks 0)
    (u v : Model d₄) {b : ℂ → ℂ} (hb : b 0 = spinSpeed hr hx S k u)
    {r : ℝ} (hr' : 0 < r) (hs : r < (S.disk k).small.r)
    (ha : DifferentiableOn ℂ b (closedBall 0 r)) :
    4 * π * (spinChartResidue hr hx S k u v).im =
      -2 * (circleIntegral (fun z => b z * fibre_quadratic h₀ S k v z) 0 r).re := by
  rw [spin_loop hr hx S k ht u v hb hr' hs ha]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,
    Complex.ofReal_re,Complex.re_ofNat,Complex.im_ofNat]
  ring

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
