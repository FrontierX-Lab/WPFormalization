import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyGauge
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowRegular

/-! The horizontal lift is the null direction against every vertical tangent. -/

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
open Drop.Several
open scoped ComplexConjugate

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {m : ℕ}
local notation "B" => Model m × ℂ
local notation "J₄" => Hermitian.J m
local notation "K" => prodJ (Hermitian.J m)
local notation "A₄" => ver (Model m) 1
local notation "B₄" => ver (Model m) Complex.I
local notation "Z₄" => (A₄, B₄)
open Relative
variable {x : Model m} {z : ℂ} {a : Model m × ℂ → ℂ} {f g : Model m × ℂ → ℝ}
local notation "F" => Many.leafMove a
local notation "D" => fderiv ℝ (Many.leafMove a) (x, z)
local notation "l" => fibreMap a (x, z)

local notation "Ch" => Physical.Liouville.Charts
variable {b : Model m × ℂ → ℂ}



theorem dz_direction (u : B → ℂ) (p : B) (v : Model m) (w : ℂ) :
    dz (Liouville.pair K (v, w)) u p = dz (basePair J₄ v) u p + w * dz Z₄ u p := by
  have h₁ : rd (v,w) u p = rd (hor v) u p + rd (ver (Model m) w) u p := by
    rw [rd_pair_sum u J₄, ← rd_fibre, ← rd_real_pair]; rfl
  have h₂ : rd (K (v,w)) u p =
      rd (hor (J₄ v)) u p + rd (ver (Model m) (Complex.I * w)) u p := by
    change rd (J₄ v, Complex.I * w) u p = _
    rw [rd_pair_sum u J₄, ← rd_fibre, ← rd_real_pair]; rfl
  change 2⁻¹ * rd (v,w) u p - Complex.I / 2 * rd (K (v,w)) u p =
    (2⁻¹ * rd (hor v) u p - Complex.I / 2 * rd (hor (J₄ v)) u p) + _
  rw [h₁, h₂, rd_fibre, rd_fibre, map_mul, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem dz_ver (u : B → ℂ) (p : B) (w : ℂ) :
    dz (Liouville.pair K (ver (Model m) w)) u p = w * dz Z₄ u p := by
  rw [show ver (Model m) w = (0, w) from rfl, dz_direction]
  simp [basePair, hor, dz, rd, show (0, 0) = (0 : B) from rfl]

theorem vertical_test (hf : ContDiff ℝ ∞ f) {p : B}
    (he : Equation Z₄ (asComplex f) p) (v : Model m) (w b : ℂ) :
    hessian K f (v, w) (ver (Model m) b) p =
      (conj b * ((w - Liouville.lift Z₄ (basePair J₄ v) (asComplex f) p) *
        area (asComplex f) p)).im /
        π := by
  rw [hessian_mixed K hf, mixed_swap hf]
  have hz : Liouville.mixed (Liouville.pair K (ver (Model m) b))
      (Liouville.pair K (v, w)) (asComplex f) p =
      b * Liouville.mixed Z₄ (Liouville.pair K (v, w)) (asComplex f) p :=
    dz_ver _ _ b
  rw [hz, map_mul, ← mixed_swap hf]
  have hh : Liouville.mixed (Liouville.pair K (v, w)) Z₄ (asComplex f) p =
      (w - Liouville.lift Z₄ (basePair J₄ v) (asComplex f) p) * area (asComplex f) p := by
    have ht := congrFun (lift_eq Z₄ (basePair J₄ v) (asComplex f)) p
    simp only [Pi.mul_apply, Pi.neg_apply] at ht
    rw [sub_mul, ht, ← he.2.2.self_of_nhds, sub_neg_eq_add, add_comm]
    exact dz_direction _ _ _ _
  rw [hh]

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
