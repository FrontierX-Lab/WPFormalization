import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativePatch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativePatchTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinSpeed

/-! Cancellation of all partition derivatives in the actual vertical trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff Real ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory Set Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric Surface.Variation

variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₄" => stable_succ hr
local notation "h₅" => stable_succ h₄
local notation "N₄" => markedMetric h₄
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
local notation "J₄" => Hermitian.J d₄
local notation "Z₄" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)
local notation "K₄" => prodJ J₄
local notation "φ₄" => leafLog N₄ h₀ S k
local notation "w₄" => leafWeight N₄ h₀ S k
local notation "Λ" f:max u:max => Liouville.lift Z₄ (basePair J₄ u) (asComplex f)
local notation "Δ" => Liouville.mirror ((1, Complex.I) : ℂ × ℂ)


theorem spin_patch_cancel {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    (v : Model d₄) :
    (∑ a, ∫ z, (dz Δ (asComplex (S.weight a a)) z * spinPrimitive hr hx S a u v z).im) = 0 := by
  refine spin_weight_cancel S.cover (fun a => spinPrimitive hr hx S a u v)
    (fun a => (spin_chart_stokes hr hx S a hu v).1) ?_
  intro a b
  have hn : ∀ᵐ z : ℂ, z ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn] with z hz
  intro h
  refine spin_patch_pull hr hx S a b h ?_ hu v
  intro t ht
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk a).small_lt.le h.1)
  exact hz ((S.patch a).isolated z hd t ht)

theorem spin_trace_main {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    (v : Model d₄) :
    nativeTrace h₀ S u v = 4 * π * (spinChartResidue hr hx S (spinMain hr S) u v).im := by
  rw [spin_trace_residue hr hx S hu v,spin_patch_cancel hr hx S hu v,mul_zero,zero_add]

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
