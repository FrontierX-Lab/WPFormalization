import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVerticalOffset
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinFibre

/-! At any retained marking the actual spin primitive is square integrable. -/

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

theorem spin_retained_mass {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    (v : Model d₄) (t : Fin n) (ht : (S.disk k).point 0 = (Y).prestable.marks t.succ) :
    ∃ r > 0, IntegrableOn (fun z => ‖spinPrimitive hr hx S k u v z‖ ^ 2)
      (ball (0 : ℂ) r) := by
  obtain ⟨σ,ha,hz,he,ho⟩ := leaf_section h₀ S k t.succ ht
  have hzc : (0 : ℂ) ∈ ball (0 : ℂ) (S.disk k).small.r :=
    mem_ball_self (S.disk k).small.pos
  have hb := spin_motion_analytic hr hx S k hu hzc
  have hb₀ := fibreMotion_succ hr hx hu (genuine h₀ S k hzc).self_of_nhds ha hz t he
  exact fibre_offset_mass h₀ S k t.succ ht σ ha hz he ho u v hb hb₀

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
