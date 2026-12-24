import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinProfileBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickMetric

/-! The actual source orbit identifies the flat region of every marked coordinate chart. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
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
namespace Drop

open scoped Real
open Forget.Fibre Physical.Liouville Surface WP.Geometry.Prestable
local notation "k₀" => Spec (CommRingCat.of ℂ)
open Metric WP.Geometry.ComponentStability
open scoped Manifold

namespace Thin

variable {hr} (μ : SourceMetric hr) (U : UniformizesCurves hr)
    (R : StableMarkedCurveFamily k₀ g n) [Smooth R.prestable.projection]
    (S : Forget.Fibre.System (forget hr) R) (k : Fin S.size)
local notation "Dₖ" => System.disk S k
local notation "Wₖ" => System.weight S k k
open Moving.FibreIntegral

open Relative

variable (D : Patch (forget hr) R)
local notation "A₀" => Deligne.Adjunction.atlas R
local notation "W'" q:max => ActualRelativeCanonicalModuleFrame.originalOpen ((A₀) q)
local notation "d₀" => dimension_succ hr
attribute [local instance] finiteType
open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open scoped UpperHalfPlane MatrixGroups
variable (A : Band hr R)
local notation "u" => A.read ∘ parametrization hr D.disk

open Extension

def site (p : Surface hr R) : (source hr).Orbits :=
  let E := (centered_patch R p).choose
  (source hr).orbit ⟨E.i,E.a 0,E.lands 0⟩

theorem site_at {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.disk.r)
    (p : Surface hr R) (he : D.disk.point z = p.point) :
    site R p = (source hr).orbit ⟨D.i,D.a z,D.lands z⟩ := by
  let E := (centered_patch R p).choose
  have hc := ball_subset_closedBall hz
  have hc' : (0 : ℂ) ∈ closedBall 0 E.disk.r := mem_closedBall_self E.disk.pos.le
  let B := Vertical.overPoint (forget hr) D.i D.u (D.lands z) (D.projects z hc)
  let H := Vertical.overPoint (forget hr) E.i E.u (E.lands 0) (E.projects 0 hc')
  have hb : H.point = B.point := (E.position 0 hc').trans
    ((centered_patch R p).choose_spec.trans (he.symm.trans (D.position z hc).symm))
  obtain ⟨a,_,_⟩ := (H.point_iff B).mp hb
  exact ((source hr).orbit_eq _ _).mpr ⟨a⟩

theorem site_flat (p : Surface hr R) (h : site R p ∉ activeCurvature hr μ) :
    let E := (centered_patch R p).choose
    (forget hr).FibreFlat μ E.i (E.a 0) := by
  intro E
  by_contra hn
  exact h (subset_closure ⟨E.i,E.a 0,E.lands 0,rfl,hn⟩)

theorem site_profile {w : ℂ} (h : disk_read R A w)
    (hμ : site R (A.value w) ∉ activeCurvature hr μ)
    (he : w = 0 ↔ ∃ i, A.value w = Surface.marked hr i) :
    removable (profile μ U R A) w := by
  let E := (centered_patch R (A.value w)).choose
  have he' : E.disk.point 0 = (A.value w).point := (centered_patch R (A.value w)).choose_spec
  obtain ⟨hg,ha,hn,hv⟩ := read_at R E A h (mem_ball_self E.disk.pos) he'
  have hc := profile_frame μ U R E A (site_flat μ R _ hμ) ha hn hv (by
    rw [hg,he,he']
    exact exists_congr fun i => Surface.ext_iff)
  rwa [hg] at hc

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
