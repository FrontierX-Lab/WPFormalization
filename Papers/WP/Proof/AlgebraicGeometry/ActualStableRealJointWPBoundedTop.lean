import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSoftComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSoftSequence
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryPole

/-! Finite local top mass for bounded potentials on the smooth locus of a stable family. -/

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
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g₁ : E → ℝ} {x : E}

open Metric
local notation "J" => SmoothCurves.rotation (WP.dimension g n)

theorem bounded_top (h : 2 < 2 * g + n) (i : Index (families h)) (p : V)
    (hp : p ∈ (charts h).C.chart i) (f : V → ℝ) {B : ℝ}
    (hf : ∀ᶠ x in 𝓝 p, x ∈ smoothOpen h i → ‖f x‖ ≤ B ∧ ContDiffAt ℝ ∞ f x ∧
      ∀ u, dir u (dir u f) x + dir (J u) (dir (J u) f) x ≤ 0) :
    ∃ U : Set V, IsOpen U ∧ p ∈ U ∧
      IntegrableOn (fun x => liouville (extDeriv (dc J f) x)) (U ∩ smoothOpen h i) := by
  obtain ⟨t,ht⟩ := local_pole h i p hp
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hf.and ht)
  have hr' : 0 < r / 2 := half_pos hr
  let K := closedBall p (r / 2)
  let U := ball p r ∩ smoothOpen h i
  have ho : IsOpen U := isOpen_ball.inter (smooth_open h i)
  obtain ⟨q,hq,hq₀,hq₁,hq₂⟩ := exterior_quadratic p hr' B
  have hu : ∀ y ∈ U, ‖f y‖ ≤ B ∧ ContDiffAt ℝ ∞ f y ∧
      ∀ u, planeTrace f u (J u) y ≤ 0 := fun y hy => (hb hy.1).1 hy.2
  have hv : ∀ y ∈ U, 0 ≤ t y ∧ ContDiffAt ℝ ∞ t y ∧
      ∀ u, planeTrace t u (J u) y = 0 := fun y hy => (hb hy.1).2.1 hy.2
  have hl (x : V) (hx : x ∈ K) (hn : x ∉ U) : Tendsto t (𝓝[U] x) atTop := by
    have hx' := closedBall_subset_ball (half_lt_self hr) hx
    have h' := (hb hx').2.2 (fun hy => hn ⟨hx',hy⟩)
    exact h'.mono_left (nhdsWithin_mono _ inter_subset_right)
  obtain ⟨a,b,ha,hb',hs,hn,he⟩ := soft_sequence (J) ho (isClosed_closedBall (x := p))
    (fun y hy => (hu y hy).2.1) (fun y hy => (hv y hy).2.1) hq
    (fun y hy => (abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (hu y hy).1)).1)
    (fun y hy => (hv y hy).1) (fun y _ => hq₁ y) hl
    (fun y hy => (hu y hy).2.2) (fun y hy => (hv y hy).2.2) (fun y _ u => hq₂ y u (J u))
  let T := ball p (r / 2) ∩ {y | B < q y}
  have hT : IsOpen T := isOpen_ball.inter (isOpen_lt continuous_const hq.continuous)
  have h₁ : T ∩ smoothOpen h i ⊆ U :=
    fun _ hy => ⟨ball_subset_ball (half_le_self hr.le) hy.1.1,hy.2⟩
  refine ⟨T,hT,⟨mem_ball_self hr',hq₀⟩,?_⟩
  refine stokes_scalar (isCompact_closedBall p (r / 2)) a b ha hb' hs hn
    (hT.inter (smooth_open h i)).measurableSet (fun _ hy => ball_subset_closedBall hy.1.1)
    (fun _ hy => (hu _ (h₁ hy)).2.1) ?_
  intro y hy
  apply he _ (h₁ hy)
  exact lt_of_le_of_lt ((le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.trans_le (hu _ (h₁ hy)).1)) hy.1.2

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
