import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusMarkLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereAnalyticArea
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRingSign

/-! A single inner circle works for the whole marked family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "V" => RealModel (WP.dimension 0 4)
local notation "c₀" => complexify (WP.dimension 0 4)
variable (i : Index (families h₄))
local notation "Y₀" u:max => Pieces.curve (domains h₄) i (c₀ u)


local notation "R₄" => actualWPReference 0 4 h₄
local notation "P₄" => actualWPPeripheral 0 4 h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "SL₂" => SL(2, ℝ)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
local notation "F₄" => actualWPStableFN 0 4 h₄ 0 (fun _ => le_rfl)
local notation "X₄" => MarkedClass P₄ 0
local notation "C₄" => actualBorderedInversePrecompositionAction P₄ 0
  (actualGeometricMarkingGroup P₄)

open SmoothCurves Leading.Fixed Leading.Fixed.Full
local notation "D₄" => actualWPPants 0 4 h₄
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)


open WP.Topology.PlanarJordanBridge
open scoped Real
local notation "A₀" => ℝ × ℝ
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
local notation "J₄" => SmoothCurves.rotation 1
local notation "B₃" => StableMarkedCurveFamily G₀ 0 3
local notation "S₀" => (Set.prod (Ioc (0 : ℝ) (1 / 2)) (Icc (0 : ℝ) 1))
local notation "A₁" => (Set.prod (Ioo (0 : ℝ) (1 / 2)) (Ioo (0 : ℝ) 1))

theorem inner_scale {d : ℝ} (hd : 0 < d) :
    ∃ a ∈ Ioo (0 : ℝ) (1 / 2), annulusPeriod a 2 < d := by
  let c := 2 * π ^ 2 / d + Real.log 4
  have hc : 2 * π ^ 2 / d < c :=
    lt_add_of_pos_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 4))
  have hp : 0 < c := (show 0 < 2 * π ^ 2 / d by positivity).trans hc
  have he : 4 < Real.exp c := by
    rw [← Real.log_lt_log_iff (by norm_num) (Real.exp_pos c), Real.log_exp]
    exact lt_add_of_pos_left _ (by positivity)
  let a := 2 / Real.exp c
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a, ⟨ha, (div_lt_iff₀ (Real.exp_pos c)).mpr (by linarith only [he])⟩, ?_⟩
  rw [annulusPeriod, show 2 / a = Real.exp c by unfold a; field_simp, Real.log_exp]
  exact (div_lt_iff₀ hp).mpr (by rw [mul_comm d]; exact (div_lt_iff₀ hd).mp hc)

theorem outer_minimum {l : A₀ → ℝ}
    (h : ∀ z ∈ S₀, 0 < l z ∧ ContDiffAt ℝ 1 l z) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Icc (0 : ℝ) 1, d ≤ l (1 / 2, t) := by
  have hu (t) (ht : t ∈ Icc (0 : ℝ) 1) : ((1 / 2 : ℝ), t) ∈ S₀ :=
    ⟨⟨by norm_num, le_rfl⟩, ht⟩
  have hc : ContinuousOn (fun t : ℝ => l (1 / 2, t)) (Icc 0 1) := by
    intro t ht
    exact ((h _ (hu t ht)).2.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨t, ht, hh⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc
  exact ⟨_, (h _ (hu t ht)).1, fun _ hy => hh hy⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
