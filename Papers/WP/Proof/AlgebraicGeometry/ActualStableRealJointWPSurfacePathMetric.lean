import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathLocal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreSmooth

/-! The full smooth hyperbolic norm on the interior of the stable marked moduli stack. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set IsManifold
open scoped Manifold ContDiff Topology UpperHalfPlane MatrixGroups
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.CuspDiskFamily
open Collision (stable_succ dimension_succ)

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₊" => stable_succ hr
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "P₁" => actualWPPeripheral g n hr
local notation "SL₂" => SL(2, ℝ)

end Surface.Variation

namespace Drop

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Collision (stable_succ)
open Surface Surface.Variation Physical Physical.SmoothCurves Physical.Boundary

variable {g n : ℕ} (hr : 2 < 2 * g + n)

local notation "h₊" => stable_succ hr
local notation "Q" => domains h₊

theorem hyperbolicSquare_smooth (U : UniformizesCurves hr) (j : Index (families h₊)) :
    ContDiffOn ℝ ∞ (hyperbolicSquare hr U j) (valid h₊ j) := by
  intro x hx
  have hs := hx.2
  rw [ContinuousLinearEquiv.apply_symm_apply] at hs
  have hy : x ∈ (Q j).coordinates.domain := valid_sub h₊ j hx
  let C := (Q).curve j x
  obtain ⟨S⟩ := disk_system h₊ C
  obtain ⟨i,z,hz,he⟩ := Variation.cover S (Surface.marked h₊ (C := C) 0)
  have h₁ := ball_subset_ball (S.disk i).small_lt.le hz
  have h₂ : (S.disk i).point z = C.prestable.marks 0 :=
    (param_point h₊ _ h₁).symm.trans (congrArg Surface.point he)
  have h₃ := (S.patch i).isolated z (ball_subset_closedBall h₁) 0 h₂
  subst z
  exact (local_square hr hy S i U hx h₂).contDiffWithinAt

def markedMetric : InteriorSource hr :=
  hyperbolicMetric hr (uniformizes hr) (hyperbolicSquare_smooth hr (uniformizes hr))

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
