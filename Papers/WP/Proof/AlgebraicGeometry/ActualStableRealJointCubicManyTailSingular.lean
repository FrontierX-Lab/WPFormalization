import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossTailRank
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyTailExclude

/-! The transferred collision lies over the nonsmooth locus of the old family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

open Drop
open Collision (stable_succ)
attribute [local instance] finiteType
variable (hr : 2 < 2 * g + n)
local notation "h₂" => stable_succ hr
local notation "d₁" => WP.dimension g n
local notation "d₂" => WP.dimension g (n + 1)
local notation "J₁" => Index (families hr)
local notation "J₂" => Index (families h₂)
local notation "V₁" => RealModel d₁
local notation "V₂" => RealModel d₂
local notation "W" => Model d₂
local notation "c₁" => complexify d₁
local notation "c₂" => complexify d₂
local notation "Q₂" => source hr
local notation "Y₂" => realDiagram (arrows hr)
local notation "F" => Drop.forget hr
local notation "U" i:max => LocalChart.domain (FramedChart.coordinates (Q₂ i))
variable (τ : Equiv.Perm (Fin (n + 1)))
variable {i j : Index (families (stable_succ hr))}

set_option maxHeartbeats 1300000 in
-- Identify the old fibre and the relabelled three-point tail in the two actual charts.
theorem many_chart_singular {x y : W} (hx : x ∈ U i) (hy : y ∈ U j)
    (e : relabelStableFamily ((Q₂).curve i x) τ ⟶ (Q₂).curve j y) (u : Fin n)
    (hst : 2 < 2 * g + (n - 1)) (h₀ : τ 0 ≠ 0) (h₁ : τ u.succ ≠ 0)
    (hz : (F).density j u y = 0) :
    ¬ Smooth ((domains hr).curve ((F).onIndex i) ((F).onChart i x)).prestable.projection := by
  let _ := reduced_piece (Q₂) j
  have h := ((F).zero_iff hr j u hy).mp hz
  obtain ⟨J,_⟩ := collision_split ((Q₂).family j) hr u ((Q₂ j).coordinates.point y) h
  let _ := tail_irreducible ((Q₂ j).coordinates.point y ≫ ((Q₂).family j).ground)
  exact many_tail_singular hst ((F).fixed i hx (𝟙 _)) J e h₀ h₁

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
