import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyTailPath

/-! The angular reading on smooth fibres is independent of the chosen exchange path. -/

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

open Drop.MeasuredCut Physical Physical.SmoothCurves WP.External WP.External.TopPairing
open OpenSmoothChartArrows

set_option maxHeartbeats 1400000 in
-- Compare the two paths after a single realized change of charts.
theorem many_angle_change {k : J₂} {x : V₂} {φ ψ : V₂ → V₂}
    (hx : x ∈ interior hr i) (hp : PairPath (hr := hr) τ i j φ x)
    (hq : PairPath (hr := hr) τ i k ψ x) (u : Fin n) (ε : ℝ) (v : V₂) :
    collisionAngular hr u ε j (φ x) ![fderiv ℝ φ x v] =
    collisionAngular hr u ε k (ψ x) ![fderiv ℝ ψ x v] := by
  obtain ⟨a,rfl,rfl,hz,he,hd⟩ := Transfer.realizes_jet (arrows hr)
    hp.1 hq.1 hp.2.1 hq.2.1
    ((hp.2.2.2.2.and hq.2.2.2.2).mono fun _ h => ⟨inv h.1.some ≫ h.2.some⟩)
  have ha := ((Y₂).smooth a).contDiffAt (((Y₂).overlapOpen _).mem_nhds hz)
  have hy := pair_interior hp hx
  rw [← hd,fderiv_comp x (ha.differentiableAt (by simp)) (hp.1.differentiableAt (by simp)),
    ← he]
  erw [collisionAngular_overlap hr u ε a hz
      (section_nonzero hr u _ hy.1 hy.2.2)]
  have hh : fderiv ℝ ((Y₂).arrow a) (φ x) ∘ ![fderiv ℝ φ x v] =
      ![fderiv ℝ ((Y₂).arrow a) (φ x) (fderiv ℝ φ x v)] := by funext s; fin_cases s; rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,hh]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
