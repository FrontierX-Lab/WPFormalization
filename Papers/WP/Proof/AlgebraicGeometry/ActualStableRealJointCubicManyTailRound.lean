import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyTailAngle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoLocal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoCost
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointFixedWeightActual

/-! Two successive exchanges recover the angular form along every smooth chart germ. -/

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

set_option maxHeartbeats 1800000 in
-- Realize the composite relabelling against the identity on the source chart.
theorem many_round_trip {k : J₂} {x : V₂} {φ ψ : V₂ → V₂}
    (hx : x ∈ interior hr i) (hp : PairPath (hr := hr) τ i j φ x)
    (hq : PairPath (hr := hr) τ.symm j k ψ (φ x)) (u : Fin n) (ε : ℝ) (v : V₂) :
    collisionAngular hr u ε i x ![v] =
    collisionAngular hr u ε k (ψ (φ x)) ![fderiv ℝ ψ (φ x) (fderiv ℝ φ x v)] := by
  have he : ∀ᶠ z in 𝓝 x, Nonempty ((Q₂).curve i (c₂ (id z)) ⟶
      (Q₂).curve k (c₂ ((ψ ∘ φ) z))) := by
    filter_upwards [hp.2.2.2.2,hp.1.continuousAt.eventually hq.2.2.2.2] with z h h'
    exact ⟨(relabelStableFamily_cancel _ τ).inv ≫
      (relabelStableFamilyFunctor (τ).symm).map h.some ≫ h'.some⟩
  obtain ⟨a,rfl,rfl,hz,hf,hd⟩ := Transfer.realizes_jet (arrows hr)
    contDiffAt_id (hq.1.comp x hp.1) hx.1 hq.2.1 he
  have hs := section_nonzero hr u _ hx.1 hx.2.2
  change (Y₂).arrow a x = ψ (φ x) at hf
  rw [Function.comp_id,fderiv_comp x (hq.1.differentiableAt (by simp))
    (hp.1.differentiableAt (by simp))] at hd
  erw [collisionAngular_overlap hr u ε a hz hs]
  change (collisionAngular hr u ε _ ((Y₂).arrow a x)).compContinuousLinearMap
    (fderiv ℝ ((Y₂).arrow a) x) ![v] = _
  have hh : fderiv ℝ ((Y₂).arrow a) x ∘ ![v] = ![fderiv ℝ ((Y₂).arrow a) x v] := by
    funext s
    fin_cases s
    rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,hh,hd,hf]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
