import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapBox
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleSamples

/-! Physical chart integral for the simultaneous collision perturbations. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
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

local notation "h₁" => stable_succ hr
local notation "h₂" => stable_succ h₁
local notation "d₁" => WP.dimension g (n + 1)
local notation "d₂" => WP.dimension g (n + 2)
local notation "J₁" => Index (families h₁)
local notation "J₂" => Index (families h₂)
local notation "V₁" => RealModel d₁
local notation "V₂" => RealModel d₂
local notation "c₁" => complexify d₁
local notation "c₂" => complexify d₂
local notation "Q₁" => source hr
local notation "Q₂" => source h₁
local notation "Y₁" => realDiagram (arrows hr)
local notation "Y₂" => realDiagram (arrows h₁)
local notation "F" => Drop.forget h₁

open Transfer Forget.Descent Physical OpenSmoothChartArrows WP.External WP.External.TopPairing

local notation "SW" => movedClosed (arrows h₁) (atlas h₂) h₂ (swapFresh n) 2
local notation "M₁" => MarkedMap.map (markedProjection h₁)
local notation "T₁" => promote (inside hr)

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

open MeasureTheory Weak
local notation "b₂" => Fin (Drop.finite h₁).choose
local notation "R₂" => arrows h₁
local notation "U₂" => cover h₁
local notation "i₂" l:max => ((U₂).piece l).target
local notation "ω₂" l:max => ((U₂).normalized R₂ l).realWeight
local notation "IC" => OpenSmoothChartArrows.integrateEven (Y₂) d₂
  (FiniteCover.pair (arrows h₁) (cover h₁))

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem density_value {ι : Type} {G N d : ℕ} {Y : ι → Family G N} {P : Pieces Y d}
    (A : P.Pairs) {m : ℕ} (U : P.FiniteCover m)
    (Ω : (realDiagram A).closedForms 2) (v : Index Y → RealModel d → Alt d 2)
    (hv : ∀ i z, z ∈ (realDiagram A).chart i → v i z = Ω.val.val i z) :
    (realDiagram A).integrateEven d (U.pair A)
      ((realDiagram A).evenCohomologyClass 1 Ω ^ d) / d.factorial =
      ∑ k, ∫ z, (U.normalized A k).realWeight z * liouville (v (U.piece k).target z) := by
  rw [class_pow_integral,FiniteCover.pair_mk,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : (U.normalized A k).realWeight z = 0
  · rw [hz,zero_mul,zero_mul,zero_div]
  let i := (U.normalized A k).target
  have hx : z ∈ (realDiagram A).chart i :=
    (U.normalized A k).inside ((U.normalized A k).supported _ hz)
  have hu (r : ℕ) : ((realDiagram A).symplecticPower Ω r).val.val i z =
      power (Ω.val.val i z) r := by
    induction r with
    | zero => exact (realDiagram A).wedgeUnit_apply i hx
    | succ r ih => rw [symplecticPower,closedWedge_val,wedge_apply,ih,power]
  rw [hu,mul_div_assoc,hv (U.piece k).target z hx]
  rfl

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem regular_value (t : Fin n) (w : (Y₂).closedForms 2) (η : Physical.Primitive h₂) :
    IC (represent h₁ (ambientForm h₁ t.succ 0 + w) ^ d₂) / (d₂).factorial =
      ∑ l, ∫ z, (ω₂ l) z * liouville ((Physical.regular h₂ 0 η).val.val (i₂ l) z +
        w.val.val (i₂ l) z) := by
  obtain ⟨ξ,hξ⟩ := source_regular h₁ η t.succ
  let Ω := ambientForm h₁ t.succ 0 + w + capExact (Y₂) ξ
  have he : represent h₁ (capExact (Y₂) ξ) = 0 := by
    have h : ((Y₂).exactForms 2).mkQ (capExact (Y₂) ξ) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨ξ, rfl⟩
    rw [represent,LinearMap.comp_apply,h,map_zero]
  have hc : (Y₂).evenCohomologyClass 1 Ω = represent h₁ (ambientForm h₁ t.succ 0 + w) := by
    change represent h₁ (ambientForm h₁ t.succ 0 + w + capExact (Y₂) ξ) = _
    rw [map_add,he,add_zero]
  refine (congrArg (fun q : (Y₂).evenCohomologyRing =>
    IC (q ^ d₂) / (d₂).factorial) hc.symm).trans
    (density_value (R₂) (U₂) Ω
      (fun i z => (Physical.regular h₂ 0 η).val.val i z + w.val.val i z) ?_)
  intro i z hx
  rw [hξ i z hx]
  exact add_right_comm _ _ _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
