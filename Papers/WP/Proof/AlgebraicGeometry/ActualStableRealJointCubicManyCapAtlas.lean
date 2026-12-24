import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapPhysical

/-! The compact source integral with arbitrary perturbation in the actual WP metric. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

open JointCap
variable {m : ℕ}

open Drop Transfer Forget.Descent Physical OpenSmoothChartArrows WP.External WP.External.TopPairing
open Collision (stable_succ)
attribute [local instance] finiteType
variable {p : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "Y₁" => realDiagram (arrows hr)
local notation "M₀" => MarkedMap.map (markedProjection hr)
local notation "W" => promote (inside hr)
local notation "d₀" => WP.dimension g n
local notation "d₁" => WP.dimension g (n + 1)
local notation "IC" => OpenSmoothChartArrows.integrateEven Y₁ d₁
  (FiniteCover.pair (arrows hr) (cover hr))

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

open MeasureTheory Physical.Weak Physical.SmoothCurves Physical.Boundary

local notation "b₁" => Fin (Drop.finite hr).choose
local notation "R₁" => arrows hr
local notation "U₁" => cover hr
local notation "i₁" l:max => ((U₁).piece l).target
local notation "ω₁" l:max => ((U₁).normalized R₁ l).realWeight
local notation "V₁" => RealModel d₁

def atlasDensity (N : Scalar h₁ 0) (w : (Y₁).closedForms 2) (l : b₁) (y : V₁) : ℝ :=
  (ω₁ l) y * liouville (N.metrics.curvature 0 (i₁ l) y + w.val.val (i₁ l) y)

def atlasMass (N : Scalar h₁ 0) (w : (Y₁).closedForms 2) : ℝ :=
  ∑ l, ∫ y, atlasDensity hr N w l y


set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.

theorem regular_mass (t : Fin n) (w : (Y₁).closedForms 2) (η : Physical.Primitive h₁) :
    IC (represent hr (ambientForm hr t 0 + w) ^ d₁) / (d₁).factorial =
      ∑ l, ∫ z, (ω₁ l) z * liouville ((Physical.regular h₁ 0 η).val.val (i₁ l) z +
        w.val.val (i₁ l) z) := by
  obtain ⟨ξ,hξ⟩ := source_regular hr η t
  let Ω := ambientForm hr t 0 + w + capExact (Y₁) ξ
  have he : represent hr (capExact (Y₁) ξ) = 0 := by
    have h : ((Y₁).exactForms 2).mkQ (capExact (Y₁) ξ) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨ξ, rfl⟩
    rw [represent,LinearMap.comp_apply,h,map_zero]
  have hc : (Y₁).evenCohomologyClass 1 Ω = represent hr (ambientForm hr t 0 + w) := by
    change represent hr (ambientForm hr t 0 + w + capExact (Y₁) ξ) = _
    rw [map_add,he,add_zero]
  refine (congrArg (fun q : (Y₁).evenCohomologyRing =>
    IC (q ^ d₁) / (d₁).factorial) hc.symm).trans
    (density_value (R₁) (U₁) Ω
      (fun i z => (Physical.regular h₁ 0 η).val.val i z + w.val.val i z) ?_)
  intro i z hx
  rw [hξ i z hx]
  exact add_right_comm _ _ _


set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.

theorem atlas_value (N : Scalar h₁ 0) (H : Height h₁) (h : BoundedChart hr N H)
    (t : Fin n) (w : (Y₁).closedForms 2) :
    (∀ l, Integrable (atlasDensity hr N w l)) ∧
    atlasMass hr N w = IC (represent hr (ambientForm hr t 0 + w) ^ d₁) / (d₁).factorial := by
  have hc (b : b₁) : ContinuousOn (w.val.val (i₁ b))
      ((fullCover hr).normalized (comparisons h₁) b).realSupport :=
    (w.val.property.1 _).continuousOn.mono (fun _ hx => ((U₁).piece b).inside hx)
  have hl := tendsto_finsetSum Finset.univ fun b _ => (mixed_limit N H _ (h b) _ (hc b)).2
  simp_rw [full_weight] at hl
  refine ⟨fun b => ?_,tendsto_nhds_unique hl ?_⟩
  · have hi := (mixed_limit N H _ (h b) _ (hc b)).1
    simp_rw [full_weight] at hi
    exact hi
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
  exact regular_mass hr t w ((N.metrics.gauge 0 H).truncate j)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
