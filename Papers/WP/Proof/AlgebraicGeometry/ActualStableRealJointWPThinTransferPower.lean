import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferExtend

/-! Extension preserves every physical top pairing for the same normalized finite cover. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff
open ComplexEtale Pieces Forget Forget.Descent
open Collision (stable_succ)

namespace Transfer

open Drop Physical OpenSmoothChartArrows MeasureTheory WP.External
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "R₁" => comparisons hr₁
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "Z₁" => realDiagram R₁
local notation "V₀" => cover hr
local notation "T₀" => markedProjection hr
local notation "d₀" => WP.dimension g (n + 1)

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

theorem inside : Inside (S₀) (R₁) where
  sub i _ hx := ((Drop.select hr).choose i).inside hx
  same _ _ := rfl
  atlas := atlas hr₁
  finite := finiteType hr₁

theorem power_eq (w : (Y₀).closedForms 2) (k : ℕ)
    (i : Index (families hr₁)) {x : RealModel d₀} (hx : x ∈ (Y₀).chart i) :
    ((Z₁).symplecticPower (close (inside hr) w) k).val.val i x =
      ((Y₀).symplecticPower w k).val.val i x := by
  have he : (close (inside hr) w).val.val i x = w.val.val i x :=
    value_inside (inside hr) w.val hx
  induction k with
  | zero =>
    exact ((Z₁).wedgeUnit_apply i ((inside hr).sub _ hx)).trans
      ((Y₀).wedgeUnit_apply i hx).symm
  | succ k ih =>
    rw [symplecticPower,symplecticPower,closedWedge_val,closedWedge_val,wedge_apply,
      wedge_apply,ih,he]

set_option synthInstance.maxHeartbeats 160000 in
-- Both real quotients use dependent graded rings.
set_option maxHeartbeats 1500000 in
-- Compare the same integration weights at the two sets of chart domains.
theorem lift_integral (w : (Y₀).closedForms 2) :
    actualIntegral hr₁ ((Z₁).evenCohomologyClass 1 (close (inside hr) w) ^ d₀) =
      IC ((Y₀).evenCohomologyClass 1 w ^ d₀) := by
  change (Z₁).integrateEven d₀ (actualPair hr₁) _ = _
  rw [actual_pair_independent hr₁ (fullCover hr),class_pow_integral,class_pow_integral,
    FiniteCover.pair_mk,FiniteCover.pair_mk]
  refine Finset.sum_congr rfl fun b _ => ?_
  apply integral_congr_ae
  filter_upwards with z
  rw [full_weight hr]
  by_cases hz : ((V₀).normalized S₀ b).realWeight z = 0
  · rw [hz,zero_mul,zero_mul]
  let i := ((V₀).piece b).target
  have hx : z ∈ (Y₀).chart i :=
    ((V₀).normalized S₀ b).inside (((V₀).normalized S₀ b).supported _ hz)
  exact congrArg (fun a : ModelForm (RealModel d₀) (2 * d₀) =>
    ((V₀).normalized S₀ b).realWeight z * a (Pi.basisFun ℝ (Fin (2 * d₀))))
    (power_eq hr w d₀ i hx)

end Transfer

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
