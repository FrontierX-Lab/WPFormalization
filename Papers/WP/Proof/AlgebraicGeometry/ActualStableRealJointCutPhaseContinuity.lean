import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseNormalized
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckActiveOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnReal

/-! The normalized one-form and curvature from the locally finite phase atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy


namespace TurnAtlas

variable {h} (T : TurnAtlas h p q)
local notation "d" => WP.dimension g n
local notation "I" => TurnAtlas.Index T
variable {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}
    {x : RealModel (WP.dimension g n)}

theorem angle_continuous {f : V → ℝ} (hf : ContDiffAt ℝ 1 f x) :
    ContinuousAt (angleForm f) x := by
  let L : (V →L[ℝ] ℝ) →ₗ[ℝ] Alt d 1 :=
    { toFun := ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)
      map_add' := by intro p q; ext v; rfl
      map_smul' := by intro r p; ext v; rfl }
  exact L.toContinuousLinearMap.continuous.continuousAt.comp (hf.continuousAt_fderiv one_ne_zero)

theorem arm_continuous (hm : Represented m x) (ha : Active h p q (m x)) (i : I) :
    ContinuousAt (fun y => T.arm m y i) x :=
  (T.rho_regular i hm ha).continuousAt.smul (angle_continuous (T.regular i m x hm ha).2)

theorem bend_continuous (hm : Represented m x) (ha : Active h p q (m x)) (i : I) :
    ContinuousAt (fun y => T.bend m y i) x := by
  have hl := (T.rho_regular i hm ha).continuousAt_fderiv one_ne_zero
  have hr := angle_continuous (T.regular i m x hm ha).2
  let L := ContinuousLinearMap.smulRightL ℝ V (Alt d 1)
  let K := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ V ℝ
  exact K.continuous.continuousAt.comp
    ((L.continuous.continuousAt.comp hl).clm_apply hr)

theorem fields_continuous (hm : Represented m x) (hc : ContinuousAt m x)
    (ha : Active h p q (m x)) :
    ContinuousAt (T.angular m) x ∧ ContinuousAt (T.horizontalForm m) x := by
  obtain ⟨S,hS⟩ := T.local_sum hc ha
  constructor
  · refine (show ContinuousAt (fun y => ∑ i ∈ S, T.arm m y i) x from
      tendsto_finsetSum _ (fun i _ => T.arm_continuous hm ha i)).congr ?_
    exact hS.mono fun _ hy => (T.angular_sum hy).symm
  · refine (show ContinuousAt (fun y => ∑ i ∈ S, T.bend m y i) x from
      tendsto_finsetSum _ (fun i _ => T.bend_continuous hm ha i)).congr ?_
    exact hS.mono fun _ hy => (T.horizontal_sum hy).symm

end TurnAtlas
end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
