import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNBound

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

variable {r : RealModel (WP.dimension g n) → RealModel (WP.dimension g n)}

theorem represented_change (hm : Represented m (r x)) (hr : ContDiffAt ℝ 1 r x) :
    Represented (m ∘ r) x := by
  obtain ⟨u,hu,he⟩ := hm
  exact ⟨u ∘ r,hu.comp hr rfl,hr.continuousAt.eventually he⟩

theorem angle_change {f : V → ℝ} (hf : ContDiffAt ℝ 1 f (r x))
    (hr : ContDiffAt ℝ 1 r x) :
    angleForm (f ∘ r) x = (angleForm f (r x)).compContinuousLinearMap (fderiv ℝ r x) := by
  unfold angleForm
  rw [fderiv_comp x (hf.differentiableAt one_ne_zero) (hr.differentiableAt one_ne_zero)]
  ext v
  rfl

theorem term_change (hm : Represented m (r x)) (ha : Active h p q (m (r x)))
    (hr : ContDiffAt ℝ 1 r x) (i : I) :
    T.arm (m ∘ r) x i = (T.arm m (r x) i).compContinuousLinearMap (fderiv ℝ r x) ∧
    T.bend (m ∘ r) x i = (T.bend m (r x) i).compContinuousLinearMap (fderiv ℝ r x) := by
  have hf := angle_change (T.regular i m _ hm ha).2 hr
  have hd := fderiv_comp x ((T.rho_regular i hm ha).differentiableAt one_ne_zero)
    (hr.differentiableAt one_ne_zero)
  constructor
  · rw [arm,arm,← Function.comp_assoc,hf]
    ext v
    rfl
  rw [bend,bend,← Function.comp_assoc,← Function.comp_assoc,hd,hf,one_wedge_pull]

end TurnAtlas
end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
