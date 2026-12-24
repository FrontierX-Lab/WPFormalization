import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingLabelled
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.ReflectFrickeGroup

/-! Reflection of the hyperbolic source and the actual projective action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped MatrixGroups UpperHalfPlane Topology ENNReal ContDiff Manifold
open Filter MeasureTheory Set
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Filling.Developing
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open Axial Axial.Classification Axial.AxisClassification
variable {Γ Δ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
   [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk


open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.BorderedSource WP.V5.RawFibre.Cusps WP.V5.Stage1.CyclicUnfold
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Local.ConformalWitness.FilledComplex
namespace Mirror

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

def vertical := verticalReflectIsometry.toHomeomorph

theorem vertical_val (z : ℍ) : (vertical z : ℂ) = -star (z : ℂ) := by
  change ((UpperHalfPlane.J • z : ℍ) : ℂ) = _
  rw [UpperHalfPlane.J_smul, UpperHalfPlane.ofComplex_apply_of_im_pos]
  · rfl
  simpa using z.im_pos

theorem vertical_twice (z : ℍ) : vertical (vertical z) = z := by
  apply UpperHalfPlane.ext
  rw [vertical_val, vertical_val, star_neg, star_star, neg_neg]

theorem vertical_action (a : PSL2) (z : ℍ) :
    vertical (a • z) = reflectingPSL a • vertical z := by
  have h := congrArg (fun f => f (verticalReflectIsometry z)) (reflectingPSL_toIsometry a)
  change reflectingPSL a • vertical z = verticalReflectIsometry (a •
    verticalReflectIsometry.symm (verticalReflectIsometry z)) at h
  rw [IsometryEquiv.symm_apply_apply] at h
  exact h.symm

theorem vertical_contracts (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] : ContractsEnds vertical Γ := by
  intro c ε hε
  refine ⟨ε, hε, fun z hz => ?_⟩
  exact (verticalReflectIsometry.isometry.dist_eq z _).trans_lt hz

theorem contracts (L : ℍ ≃ₜ ℍ) (h : ContractsEnds (L.trans vertical) Γ) :
    ContractsEnds L Γ := by
  intro c ε hε
  obtain ⟨δ, hd, hh⟩ := h c ε hε
  refine ⟨δ, hd, fun z hz => ?_⟩
  exact (verticalReflectIsometry.isometry.dist_eq (L z) _).symm.trans_lt (hh z hz)

end Mirror
end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
