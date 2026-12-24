import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorAdmissible

/-! The reflected deck automorphism retains the original peripheral labels. -/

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

variable {n : ℕ} {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val n)
local notation "Δ₀" => linearGroup R.val
local notation "Word" => Deck R.val
local notation "Ref" => CompleteSurface R.val
local notation "Raw" => BorderedWP.MarkedRepresentation P 0
open WP.V5.GenuineChildCut
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP
variable (e : MulAut (Deck R.val)) (κ : BorderedWP.MarkedRepresentation P 0 →
  BorderedWP.MarkedRepresentation P 0)

theorem preserves (d : MulAut (Deck R.val)) (hd : PreservesPeripheralLabels P d)
    (he : ∀ j, IsConj (P.generator j) (e (P.generator j)) ∨
        IsConj (P.generator j)⁻¹ (e (P.generator j))) (j : Fin n) :
    ∃ b : Word, d (e (P.generator j)) = b * e (P.generator j) * b⁻¹ := by
  obtain ⟨w, hw⟩ := hd j
  rcases he j with h | h <;> obtain ⟨c, hc⟩ := isConj_iff.mp h <;>
    refine ⟨d c * w * c⁻¹, ?_⟩ <;> rw [← hc, map_mul, map_mul, map_inv]
  · rw [hw]
    group
  rw [map_inv, hw]
  group

theorem twice (hi : Function.Involutive e)
    (hk : ∀ (u : Raw) (a : Word), (κ u).val.hom a = reflectingPSL (u.val.hom (e a))) :
    Function.Involutive κ := by
  intro u
  apply Subtype.ext
  have h : (κ (κ u)).val.hom = u.val.hom := by
    apply MonoidHom.ext
    intro a
    rw [hk, hk, hi, reflectingPSL_involutive]
  exact congrArg (fun g => FN.Representation.mk (R := R) g) h

end Mirror
end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
