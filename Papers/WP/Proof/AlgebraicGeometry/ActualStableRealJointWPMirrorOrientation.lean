import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorVertical
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMobiusProjectionGerm

/-! Reflected lifts of geometric markings retain an isotopy of the plane. -/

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

theorem reflect_isotopy (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F) :
    IsotopicToIdentity (vertical.trans (F.trans vertical)) := by
  obtain ⟨H, h₀, h₁, hc, hd⟩ := hF
  refine ⟨fun t => vertical.trans ((H t).trans vertical), ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [h₀]
    exact Homeomorph.ext vertical_twice
  · exact congrArg (fun k : ℍ ≃ₜ ℍ => vertical.trans (k.trans vertical)) h₁
  · exact vertical.continuous.comp
      (hc.comp (continuous_fst.prodMk (vertical.continuous.comp continuous_snd)))
  exact vertical.symm.continuous.comp
    (hd.comp (continuous_fst.prodMk (vertical.symm.continuous.comp continuous_snd)))

def reflected (e : MulAut (Deck R.val)) (u : FN.Representation R) :
    FN.Representation R := ⟨reflectingPSL.comp (u.hom.comp e.toMonoidHom)⟩

theorem reflection_marking (L : ℍ ≃ₜ ℍ) (e : MulAut (Deck R.val))
    (hL : ∀ (a : Word) z, L ((a : PSL2) • z) = (e a : PSL2) • L z)
    (ho : IsotopicToIdentity (L.trans vertical)) (u : Raw) :
    HasGeometricMarking R (reflected e u.val) := by
  obtain ⟨F, hF, he⟩ := u.property.marking
  refine ⟨(L.trans vertical).trans (vertical.trans (F.trans vertical)),
    MarkedReference.plane_isotopicToIdentity_composition ho (reflect_isotopy F hF), ?_⟩
  intro a z
  change vertical (F (vertical (vertical (L ((a : PSL2) • z))))) =
    reflectingPSL (u.val.hom (e a)) • vertical (F (vertical (vertical (L z))))
  rw [vertical_twice, vertical_twice, hL, he, vertical_action]

end Mirror
end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
