import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorReversedCusp

/-! Reflect the geometric marking using the actual reversal of the peripheral generators. -/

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

theorem reversal_admissible (L : ℍ ≃ₜ ℍ) (e : MulAut (Deck R.val))
    (hL : ∀ (a : Word) z, L ((a : PSL2) • z) = (e a : PSL2) • L z)
    (ho : IsotopicToIdentity (L.trans vertical)) (hg : ∀ i, IsConj (P.generator i)⁻¹ (e
      (P.generator i)))
    (u : Raw) : BorderedWP.MixedAdmissible P 0 (reflected e u.val) := by
  let ρ := reflected e u.val
  obtain ⟨F, hi, hf⟩ := reflection_marking P L e hL ho u
  let T := representationImage R ρ (discrete ρ F hf) (torsionFree ρ F hf)
  let S : CofiniteSurfaceGroup :=
    ⟨FN.markedImage (completeMarking u), (completeMarking u).property.cofinite⟩
  let d : Deck R.val ≃* Deck T := MulEquiv.ofBijective ρ.hom.rangeRestrict
    ⟨fun _ _ ha => faithful ρ F hf (congrArg Subtype.val ha), ρ.hom.rangeRestrict_surjective⟩
  let f : Deck R.val ≃* Deck S.val := markedImageDeckEquiv (completeMarking u)
  let N := (f.symm.trans e.symm).trans d
  have hn (a : Deck S.val) (z : ℍ) :
      vertical ((a : PSL2) • z) = (N a : PSL2) • vertical z := by
    obtain ⟨b, rfl⟩ := f.surjective a
    change vertical (u.val.hom b • z) =
      reflectingPSL (u.val.hom (e (e.symm (f.symm (f b))))) • vertical z
    rw [f.symm_apply_apply, e.apply_symm_apply, vertical_action]
  obtain ⟨ht, hp⟩ := native_peripheral S T vertical N hn (vertical_contracts _)
  refine (actual_zero_mixedAdmissible_iff P ρ).mpr
    ⟨faithful ρ F hf, discrete ρ F hf, torsionFree ρ F hf, ht, ?_, F, hi, hf⟩
  intro a
  have h : N (f (e a)) = d a := by
    change d (e.symm (f.symm (f (e a)))) = d a
    rw [f.symm_apply_apply, e.symm_apply_apply]
  change IsParabolicPSL (d a : PSL2) ↔ _
  rw [← h, hp]
  exact ((completeMarking u).property.typePreserving (e a)).trans (reversed_parabolic P e hg a)

end Mirror
end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
