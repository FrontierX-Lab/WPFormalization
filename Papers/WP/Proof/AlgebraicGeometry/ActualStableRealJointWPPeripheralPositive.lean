import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPeripheralTail
import Papers.WP.Proof.Local.GenuineCutModuli.ParabolicFrameOrientation
import Papers.WP.Proof.Local.WeilPetersson.ActualOriginalLabelledCuspSource
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSliceCoordinates

/-! The positive orientation of a cusp loop rules out inverse conjugacy. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open Function.Periodic
open scoped UpperHalfPlane Manifold

namespace Filling
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift


open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Spectral.ActualCuspCountProof

open WP.V5.Local.WPSource
open WP.V5.GenuineChildCut

variable {g n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "G₀" => BorderedWP.markedImage ρ
local notation "Δ₀" => linearGroup G₀

theorem negative_inverse {a : PSL2} (ha : PositiveParabolicPSL a) :
    ¬ PositiveParabolicPSL a⁻¹ := by
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective a
  intro hi
  rw [← QuotientGroup.mk_inv] at hi
  obtain ⟨V, hv⟩ := positiveParabolicPSL_unit_frame m ha
  obtain ⟨U, hu⟩ := positiveParabolicPSL_unit_frame m⁻¹ hi
  have hn := signed_parabolic_frame_inverse V m 1 hv
  have hh := signed_parabolic_frames_conjugate_same_sign U V _ _ 1 _ _ one_ne_zero
    hu hn (by simp)
  norm_num at hh

theorem positive_reference (P : PeripheralSystem R.val n) :
    ∃ ρ : FN.MarkedRepresentation P, ∀ b, ρ.val.hom b = (b : PSL2) := by
  let a : Representation R := ⟨(Deck R.val).subtype⟩
  have he : a.hom.range = Deck R.val := by
    ext d
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hd
      exact ⟨⟨d, hd⟩, rfl⟩
  have hd : DiscreteTopology a.hom.range := he.symm ▸ R.val.property.1
  have ht : TorsionFree a.hom.range := he.symm ▸ R.val.property.2
  have hh : representationImage R a hd ht = R.val := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact congrArg SetLike.coe he
  exact ⟨⟨a, Subtype.val_injective, hd, ht, hh.symm ▸ R.property, fun _ => Iff.rfl,
    Homeomorph.refl ℍ, isotopicToIdentity_refl, fun _ _ => rfl⟩, fun _ => rfl⟩

theorem positive_orientation (F : BorderedWP.ClassicalFNCoordinates D 0)
    (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2)) (i : Fin n) :
    PositiveParabolicPSL (ρ.val.hom (P.generator i)) := by
  obtain ⟨r, hr⟩ := positive_reference P
  exact actual_positive_peripheral_orientation_on_marked_FN
    (cofiniteCoordinatesOfActualZeroSlice F) r i (by rw [hr]; exact hP i) (completeMarking ρ)

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
