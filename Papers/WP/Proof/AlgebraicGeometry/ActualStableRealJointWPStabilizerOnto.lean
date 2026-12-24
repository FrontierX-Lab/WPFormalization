import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStabilizerAutomorphism

/-! Pointed analytic automorphisms of a compactified marked group all come from the stabilizer. -/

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


open WP.V5.Local.BorderedSource WP.V5.Spectral.PantsConjugacyProof
open WP.Geometry.HyperbolicModel.Axial
local notation "q₀" => (QuotientGroup.mk' _ : SL₂ →* PSL2)
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₀

variable {M : GeometricMarkingGroup P} (C : BorderedWP.InversePrecompositionAction P 0 M)
  {b c : M.geometricAut} {α β : SL₂}
local notation "mc" => mappingClassOf P M


theorem Represents.onto (F : BorderedWP.ClassicalFNCoordinates D 0)
    (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2)) (f : PointedAut ρ) :
    ∃ s, Represents ρ C s f := by
  let e := f.val
  have he : ∀ i, e (markedCentre ρ i) = markedCentre ρ i := f.property
  have hs (i : Fin n) : e.symm (markedCentre ρ i) = markedCentre ρ i :=
    e.symm_apply_eq.mpr (he i).symm
  obtain ⟨A, B, h, hb⟩ := filled_rigidity Δ₀ Δ₀ e (old_points ρ e he) (old_points ρ e.symm hs)
  have hn : Identifies ρ ρ A := by
    refine ⟨deck_ranges ρ ρ A B hb, fun i => ?_⟩
    obtain ⟨c, hc⟩ := unoriented_peripheral Δ₀ Δ₀ e e.continuous A B h hb
      (word ρ i) (word ρ i) (he i)
    have ho := oriented_image ρ ρ A B hb F hP i c hc
    obtain ⟨b, h'⟩ := (deck_ranges ρ ρ A B hb (q₀ c.val)).mp
      ((projected_deck ρ).mpr ⟨c, rfl⟩)
    refine ⟨ρ.val.hom b, ⟨b, rfl⟩, ?_⟩
    conv_lhs => rw [ho]
    rw [h']
    group
  obtain ⟨b, hb⟩ := hn.induced ρ M
  exact ⟨⟨mc b, (stabilized_iff ρ C b).mpr ⟨A, hb⟩⟩, b, rfl, A, hb, fun z => (h z).symm⟩

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
