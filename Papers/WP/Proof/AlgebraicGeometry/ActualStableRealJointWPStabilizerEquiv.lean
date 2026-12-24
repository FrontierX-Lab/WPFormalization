import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStabilizerOnto

/-! The actual inverse-precomposition stabilizer is precisely the pointed analytic automorphisms. -/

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


def stabilizerEquiv (F : BorderedWP.ClassicalFNCoordinates D 0)
    (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2)) :
    BorderedWP.actualStabilizer P 0 C (BorderedWP.toMarkedClass ρ) ≃ PointedAut ρ := by
  let f := fun s => (Represents.total ρ C s).choose
  have hf (s) : Represents ρ C s (f s) := (Represents.total ρ C s).choose_spec
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro s t h
    exact ((hf s).eq_iff ρ C (hf t)).mpr h
  · intro e
    obtain ⟨s, hs⟩ := Represents.onto ρ C F hP e
    exact ⟨s, ((hf s).eq_iff ρ C hs).mp rfl⟩

theorem stabilizerEquiv_represents (F : BorderedWP.ClassicalFNCoordinates D 0)
    (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2))
    (s : BorderedWP.actualStabilizer P 0 C (BorderedWP.toMarkedClass ρ)) :
    Represents ρ C s (stabilizerEquiv ρ C F hP s) :=
  (Represents.total ρ C s).choose_spec

def actualStabilizerEquiv (hr : 2 < 2 * g + n)
    (r : BorderedWP.MarkedRepresentation (actualWPPeripheral g n hr) 0)
    {N : GeometricMarkingGroup (actualWPPeripheral g n hr)}
    (K : BorderedWP.InversePrecompositionAction (actualWPPeripheral g n hr) 0 N) :
    BorderedWP.actualStabilizer (actualWPPeripheral g n hr) 0 K (BorderedWP.toMarkedClass r) ≃
      PointedAut r :=
  stabilizerEquiv r K (actualWPStableFN g n hr 0 (fun _ => le_rfl))
    (actualWPPeripheral_positive g n hr)

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
