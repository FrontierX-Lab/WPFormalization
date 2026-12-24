import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledLifts
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSlice
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFilledReferenceSphere
import Papers.WP.Proof.Local.WeilPetersson.ActualMarkedCuspGeometry

/-! The filling of every genuine zero-boundary Fricke representative is compact. -/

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

variable {n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "G₀" => BorderedWP.markedImage ρ
local notation "Δ₀" => linearGroup G₀

def completeMarking : FN.MarkedRepresentation P :=
  ⟨ρ.val, (actual_zero_mixedAdmissible_iff P ρ.val).mp ρ.property⟩

theorem complete_compact : CompactSpace (CompleteSurface G₀) := by
  apply BorderedSource.actual_cofinite_filling_compact Δ₀
  exact (actual_lift_total_area G₀ (classicalLift (Deck G₀) (G₀).property.2)).trans_ne
    (completeMarking ρ).property.cofinite.2

def ends : Fin n ≃ ParabolicCuspClass Δ₀ := by
  let l := classicalLift (Deck G₀) (G₀).property.2
  let : DiscreteTopology l.group := discreteLinear G₀
  let : IsCancelSMul l.group ℍ := freeLinear G₀
  exact peripheralCuspClassEquiv G₀ l (WPSource.markedImagePeripheral (completeMarking ρ))

def markedCentre (i : Fin n) : CompleteSurface G₀ :=
  newPoint Δ₀ (ends ρ i)

theorem centre_injective : Function.Injective (markedCentre ρ) := by
  intro i j hij
  exact (ends ρ).injective (Sum.inr.inj hij)

theorem ordinary_iff {p : CompleteSurface G₀} :
    Ordinary G₀ p ↔ ∀ i, p ≠ markedCentre ρ i := by
  constructor
  · rintro ⟨q, rfl⟩ i he
    exact Sum.inl_ne_inr he
  · intro h
    cases p with
    | inl q => exact ⟨q, rfl⟩
    | inr c =>
      obtain ⟨i, rfl⟩ := (ends ρ).surjective c
      exact (h i rfl).elim

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
