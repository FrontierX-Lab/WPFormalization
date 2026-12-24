import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPeripheralPositive

/-! Read the actual ordered holonomies in the primitive cusp classes of the marked filling. -/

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

local notation "L₀" => classicalLift (Deck G₀) (And.right (Subtype.property G₀))
local notation "q₀" => (QuotientGroup.mk' _ : SL₂ →* PSL2)

def word (i : Fin n) : primitiveParabolics Δ₀ := by
  let : IsCancelSMul (L₀).group ℍ := freeLinear G₀
  exact peripheralPrimitive G₀ L₀ (markedImagePeripheral (completeMarking ρ)) i

theorem word_deck (i : Fin n) :
    q₀ ((word ρ i).val : SL₂) = ρ.val.hom (P.generator i) := by
  have he := (L₀).projects (word ρ i).val
  exact he.trans (congrArg (fun b : Deck G₀ => (b : PSL2))
    (peripheralLift_project G₀ L₀ (markedImagePeripheral (completeMarking ρ)) i))

theorem word_centre (i : Fin n) :
    newPoint Δ₀ (Quotient.mk (parabolicCuspSetoid Δ₀) (word ρ i)) = markedCentre ρ i := rfl

theorem projected_deck {a : PSL2} :
    a ∈ ρ.val.hom.range ↔ ∃ b : Δ₀, q₀ b.val = a := by
  constructor
  · intro ha
    let b : Deck G₀ := ⟨a, ha⟩
    refine ⟨(L₀).equivalence.symm b, ?_⟩
    exact ((L₀).projects _).trans (congrArg (fun x : Deck G₀ => (x : PSL2))
      ((L₀).equivalence.apply_symm_apply b))
  · rintro ⟨b, rfl⟩
    have he : q₀ b.val = ((L₀).equivalence b : PSL2) := (L₀).projects b
    rw [he]
    exact ((L₀).equivalence b).property

theorem old_points {σ : BorderedWP.MarkedRepresentation P 0}
    (e : CompleteSurface G₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (BorderedWP.markedImage σ))
    (he : ∀ i, e (markedCentre ρ i) = markedCentre σ i)
    (p : Anchor G₀) : Ordinary (BorderedWP.markedImage σ) (e (oldPoint Δ₀ p)) := by
  apply (ordinary_iff σ).mpr
  intro i h
  rw [← he] at h
  exact (ordinary_iff ρ).mp (show Ordinary G₀ (oldPoint Δ₀ p) from ⟨p, rfl⟩) i (e.injective h)

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
