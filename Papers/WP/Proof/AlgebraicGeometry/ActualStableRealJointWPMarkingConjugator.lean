import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryAnalytic

/-! Original physical moduli equivalence supplies one conjugator for the group and all labels. -/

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

variable (σ : BorderedWP.MarkedRepresentation P 0)
local notation "G₁" => BorderedWP.markedImage σ
local notation "Δ₁" => linearGroup G₁
local notation "q₀" => (QuotientGroup.mk' _ : SL₂ →* PSL2)
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₀
local notation "π₁" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₁
variable {α : SL₂}

def Identifies (α : SL₂) : Prop :=
  (∀ x : PSL2, x ∈ σ.val.hom.range ↔ (q₀ α)⁻¹ * x * q₀ α ∈ ρ.val.hom.range) ∧
    ∀ i, ∃ d ∈ ρ.val.hom.range, σ.val.hom (P.generator i) =
      q₀ α * (d * ρ.val.hom (P.generator i) * d⁻¹) * (q₀ α)⁻¹

theorem identifies_of_moduli_eq (h : BorderedWP.toModuli ρ = BorderedWP.toModuli σ) :
    ∃ α, Identifies ρ σ α := by
  have ht : FN.toUnmarkedClass (completeMarking ρ) = FN.toUnmarkedClass (completeMarking σ) :=
    congrArg (actualZeroSliceIdentification P).moduli h
  obtain ⟨u, hu, hv⟩ := (toUnmarkedClass_eq_iff_labelledImageEquivalent P _ _).mp ht
  obtain ⟨α, ha⟩ := QuotientGroup.mk_surjective u⁻¹
  change q₀ α = u⁻¹ at ha
  refine ⟨α, fun x => ?_, fun i => ?_⟩
  · rw [ha, inv_inv]
    exact hu x
  · obtain ⟨d, hd⟩ := hv i
    refine ⟨ρ.val.hom d, ⟨d, rfl⟩, ?_⟩
    rw [ha, inv_inv]
    exact hd

theorem Identifies.into (h : Identifies ρ σ α) {x : PSL2} (hx : x ∈ ρ.val.hom.range) :
    q₀ α * x * (q₀ α)⁻¹ ∈ σ.val.hom.range := by
  rw [h.1]
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hx

theorem Identifies.inverse (h : Identifies ρ σ α) : Identifies σ ρ α⁻¹ := by
  constructor
  · intro x
    rw [map_inv, inv_inv, h.1]
    group
  intro i
  obtain ⟨d, hd, he⟩ := h.2 i
  refine ⟨_, σ.val.hom.range.inv_mem (h.into ρ σ hd), ?_⟩
  rw [he, map_inv]
  group

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
