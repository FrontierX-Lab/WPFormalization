import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMarkingConjugator

/-! Descend the physical Möbius action and fill the centres by their original labels. -/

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

namespace Identifies

variable (h : Identifies ρ σ α)

include h in
theorem equivalent (b : Δ₀) (z : ℍ) :
    π₁ (α • (b • z)) = π₁ (α • z) := by
  have hb : q₀ b.val ∈ ρ.val.hom.range := (projected_deck ρ).mpr ⟨b, rfl⟩
  obtain ⟨a, ha⟩ := (projected_deck σ).mp (h.into ρ σ hb)
  have he : (a : SL₂) • (α • z) = α • (b • z) := by
    change q₀ a.val • (q₀ α • z) = q₀ α • (q₀ b.val • z)
    rw [ha, mul_smul, inv_smul_smul, mul_smul]
  rw [← he]
  exact WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Δ₁ a _

def descend : Anchor G₀ → Anchor G₁ :=
  WP.Geometry.HyperbolicModel.OrbitSurface.descend Δ₀ (fun z => π₁ (α • z))
    (h.equivalent ρ σ)

def extend : CompleteSurface G₀ → CompleteSurface G₁ :=
  Sum.map (h.descend ρ σ) ((ends ρ).symm.trans (ends σ))

theorem project (z : ℍ) :
    h.extend ρ σ (oldPoint Δ₀ (π₀ z)) = oldPoint Δ₁ (π₁ (α • z)) := rfl

theorem marked (i : Fin n) :
    h.extend ρ σ (markedCentre ρ i) = markedCentre σ i := by
  change newPoint Δ₁ (ends σ ((ends ρ).symm (ends ρ i))) = _
  rw [(ends ρ).symm_apply_apply]
  rfl

include h in
theorem word_action (i : Fin n) :
    ∃ b : Δ₀, ∀ z : ℍ, (α * b.val) • ((word ρ i).val • z) =
      (word σ i).val • ((α * b.val) • z) := by
  obtain ⟨d, hd, he⟩ := h.2 i
  obtain ⟨b, rfl⟩ := (projected_deck ρ).mp hd
  refine ⟨b, fun z => ?_⟩
  change q₀ (α * b.val) • (q₀ (word ρ i).val.val • z) =
    q₀ (word σ i).val.val • (q₀ (α * b.val) • z)
  rw [word_deck ρ, word_deck σ, he, map_mul, ← mul_smul, ← mul_smul]
  congr 1
  group

end Identifies

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
