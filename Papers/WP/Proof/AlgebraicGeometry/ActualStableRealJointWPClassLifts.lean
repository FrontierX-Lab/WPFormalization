import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeckProjection

/-! Marked classes of quotient automorphisms are determined by their projective lifts. -/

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


def Induces (b : M.geometricAut) (α : SL₂) : Prop :=
  ∀ d, ρ.val.hom (b.val d) = q₀ α * ρ.val.hom d * (q₀ α)⁻¹

theorem class_iff (b c : M.geometricAut) :
    mc b = mc c ↔ ∃ d : Deck R.val, ∀ a, c.val a = d * b.val a * d⁻¹ := by
  let := M.inner_normal
  have ht : mc b = mc c ↔ c * b⁻¹ ∈ M.inner := by
    rw [eq_comm, ← mul_inv_eq_one, ← map_inv, ← map_mul]
    exact QuotientGroup.eq_one_iff _
  rw [ht, M.inner_mem]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, fun a => ?_⟩
    have he := DFunLike.congr_fun hd (b.val a)
    change c.val (b.val.symm (b.val a)) = d * b.val a * d⁻¹ at he
    rwa [b.val.symm_apply_apply] at he
  · rintro ⟨d, hd⟩
    refine ⟨d, ?_⟩
    apply MulEquiv.ext
    intro a
    change c.val (b.val.symm a) = d * a * d⁻¹
    rw [hd, b.val.apply_symm_apply]

theorem Induces.iff_projection (hb : Induces ρ b α) (hc : Induces ρ c β) :
    mc b = mc c ↔ ∀ z : ℍ, π₀ (α • z) = π₀ (β • z) := by
  rw [class_iff, same_projection]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, same_conjugator ρ (fun a => ?_)⟩
    rw [← hc a, hd, map_mul, map_mul, map_inv, hb a]
    group
  · rintro ⟨d, hd⟩
    refine ⟨d, fun a => ρ.property.faithful ?_⟩
    rw [hc a, hd, map_mul, map_mul, map_inv, hb a]
    group

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
