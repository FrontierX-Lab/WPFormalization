import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPeripheralWord

/-! The conjugated projective image and the oriented peripheral words agree. -/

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
variable (A : SL₂) (B : linearGroup (BorderedWP.markedImage ρ) ≃*
  linearGroup (BorderedWP.markedImage σ))
    (hb : ∀ (b : linearGroup (BorderedWP.markedImage ρ)) (z : ℍ),
      A • (b • z) = B b • (A • z))

include hb in
theorem deck_ranges (a : PSL2) :
    a ∈ σ.val.hom.range ↔ (q₀ A)⁻¹ * a * q₀ A ∈ ρ.val.hom.range := by
  have he (c : Δ₀) : q₀ (B c).val = q₀ A * q₀ c.val * (q₀ A)⁻¹ :=
    deck_conjugate Δ₀ Δ₁ A B hb c
  rw [projected_deck ρ, projected_deck σ]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨b, rfl⟩ := B.surjective c
    refine ⟨b, ?_⟩
    rw [he]
    group
  · rintro ⟨c, hc⟩
    refine ⟨B c, ?_⟩
    rw [he, hc]
    group

theorem oriented_of_unsigned {a b : PSL2} (ha : PositiveParabolicPSL a)
    (hb' : PositiveParabolicPSL b) (c : PSL2)
    (h : b = c * a * c⁻¹ ∨ b = c * a⁻¹ * c⁻¹) : b = c * a * c⁻¹ := by
  rcases h with he | he
  · exact he
  · have hc : IsConj a⁻¹ b := isConj_iff.mpr ⟨c, he.symm⟩
    exact (negative_inverse ha ((positiveParabolicPSL_iff_of_conj hc).mpr hb')).elim

include hb in
theorem oriented_image (F : BorderedWP.ClassicalFNCoordinates D 0)
    (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2)) (i : Fin n)
    (c : Δ₁) (he : (word σ i).val = c * B (word ρ i).val * c⁻¹ ∨
      (word σ i).val = c * (B (word ρ i).val)⁻¹ * c⁻¹) :
    σ.val.hom (P.generator i) =
      q₀ c.val * (q₀ A * ρ.val.hom (P.generator i) * (q₀ A)⁻¹) * (q₀ c.val)⁻¹ := by
  have hp : IsConj (ρ.val.hom (P.generator i)) (q₀ A * ρ.val.hom (P.generator i) * (q₀ A)⁻¹) :=
    isConj_iff.mpr ⟨q₀ A, rfl⟩
  apply oriented_of_unsigned ((positiveParabolicPSL_iff_of_conj hp).mp
    (positive_orientation ρ F hP i)) (positive_orientation σ F hP i)
  have hc : q₀ (B (word ρ i).val).val = q₀ A * ρ.val.hom (P.generator i) * (q₀ A)⁻¹ := by
    rw [← word_deck]
    exact deck_conjugate Δ₀ Δ₁ A B hb _
  rw [← word_deck σ, ← hc]
  rcases he with he | he
  · left
    rw [he]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
  · right
    rw [he]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
