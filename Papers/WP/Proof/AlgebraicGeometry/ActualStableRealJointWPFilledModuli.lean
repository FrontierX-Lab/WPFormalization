import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPeripheralRange

/-! A pointed biholomorphism forces equality of the original physical moduli points. -/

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

local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₀
local notation "π₁" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₁

include hb in
theorem peripheral_orbit (F : BorderedWP.ClassicalFNCoordinates D 0)
    (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2))
    (e : CompleteSurface G₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface G₁)
    (he : ∀ i, e (markedCentre ρ i) = markedCentre σ i)
    (h : ∀ z : ℍ, oldPoint Δ₁ (π₁ (A • z)) = e (oldPoint Δ₀ (π₀ z))) :
    LabelledImageEquivalent P (completeMarking ρ) (completeMarking σ) := by
  refine ⟨(q₀ A)⁻¹, ?_, ?_⟩
  · intro a
    rw [inv_inv]
    exact deck_ranges ρ σ A B hb a
  · intro i
    obtain ⟨c, hc⟩ := unoriented_peripheral Δ₀ Δ₁ e e.continuous A B h hb
      (word ρ i) (word σ i) (he i)
    have ho := oriented_image ρ σ A B hb F hP i c hc
    obtain ⟨b, h'⟩ := (deck_ranges ρ σ A B hb (q₀ c.val)).mp
      ((projected_deck σ).mpr ⟨c, rfl⟩)
    refine ⟨b, ?_⟩
    change σ.val.hom (P.generator i) = ((q₀ A)⁻¹)⁻¹ *
      (ρ.val.hom b * ρ.val.hom (P.generator i) * (ρ.val.hom b)⁻¹) * (q₀ A)⁻¹
    rw [ho, h']
    group

theorem moduli_eq (F : BorderedWP.ClassicalFNCoordinates D 0)
    (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2))
    (e : CompleteSurface G₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface G₁)
    (he : ∀ i, e (markedCentre ρ i) = markedCentre σ i) :
    BorderedWP.toModuli ρ = BorderedWP.toModuli σ := by
  have hs (i : Fin n) : e.symm (markedCentre σ i) = markedCentre ρ i :=
    (e.symm_apply_eq.mpr (he i).symm)
  obtain ⟨A, B, h, hb⟩ := filled_rigidity Δ₀ Δ₁ e (old_points ρ e he) (old_points σ e.symm hs)
  have ho := peripheral_orbit ρ σ A B hb F hP e he h
  exact Quot.sound ((actualOrbitDictionary P _ _).mpr ho)

theorem actual_moduli_eq (hr : 2 < 2 * g + n)
    (r s : BorderedWP.MarkedRepresentation (actualWPPeripheral g n hr) 0)
    (e : CompleteSurface (BorderedWP.markedImage r) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      CompleteSurface (BorderedWP.markedImage s))
    (he : ∀ i, e (markedCentre r i) = markedCentre s i) :
    BorderedWP.toModuli r = BorderedWP.toModuli s :=
  moduli_eq r s (actualWPStableFN g n hr 0 (fun _ => le_rfl))
    (actualWPPeripheral_positive g n hr) e he

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
