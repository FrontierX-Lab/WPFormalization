import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusTurn
import Papers.WP.Proof.Local.IntrinsicLift.Rigidity

/-! The two chart germs suffice to identify the actual marked deck words. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open scoped MatrixGroups UpperHalfPlane ComplexConjugate Real
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open Function.Periodic
local notation "I₀" => Complex.I
local notation "SL₂" => SL(2, ℝ)

open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness WP.Geometry.HyperbolicCollar
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
    {v : E → BorderedWP.MarkedRepresentation P L}

open WP.V5.Spectral.PantsConjugacyProof Observation
open WP.Geometry.HyperbolicModel.Axial.Classification
namespace Filling.Developing
local notation "up" => ((0, 1, 0, 1) : Slot)
local notation "T₀" => WP.Geometry.HyperbolicModel.Axial.diagonal

theorem turn_word (u v : Raw) (H K : ℍ ≃ₜ ℍ)
    (hH : ∀ (a : Word) z, H ((a : PSL2) • z) = u.val.hom a • H z)
    (hK : ∀ (a : Word) z, K ((a : PSL2) • z) = v.val.hom a • K z)
    (k : PSL2) (a b : Word) {z : ℍ}
    (hz : ∀ᶠ x in 𝓝 z, K x = k • H x)
    (hw : ∀ᶠ x in 𝓝 z, K ((a : PSL2) • x) = k • H ((b : PSL2) • x)) :
    v.val.hom a = k * u.val.hom b * k⁻¹ := by
  obtain ⟨U, hs, hu, hx⟩ := mem_nhds_iff.mp (hz.and hw)
  apply inv_mul_eq_one.mp
  refine WP.V5.IntrinsicLift.psl_eq_one_of_fix_open _ (K '' U)
    (K.isOpenMap U hu) ⟨K z, z, hx, rfl⟩ ?_
  rintro _ ⟨x, h, rfl⟩
  obtain ⟨h₁, h₂⟩ := hs h
  rw [mul_smul, inv_smul_eq_iff, ← hK, h₂, hH, mul_smul, mul_smul, h₁, inv_smul_smul]

theorem full_turn_germs (j : Fin d₀) (u v : Raw) (H K : ℍ ≃ₜ ℍ)
    (hH : ∀ (a : Word) z, H ((a : PSL2) • z) = u.val.hom a • H z)
    (hK : ∀ (a : Word) z, K ((a : PSL2) • z) = v.val.hom a • K z)
    (k : PSL2)
    (hl : ∀ w ∈ componentStabilizer (D.axis j) (D.sides j).left, ∃ z : ℍ,
      (∀ᶠ x in 𝓝 z, K x = k • H x) ∧
      ∀ᶠ x in 𝓝 z, K ((w : PSL2) • x) = k • H ((w : PSL2) • x))
    (hr : ∀ w ∈ componentStabilizer (D.axis j) (D.sides j).right, ∃ z : ℍ,
      (∀ᶠ x in 𝓝 z, K x = k • H x) ∧
      ∀ᶠ x in 𝓝 z, K ((w : PSL2) • x) =
        k • H ((((D.axis j).deck⁻¹ * w * (D.axis j).deck : Word) : PSL2) • x)) :
    let q := toMarkedClass u
    let q' := toMarkedClass v
    let l := cuff D j
    let t y := raw (intrinsicFN F) y j
    l q' = l q ∧ t q' = t q - l q ∧ t q' / l q' = t q / l q - 1 := by
  apply full_turn F j u v k
  · intro w hw
    obtain ⟨z, hs, ht⟩ := hl w hw
    exact turn_word u v H K hH hK k w w hs ht
  intro w hw
  obtain ⟨z, hs, ht⟩ := hr w hw
  exact turn_word u v H K hH hK k w _ hs ht

end Filling.Developing
end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
