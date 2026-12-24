import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusNormalize

/-! The negative full twist in the actual physical FN coordinates. -/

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

theorem full_turn (j : Fin d₀) (u v : Raw) (k : PSL2)
    (hl : ∀ w ∈ componentStabilizer (D.axis j) (D.sides j).left,
      v.val.hom w = k * u.val.hom w * k⁻¹)
    (hr : ∀ w ∈ componentStabilizer (D.axis j) (D.sides j).right,
      v.val.hom w = k * u.val.hom (((D.axis j).deck)⁻¹ * w * (D.axis j).deck) * k⁻¹) :
    let q := toMarkedClass u
    let q' := toMarkedClass v
    let l : X₀ → ℝ := cuff D j
    let t y := raw (intrinsicFN F) y j
    l q' = l q ∧ t q' = t q - l q ∧ t q' / l q' = t q / l q - 1 := by
  let Q := leftProbe F j
  let R := rightProbe F j
  let q := toMarkedClass u
  let q' := toMarkedClass v
  let l : X₀ → ℝ := cuff D j
  let t (y : X₀) := raw (intrinsicFN F) y j
  have hp : 0 < l q := ((F.chart q).property j).trans_eq (chart_length F q j)
  have hc (z : X₀) : l z =
      physicalLength ((Q.normalizedRep z).val.hom (D.axis j).deck) := by
    have he := F.actualLength (Q.normalizedRep z) j
    rw [show toMarkedClass (Q.normalizedRep z) = z from (Q.normalized z).choose_spec.1,
      chart_length] at he
    exact he
  obtain ⟨ha, hb⟩ := full_normalized F j u v k hl hr
  have h₁ : l q' = l q := (hc q').trans ((congrArg physicalLength ha).trans (hc q).symm)
  have hm : ((Q.normalizedRep q).val.hom (D.axis j).deck)⁻¹ = proj (T₀ (-(l q))) := by
    rw [normalized_waist F, ← map_inv, diagonal_inv]
  have hu : upperSquare Q R q' = Real.exp (2 * -(l q)) * upperSquare Q R q := by
    change Holonomy.test up ((Q.normalizedRep q').val.hom R.b) =
      Real.exp (2 * -(l q)) * Holonomy.test up ((Q.normalizedRep q).val.hom R.b)
    rw [hb, map_mul, map_mul, map_inv, ← diagonal_upper, ← hm, inv_inv]
  have h₂ : t q' = t q - l q := by
    change Real.log (upperSquare Q R q') / 2 = Real.log (upperSquare Q R q) / 2 - l q
    rw [hu, Real.log_mul (Real.exp_ne_zero _)
      (upper_square_pos (probes_around F j).1.1 q).ne', Real.log_exp]
    ring
  refine ⟨h₁, h₂, ?_⟩
  change t q' / l q' = t q / l q - 1
  rw [h₂, h₁, sub_div, div_self hp.ne']

end Filling.Developing
end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
