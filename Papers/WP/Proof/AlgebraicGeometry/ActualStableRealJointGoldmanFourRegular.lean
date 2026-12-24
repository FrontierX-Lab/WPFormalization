import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRecoverProbe

/-! A single length and angle recover the full C¹ four-holed holonomy family. -/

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

open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

local notation "SL₂" => SL(2, ℝ)
local notation "mD" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))
local notation "up" => ((0, 1, 0, 1) : Slot)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {l t : E → ℝ} {B : E → SL(2, ℝ)}

open Leading.Fixed Leading.Fixed.Full

theorem four_regular {L : Fin 4 → ℝ} {D : fourSurface.Decomposition}
    (F : ClassicalFNCoordinates D L)
    {q : E → BorderedWP.MarkedClass fourSurface.P L}
    (hc : ContinuousAt q p)
    (hl : ContDiffAt ℝ 1 (cuff D (0 : Fin 1) ∘ q) p)
    (ht : ContDiffAt ℝ 1 (fun z => raw (intrinsicFN F) (q z) (0 : Fin 1)) p) :
    Regular ((leftProbe F (0 : Fin 1)).normalizedRep ∘ q) p := by
  let J : Full fourSurface := ⟨D⟩
  let i := (0 : Fin 1)
  let Q := leftProbe F i
  let R := rightProbe F i
  let v := Q.normalizedRep ∘ q
  have hn : Opposite D i Q R := (probes_around F i).1
  have hv : ContinuousAt v p := (normalized_continuous Q).continuousAt.comp hc
  have hp : 0 < (cuff D i ∘ q) p := by
    rw [Function.comp_apply, ← chart_length F]
    exact (F.chart (q p)).property i
  have he (z) : (v z).val.hom (D.axis i).deck = proj (mD ((cuff D i ∘ q) z)) :=
    normalized_waist F i (q z)
  have hw : (D.axis i).deck ∈ wallStabilizer (D.axis i) := (seamWord (D.sides i)).property
  have hs := original_four_cusp_reference_separating_presentation D i
  apply sep_generate hs (smoothWords v p)
  · obtain ⟨T, ha, hb, hd⟩ := four_waist J _ ((D.sides i).edgeLeft hw)
    refine recover_side T ha hb ?_ hv hl hp he hn.2.2.1 ?_ ?_ ?_
    · rwa [map_mul, Subgroup.coe_mul] at hd
    · rw [← hn.2.1]
      exact Q.independent _
    · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
        (Eventually.of_forall fun z => left_unit Q (q z))
    exact upper_square_pos (Q := Q) rfl (q p)
  obtain ⟨T, ha, hb, hd⟩ := four_waist J _ ((D.sides i).edgeRight hw)
  refine recover_side T ha hb ?_ hv hl hp he hn.2.2.2 ?_ (angle_square_smooth F i ht) ?_
  · rwa [map_mul, Subgroup.coe_mul] at hd
  · rw [← hn.2.1, ← hn.1]
    exact R.independent _
  exact upper_square_pos hn.1 (q p)

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
