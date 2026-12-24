import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRecoverEntries

/-! A smooth trinion frame from continuously varying holonomies at fixed external lengths. -/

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

omit [NormedSpace ℝ E] in
theorem positive_lift_continuous {v : E → Raw} (hv : ContinuousAt v p)
    {b : Word} (hb : Peripheral P b) :
    ∃ (B : E → SL₂), ContinuousAt B p ∧
      (∀ z, proj (B z) = (v z).val.hom b) ∧ 2 ≤ tr(B p) := by
  obtain ⟨i, hi⟩ := hb
  choose B hB hT using fun z => exists_positive_peripheral_lift (v z) i b hi
  let c := 2 * Real.cosh (L i / 2)
  have hc : 2 ≤ c := le_mul_of_one_le_right zero_le_two (Real.one_le_cosh _)
  refine ⟨B, ?_, hB, (hT p).symm ▸ hc⟩
  have he := (continuous_representation_evaluation G b).continuousAt.comp
    (continuous_subtype_val.continuousAt.comp hv)
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  refine continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun k => ?_
  apply (((test_continuous (j, k, 0, 0)).continuousAt.comp he).add
    ((test_continuous (j, k, 1, 1)).continuousAt.comp he) |>.div_const c).congr
  refine Eventually.of_forall fun z => ?_
  change (Holonomy.test (j, k, 0, 0) ((v z).val.hom b) +
    Holonomy.test (j, k, 1, 1) ((v z).val.hom b)) / c = B z j k
  rw [← show proj (B z) = (v z).val.hom b from hB z, test_proj, test_proj]
  change (B z j k * B z 0 0 + B z j k * B z 1 1) / c = _
  rw [← mul_add, ← Matrix.trace_fin_two, hT]
  exact mul_div_cancel_right₀ _ (lt_of_lt_of_le zero_lt_two hc).ne'

theorem fixed_cuff_trace {v : E → Raw} {b : Word} (hb : Peripheral P b)
    (hc : ContinuousAt B p) (he : ∀ z, proj (B z) = (v z).val.hom b) :
    ContDiffAt ℝ 1 (fun z => tr(B z)) p := by
  obtain ⟨i, hi⟩ := hb
  apply abs_fixed_smooth
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.matrix_trace.continuousAt.comp hc)
    (mul_pos zero_lt_two (Real.cosh_pos (L i / 2)))
  exact Eventually.of_forall fun z => peripheral_abs_trace (v z) i b hi _ (he z)

open WP.Geometry.HyperbolicCollar

theorem normalize_scale (hl : ContDiffAt ℝ 1 l p) (hne : l p ≠ 0)
    (hc : ContinuousAt B p) (hd : B p 0 1 ≠ 0)
    (ht : ContDiffAt ℝ 1 (fun z => tr(B z)) p)
    (hu : ContDiffAt ℝ 1 (fun z => tr(mD (l z) * B z)) p) :
    ∃ s : E → ℝ, Entries (fun z => (mD (s z))⁻¹ * B z * mD (s z)) p := by
  let s z := Real.log |B z 0 1|
  let A z := (mD (s z))⁻¹ * B z * mD (s z)
  have hB : ContinuousAt (fun z => B z 0 1) p := (continuous_apply 1).continuousAt.comp
    ((continuous_apply 0).continuousAt.comp (continuous_subtype_val.continuousAt.comp hc))
  have hs : ContinuousAt s p := hB.abs.log (abs_ne_zero.mpr hd)
  have ha : ContinuousAt (fun z => A z 0 1) p := by
    simp only [A, axial_diagonal_frame_upper_entry]
    exact (Real.continuous_exp.continuousAt.comp hs.neg).mul hB
  have hz : ∀ᶠ z in 𝓝 p, |A z 0 1| = 1 := by
    filter_upwards [hB.eventually_ne hd] with z hn
    rw [show A z 0 1 = _ from axial_diagonal_frame_upper_entry (s z) (B z), abs_mul,
      abs_of_pos (Real.exp_pos _), Real.exp_neg, Real.exp_log (abs_pos.mpr hn),
      inv_mul_cancel₀ (abs_ne_zero.mpr hn)]
  refine ⟨s, recover_entries hl hne ?_ ?_ (abs_fixed_smooth ha zero_lt_one hz)
    (abs_pos.mp (hz.self_of_nhds.symm ▸ zero_lt_one))⟩
  · apply ht.congr_of_eventuallyEq
    refine Eventually.of_forall fun z => ?_
    simpa only [inv_inv] using trace_conjugate (B z) (mD (s z))⁻¹
  apply hu.congr_of_eventuallyEq
  refine Eventually.of_forall fun z => ?_
  have he : mD (l z) * (mD (s z))⁻¹ = (mD (s z))⁻¹ * mD (l z) := by
    rw [diagonal_inv, ← diagonal_add, ← diagonal_add, add_comm]
  dsimp only
  rw [← mul_assoc, ← mul_assoc, he, mul_assoc]
  simpa only [inv_inv, mul_assoc] using trace_conjugate (mD (l z) * B z) (mD (s z))⁻¹

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
