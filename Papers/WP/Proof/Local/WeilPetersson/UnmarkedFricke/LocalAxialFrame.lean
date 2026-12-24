import Papers.WP.Proof.Local.WeilPetersson.RawFricke.PeripheralBorel
import Papers.WP.Proof.Geometry.MarkedParabolicPants.ContinuousMarkedAxialPoint

/-! Actual oriented PSL holonomies have continuous local diagonalizing frames. -/

noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ParabolicPairProof

local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal

/-- A moving original PSL holonomy admits an actual continuous local frame
whose positive diagonal action agrees with that same oriented deck element. -/
theorem actual_axial_frame_continuous_locally {X : Type*} [TopologicalSpace X]
    {A : X → PSL2} {s₀ : X} (hA : ContinuousAt A s₀) (hAx : IsAxial (A s₀)) :
    ∃ C : X → SL(2, ℝ), ContinuousAt C s₀ ∧ ∀ᶠ s in 𝓝 s₀,
      ∃ L : ℝ, 0 < L ∧ A s = (C s : PSL2) * (axialDiagonal L : PSL2) * (C s : PSL2)⁻¹ := by
  obtain ⟨lift,hLift,hAt,hEventually⟩ := exists_continuousAt_axial_SL_lift (A s₀) hAx
  let B (s : X) := lift (A s)
  have hB : ContinuousAt B s₀ := hLift.comp' hA
  have hAt' : (B s₀ : PSL2) = A s₀ := hAt
  have hTr : 2 < |Matrix.trace (B s₀).val| := (isAxial_mk_iff _).mp (by rw [hAt']; exact hAx)
  have hBClass : ∀ᶠ s in 𝓝 s₀, (B s : PSL2) = A s := hA.tendsto.eventually hEventually
  let positive := 0 < Matrix.trace (B s₀).val
  let D (s : X) : SL(2, ℝ) := if positive then B s else -B s
  have hD : ContinuousAt D s₀ := by
    by_cases hp : positive
    · simpa only [D,if_pos hp] using hB
    · have hNeg : ContinuousAt (fun s => -B s) s₀ := by
        apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
        exact (continuous_subtype_val.continuousAt.comp' hB).neg
      simpa only [D,if_neg hp] using hNeg
  have hDTrace : 2 < Matrix.trace (D s₀).val := by
    by_cases hp : positive
    · simpa only [D,if_pos hp,abs_of_pos hp] using hTr
    · simpa only [D,if_neg hp,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,
        abs_of_nonpos (le_of_not_gt hp)] using hTr
  have hDClass : ∀ᶠ s in 𝓝 s₀, (D s : PSL2) = A s := by
    filter_upwards [hBClass] with s hs
    by_cases hp : positive
    · simpa only [D,if_pos hp] using hs
    · simpa only [D,if_neg hp] using (projective_class_neg_eq (B s)).trans hs
  obtain ⟨C,hC,hFrame⟩ := positive_axial_frame_continuous_locally hD hDTrace
  refine ⟨C,hC,?_⟩
  filter_upwards [hDClass,hFrame] with s hClass hFs
  refine ⟨traceLength (D s),hFs.1,?_⟩
  let q : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' _
  rw [← hClass]
  change q (D s) = q (C s) * q (axialDiagonal (traceLength (D s))) * (q (C s))⁻¹
  exact (congrArg q hFs.2).trans (by rw [map_mul,map_mul,map_inv])

end WP.V5.Local.BorderedSource
