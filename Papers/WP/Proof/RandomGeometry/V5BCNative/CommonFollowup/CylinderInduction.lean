import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.StepSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.MarkovCylinders
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.PrefixMeasurability

/-! The one-step Fubini/coproduct recursion on the same measures is isolated
as a formal target. This module proves its consequences; Results supplies the
actual recursion proof. It is never an external Source field. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set
open scoped ENNReal

/-- Formal target for the coproduct/Fubini step. Its proved inhabitant is
`Results.actualCylinderRecursion`, built from actual disintegration and
aggregation. No source assumption supplies this target. -/
def ActualCylinderRecursion : Prop :=
  ∀ (θ : SpineType) (h : ℕ),
    (WP.V5.BC.infinitePrefixMeasure θ.val (h + 1)).map (legacyPrefixToData (h + 1)) =
      (spineStepMeasure θ.val).bind (fun s =>
        ((WP.V5.BC.infinitePrefixMeasure (continuationType s) h).map (legacyPrefixToData h)).map
          (Fin.cons s))

/-- True-type support plus the independently proved empty cylinder closes
all of the induction once the explicit one-step computation is supplied. -/
theorem all_cylinders_of_recursion (hRec : ActualCylinderRecursion) :
    ∀ h (θ : SpineType),
      (WP.V5.BC.infinitePrefixMeasure θ.val h).map (legacyPrefixToData h) =
        prefixMeasure h θ.val := by
  intro h
  induction h with
  | zero => intro θ; exact local_product_markov_zero θ
  | succ h ih =>
    intro θ
    rw [hRec θ h, prefixMeasure]
    apply Measure.bind_congr_right
    filter_upwards [spineStep_ae_type θ.val] with s hs
    exact congrArg (fun μ : Measure (PrefixData h) =>
      μ.map (fun p : PrefixData h => (Fin.cons s p : PrefixData (h + 1))))
        (ih ⟨continuationType s, hs⟩)

/-- Modular probability transfer from the project recursion (proved in Results).
The old density is never treated as pre-normalized. -/
theorem infinite_density_probability_of_recursion (hRec : ActualCylinderRecursion)
    (θ : SpineType) (S : ClassicalSpineSource θ) (h : ℕ) :
    IsProbabilityMeasure (WP.V5.BC.infinitePrefixMeasure θ.val h) :=
  infinite_density_probability_of_cylinders θ S h (all_cylinders_of_recursion hRec h θ)

/-- Modular RN consequence of the recursion. Results discharges the recursion,
so its final exact_prefix_RN theorem has no project representation premise. -/
theorem actual_step_prefix_RN_of_recursion (hRec : ActualCylinderRecursion)
    (θ : SpineType) (N h : ℕ) :
    finiteLivePrefixFromCells θ.val N h =
      (prefixMeasure h θ.val).withDensity (prefixRNDensity θ.val N h) :=
  Followup.actual_step_prefix_RN θ N h (all_cylinders_of_recursion hRec h θ)

end WP.V5.Brownian.BC.Common.Followup
