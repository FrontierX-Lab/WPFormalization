import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.MarkovNormalForm
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.CylinderInduction

/-! The project representation obligations are closed here on the same actual
finite/infinite angle-prefix objects. Probability of the ordinary infinite
trajectory still has the explicitly registered independent BC existence input. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set
open scoped ENNReal

/-- The missing one-step recursion is now proved by actual cell disintegration,
head reindexing, countable aggregation and nonnegative Fubini. -/
theorem actualCylinderRecursion : ActualCylinderRecursion := by
  intro θ h
  rw [mappedInfinitePrefix_normalform]
  exact normalform_eq_markov_bind θ.val h

/-- Actual local-density coproduct equals the actual Markov cylinder at EVERY
finite depth. No desired likelihood, limit or normalization is a premise. -/
theorem local_product_markov_cylinders (θ : SpineType) (h : ℕ) :
    (WP.V5.BC.infinitePrefixMeasure θ.val h).map (legacyPrefixToData h) =
      prefixMeasure h θ.val :=
  all_cylinders_of_recursion actualCylinderRecursion h θ

/-- The paper's exact off-cemetery RN formula on actual ordered step prefixes.
There are no remaining project representation premises hR/hMarkov/hRec. -/
theorem exact_prefix_RN (θ : SpineType) (N h : ℕ) :
    finiteLivePrefixFromCells θ.val N h =
      (prefixMeasure h θ.val).withDensity (prefixRNDensity θ.val N h) :=
  actual_step_prefix_RN_of_recursion actualCylinderRecursion θ N h

/-- Given the accurately pinned ordinary BC source, the old density measure
really is a probability. This is a consequence of the proved identification,
not a hypothesis used to prove it. -/
theorem infinite_prefix_probability (θ : SpineType) (S : ClassicalSpineSource θ) (h : ℕ) :
    IsProbabilityMeasure (WP.V5.BC.infinitePrefixMeasure θ.val h) :=
  infinite_density_probability_of_recursion actualCylinderRecursion θ S h

/-- Stage1 version using ONLY the registered independent ordinary BC existence
result. It depends transitively on that explicit classic admission; the project
representation and RN proofs above do not. -/
theorem infinite_prefix_probability_from_BC (θ : SpineType) (h : ℕ) :
    IsProbabilityMeasure (WP.V5.BC.infinitePrefixMeasure θ.val h) := by
  obtain ⟨S⟩ := classical_spine_source_exists θ
  exact infinite_prefix_probability θ S h

end WP.V5.Brownian.BC.Common.Followup
