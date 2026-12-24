import Papers.WP.Proof.RandomGeometry.V5BCNative.Common.PrefixCoordinates

/-! The v5 exact RN calculation transported through the literal new coordinates.
The two remaining representation lemmas are EXPLICIT premises, not called
independently published results and not put into ClassicalSpineSource. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common
open MeasureTheory Set
open scoped ENNReal

/-- The actual finite off-cemetery marked-cell pushforward in ordered step
coordinates. The old cell decomposition theorem identifies its uniform-mark
factor from the original whole tree and does not assume a prefix density. -/
def finiteLivePrefixFromCells (θ : ℝ) (N h : ℕ) : Measure (PrefixData h) :=
  (WP.V5.BC.finitePrefixOffCemetery θ N h).map (legacyPrefixToData h)

/-- This is a proof of the RN calculation conditional on two EXACT ordinary
representation obligations. Neither hypothesis is a desired new likelihood,
TV estimate, coupling or limit. The whole actual-step RN remains incomplete
until these two premises are proved on the fixed formulas. -/
theorem actual_step_prefix_RN (θ₀ : SpineType) (N h : ℕ)
    (hR : Measurable (prefixRNDensity θ₀.val N h))
    (hMarkov : (WP.V5.BC.infinitePrefixMeasure θ₀.val h).map
      (legacyPrefixToData h) = prefixMeasure h θ₀.val) :
    finiteLivePrefixFromCells θ₀.val N h =
      (prefixMeasure h θ₀.val).withDensity (prefixRNDensity θ₀.val N h) := by
  rw [finiteLivePrefixFromCells, WP.V5.BC.finite_infinite_full_prefix_RN]
  have heq : WP.V5.BC.prefixLikelihoodOnSpace θ₀.val N h =
      prefixRNDensity θ₀.val N h ∘ legacyPrefixToData h := by
    funext p
    exact (legacy_prefixRNDensity θ₀.val N h p).symm
  rw [heq, ← WP.V5.BC.withDensity_map_pullback _ _ (measurable_legacyPrefixToData h) _ hR,
    hMarkov]

end WP.V5.Brownian.BC.Common
