import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.FiniteWPLaw
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The proved actual RN formula remains exact after adjoining the actual
area-uniform point of a distinguished ideal triangle. This does not replace
uniform-vertex rerooting by uniform-tip rerooting, and is not a theorem about
the still missing Corollary 22 blob/star prefix law. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.Geometry
open Common Common.Followup

/-- Literal off-cemetery prefix law jointly with its independent H²-area mark.
All numerical factors are the already proved exact finite/infinite RN factor. -/
theorem actual_prefix_triangle_RN (θ : SpineType) (N h : ℕ) :
    (finiteLivePrefixFromCells θ.val N h).prod triangleProbability =
      ((prefixMeasure h θ.val).prod triangleProbability).withDensity
        (fun p => prefixRNDensity θ.val N h p.1) := by
  letI := triangleProbability_probability
  rw [exact_prefix_RN, prod_withDensity_left (measurable_prefixRNDensity θ.val N h)]

theorem infinite_prefix_triangle_probability (θ : SpineType)
    (S : ClassicalSpineSource θ) (h : ℕ) :
    IsProbabilityMeasure ((prefixMeasure h θ.val).prod triangleProbability) := by
  letI := triangleProbability_probability
  letI := prefixMeasure_probability θ S h
  infer_instance

def actualMarkedPrefixAndPoint (h : ℕ) : MarkedFiniteTree × Triangle →
    FullPrefixCarrier h × Triangle := Prod.map (actualPrefixCode h) id

theorem actualMarkedPrefixAndPoint_pushforward (θ : SpineType) (N h : ℕ) (hN : 0 < N) :
    ((fixedSizeMarkedTreeMeasure θ.val N).prod triangleProbability).map
        (actualMarkedPrefixAndPoint h) =
      (finiteActualPrefixLaw θ.val N h).prod triangleProbability := by
  letI := triangleProbability_probability
  letI := fixedSizeMarked_probability θ N hN
  rw [actualMarkedPrefixAndPoint, ← Measure.map_prod_map _ _
    (measurable_actualPrefixCode h) measurable_id, Measure.map_id,
    finiteActualPrefixLaw_pushforward]

/-- No normalization of the live component is asserted; its lost mass is the
same genuine early-tip cemetery as before, now carrying the same triangle mark. -/
theorem actual_full_prefix_triangle_RN (θ : SpineType) (N h : ℕ) (hN : 0 < N) :
    ((fixedSizeMarkedTreeMeasure θ.val N).prod triangleProbability).map
        (actualMarkedPrefixAndPoint h) =
      (((prefixMeasure h θ.val).withDensity (prefixRNDensity θ.val N h)).map Sum.inr +
        WP.V5.BC.finiteCemeteryMass θ.val N h • Measure.dirac (Sum.inl ())).prod
          triangleProbability := by
  rw [actualMarkedPrefixAndPoint_pushforward θ N h hN, ← finiteActualPrefixLaw_pushforward,
    actual_full_prefix_RN]

end WP.V5.Brownian.BC.Geometry
