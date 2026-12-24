import Papers.WP.Proof.Local.ConformalWitness.SubsurfaceClassificationCandidate.Specification
import Papers.WP.Proof.Local.ConformalWitness.SubsurfaceClassificationCandidate.ActualOrientableRepresentative
import Vendor.SurfaceClassification.EvalStatement

/-! Classify the original compact half-atlas and identify its intrinsic
boundary with the physical frontier in the original quotient. -/

open scoped Manifold

namespace WP.V5.Local.ConformalWitness.OrdinaryCompactClassification

open SubsurfaceClassificationCandidate
open LeanEval.Topology.ClassificationOfSurfaces

/-- The original compact oriented subsurface classification. -/
theorem compact_subsurface_classification : CompactSubsurfaceTarget := by
  intro Γ _ _ K hK _ _ hM
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : IsManifold (𝓡∂ 2) 0 K := hM
  exact actual_physical_pair_of_stock_representative Γ K (classification_of_surfaces K)

end WP.V5.Local.ConformalWitness.OrdinaryCompactClassification
