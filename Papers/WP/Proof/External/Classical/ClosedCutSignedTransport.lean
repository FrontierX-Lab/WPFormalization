import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicStraighteningTraceData

/-! Deferred specialization of smooth Stokes to a compactly supported isotopy
of a cut on an oriented surface. See Lee, *Introduction to Smooth Manifolds*,
second edition, Theorems 16.11 and 16.25. Apply Stokes to the pullback of
the area form on the cylinder over the side, subtracting its stationary
pullback so the difference has compact support. Stokes on each lifted
annulus gives the difference of primitive integrals, with the seam terms
cancelled by the deck translation. This input supplies an exact oriented
identity and carries no area or length bounds. DOI: 10.1007/978-1-4419-9982-5_16. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal MatrixGroups Manifold Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut FreeLoops
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

/-- Stokes applied to an actual compactly supported side motion and the
coherent annulus lifts. The orientation signs compare the loop
parametrizations with the side's boundary orientation. -/
def SignedCutTransport (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) : Prop :=
  canonicalArea Γ C univ ≠ ⊤ →
  ∀ {n : ℕ} (D : Set (Space Γ C)) (f : Fin n → ClosedLoop (Space Γ C)),
    IsOpen D → interior (closure D) = D →
    (∀ i, (f i).Simple ∧ smoothClosedLoop Γ C (f i) ∧
      (f i).trace ⊆ relativeInterior Γ C) →
    Pairwise (fun i j => Disjoint (f i).trace (f j).trace) →
    frontier D = (⋃ i, (f i).trace) →
    ∀ (motion : ℕ → CompactCutIsotopy Γ C) (A : StraighteningAnnulus f motion),
      ∃ sign : Fin n → ℝ, (∀ i, |sign i| = 1) ∧ ∀ k,
        (canonicalArea Γ C).real ((motion k).imageSide D) - (canonicalArea Γ C).real D =
          ∑ i, sign i * A.endpointSweep k i

end WP.Spectral.RelativeGeodesic
