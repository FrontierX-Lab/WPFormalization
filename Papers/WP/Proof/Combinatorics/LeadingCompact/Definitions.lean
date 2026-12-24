import Papers.WP.Proof.Combinatorics.LeadingCandidates.Kernel
import Papers.WP.Proof.Combinatorics.CompactCapRoot.Uniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.LeadingCompact
open Set Filter WP.External WP.Critical
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.BoundaryGraph
variable {r q : ℕ}

/-- ORIGINAL exterior vertices except the specified candidate root; no
virtual component or unlabelled representative is used. -/
def capVertices (U : Finset (Fin q)) (root : Fin q) : Finset (Fin q) :=
  (Finset.univ\U).erase root

def capEnum (S : CutSkeleton r q) (U : Finset (Fin q)) (root : Fin q) :
    Fin (capVertices U root).card ≃ {v // v∈capVertices U root} :=
  WP.V5.Stage1.CarrierFamily.enumeration S.emptyCuspData (capVertices U root)

def capDegrees (S : CutSkeleton r q) (U : Finset (Fin q)) (root : Fin q) :
    Fin (capVertices U root).card → ℕ := fun j => S.degree (capEnum S U root j).val

def capLengths (S : CutSkeleton r q) (U : Finset (Fin q)) (root : Fin q) (x : Fin r → ℝ) :
    ∀ j, Fin (capDegrees S U root j) → ℝ := fun j => physicalLengths S x (capEnum S U root j).val

/-- Literal ORIGINAL exterior marked series at the original delta-genus
candidate. Original edge labels and every physical slot length remain. -/
def candidateSeries (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (root : Fin q) (g : ℕ) (x : Fin r → ℝ) : PowerSeries ℝ :=
  ∏ v∈Finset.univ\U, boundarySeries P G (parentGenus root g v) (S.degree v) (physicalLengths S x v)

/-- Full source extraction and parent profile at a single ORIGINAL root;
the impossible a0>n prefix contributes zero. -/
def candidateNormalized (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (root : Fin q) (g n a0 : ℕ) (x : Fin r → ℝ) : ℝ :=
  (if a0≤n then PowerSeries.coeff (n-a0) (candidateSeries P G S U root g x) else 0) /
    ((n : ℝ)^(S.degree root-1)*WP.RandomGeometry.primitiveSaddleX g n^((a0 : ℤ)-(S.degree root : ℤ))*
      realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*
        WP.V5.Stage1.MovingRoot.parentBoundaryProduct g n (physicalLengths S x root))

end WP.V5.Stage1.LeadingCompact
