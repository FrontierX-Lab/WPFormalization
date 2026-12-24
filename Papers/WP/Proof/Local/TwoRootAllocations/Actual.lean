import Papers.WP.Proof.Local.TwoRootAllocations.Cusps
import Papers.WP.Proof.Local.TwoRootAllocations.Genus
import Papers.WP.Proof.Local.TwoRootJointMatching.Objects
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Complete normal allocation reindexing to the SAME independent two-root
cut skeleton. Original labels/genera, not just their totals, are retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal
namespace WP.V5.Stage1.PairAllocation
open WP.External WP.V5.Local WP.V5.SourceSlotRealization
open WP.V5.Stage1.JointMatching WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.TwoRootSkeleton

/-- Auxiliary normal arrays are equivalent to TWO independent prescribed
root genera and EVERY full original cusp-label map. No ambient WP model is
assigned to the auxiliary contraction. -/
def normalAllocationEquiv {n k1 k2 : ℕ} (p : SlotPattern (k1+k2)) (h0 h1 : ℕ) :
    ({gen : Fin (Fintype.card (Vertex p))→ℕ // gen (root p)=h0+h1}×CuspData (n:=n) (root p))≃
      ({h : Fin (Fintype.card (Vertex p)+1)→ℕ //
        h (Fin.castSucc (root p))=h0 ∧ h (Fin.last (Fintype.card (Vertex p)))=h1}×
        (Fin n→Fin (Fintype.card (Vertex p)+1))):=
  Equiv.prodCongr (genusSplitEquiv (root p) h0 h1) (cuspSplitEquiv (root p))

/-- Actual normal joint matching supplies these arrays by proof. -/
def matchingAllocation {n r k1 k2 : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components)
    (p : SlotPattern (k1+k2)) (M : NormalMatching D c d p) :
    {gen : Fin (Fintype.card (Vertex p))→ℕ // gen (root p)=D.genus c+D.genus d}×CuspData (n:=n) (root p):=
  (⟨M.1,M.2.2.2.2.property.2.2.1⟩,⟨M.2.1,⟨M.2.2.2.1,M.2.2.2.2.property.2.2.2⟩⟩)

/-- Whole descriptor value equality after the COMPLETE allocation change. -/
theorem matching_allocation_cutData {n r k1 k2 : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components)
    (p : SlotPattern (k1+k2)) (M : NormalMatching D c d p) :
    (twoRootSkeleton p M.2.2.1).cutData
      (normalAllocationEquiv p (D.genus c) (D.genus d) (matchingAllocation D c d p M)).1.val
      (normalAllocationEquiv p (D.genus c) (D.genus d) (matchingAllocation D c d p M)).2=
      nominalTwoCut p M.1 M.2.1 M.2.2.1 (D.genus c) (D.genus d) M.2.2.2.1:=rfl

/-- Arbitrary NN weights retain the complete genus and cusp label sum.
There is no omitted colour multiplicity, root permutation or factorial. -/
theorem all_allocation_tsum {n k1 k2 : ℕ} (p : SlotPattern (k1+k2)) (h0 h1 : ℕ)
    (f : ({h : Fin (Fintype.card (Vertex p)+1)→ℕ //
      h (Fin.castSucc (root p))=h0 ∧ h (Fin.last (Fintype.card (Vertex p)))=h1}×
      (Fin n→Fin (Fintype.card (Vertex p)+1)))→ℝ≥0∞) :
    (∑'a : {gen : Fin (Fintype.card (Vertex p))→ℕ // gen (root p)=h0+h1}×CuspData (n:=n) (root p),
      f (normalAllocationEquiv p h0 h1 a))=∑'a,f a:=
  Equiv.tsum_eq (normalAllocationEquiv p h0 h1) f

end WP.V5.Stage1.PairAllocation
