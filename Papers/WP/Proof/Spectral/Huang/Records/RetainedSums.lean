import Papers.WP.Proof.Spectral.Huang.Records.RetainedEquivalence
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup Finset
attribute [local instance] Classical.propDecidable

/-- Exact finite sum reindexing, derived from actual reconstruction equivalence.
The only n-dependence of the index is the ordinary cusp-availability test. -/
theorem retained_sum_reindex {k : ℕ} (p : CarrierPattern k) (g n h a R : ℕ)
    (hst : 3 ≤ 2*h+a+k) (hg : R+3 ≤ g) (hN : 2*R<ambientFactorialIndex g n)
    (f : ComplementaryAllocation p g n h a → ℝ) :
    (∑q:ComplementaryAllocation p g n h a,if q.deficit ≤ R then f q else 0) =
      ∑c:{c : RetainedRecord p h a R // c.val.outside a ≤ n},
        f (reconstruct c.val g n (by have hh := record_shift_le_order c.val hst;omega) c.property) := by
  classical
  let e := retainedEquiv p g n h a R hst hg hN
  have hs : (∑q∈(univ:Finset (ComplementaryAllocation p g n h a)).filter (fun q => q.deficit ≤ R),f q) =
      ∑q:{q : ComplementaryAllocation p g n h a // q.deficit ≤ R},f q.val :=
    sum_subtype (p:=fun q : ComplementaryAllocation p g n h a => q.deficit ≤ R)
      (univ.filter (fun q => q.deficit ≤ R)) (fun q => by simp) f
  calc
    _ = ∑q:{q : ComplementaryAllocation p g n h a // q.deficit ≤ R},f q.val := by
      simpa only [sum_filter] using hs
    _ = ∑c:{c : RetainedRecord p h a R // c.val.outside a ≤ n},f ((e.symm c).val) :=
      Fintype.sum_equiv e _ _ (fun q => by simp)
    _ = _ := rfl

/-- The literal carrier kernel splits into the genuine finite retained-record
sum and the already explicit positive boundary tail. No retained identity or
kernel approximation is an input field. This identity holds at zero lengths too. -/
theorem actual_carrier_kernel_retained {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (p : CarrierPattern k) (g n h a R : ℕ)
    (hst : 3 ≤ 2*h+a+k) (hg : R+3 ≤ g) (hN : 2*R<ambientFactorialIndex g n)
    (x : Fin k→ℝ) :
    actualCarrierKernel G p g n h a x =
      (∑c:{c : RetainedRecord p h a R // c.val.outside a ≤ n},
        p.jacobian x*labeledBoundaryWeight G
          (reconstruct c.val g n (by have hh := record_shift_le_order c.val hst;omega) c.property) x)+
      patternBoundaryTail G p g n h a R x := by
  have he := retained_sum_reindex p g n h a R hst hg hN
    (fun q => p.jacobian x*labeledBoundaryWeight G q x)
  rw [←he]
  unfold actualCarrierKernel patternBoundaryTail
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  by_cases hr : q.deficit ≤ R
  · have hn : ¬R+1 ≤ q.deficit := by omega
    simp only [ite_eq_left hr,ite_eq_right hn,add_zero]
  · have hy : R+1 ≤ q.deficit := by omega
    simp only [ite_eq_right hr,ite_eq_left hy,zero_add]

end WP.V5.Spectral.RetainedProof
