import Papers.WP.Proof.Coefficients.V5BoundedDenseCapRoot.SourceFactorization
import Papers.WP.Proof.Local.SphereFamilyEndpoint.Model
import Papers.WP.Proof.Combinatorics.LeadingCompact.Source

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.DenseLeading
open Set Filter WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.LeadingCompact
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph
open WP.V5.Stage1.BoundedCapRoot WP.V5.Stage1.MovingRoot
variable {r q : ℕ}

/-- Exact dense normalization of the SAME actual labelled-cusp candidate.
The root degree c and degree-one cap conditions are consequences of the
original leading classification, rather than analytic result premises. -/
theorem actual_candidate_dense_identity (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2) (h d : Fin q → ℕ)
    (hRoot : ∀ i∈U, WP.Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (root : Fin q) (hr : root∈leadingCandidates S U h)
    (g n : ℕ) (hg : 1≤g) (hn : 2≤n) (ha : (∑ i∈U,d i)≤n)
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    (rootCuspKernel P G S U d (parentGenus root g) n x/cuspVolume G g n)/(n:ℝ)^U.card =
      (primitiveSaddleX g n^(((∑ i∈U,d i):ℤ)-(S.degree root:ℤ)) *
        (2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ))) *
      rootVolumeProduct P G S U h d x *
      (sourceCapRootError P G (capVertices U root).card (capDegrees S U root)
        (capLengths S U root x) g n (∑i∈U,d i) (S.degree root)
          (physicalLengths S x root) +
        criticalBoundaryProduct (physicalLengths S x root) *
          capProductValue P G (capVertices U root).card (capDegrees S U root)
            (capLengths S U root x) xCritical) := by
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hdeg := candidate_root_degree S hS U hU h hCover root hr
  have hc1 : 1≤S.degree root := by omega
  have hnot := candidate_outside S U h root hr
  have hxne := (general_planar_saddle_mem g n hg hn).1.ne'
  have hnne : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have hprofile : parentBoundaryProduct g n (physicalLengths S x root)≠0 :=
    (zero_lt_one.trans_le (one_le_boundaryFactor_product _ _)).ne'
  have hp : (n:ℝ)^(S.degree root)=(n:ℝ)*(n:ℝ)^(S.degree root-1) := by
    rw [←pow_succ',Nat.sub_add_cancel hc1]
  rw [actual_candidate_kernel_factor P G S hS U hc h d hRoot hCover root hr g n hg hn x hx,
    ←hdeg]
  unfold sourceAmplitude candidateNormalized sourceCapRootError boundedCapRootSeries
  rw [ite_eq_left ha,candidate_series_cap_root P G S U root hnot]
  rw [hp]
  field_simp [hxne,hnne,hprofile]
  ring
