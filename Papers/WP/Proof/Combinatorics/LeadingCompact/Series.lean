import Papers.WP.Proof.Combinatorics.LeadingCompact.Definitions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.LeadingCompact
open Set Filter WP.External WP.Critical
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingCandidates
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
variable {r q : ℕ}

theorem cap_series_original_product (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (root : Fin q) (x : Fin r → ℝ) :
    capProductSeries P G (capVertices U root).card (capDegrees S U root) (capLengths S U root x)=
      ∏ v∈capVertices U root, boundarySeries P G 0 (S.degree v) (physicalLengths S x v) := by
  exact WP.V5.Stage1.CarrierFamily.prod_dataOn S.emptyCuspData (capVertices U root)
    (fun v => boundarySeries P G 0 (S.degree v) (physicalLengths S x v))

/-- Exact product split at the ORIGINAL root; every original exterior
vertex occurs once, and loops/parallel-edge physical slots remain literal. -/
theorem candidate_series_cap_root (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (root : Fin q) (hr : root∉U)
    (g : ℕ) (x : Fin r → ℝ) :
    candidateSeries P G S U root g x=
      capProductSeries P G (capVertices U root).card (capDegrees S U root) (capLengths S U root x)*
        boundarySeries P G g (S.degree root) (physicalLengths S x root) := by
  rw [cap_series_original_product]
  have hroot : root∈Finset.univ\U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hr⟩
  rw [candidateSeries,←Finset.prod_erase_mul _ _ hroot]
  congr 1
  · apply Finset.prod_congr rfl
    intro v hv
    have hne : v≠root := (Finset.mem_erase.mp hv).1
    simp only [parentGenus,ite_eq_right hne]
  · simp only [parentGenus,ite_true]

/-- Original leading classification PRODUCES the cap-degree-one condition;
there is no additional analytic/cap-degree premise. -/
theorem candidate_cap_degrees_one (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h : Fin q → ℕ)
    (root : Fin q) (hr : root∈leadingCandidates S U h) :
    ∀ j, capDegrees S U root j=1 := by
  intro j
  have hj := (capEnum S U root j).property
  have he := Finset.mem_erase.mp hj
  exact candidate_other_degree_one S hS U hU h root hr _ (Finset.mem_sdiff.mp he.2).2 he.1

theorem original_physical_lengths_box (S : CutSkeleton r q) (L0 : ℝ) (x : Fin r → ℝ)
    (hx : ∀ e, x e∈Icc (0 : ℝ) L0) : ∀ v i, physicalLengths S x v i∈Icc (0 : ℝ) L0 := by
  intro v i
  exact hx _

/-- Source-normalized original coefficient is exactly the already proved
actual cap/root coefficient, without changing any physical label. -/
theorem candidate_normalized_eq (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (root : Fin q) (hr : root∉U)
    (g n a0 : ℕ) (x : Fin r → ℝ) :
    candidateNormalized P G S U root g n a0 x=
      WP.V5.Stage1.CompactCapRoot.normalizedCapRoot P G (capVertices U root).card (capDegrees S U root)
        (capLengths S U root x) g n a0 (S.degree root) (physicalLengths S x root) := by
  unfold candidateNormalized WP.V5.Stage1.CompactCapRoot.normalizedCapRoot
  rw [candidate_series_cap_root P G S U root hr]

end WP.V5.Stage1.LeadingCompact
