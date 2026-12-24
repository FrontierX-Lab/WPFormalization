import Papers.WP.Proof.External.Classical.ActualLineSectionCutoffs

/-! From smooth sections with disjoint zero sets to the actual vanishing
of products in the even cohomology ring. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped ContDiff Topology
namespace WP.Geometry.Cohomology

variable {I A : Type} {d : ℕ}
    {C : OpenSmoothChartArrows I A (RealChartPoint d)} {L M : OpenComplexLineFrames C}

namespace OpenLineSection

variable (s : OpenLineSection L) (t : OpenLineSection M)
    {J K : Type} [Fintype J] [Fintype K] (P : OpenComplexLinePartition L J)
    (Q : OpenComplexLinePartition M K)
    (h : ∀ i x, x ∈ C.chart i → s.coord i x ≠ 0 ∨ t.coord i x ≠ 0)

include s t P Q h

theorem separate_of_disjoint : WP.External.TopPairing.SeparateCurvatures L M := by
  have h' := fun i x hx => (h i x hx).symm
  apply (s.cutoff t P Q h).separate (t.cutoff s Q P h') P.connection Q.connection
  intro i x hx
  rcases le_total (t.size Q i x) (s.size P i x) with ht | hs
  · rw [s.cutoff_eq_one t P Q h hx ht]
    exact le_add_of_nonneg_right (Real.smoothTransition.nonneg _)
  · rw [t.cutoff_eq_one s Q P h' hx hs]
    exact le_add_of_nonneg_left (Real.smoothTransition.nonneg _)

theorem product_zero_of_disjoint (D : OpenComplexLineConnection C L)
    (F : OpenComplexLineConnection C M) : D.inEvenRing * F.inEvenRing = 0 := by
  obtain ⟨D', F', hf⟩ := s.separate_of_disjoint t P Q h
  exact D.mul_zero_of_separate_representatives F D' F' hf

end OpenLineSection

end WP.Geometry.Cohomology
