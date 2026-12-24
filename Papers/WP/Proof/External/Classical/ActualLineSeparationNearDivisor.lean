import Papers.WP.Proof.External.Classical.ActualExtendAlongZeros

/-! The normal and marked line comparisons only use trivializations
near the actual zero set of a section. -/

noncomputable section
set_option autoImplicit false
open Filter Set
open scoped ContDiff Topology
namespace WP.Geometry.Cohomology

variable {I A : Type} {d : ℕ} {C : OpenSmoothChartArrows I A (RealChartPoint d)}
    {L M : OpenComplexLineFrames C}

namespace SectionAlongZeros

variable {s : OpenLineSection L} (t : SectionAlongZeros s M)
    {J : Type} [Fintype J] (P : OpenComplexLinePartition L J)

variable {K : Type} [Fintype K] (Q : OpenComplexLinePartition M K)

include t P Q in
theorem separate [Finite I] (R : OpenAtlasIntegralCutoff C) (hr : R.Covers) :
    WP.External.TopPairing.SeparateCurvatures L M := by
  obtain ⟨u, hu⟩ := t.exists_extension P R hr
  apply s.separate_of_disjoint u P Q
  intro i x hx
  by_cases hs : s.coord i x = 0
  · right
    rw [hu i x hx hs]
    exact t.live i x (t.contains i x hx hs)
  · exact Or.inl hs

end SectionAlongZeros

end WP.Geometry.Cohomology

namespace WP.External.TopPairing

theorem SeparateCurvatures.symm {I A : Type} {d : ℕ}
    {C : WP.Geometry.Cohomology.OpenSmoothChartArrows I A (WP.Geometry.Cohomology.RealChartPoint d)}
    {L M : WP.Geometry.Cohomology.OpenComplexLineFrames C}
    (h : SeparateCurvatures L M) : SeparateCurvatures M L := by
  obtain ⟨D, E, h⟩ := h
  exact ⟨E, D, fun i x hx => (h i x hx).symm⟩

end WP.External.TopPairing
