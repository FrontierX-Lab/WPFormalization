import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic

noncomputable section
open Set Metric

namespace WP.Topology.DiskCrosscut

/-- Near a boundary point away from a closed obstruction, a region inside a
convex domain occupies the whole local cap of that domain. No regularity of the
region's boundary is required. -/
theorem convex_boundary_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V P : Set E} {x : E}
    (hU : Convex ℝ U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hP : IsClosed P) (hfront : frontier V ⊆ Uᶜ ∪ P)
    (hx : x ∈ closure V) (hxP : x ∉ P) :
    ∃ ε > 0, ball x ε ∩ U ⊆ V := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hP.isOpen_compl x hxP
  refine ⟨ε, hε, ?_⟩
  have hconn : IsPreconnected (ball x ε ∩ U) :=
    ((convex_ball x ε).inter hU).isPreconnected
  have hcover : ball x ε ∩ U ⊆ V ∪ (closure V)ᶜ := by
    intro y hy
    by_cases hyV : y ∈ V
    · exact Or.inl hyV
    · refine Or.inr ?_
      intro hycl
      have hyfr : y ∈ frontier V := by
        rw [hV.frontier_eq]
        exact ⟨hycl, hyV⟩
      rcases hfront hyfr with hyU | hyP
      · exact hyU hy.2
      · exact hball hy.1 hyP
  have hmeet : ((ball x ε ∩ U) ∩ V).Nonempty := by
    obtain ⟨y, hyV, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
    exact ⟨y, ⟨by simpa only [mem_ball, dist_comm] using hxy, hVU hyV⟩, hyV⟩
  exact hconn.subset_left_of_subset_union hV isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hcover hmeet

end WP.Topology.DiskCrosscut
