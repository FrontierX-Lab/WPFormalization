import Papers.WP.Proof.Topology.Crosscut.ConvexBoundaryEntry
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.ContinuousMap.Basic

noncomputable section
open Set Metric

namespace WP.Topology.DiskCrosscut

/-- A path through a convex domain must cross the closed part of a region's
boundary when its two endpoints approach opposite sides. -/
theorem convex_region_crossing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V P : Set E} (b : C(unitInterval, E))
    (hU : Convex ℝ U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hP : IsClosed P) (hfront : frontier V ⊆ Uᶜ ∪ P)
    (hb : ∀ t ∈ Ioo (0 : unitInterval) 1, b t ∈ U)
    (hzero : b 0 ∈ closure V) (hzeroP : b 0 ∉ P)
    (hone : b 1 ∉ closure V) :
    ∃ t ∈ Ioo (0 : unitInterval) 1, b t ∈ P := by
  by_contra hcross
  have havoid : ∀ t ∈ Ioo (0 : unitInterval) 1, b t ∉ P := by
    simpa only [not_exists, not_and] using hcross
  let R := b '' Ioo (0 : unitInterval) 1
  have hcl0 : b 0 ∈ closure R := by
    apply mem_closure_image b.continuous.continuousAt
    rw [closure_Ioo (show (0 : unitInterval) ≠ 1 from zero_ne_one)]
    exact ⟨le_rfl, zero_le_one⟩
  have hcl1 : b 1 ∈ closure R := by
    apply mem_closure_image b.continuous.continuousAt
    rw [closure_Ioo (show (0 : unitInterval) ≠ 1 from zero_ne_one)]
    exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨ε, hε, hcap⟩ := convex_boundary_entry hU hV hVU hP hfront hzero hzeroP
  have hmeet : (R ∩ V).Nonempty := by
    obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp hcl0 ε hε
    exact ⟨b t, ⟨t, ht, rfl⟩,
      hcap ⟨by simpa only [mem_ball, dist_comm] using hz, hb t ht⟩⟩
  have hconn : IsPreconnected R :=
    isPreconnected_Ioo.image b b.continuous.continuousOn
  have hRV : R ⊆ V := by
    apply hconn.subset_of_closure_inter_subset hV hmeet
    rintro z ⟨hzcl, t, ht, rfl⟩
    by_contra hzV
    have hzfr : b t ∈ frontier V := by
      rw [hV.frontier_eq]
      exact ⟨hzcl, hzV⟩
    rcases hfront hzfr with hnotU | hinP
    · exact hnotU (hb t ht)
    · exact havoid t ht hinP
  exact hone (closure_mono hRV hcl1)

end WP.Topology.DiskCrosscut
