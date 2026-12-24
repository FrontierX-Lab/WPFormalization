import Papers.WP.Proof.Local.MarkedPhysicalBoundary

/-! Joint control of actual entrance and exit labels, uniformly over all subtrees. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem child_physical_boundary_control {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N in atTop, ∃ G : Set FiniteTree,
      ChildLaw.conditionedChild N Gᶜ ≤ ENNReal.ofReal δ ∧
      ∀ t ∈ G, N ≤ (ordinaryMarkedWordReadout t).length ∧ boundaryControl N η v t ∧
        ∀ x y : I, dist x y ≤ η → |rankSample N t x - rankSample N t y| ≤ v := by
  have h₁ := half_pos hδ
  have h₂ := half_pos h₁
  obtain ⟨r,hr,h⟩ := original_child_rank_sample_modulus h₁ (half_pos hv)
  have he : 0 < r / 4 := by positivity
  refine ⟨r / 4,he,?_⟩
  filter_upwards [eventually_gt_atTop 0,h,original_child_minimum_control (half_pos hv) h₂,
    physicalClock_high he h₂,tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)]
      with N hn ha hb hc hs
  obtain ⟨G,hg,hsamp⟩ := ha
  obtain ⟨H,hh,hm⟩ := hb
  let B := entryFailure (r / 4) ∪ exitFailure (r / 4)
  refine ⟨G ∩ (H ∩ Bᶜ),?_,?_⟩
  · refine (measure_mono ?_).trans ((measure_union_le _ _).trans
      ((add_le_add hg ((measure_union_le _ _).trans (add_le_add hh hc))).trans ?_))
    · intro t ht
      by_cases h₃ : t ∈ G
      · by_cases h₄ : t ∈ H
        · exact Or.inr (Or.inr (by by_contra he; exact ht ⟨h₃,h₄,he⟩))
        exact Or.inr (Or.inl h₄)
      exact Or.inl h₃
    rw [← ENNReal.ofReal_add h₂.le h₂.le,add_halves,
      ← ENNReal.ofReal_add h₁.le h₁.le,add_halves]
  rintro t ⟨ht,hu,hc'⟩
  obtain ⟨hw,ha,hb⟩ := hsamp t ht
  exact ⟨hw,physical_boundary hv.le hn hs.le hw hc' (hm t hu) hb,
    fun _ _ hx => (ha _ _ (hx.trans (by linarith))).trans (half_le_self hv.le)⟩

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
