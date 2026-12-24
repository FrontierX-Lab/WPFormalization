import Papers.WP.Proof.Local.MarkedRankSampling

/-! Stochastic equicontinuity of the step process used in the joint Fourier tests. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem original_child_rank_sample_modulus {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N in atTop, ∃ G : Set FiniteTree,
      ChildLaw.conditionedChild N Gᶜ ≤ ENNReal.ofReal δ ∧
      ∀ t ∈ G, N ≤ (ordinaryMarkedWordReadout t).length ∧
        (∀ x y : I, dist x y ≤ r → |rankSample N t x - rankSample N t y| ≤ ε) ∧
        (∀ (i : ℕ) (x : I), i < (ordinaryMarkedWordReadout t).length →
          dist (rankTime (ordinaryMarkedWordReadout t) i) x ≤ r →
            |rankValue N t i - rankSample N t x| ≤ ε) := by
  obtain ⟨η,hη,h⟩ := original_child_rank_modulus hδ hε
  refine ⟨η / 4,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,
    tendsto_one_div_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (show (0:ℝ) < η / 4 by positivity))] with N he hn hs
  obtain ⟨G,hg,hc⟩ := he
  refine ⟨G,hg,?_⟩
  intro t ht
  obtain ⟨hw,hr⟩ := hc t ht
  exact ⟨hw,fun _ _ => hr.oscillation hw hn hs.le,
    fun _ _ hi hx => hr.sample hw hn hs.le hi (hx.trans (by linarith))⟩

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
