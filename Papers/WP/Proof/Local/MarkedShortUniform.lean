import Papers.WP.Proof.Local.MarkedShortTail

/-! Uniform agreement of labels on pairs at the same minimum of the intervening walk. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def minimumControl (N : ℕ) (v : ℝ) (t : FiniteTree) : Prop :=
  let w := ordinaryMarkedWordReadout t
  ∀ i j : ℕ, i < w.length → j < w.length → atMinimum t i j →
    |rankValue N t i - rankValue N t j| ≤ v

theorem original_child_minimum_control {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∃ G : Set FiniteTree, ChildLaw.conditionedChild N Gᶜ ≤ ENNReal.ofReal δ ∧
      ∀ t ∈ G, minimumControl N v t := by
  have hh := half_pos hδ
  obtain ⟨K,Q,L,hK,_,_,he⟩ := validMesh_high _ hh
  filter_upwards [he,shortOverflow_small hK.le (blockCount Q) hv hh] with N hn hs
  let G := validMesh K Q L N ∩ (shortOverflow (blockCount Q) N v)ᶜ
  refine ⟨G,?_,?_⟩
  · refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add hn hs).trans ?_))
    · intro t ht
      by_cases hm : t ∈ validMesh K Q L N
      · exact Or.inr ⟨hm.1.1,by by_contra hc; exact ht ⟨hm,hc⟩⟩
      exact Or.inl hm
    rw [← ENNReal.ofReal_add hh.le hh.le, add_halves]
  intro t ht i j hi hj ha
  exact le_of_not_gt fun hb => ht.2 ⟨length_bound ht.1,i,j,hi,hj,ha,hb.le⟩

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
