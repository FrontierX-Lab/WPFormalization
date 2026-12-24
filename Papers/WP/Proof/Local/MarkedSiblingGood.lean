import Papers.WP.Proof.Local.MarkedSiblingLeaf
import Papers.WP.Proof.Local.MarkedPairGood
import Papers.WP.Proof.Local.MarkedSpatialReadout

/-! Joint high probability control for all ancestral label and arity paths. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

def treeGood (K : ℝ) (N : ℕ) : Set FiniteTree :=
  {t | ordinaryMarkedWordReadout t ∈ momentGood K N ∧
    ∃ u : OrdinaryExplorationTree, u.val.val = t ∧ siblingControl u ((N:ℝ) ^ ((9:ℝ)/32))}

theorem sibling_of_momentGood {K : ℝ} {N : ℕ} (u : OrdinaryExplorationTree)
    (h : ordinaryMarkedWordReadout u.val.val ∈ momentGood K N)
    (he : u.val.val ∉ siblingError K N) :
    siblingControl u ((N:ℝ) ^ ((9:ℝ)/32)) := by
  obtain ⟨s,hs,_,_,hd⟩ := h.1.1
  intro q hq
  have hm := List.mem_map_of_mem (f := List.length) hq
  rw [actualOrdinaryRightSiblingPaths_map_length,← s.actual_rank_depths u hs.symm] at hm
  obtain ⟨p,hp,heq⟩ := List.mem_map.mp hm
  have hD : q.length ≤ rankCeiling K N := heq ▸ hd p hp
  exact le_of_not_gt fun hgt => he ⟨u,rfl,q,hq,hD,hgt.le⟩

theorem treeGood_high (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop,
      (ChildLaw.conditionedChild N).real (treeGood K N)ᶜ ≤ δ := by
  obtain ⟨K,hK,hg⟩ := momentGood_high _ (half_pos hδ)
  refine ⟨K,hK,?_⟩
  have he := sibling_error_vanishes K hK.le
  filter_upwards [eventually_gt_atTop 0,hg,he.eventually (gt_mem_nhds (half_pos hδ))]
    with N hn h₁ h₂
  have := ChildLaw.conditionedChild_probability N hn
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂.le).trans_eq (add_halves _)))
  filter_upwards [ae_actual_shape N] with t ht
  obtain ⟨⟨u,rfl⟩,_⟩ := ht
  intro h
  by_cases hw : ordinaryMarkedWordReadout u.val.val ∈ momentGood K N
  · exact Or.inr (by_contra fun h' =>
      h ⟨hw,u,rfl,sibling_of_momentGood u hw h'⟩)
  exact Or.inl hw

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
