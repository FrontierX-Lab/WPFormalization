import Papers.WP.Proof.Local.MarkedMeshTight
import Papers.WP.Proof.Local.MarkedGapEstimate

/-! One event of large probability works for all valid pairs and all mesh levels. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open private conditioned_leaf_count conditioned_wordLength_ge from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityConditionedLimit

def validMesh (K Q L : ℝ) (N : ℕ) :=
  meshGood K Q L N ∩ {t | N ≤ (ordinaryMarkedWordReadout t).length}

theorem validMesh_high (δ : ℝ) (hδ : 0 < δ) :
    ∃ K Q L : ℝ, 0 < K ∧ 0 ≤ Q ∧ 0 < L ∧ ∀ᶠ N in atTop,
      ChildLaw.conditionedChild N (validMesh K Q L N)ᶜ ≤ ENNReal.ofReal δ := by
  have hε : 0 < δ/4 := by positivity
  obtain ⟨K,hK,hg⟩ := treeGood_high _ hε
  obtain ⟨B,hB,hb⟩ := originalOrdinaryMarked_leafResidual_conditioned_tight _ hε
  obtain ⟨L,hL,hl⟩ := arity_tight_mesh hB _ hε
  refine ⟨K,lengthFactor B,L,hK,lengthFactor_nonneg hB,hL,?_⟩
  filter_upwards [eventually_gt_atTop 0,hg,hb,hl] with N hn h₁ h₂ h₃
  let μ := ChildLaw.conditionedChild N
  have : IsProbabilityMeasure μ := ChildLaw.conditionedChild_probability _ hn
  change μ.real (residualTail B) ≤ _ at h₂
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hδ.le]
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)).trans
    ((measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _) le_rfl).trans
      ((add_le_add (add_le_add h₁ h₂) (h₃.trans (add_le_add le_rfl h₂))).trans (by linarith))))
  filter_upwards [conditioned_leaf_count N,conditioned_wordLength_ge N] with t ht hd
  intro hx
  by_cases hm : t ∈ treeGood K N
  · by_cases he : t ∈ residualTail B
    · exact Or.inl (Or.inr he)
    exact Or.inr fun hf => hx ⟨⟨hm,residual_length hn ht hd (le_of_not_ge he),hf⟩,hd⟩
  exact Or.inl (Or.inl hm)

theorem original_child_rank_tail (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∃ S : Set FiniteTree,
      ChildLaw.conditionedChild N Sᶜ ≤ ENNReal.ofReal δ ∧
      (∀ t ∈ S, N ≤ (ordinaryMarkedWordReadout t).length) ∧
      ∀ k : ℕ, 32 ^ k ≤ N → ∀ i j : Word → ℕ, ∀ G : Set FiniteTree, G ⊆ S →
      (∀ t ∈ G, let w := ordinaryMarkedWordReadout t
        i w < w.length ∧ j w < w.length ∧ closeRanks w k (i w) (j w)) →
      ∀ v : ℝ, 0 < v → ChildLaw.conditionedChild N
        (G ∩ {t | v ≤ |(N : ℝ) ^ (-(1 / 4 : ℝ)) * rankGap i j t|}) ≤
        ENNReal.ofReal (C * (1/2:ℝ)^(12*k) / v^24) := by
  obtain ⟨K,Q,L,hK,_,hL,h⟩ := validMesh_high δ hδ
  refine ⟨meshConstant K Q L,pairConstant_pos _,?_⟩
  filter_upwards [h] with N hn
  refine ⟨validMesh K Q L N,hn,fun _ ht => ht.2,?_⟩
  intro k hk i j G hG
  exact pair_estimate hK.le hL.le hk i j (hG.trans Set.inter_subset_left)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
