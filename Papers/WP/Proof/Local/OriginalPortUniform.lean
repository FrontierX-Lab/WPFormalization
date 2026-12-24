import Papers.WP.Proof.Local.OriginalPortError
import Papers.WP.Proof.Local.OriginalCloseCompact

/-! Uniform same-port comparison of the original pair with a recoded marked tree. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.FiniteForestCoding
open Common CyclicReroot VertexRoot StarFactor SelectedChildJoint FiniteAnySidePriorProposal
open FiniteAnySideBaseProposal FiniteUniformRootMark RootPrefixGeometry NativeTVApplication
open WP.V5.Brownian.BC.Geometry OrdinaryOffspring.MarkedSpatialShape
open Common.Followup WPQStarClassCoupling WP.V5.Brownian.TangentCoding Metric

theorem uniform_local_turn (K : Set ContourPair) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (t : FiniteTree), M ≤ t.1.numLeaves → ownPair t ∈ K →
      StrictAdmissible 0 t.1 t.2 → t ∈ goodChild (ε / 12) →
      ∀ (i : LeafNodeIndex t.1) (u : I),
        |(u : ℝ) - ((leafNodeOrder t.1 i).val : ℝ) / t.1.numLeaves| ≤
          (t.1.numLeaves : ℝ)⁻¹ →
        dist (finiteNormalizedContourHeight (localTurn t i)) (pairTurn (u,ownPair t)).1 < ε ∧
        ∀ s : I, |signedValue t.1.numLeaves (localTurn t i) s -
          (pairTurn (u,ownPair t)).2 s| < ε := by
  have h₁ := hK.image continuous_fst
  have h₂ := hK.image continuous_snd
  obtain ⟨M,hM⟩ := planar_leaf_uniform _ h₁ ε hε
  obtain ⟨B,hB⟩ := planar_signed_uniform _ _ h₁ h₂ ε hε
  refine ⟨max M B,fun t ht hk hs hg i u hu => ?_⟩
  have hK₁ : finiteNormalizedContourHeight t ∈ Prod.fst '' K := ⟨_,hk,rfl⟩
  have hK₂ : signedPath t.1.numLeaves t ∈ Prod.snd '' K := ⟨_,hk,rfl⟩
  refine ⟨?_,hB t (le_of_max_le_right ht) hK₁ hK₂ hs (goodChild_close hg) i u hu⟩
  change dist _ (heightTurn u (finiteNormalizedContourHeight t)) < _
  rw [heightTurn_eq _ _ (radialScale_rooted t)]
  exact hM t (le_of_max_le_left ht) hK₁ i u hu

theorem contourPair_near (ε : ℝ) (t T : FiniteTree) (i : LeafNodeIndex t.1)
    (N : ℕ) (z : ContourPair)
    (h₁ : dist (finiteNormalizedContourHeight T)
      (finiteNormalizedContourHeight (localTurn t i)) < ε / 2)
    (h₂ : ∀ s : I, |signedPath N T s - signedValue t.1.numLeaves (localTurn t i) s| ≤ ε / 3)
    (h₃ : dist (finiteNormalizedContourHeight (localTurn t i)) z.1 < ε / 2)
    (h₄ : ∀ s : I, |signedValue t.1.numLeaves (localTurn t i) s - z.2 s| < ε / 2) :
    dist (finiteNormalizedContourHeight T,signedPath N T) z < ε := by
  have he : 0 < ε := by linarith [lt_of_le_of_lt dist_nonneg h₁]
  rw [Prod.dist_eq]
  apply max_lt
  · exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₁ h₃).trans_eq (by ring))
  refine lt_of_le_of_lt ((ContinuousMap.dist_le
    (show 0 ≤ ε / 3 + ε / 2 by positivity)).mpr ?_) (by linarith)
  intro s
  rw [Real.dist_eq]
  exact (abs_sub_le _ _ _).trans (add_le_add (h₂ s) (h₄ s).le)

end WP.V5.Brownian.BC.FiniteForestCoding
