import Papers.WP.Proof.Local.OriginalRankProduct

/-! Joint weak convergence on the strict physical tree, at the variance determined by the labels. -/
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

local instance : MeasurableSpace C(I, ℝ) := borel _
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

open private marked_sf prodProbability portion_error from Papers.WP.Proof.Local.RecordedForestHeight

theorem strict_joint_physical_limit :
    Tendsto strictPairLaw atTop (𝓝 scaledSnakeProbability) := by
  apply transfer_closed_bounds _ _ _ recodedPair_limit
  intro F hF ε hε
  have hδ := half_pos hε
  obtain ⟨K,hK,A,hA⟩ := pairBudget_high (ε/2/12) (by positivity) (ε/2) hδ
  let D := cthickening ε F
  have hD : IsClosed D := isClosed_cthickening
  have hXY : ∀ x ∈ Dᶜ, ∀ y, dist y x < ε → y ∈ Fᶜ := by
    intro x hx y hy hyF
    exact hx (mem_cthickening_of_dist_le x y ε F hyF ((dist_comm _ _).trans_lt hy).le)
  filter_upwards [portion_pair K hK ε hε A Dᶜ Fᶜ hD.measurableSet.compl
    hF.measurableSet.compl hXY,hA,angleLoss_vanishes.eventually_lt_const hε,
    (fraction_limit A).eventually_const_lt (sub_lt_self 1 hδ)] with k hk ha hl hfrac
  let := marked_sf k
  let := prodProbability k
  let := fullRoot_probability k
  let P := (volume : Measure I).prod (finiteConditionedForestLaw (k + 2))
  have hg : P.real (univ ×ˢ pairBudget k A K (ε/2/12))ᶜ ≤ 2 * (ε/2) := by
    rw [show (univ ×ˢ pairBudget k A K (ε/2/12) : Set (I × FiniteForestSeed))ᶜ =
        univ ×ˢ (pairBudget k A K (ε/2/12))ᶜ by ext; simp]
    dsimp only [P]
    rw [measureReal_prod_prod,show (volume : Measure I).real univ = 1 by
      simp [measureReal_def],one_mul]
    exact ha
  have hh := portion_error (fullRootLaw k) P (fullPair k ⁻¹' Fᶜ ∪ angleLoss k)
    (recodedPair k ⁻¹' Dᶜ) _ (((measurable_fullPair k) hF.measurableSet.compl).union
      (measurableSet_angleLoss k)) ((measurable_recodedPair k) hD.measurableSet.compl)
      (ε/2) hδ _ hfrac.le hg hk
  rw [compl_union,preimage_compl,compl_compl,preimage_compl,compl_compl] at hh
  have hsub : fullPair k ⁻¹' F ⊆
      ((fullPair k ⁻¹' F) ∩ (angleLoss k)ᶜ) ∪ angleLoss k := by grind
  have hm := (measureReal_mono (μ := fullRootLaw k) hsub).trans (measureReal_union_le _ _)
  have h₁ : (strictPairLaw k : Measure ContourPair).real F =
      (fullRootLaw k).real (fullPair k ⁻¹' F) := by
    rw [← strictPair_map,measureReal_def,Measure.map_apply (measurable_fullPair _) hF.measurableSet]
    rfl
  have h₂ : (recodedPairLaw k : Measure ContourPair).real D =
      P.real (recodedPair k ⁻¹' D) := by
    change (P.map (recodedPair k)).real D = _
    rw [measureReal_def,Measure.map_apply (measurable_recodedPair k) hD.measurableSet]
    rfl
  rw [h₁,h₂]
  exact hm.trans ((add_le_add hh hl.le).trans (by linarith))

theorem strict_joint_interpolated_limit :
    Tendsto (fun n : ℕ => (strictFiniteBCTreeProbability (n + 1) (Nat.succ_pos n)).map
      (fun t => (finiteNormalizedContourHeight t.val, continuousActualOrdinaryLabelPath (n + 1) t)))
      atTop (𝓝 scaledSnakeProbability) := by
  apply strict_joint_physical_limit.congr'
  filter_upwards with n
  unfold strictPairLaw childPath
  simp_rw [signedPath_strict]

end WP.V5.Brownian.BC.FiniteForestCoding
