import Papers.WP.Proof.Geometry.KleinVerticalSideTails

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.RetainedSides

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
variable (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ)

/-- Actual start of the retained original directed side: finite original vertex, or
its true NEXT/left cusp cut. There is no constant corner piece at a finite vertex. -/
def retainedSideStart (j : Fin (dirichletVertices Γ o F).card) : ℂ :=
  if hj : ‖orderedDirichletVertex Γ o F hD j‖ = 1 then
    let i : ActualIdealIndex Γ o F hD := ⟨j, hj⟩
    klein (framedHorocyclePoint (P i) (actualHorocycleHeight (q i) δ)
      (actualHorocycleHeight_pos (q i) δ (hq i) hδ) (idealCornerLeft Γ o F hD j (P i)))
  else orderedDirichletVertex Γ o F hD j

/-- Actual finish of the same side: finite original next vertex, or the true
PREVIOUS/right cusp cut at that next ideal corner. -/
def retainedSideFinish (j : Fin (dirichletVertices Γ o F).card) : ℂ :=
  if hk : ‖orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)‖ = 1 then
    let i : ActualIdealIndex Γ o F hD := ⟨finRotate (dirichletVertices Γ o F).card j, hk⟩
    klein (framedHorocyclePoint (P i) (actualHorocycleHeight (q i) δ)
      (actualHorocycleHeight_pos (q i) δ (hq i) hδ) (idealCornerRight Γ o F hD i (P i)))
  else orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)

variable (hf : OrbitSurface.area Γ univ ≠ ⊤)
variable (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
variable (hhigh : ∀ i : ActualIdealIndex Γ o F hD,
  actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) < actualHorocycleHeight (q i) δ)
variable (havoid : ∀ i : ActualIdealIndex Γ o F hD,
  Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
    (actualIdealForbidden Γ o F hD i))

include hf in
/-- Both ACTUAL retained endpoints are finite upper-half-plane Klein points, including
all four finite/ideal combinations of the original endpoints. -/
theorem retainedSideEndpoints_norm_lt_one (j : Fin (dirichletVertices Γ o F).card) :
    ‖retainedSideStart Γ o F hD P q δ hq hδ j‖ < 1 ∧
      ‖retainedSideFinish Γ o F hD P q δ hq hδ j‖ < 1 := by
  constructor
  · unfold retainedSideStart
    split_ifs with hj
    · exact klein_norm_lt_one _
    · exact (dirichletVertices_norm_le_one Γ hf o F hD _
        (dirichletVertexEnumeration Γ o F hD j).2).lt_of_ne hj
  · unfold retainedSideFinish
    split_ifs with hk
    · exact klein_norm_lt_one _
    · exact (dirichletVertices_norm_le_one Γ hf o F hD _
        (dirichletVertexEnumeration Γ o F hD _).2).lt_of_ne hk

include hf hpole hhigh havoid in
/-- The original start position is in [0,1), strictly before the original next vertex. -/
theorem retainedSideStart_parameter (j : Fin (dirichletVertices Γ o F).card) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ retainedSideStart Γ o F hD P q δ hq hδ j =
      AffineMap.lineMap (orderedDirichletVertex Γ o F hD j)
        (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)) s := by
  classical
  by_cases hj : ‖orderedDirichletVertex Γ o F hD j‖ = 1
  · let i : ActualIdealIndex Γ o F hD := ⟨j, hj⟩
    have hmem := (actual_ideal_cut_endpoints Γ hf o F hD i (P i) (q i) δ (hq i) hδ
      (hpole i) (hhigh i) (havoid i)).2.2.1
    rw [openSegment_eq_image_lineMap] at hmem
    obtain ⟨s, hs, he⟩ := hmem
    refine ⟨s, hs.1.le, hs.2, ?_⟩
    simpa only [retainedSideStart, dite_eq_left hj] using he.symm
  · exact ⟨0, le_rfl, by norm_num, by simp only [retainedSideStart, dite_eq_right hj,
      AffineMap.lineMap_apply_zero]⟩

include hf hpole hhigh havoid in
/-- The original finish position is in (0,1], strictly after the original first vertex. -/
theorem retainedSideFinish_parameter (j : Fin (dirichletVertices Γ o F).card) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ retainedSideFinish Γ o F hD P q δ hq hδ j =
      AffineMap.lineMap (orderedDirichletVertex Γ o F hD j)
        (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)) t := by
  classical
  let next := finRotate (dirichletVertices Γ o F).card
  by_cases hk : ‖orderedDirichletVertex Γ o F hD (next j)‖ = 1
  · dsimp only [next] at hk
    let i : ActualIdealIndex Γ o F hD := ⟨next j, hk⟩
    have hmem := (actual_ideal_cut_endpoints Γ hf o F hD i (P i) (q i) δ (hq i) hδ
      (hpole i) (hhigh i) (havoid i)).2.2.2
    change _ ∈ openSegment ℝ (orderedDirichletVertex Γ o F hD (next.symm (next j)))
      (orderedDirichletVertex Γ o F hD (next j)) at hmem
    rw [next.symm_apply_apply, openSegment_eq_image_lineMap] at hmem
    obtain ⟨t, ht, he⟩ := hmem
    refine ⟨t, ht.1, ht.2.le, ?_⟩
    simpa only [retainedSideFinish, dite_eq_left hk] using he.symm
  · dsimp only [next] at hk
    exact ⟨1, by norm_num, le_rfl, by simp only [retainedSideFinish, dite_eq_right hk,
      AffineMap.lineMap_apply_one]⟩

include hf hpole hhigh havoid in
/-- Even with TWO original ideal endpoints, the actual start strictly precedes the
actual finish. This comes from the genuine disjoint closed caps and entire true tails,
not from an input ordering or nondegeneracy field. -/
theorem retainedSideEndpoints_ordered
    (hdisj : Pairwise (fun i k : ActualIdealIndex Γ o F hD => Disjoint
      (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
      (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))
    (j : Fin (dirichletVertices Γ o F).card) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧
      retainedSideStart Γ o F hD P q δ hq hδ j =
        AffineMap.lineMap (orderedDirichletVertex Γ o F hD j)
          (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)) s ∧
      retainedSideFinish Γ o F hD P q δ hq hδ j =
        AffineMap.lineMap (orderedDirichletVertex Γ o F hD j)
          (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)) t := by
  classical
  let p := orderedDirichletVertex Γ o F hD
  let next := finRotate (dirichletVertices Γ o F).card
  obtain ⟨s, hs0, hs1, hs⟩ :=
    retainedSideStart_parameter Γ o F hD P q δ hq hδ hf hpole hhigh havoid j
  obtain ⟨t, ht0, ht1, ht⟩ :=
    retainedSideFinish_parameter Γ o F hD P q δ hq hδ hf hpole hhigh havoid j
  have hab : p j ≠ p (next j) := orderedDirichletVertex_adjacent_ne Γ hf o F hD j
  refine ⟨s, t, hs0, ?_, ht1, hs, ht⟩
  by_cases hj : ‖p j‖ = 1
  · by_cases hk : ‖p (next j)‖ = 1
    · dsimp only [p, next] at hj hk
      let i : ActualIdealIndex Γ o F hD := ⟨j, hj⟩
      let k : ActualIdealIndex Γ o F hD := ⟨next j, hk⟩
      let c := framedHorocyclePoint (P i) (actualHorocycleHeight (q i) δ)
        (actualHorocycleHeight_pos (q i) δ (hq i) hδ) (idealCornerLeft Γ o F hD i (P i))
      let d := framedHorocyclePoint (P k) (actualHorocycleHeight (q k) δ)
        (actualHorocycleHeight_pos (q k) δ (hq k) hδ) (idealCornerRight Γ o F hD k (P k))
      have hstart : retainedSideStart Γ o F hD P q δ hq hδ j = klein c := by
        simp only [retainedSideStart, dite_eq_left hj]; rfl
      have hfinish : retainedSideFinish Γ o F hD P q δ hq hδ j = klein d := by
        simp only [retainedSideFinish, dite_eq_left hk]; rfl
      have htail : segment ℝ (p j) (klein c) ⊆
          actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ) := by
        rw [show p j = _ from hpole i, segment_symm]
        exact framed_closed_tail_subset_cap (P i) _
          (actualHorocycleHeight_pos (q i) δ (hq i) hδ) c (by simp [c])
      have hdCap : klein d ∈ actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ) :=
        subset_closure ⟨d, by simp [d], rfl⟩
      by_contra hn
      have hts : t ≤ s := le_of_not_gt hn
      have hm := (lineMap_mem_subsegment_iff (p j) (p (next j)) hab 0 s t hs0).mpr ⟨ht0.le, hts⟩
      have hcs : AffineMap.lineMap (p j) (p (next j)) s = klein c := hs.symm.trans hstart
      have hdt : AffineMap.lineMap (p j) (p (next j)) t = klein d := ht.symm.trans hfinish
      have hdTail : klein d ∈ segment ℝ (p j) (klein c) := by
        simpa only [AffineMap.lineMap_apply_zero, hcs, hdt] using hm
      have hik : i ≠ k := by
        intro he
        exact hab (congrArg p (congrArg Subtype.val he))
      exact disjoint_left.mp (hdisj hik) (htail hdTail) hdCap
    · dsimp only [p, next] at hk
      have htEq : t = 1 := (AffineMap.lineMap_injective ℝ hab) (by
        simpa only [retainedSideFinish, dite_eq_right hk, AffineMap.lineMap_apply_one]
          using ht.symm)
      rwa [htEq]
  · dsimp only [p] at hj
    have hsEq : s = 0 := (AffineMap.lineMap_injective ℝ hab) (by
      simpa only [retainedSideStart, dite_eq_right hj, AffineMap.lineMap_apply_zero] using hs.symm)
    rwa [hsEq]

end WP.Geometry.HyperbolicDirichlet
