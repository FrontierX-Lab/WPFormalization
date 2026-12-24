import Papers.WP.Proof.Geometry.MixedIdealCutEndpoints

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.FiniteHalfspaces WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicCusps WP.Geometry.RetainedSides

variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (c : ℂ) (hc : c ∈ interior (affineRegion f))
variable (P : MixedIdealIndex f c hc → SL(2, ℝ)) (q : MixedIdealIndex f c hc → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ)

/-- Actual start of the retained original directed side: finite original vertex, or
its true NEXT/left cusp cut. There is no constant corner piece at a finite vertex. -/
def mixedRetainedSideStart (j : Fin (affineVertices f).card) : ℂ :=
  if hj : ‖orderedAffineVertex f c hc j‖ = 1 then
    let i : MixedIdealIndex f c hc := ⟨j, hj⟩
    klein (framedHorocyclePoint (P i) (actualHorocycleHeight (q i) δ)
      (actualHorocycleHeight_pos (q i) δ (hq i) hδ) (mixedIdealLeft f c hc j (P i)))
  else orderedAffineVertex f c hc j

/-- Actual finish of the same side: finite original next vertex, or the true
PREVIOUS/right cusp cut at that next ideal corner. -/
def mixedRetainedSideFinish (j : Fin (affineVertices f).card) : ℂ :=
  if hk : ‖orderedAffineVertex f c hc (finRotate (affineVertices f).card j)‖ = 1 then
    let i : MixedIdealIndex f c hc := ⟨finRotate (affineVertices f).card j, hk⟩
    klein (framedHorocyclePoint (P i) (actualHorocycleHeight (q i) δ)
      (actualHorocycleHeight_pos (q i) δ (hq i) hδ) (mixedIdealRight f c hc i (P i)))
  else orderedAffineVertex f c hc (finRotate (affineVertices f).card j)

variable (hcompact : IsCompact (affineRegion f))
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
variable (hpole : ∀ i : MixedIdealIndex f c hc, orderedAffineVertex f c hc i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
variable (hstrip : ∀ i : MixedIdealIndex f c hc, ∀ x : ℍ,
  actualHorocycleHeight (q i) δ ≤ ((P i)⁻¹ • x).im →
    (klein x ∈ affineRegion f ↔ mixedIdealLeft f c hc i (P i) ≤ ((P i)⁻¹ • x).re ∧
      ((P i)⁻¹ • x).re ≤ mixedIdealRight f c hc i (P i)))
variable (havoid : ∀ i : MixedIdealIndex f c hc,
  Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
    (mixedIdealForbidden f c hc i))

include hsub in
/-- Both ACTUAL retained endpoints are finite upper-half-plane Klein points, including
all four finite/ideal combinations of the original endpoints. -/
theorem mixedRetainedSideEndpoints_norm_lt_one (j : Fin (affineVertices f).card) :
    ‖mixedRetainedSideStart f c hc P q δ hq hδ j‖ < 1 ∧
      ‖mixedRetainedSideFinish f c hc P q δ hq hδ j‖ < 1 := by
  constructor
  · unfold mixedRetainedSideStart
    split_ifs with hj
    · exact klein_norm_lt_one _
    · exact (show ‖orderedAffineVertex f c hc j‖ ≤ 1 from by
        simpa only [mem_closedBall, dist_zero_right] using
          hsub (orderedAffineVertex_extreme f c hc j).1).lt_of_ne hj
  · unfold mixedRetainedSideFinish
    split_ifs with hk
    · exact klein_norm_lt_one _
    · exact (show ‖orderedAffineVertex f c hc _‖ ≤ 1 from by
        simpa only [mem_closedBall, dist_zero_right] using
          hsub (orderedAffineVertex_extreme f c hc _).1).lt_of_ne hk

include hcompact hsub hpole hstrip havoid in
/-- The original start position is in [0,1), strictly before the original next vertex. -/
theorem mixedRetainedSideStart_parameter (j : Fin (affineVertices f).card) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ mixedRetainedSideStart f c hc P q δ hq hδ j =
      AffineMap.lineMap (orderedAffineVertex f c hc j)
        (orderedAffineVertex f c hc (finRotate (affineVertices f).card j)) s := by
  classical
  by_cases hj : ‖orderedAffineVertex f c hc j‖ = 1
  · let i : MixedIdealIndex f c hc := ⟨j, hj⟩
    have hmem := (mixed_ideal_cut_endpoints f hcompact c hc hsub i (P i) (q i) δ (hq i) hδ
      (hpole i) (hstrip i) (havoid i)).2.2.1
    rw [openSegment_eq_image_lineMap] at hmem
    obtain ⟨s, hs, he⟩ := hmem
    refine ⟨s, hs.1.le, hs.2, ?_⟩
    simpa only [mixedRetainedSideStart, dite_eq_left hj] using he.symm
  · exact ⟨0, le_rfl, by norm_num, by simp only [mixedRetainedSideStart, dite_eq_right hj,
      AffineMap.lineMap_apply_zero]⟩

include hcompact hsub hpole hstrip havoid in
/-- The original finish position is in (0,1], strictly after the original first vertex. -/
theorem mixedRetainedSideFinish_parameter (j : Fin (affineVertices f).card) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ mixedRetainedSideFinish f c hc P q δ hq hδ j =
      AffineMap.lineMap (orderedAffineVertex f c hc j)
        (orderedAffineVertex f c hc (finRotate (affineVertices f).card j)) t := by
  classical
  let next := finRotate (affineVertices f).card
  by_cases hk : ‖orderedAffineVertex f c hc (next j)‖ = 1
  · dsimp only [next] at hk
    let i : MixedIdealIndex f c hc := ⟨next j, hk⟩
    have hmem := (mixed_ideal_cut_endpoints f hcompact c hc hsub i (P i) (q i) δ (hq i) hδ
      (hpole i) (hstrip i) (havoid i)).2.2.2
    change _ ∈ openSegment ℝ (orderedAffineVertex f c hc (next.symm (next j)))
      (orderedAffineVertex f c hc (next j)) at hmem
    rw [next.symm_apply_apply, openSegment_eq_image_lineMap] at hmem
    obtain ⟨t, ht, he⟩ := hmem
    refine ⟨t, ht.1, ht.2.le, ?_⟩
    simpa only [mixedRetainedSideFinish, dite_eq_left hk] using he.symm
  · dsimp only [next] at hk
    exact ⟨1, by norm_num, le_rfl, by simp only [mixedRetainedSideFinish, dite_eq_right hk,
      AffineMap.lineMap_apply_one]⟩

include hcompact hsub hpole hstrip havoid in
/-- Even with TWO original ideal endpoints, the actual start strictly precedes the
actual finish. This comes from the genuine disjoint closed caps and entire true tails,
not from an input ordering or nondegeneracy field. -/
theorem mixedRetainedSideEndpoints_ordered
    (hdisj : Pairwise (fun i k : MixedIdealIndex f c hc => Disjoint
      (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
      (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))
    (j : Fin (affineVertices f).card) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧
      mixedRetainedSideStart f c hc P q δ hq hδ j =
        AffineMap.lineMap (orderedAffineVertex f c hc j)
          (orderedAffineVertex f c hc (finRotate (affineVertices f).card j)) s ∧
      mixedRetainedSideFinish f c hc P q δ hq hδ j =
        AffineMap.lineMap (orderedAffineVertex f c hc j)
          (orderedAffineVertex f c hc (finRotate (affineVertices f).card j)) t := by
  classical
  let p := orderedAffineVertex f c hc
  let next := finRotate (affineVertices f).card
  obtain ⟨s, hs0, hs1, hs⟩ :=
    mixedRetainedSideStart_parameter f c hc P q δ hq hδ hcompact hsub hpole hstrip havoid j
  obtain ⟨t, ht0, ht1, ht⟩ :=
    mixedRetainedSideFinish_parameter f c hc P q δ hq hδ hcompact hsub hpole hstrip havoid j
  have hab : p j ≠ p (next j) := orderedAffineVertex_adjacent_ne f hcompact c hc j
  refine ⟨s, t, hs0, ?_, ht1, hs, ht⟩
  by_cases hj : ‖p j‖ = 1
  · by_cases hk : ‖p (next j)‖ = 1
    · dsimp only [p, next] at hj hk
      let i : MixedIdealIndex f c hc := ⟨j, hj⟩
      let k : MixedIdealIndex f c hc := ⟨next j, hk⟩
      let cutA := framedHorocyclePoint (P i) (actualHorocycleHeight (q i) δ)
        (actualHorocycleHeight_pos (q i) δ (hq i) hδ) (mixedIdealLeft f c hc i (P i))
      let d := framedHorocyclePoint (P k) (actualHorocycleHeight (q k) δ)
        (actualHorocycleHeight_pos (q k) δ (hq k) hδ) (mixedIdealRight f c hc k (P k))
      have hstart : mixedRetainedSideStart f c hc P q δ hq hδ j = klein cutA := by
        simp only [mixedRetainedSideStart, dite_eq_left hj]; rfl
      have hfinish : mixedRetainedSideFinish f c hc P q δ hq hδ j = klein d := by
        simp only [mixedRetainedSideFinish, dite_eq_left hk]; rfl
      have htail : segment ℝ (p j) (klein cutA) ⊆
          actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ) := by
        rw [show p j = _ from hpole i, segment_symm]
        exact framed_closed_tail_subset_cap (P i) _
          (actualHorocycleHeight_pos (q i) δ (hq i) hδ) cutA (by simp [cutA])
      have hdCap : klein d ∈ actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ) :=
        subset_closure ⟨d, by simp [d], rfl⟩
      by_contra hn
      have hts : t ≤ s := le_of_not_gt hn
      have hm := (lineMap_mem_subsegment_iff (p j) (p (next j)) hab 0 s t hs0).mpr ⟨ht0.le, hts⟩
      have hcs : AffineMap.lineMap (p j) (p (next j)) s = klein cutA := hs.symm.trans hstart
      have hdt : AffineMap.lineMap (p j) (p (next j)) t = klein d := ht.symm.trans hfinish
      have hdTail : klein d ∈ segment ℝ (p j) (klein cutA) := by
        simpa only [AffineMap.lineMap_apply_zero, hcs, hdt] using hm
      have hik : i ≠ k := by
        intro he
        exact hab (congrArg p (congrArg Subtype.val he))
      exact disjoint_left.mp (hdisj hik) (htail hdTail) hdCap
    · dsimp only [p, next] at hk
      have htEq : t = 1 := (AffineMap.lineMap_injective ℝ hab) (by
        simpa only [mixedRetainedSideFinish, dite_eq_right hk, AffineMap.lineMap_apply_one]
          using ht.symm)
      rwa [htEq]
  · dsimp only [p] at hj
    have hsEq : s = 0 := (AffineMap.lineMap_injective ℝ hab) (by
      simpa only [mixedRetainedSideStart, dite_eq_right hj, AffineMap.lineMap_apply_zero] using
          hs.symm)
    rwa [hsEq]


end WP.Geometry.HyperbolicModel.ConvexDomain
