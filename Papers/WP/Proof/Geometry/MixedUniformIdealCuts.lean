import Papers.WP.Proof.Geometry.MixedIdealCornerStrips
import Papers.WP.Proof.Geometry.ActualIdealTruncation

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.FiniteHalfspaces WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet WP.Geometry.EuclideanConvexFan

variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f)) (c : ℂ) (hc : c ∈ interior (affineRegion f))
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)

/-- Original center, all other original vertices, and all nonincident original closed
sides. This exclusion set is actual geometry, not supplied local-chart data. -/
def mixedIdealForbidden (i : Fin (affineVertices f).card) : Set ℂ :=
  {c} ∪ (⋃ j : {j : Fin (affineVertices f).card // j ≠ i},
    {orderedAffineVertex f c hc j}) ∪
      ⋃ j : {j : Fin (affineVertices f).card //
        j ≠ i ∧ finRotate (affineVertices f).card j ≠ i}, segment ℝ (orderedAffineVertex f c hc j)
        (orderedAffineVertex f c hc (finRotate (affineVertices f).card j))

theorem isClosed_mixedIdealForbidden (i : Fin (affineVertices f).card) : IsClosed
    (mixedIdealForbidden f c hc i) := by
  classical
  apply IsClosed.union (IsClosed.union isClosed_singleton (isClosed_iUnion_of_finite fun _ =>
    isClosed_singleton))
  apply isClosed_iUnion_of_finite
  intro j
  rw [segment_eq_image]
  exact (isCompact_Icc.image ((continuous_const.sub continuous_id).smul continuous_const |>.add
    (continuous_id.smul continuous_const))).isClosed

theorem vertex_notMem_mixedIdealForbidden (i : Fin (affineVertices f).card) :
    orderedAffineVertex f c hc i ∉ mixedIdealForbidden f c hc i := by
  rintro ((hcenterHit | hv) | he)
  · exact orderedAffineVertex_ne_center f c hc i (sub_eq_zero.mpr (mem_singleton_iff.mp hcenterHit))
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hv
    exact j.property (orderedAffineVertex_injective f c hc (mem_singleton_iff.mp hj)).symm
  · obtain ⟨j, hj⟩ := mem_iUnion.mp he
    have hs := (mem_extremePoints_iff_forall_segment.mp
      (orderedAffineVertex_extreme f c hc i)).2
      _ (orderedAffineVertex_extreme f c hc j).1
      _ (orderedAffineVertex_extreme f c hc
        (finRotate (affineVertices f).card j)).1 hj
    rcases hs with hs | hs
    · exact j.property.1 (orderedAffineVertex_injective f c hc hs)
    · exact j.property.2 (orderedAffineVertex_injective f c hc hs)

/-- One positive Euclidean radius separates all actual ideal corners from their actual
forbidden geometry, and gives pairwise disjoint corner neighborhoods. -/
theorem exists_mixed_uniform_ideal_radius :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ i : MixedIdealIndex f c hc,
        ball (orderedAffineVertex f c hc i) (3 * ε) ⊆ (mixedIdealForbidden f c hc i)ᶜ) ∧
      Pairwise (fun i j : MixedIdealIndex f c hc => Disjoint
        (ball (orderedAffineVertex f c hc i) ε)
        (ball (orderedAffineVertex f c hc j) ε)) := by
  classical
  have he (i : MixedIdealIndex f c hc) : ∃ r : ℝ, 0 < r ∧
      ball (orderedAffineVertex f c hc i) r ⊆ (mixedIdealForbidden f c hc i)ᶜ :=
    Metric.mem_nhds_iff.mp ((isClosed_mixedIdealForbidden f c hc i).isOpen_compl.mem_nhds
      (vertex_notMem_mixedIdealForbidden f c hc i))
  choose r hr hs using he
  obtain ⟨ε, hε, hsmall⟩ := exists_uniform_positive_bound (fun i => r i / 3)
    (fun i => div_pos (hr i) (by norm_num))
  have hsub (i : MixedIdealIndex f c hc) :
      ball (orderedAffineVertex f c hc i) (3 * ε) ⊆ (mixedIdealForbidden f c hc i)ᶜ := by
    exact (ball_subset_ball (by have := hsmall i; linarith)).trans (hs i)
  refine ⟨ε, hε, hsub, fun i j hij => ?_⟩
  apply disjoint_left.mpr
  intro x hxi hxj
  have hdist : dist (orderedAffineVertex f c hc j)
      (orderedAffineVertex f c hc i) < 3 * ε := by
    have := dist_triangle (orderedAffineVertex f c hc j) x
      (orderedAffineVertex f c hc i)
    rw [dist_comm (orderedAffineVertex f c hc j) x] at this
    have hi := mem_ball.mp hxi
    have hj := mem_ball.mp hxj
    linarith
  apply hsub i hdist
  exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j.val, fun he => hij (Subtype.ext he.symm)⟩,
    mem_singleton _⟩))

include hcompact hsub in
/-- Genuine mixed-polygon cuts at a positive depth below ANY supplied bound.
All strip thresholds and cap separation are produced, including the empty-ideal case. -/
theorem exists_mixed_uniform_ideal_cuts
    (P : MixedIdealIndex f c hc → SL(2, ℝ)) (q : MixedIdealIndex f c hc → ℝ)
    (hq : ∀ i, q i ≠ 0) (hpole : ∀ i : MixedIdealIndex f c hc,
      orderedAffineVertex f c hc i = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i))
        Complex.I) (σ : ℝ) (hσ : 0 < σ) :
    ∃ Y : MixedIdealIndex f c hc → ℝ,
      (∀ i, 0 < Y i ∧ mixedIdealLeft f c hc i (P i) < mixedIdealRight f c hc i (P i) ∧
        ∀ x : ℍ, Y i < ((P i)⁻¹ • x).im →
          (klein x ∈ affineRegion f ↔
            mixedIdealLeft f c hc i (P i) ≤ ((P i)⁻¹ • x).re ∧
              ((P i)⁻¹ • x).re ≤ mixedIdealRight f c hc i (P i))) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < σ ∧ δ < 1 / 8 ∧
        (∀ i, Y i < actualHorocycleHeight (q i) δ) ∧
        (∀ i, ∀ x : ℍ, actualHorocycleHeight (q i) δ ≤ ((P i)⁻¹ • x).im →
          (klein x ∈ affineRegion f ↔
            mixedIdealLeft f c hc i (P i) ≤ ((P i)⁻¹ • x).re ∧
              ((P i)⁻¹ • x).re ≤ mixedIdealRight f c hc i (P i))) ∧
        (∀ i, Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
          (mixedIdealForbidden f c hc i)) ∧
        Pairwise (fun i j =>
          Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
            (actualClosedCuspCap (P j) (actualHorocycleHeight (q j) δ))) := by
  classical
  have hs (i : MixedIdealIndex f c hc) :=
    exists_mixed_ideal_corner_high_strip f hcompact c hc hsub i (P i) (hpole i)
  choose Y hY hstrip using fun i => (hs i).2
  obtain ⟨ε, hε, havoid, hdisj⟩ := exists_mixed_uniform_ideal_radius f c hc
  choose H hH hcap using fun i => exists_height_closed_cap_subset (P i) ε hε
  obtain ⟨E, hE, hEe, hhigh⟩ := exists_uniform_horocycle_depth q (fun i => max (Y i) (H i))
    hq (fun i => lt_max_of_lt_left (hY i))
  let δ := min σ E / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδσ : δ < σ := by dsimp [δ]; linarith [min_le_left σ E]
  have hδE : δ < E := by dsimp [δ]; linarith [min_le_right σ E]
  have hheight (i) : actualHorocycleHeight (q i) E ≤ actualHorocycleHeight (q i) δ :=
    actualHorocycleHeight_le_of_depth_le (q i) hδ hδE.le
  have hcCap (i : MixedIdealIndex f c hc) :
      actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ) ⊆
        ball (orderedAffineVertex f c hc i) ε := by
    rw [hpole i]
    exact hcap i _ (((le_max_right _ _).trans_lt (hhigh i)).trans_le (hheight i))
  have hh (i) : Y i < actualHorocycleHeight (q i) δ :=
    ((le_max_left _ _).trans_lt (hhigh i)).trans_le (hheight i)
  refine ⟨Y, (fun i => ⟨hY i, (hs i).1, hstrip i⟩), δ, hδ, hδσ,
    hδE.trans hEe, hh, (fun i x hx => hstrip i x ((hh i).trans_le hx)), ?_, ?_⟩
  · intro i
    exact disjoint_left.mpr fun x hx hxF => havoid i
      ((ball_subset_ball (by linarith)) (hcCap i hx)) hxF
  · intro i j hij
    exact (hdisj hij).mono (hcCap i) (hcCap j)

end WP.Geometry.HyperbolicModel.ConvexDomain
