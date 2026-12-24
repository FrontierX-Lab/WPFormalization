import Papers.WP.Proof.Topology.ActualFiniteCutGlobalLabels

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge ConvexDomain Axial
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

/-- A genuine strict side meets every ball at a point of its affine boundary. -/
theorem strict_side_meets_ball (f : ℂ →ᴬ[ℝ] ℝ) (x v : ℂ)
    (hx : f x = 0) (hv : f v < 0) (r : ℝ) (hr : 0 < r) :
    ∃ w ∈ ball x r, f w < 0 := by
  have hlarge : v ∈ ball x (dist v x + 1) := by
    rw [mem_ball]
    linarith
  have hcl : x ∈ closure {w | f w < 0} := closure_mono inter_subset_right
    (weak_halfball_subset_closure_strict f v x (dist v x + 1) hlarge hv
      ⟨mem_ball_self (by positivity), hx.le⟩)
  obtain ⟨w, hw, hfw⟩ := mem_closure_iff.mp hcl (ball x r) isOpen_ball (mem_ball_self hr)
  exact ⟨w, hw, hfw⟩

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

include hs hd in
/-- Both original signed sides have an actual adjacent chamber with the whole line in its
frontier. The sign and the original line are retained in the conclusion. -/
theorem exists_adjacent_signed_chamber (c : Classes.Primitive Δ) (hc : c ∈ F) (b : Bool) :
    ∃ z ∈ cutOpen Δ F, cutLiftSide Δ z c 1 = b ∧
      axisLift Δ c 1 ⊆ frontier (pieceDomain Δ F z) := by
  let P := liftFrame Δ c 1
  let x := conjugateAxis P 0
  have hxL : x ∈ axisLift Δ c 1 := (axisLift_eq_normalized Δ c 1).symm ▸ mem_range_self 0
  obtain ⟨R, hR, he⟩ := cut_line_neighborhood Δ F hs hd (axisLift Δ c 1)
    ⟨c, hc, 1, rfl⟩ x hxL
  have hopen := klein_chart_openEmbedding.isOpenMap (ball x R) isOpen_ball
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hopen.mem_nhds ⟨x, mem_ball_self hR, rfl⟩)
  let f₀ := boundaryAxisAffine P
  let f := if b then f₀ else -f₀
  let q : ℍ := if b then ⟨⟨-1, 1⟩, by norm_num⟩ else ⟨⟨1, 1⟩, by norm_num⟩
  have hxzero : f (klein x) = 0 := by
    have hzero : f₀ (klein x) = 0 :=
      (boundaryAxisAffine_zero_iff P x).mpr (mem_range_self 0)
    cases b <;> simp [f, hzero]
  have hqneg : f (klein (P • q)) < 0 := by
    cases b
    · change -boundaryAxisAffine P
        (klein (P • (⟨⟨1, 1⟩, by norm_num⟩ : ℍ))) < 0
      rw [neg_lt_zero, boundaryAffine_pos_iff]
      simp
    · change boundaryAxisAffine P
        (klein (P • (⟨⟨-1, 1⟩, by norm_num⟩ : ℍ))) < 0
      rw [boundaryAffine_neg_iff]
      simp
  obtain ⟨v, hvB, hvf⟩ := strict_side_meets_ball f (klein x) (klein (P • q))
    hxzero hqneg r hr
  obtain ⟨z, hzB, hzv⟩ := hball hvB
  let A := ball (klein x) r ∩ {w | f w < 0}
  have hzA : klein z ∈ A := ⟨hzv ▸ hvB, hzv ▸ hvf⟩
  have hArange : A ⊆ range klein := fun _ hw => image_subset_range _ _ (hball hw.1)
  have hpre : IsPreconnected (klein ⁻¹' A) :=
    ((convex_ball _ _).inter ((convex_Iio (0 : ℝ)).affine_preimage f.toAffineMap)).isPreconnected
      |>.preimage_of_isOpenMap klein_injective klein_chart_openEmbedding.isOpenMap hArange
  have hsub : klein ⁻¹' A ⊆ cutOpen Δ F := by
    intro y hy hycut
    obtain ⟨w, hw, hwy⟩ := hball hy.1
    have hwye : w = y := klein_injective hwy
    subst w
    have hyL := (he.subset ⟨hw, hycut⟩).2
    have hfzero : f (klein y) = 0 := by
      have hzero : f₀ (klein y) = 0 :=
        (boundaryAxisAffine_zero_iff P y).mpr ((axisLift_eq_normalized Δ c 1) ▸ hyL)
      cases b <;> simp [f, hzero]
    exact (ne_of_lt hy.2) hfzero
  have hz : z ∈ cutOpen Δ F := hsub hzA
  have hAimage : A ⊆ klein '' cutComponent Δ F z := by
    intro w hw
    obtain ⟨y, _, hy⟩ := hball hw.1
    refine ⟨y, hpre.subset_connectedComponentIn hzA hsub ?_, hy⟩
    change klein y ∈ A
    rwa [hy]
  have hxC : x ∈ pieceDomain Δ F z := by
    rw [pieceDomain_eq_preimage_klein_closure]
    exact closure_mono hAimage
      (weak_halfball_subset_closure_strict f (klein z) (klein x) r hzA.1 hzA.2
        ⟨mem_ball_self hr, hxzero.le⟩)
  have hxF : x ∈ frontier (pieceDomain Δ F z) := by
    apply (mem_frontier_iff_notMem_interior hxC).mpr
    intro hxi
    rw [pieceDomain_interior_eq_component Δ F z hz] at hxi
    have hxcut : x ∈ upstairsCut Δ F :=
      (he.symm.subset ⟨mem_ball_self hR, hxL⟩).2
    exact cutComponent_subset Δ F z hxi hxcut
  refine ⟨z, hz, ?_, cut_lift_whole_frontier Δ F hs hd z hz c hc 1 x hxL hxF⟩
  have hzf : f (klein z) < 0 := hzA.2
  cases b
  · have hp : 0 < f₀ (klein z) := by simpa only [f, Bool.false_eq_true, ite_false,
      ContinuousAffineMap.neg_apply, neg_lt_zero] using hzf
    simp only [cutLiftSide, decide_eq_false_iff_not]
    exact not_lt_of_gt hp
  · have hn : f₀ (klein z) < 0 := by simpa only [f, ite_true] using hzf
    simpa only [cutLiftSide, decide_eq_true_eq] using hn

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
