import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.NPSTarget
import Papers.WP.Proof.Geometry.CompactProperContinuity.Functor
import Papers.WP.Proof.Geometry.ProperMeasuredTruncation.Truncation

/-! Continuous fixed-carrier rerooting for the actual pointed measured
topology in Appendix N.2. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace WP.V5.Geometry.ConformalNormal
open WP.V5.MeasuredGeometry
open WP.V5.MeasuredGeometry.CompactProper WP.V5.MeasuredGeometry.CompactGlobal

private def compactReroot (X : ProperPointedMeasured) [CompactSpace X] (p : X) :
    CompactPointedMeasured where
  toPointedMeasured :=
    { Carrier := X
      metric := X.metric
      measurable := X.measurable
      borel := X.borel
      root := p
      measure := X.measure }
  compact := ‹CompactSpace X›
  finite := ⟨show X.measure univ < ⊤ from isCompact_univ.measure_lt_top⟩

private theorem compactReroot_class_lipschitz (X : ProperPointedMeasured) [CompactSpace X] :
    let := compactClassMetric
    LipschitzWith 1 (fun p : X => toCompactGHP (compactReroot X p)) := by
  let := compactClassMetric
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [NNReal.coe_one, one_mul]
  change compactGHPDistance (toCompactGHP (compactReroot X p))
    (toCompactGHP (compactReroot X q)) ≤ dist p q
  let e : compactReroot X p ≃ᵢ compactReroot X q := IsometryEquiv.refl X
  have hMap : (compactReroot X p).measure.map e = (compactReroot X q).measure := Measure.map_id
  have hBound := compact_ghp_le_root_dist_of_measured_isometry
    (compactReroot X p) (compactReroot X q) e hMap
  exact (CompactGHPQuotient.representative_inf_eq (compactReroot X p) (compactReroot X q)).trans_le hBound

/-- Marking a different point in one compact measured source is a
continuous map into the pointed proper GHP quotient. -/
theorem continuous_compact_reroot_toProperGHP (X : ProperPointedMeasured) [CompactSpace X] :
    Continuous (fun p : X => toProperGHP (reroot X p)) := by
  let := compactClassMetric
  have h := continuous_compactToProperClass.comp (compactReroot_class_lipschitz X).continuous
  have hEq : (compactToProperClass ∘ fun p : X => toCompactGHP (compactReroot X p)) =
      (fun p : X => toProperGHP (reroot X p)) := by
    funext p
    rw [Function.comp_apply, compactToProperClass_mk]
    rfl
  rwa [hEq] at h

private theorem contained_reroot_ball_isometry (X : ProperPointedMeasured)
    (r R : ℝ≥0) (p : closedBall X.root (R : ℝ)) (hr : (r : ℝ) + dist p.val X.root ≤ R) :
    RootedMeasuredIsometry (closedBallSpace (reroot X p.val).toPointedMeasured r)
      (closedBallSpace (reroot (X.closedBall R).toProper p).toPointedMeasured r) := by
  let D := closedBall X.root (R : ℝ)
  let A := closedBall p.val (r : ℝ)
  let B : Set D := closedBall p (r : ℝ)
  have hContains : A ⊆ closedBall X.root (R : ℝ) := by
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle z p.val X.root).trans
      ((add_le_add (mem_closedBall.mp hz) le_rfl).trans hr))
  let e : A ≃ᵢ B :=
    { toFun := fun x => ⟨⟨x.val,hContains x.property⟩,x.property⟩
      invFun := fun x => ⟨x.val.val,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := fun _ _ => rfl }
  refine ⟨e,rfl,?_⟩
  change (X.measure.comap (Subtype.val : A → X)).map e =
    (X.measure.comap (Subtype.val : D → X)).comap (Subtype.val : B → D)
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply e.continuous.measurable hS,
    comap_subtype_coe_apply isClosed_closedBall.measurableSet,
    comap_subtype_coe_apply isClosed_closedBall.measurableSet,
    comap_subtype_coe_apply isClosed_closedBall.measurableSet]
  congr 1
  simp only [image_image]
  have hc : (Subtype.val : A → X) = (fun b : B => b.val.val) ∘ e := rfl
  change (Subtype.val : A → X) '' (e ⁻¹' S) = (fun b : B => b.val.val) '' S
  rw [hc, image_comp, image_preimage_eq S e.surjective]

private theorem localGHP_reroot_within_fixed_ball (X : ProperPointedMeasured)
    (L R : ℝ≥0) (p : X.closedBall R) (hp : (L : ℝ) + dist p.val X.root ≤ R) :
    localGHP (reroot X p.val) (reroot (X.closedBall R).toProper p) ≤ Real.exp (-(L : ℝ)) := by
  let Y := reroot X p.val
  let Z := reroot (X.closedBall R).toProper p
  apply WP.V5.MeasuredGeometry.ProperTruncation.capped_exp_tail_le
    (fun r => compactGHP (closedBallSpace Y.toPointedMeasured r)
      (closedBallSpace Z.toPointedMeasured r))
    (WP.V5.MeasuredGeometry.ProperCosts.ball_ghp_measurable Y Z)
  · intro r
    exact compact_ghp_nonneg (Y.closedBall r) (Z.closedBall r)
  · intro r hr
    exact compact_ghp_zero_of_rooted_measured_isometry (Y.closedBall r) (Z.closedBall r)
      (contained_reroot_ball_isometry X r R p ((add_le_add (show (r : ℝ) ≤ L from hr) le_rfl).trans hp))

/-- On a fixed proper measured metric carrier, varying only the
marked point is continuous for the original local pointed GHP metric. -/
theorem continuous_reroot_toProperGHP (X : ProperPointedMeasured) :
    Continuous (fun p : X => toProperGHP (reroot X p)) := by
  let := properClassMetric
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hExp := Real.tendsto_exp_neg_atTop_nhds_zero
  obtain ⟨L, hL, hTail⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hExp.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))).exists
  let K : ℝ≥0 := ⟨L,hL⟩
  let R : ℝ≥0 := K+1
  let Y := reroot X p
  let B := Y.closedBall R
  let pB : B := ⟨p, mem_closedBall_self R.property⟩
  let Z := B.toProper
  let : CompactSpace Z := B.compact
  have hNearby := Metric.continuousAt_iff.mp
    ((continuous_compact_reroot_toProperGHP Z).continuousAt (x := pB))
    (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hNear⟩ := hNearby
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro q hq
  have hq1 : dist q p < 1 := hq.trans_le (min_le_right _ _)
  let qB : B := ⟨q, mem_closedBall.mpr (by
    change dist q p ≤ (R : ℝ)
    change dist q p ≤ L + 1
    linarith)⟩
  have hl : dist (toProperGHP (reroot X q)) (toProperGHP (reroot Z qB)) ≤ Real.exp (-L) := by
    change localGHPDistance _ _ ≤ _
    rw [WP.V5.MeasuredGeometry.ProperZero.properGHP_representative_inf_eq]
    exact localGHP_reroot_within_fixed_ball Y K R qB (by
      change L + dist q p ≤ L + 1
      linarith)
  have hr : dist (toProperGHP (reroot Z pB)) (toProperGHP (reroot X p)) ≤ Real.exp (-L) := by
    rw [dist_comm]
    change localGHPDistance _ _ ≤ _
    rw [WP.V5.MeasuredGeometry.ProperZero.properGHP_representative_inf_eq]
    exact localGHP_reroot_within_fixed_ball Y K R pB (by
      change L + dist p p ≤ L + 1
      simp)
  have hc : dist (toProperGHP (reroot Z qB)) (toProperGHP (reroot Z pB)) < ε / 3 :=
    hNear (hq.trans_le (min_le_left _ _))
  have hTriangle : dist (toProperGHP (reroot X q)) (toProperGHP (reroot X p)) ≤
      dist (toProperGHP (reroot X q)) (toProperGHP (reroot Z qB)) +
        dist (toProperGHP (reroot Z qB)) (toProperGHP (reroot Z pB)) +
        dist (toProperGHP (reroot Z pB)) (toProperGHP (reroot X p)) :=
    (dist_triangle _ (toProperGHP (reroot Z pB)) _).trans
      (add_le_add (dist_triangle _ (toProperGHP (reroot Z qB)) _) le_rfl)
  linarith

/-- Fixed-carrier rerooting is Borel in the exact quotient used by the
deterministic NPS source specification. -/
theorem measurable_reroot_toProperGHP (X : ProperPointedMeasured) :
    Measurable (fun p : X => toProperGHP (reroot X p)) :=
  (continuous_reroot_toProperGHP X).measurable

end WP.V5.Geometry.ConformalNormal
