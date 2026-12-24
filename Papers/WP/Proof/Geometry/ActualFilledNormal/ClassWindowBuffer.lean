import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassShallowRoot
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassConformal

/-! Exact original buffer radius for the actual filled surfaces of arbitrary
area, retaining complete stock disks for the old cap tails it meets. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Spectral.CuspDisk WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspRelative
open WP.V5.Spectral.FilledCapWeight WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.PlanarCutoffs
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Each real closed cap fits in a ball of a universal radius about its
actual added point in the intrinsic filled metric. -/
theorem group_closed_cap_radius_uniform :
    ∃ D : ℝ, 0 < D ∧ ∀ (G : Subgroup SL(2,ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ],
      ∀ (c : ParabolicCuspClass G) (x : FilledPoint G), x ∈ bufferedClosedCap G normInnerCut c →
        letI := groupMetric G
        dist (newPoint G c) x ≤ D := by
  obtain ⟨m,M,hm,hM,hB⟩ := fixed_centerWeight_bounds
  let R := capRadius
  have hR : R < fillRadius := cuspDiskRadius_strictMono normInnerCut_pos normInnerCut_lt_fillCut
  refine ⟨Real.sqrt M*R,mul_pos (Real.sqrt_pos.mpr hM) capRadius_positive,?_⟩
  intro G iD iF c x hx
  let : DiscreteTopology G := iD
  let : IsCancelSMul G ℍ := iF
  let := groupMetric G
  let p := newPoint G c
  rw [groupClosedCap_eq_range G c] at hx
  obtain ⟨z,hz⟩ := hx
  have hr : ‖z.val‖ ≤ R := z.property
  have hzq : (chartAt ℂ p).symm z.val = x := by
    change (centerFilledChart G c).symm z.val = _
    rw [centerFilledChart_symm_apply G c z.val (hr.trans_lt hR)]
    exact hz
  have hZero : (chartAt ℂ p).symm 0 = p := by
    change (centerFilledChart G c).symm 0 = _
    rw [centerFilledChart_symm_apply G c 0]
    · simp [centerChart,p]
    · simpa only [norm_zero] using cuspDiskRadius_pos fillCut
  have hDom (w : ℂ) (hw : w ∈ closedBall (0:ℂ) R) : w ∈ (chartAt ℂ p).target := by
    change w ∈ (centerFilledChart G c).target
    rw [centerFilledChart_target]
    exact (by simpa only [mem_closedBall,dist_zero_right] using hw : ‖w‖ ≤ R).trans_lt hR
  have hW (w : ℂ) (hw : w ∈ closedBall (0:ℂ) R) : groupPointCoefficient G p w ≤ M :=
    (hB w ((by simpa only [mem_closedBall,dist_zero_right] using hw : ‖w‖ ≤ R).trans hR.le)).2
  have he := group_intrinsicEDist_le_chart_chord G p 0 z.val R M hDom hW
    (by simpa only [mem_closedBall,dist_zero_right] using hr)
  rw [hZero,hzq,← groupMetric_edist G,edist_dist,sub_zero] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp he
    |>.trans (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _))

theorem retainedFilledCarrier_mono {K L : Set (OrbitSurface Γ)} (h : K ⊆ L) :
    retainedFilledCarrier Γ K ⊆ retainedFilledCarrier Γ L := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl (image_mono h hx)
  · obtain ⟨c,hc⟩ := mem_iUnion.mp hx
    obtain ⟨hmeet,hcap⟩ := mem_iUnion.mp hc
    obtain ⟨z,hzT,hzK⟩ := hmeet
    exact Or.inr (mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨⟨z,hzT,h hzK⟩,hcap⟩⟩)

/-- One old radius of the paper's form works uniformly for the genuine
filled buffer of every shallow root, with any number of original cusps. -/
theorem group_filled_buffer_inside_shallow_old_window :
    ∃ D C₁ : ℝ, 0 < D ∧ 0 < C₁ ∧
      ∀ (G : Subgroup SL(2,ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ],
      ∀ (p : OrbitSurface G) (τ R : ℝ), 0 ≤ τ → 0 ≤ R → p ∈ groupRootDepthCore G τ →
        letI := groupMetric G
        ball (oldPoint G p) (3*R+1) ⊆
          retainedFilledCarrier G (ball p (τ+C₁*(R+D+1))) := by
  obtain ⟨r,hr,hCap⟩ := group_closed_cap_radius_uniform
  obtain ⟨C,hC,hCore⟩ := group_closedBall_cover_of_core
  refine ⟨2*r,3*C+1,by positivity,by positivity,?_⟩
  intro G iD iF p τ R hτ hR hp
  let : DiscreteTopology G := iD
  let : IsCancelSMul G ℍ := iF
  let := groupMetric G
  obtain ⟨p₀,hp₀,hOld,hCases⟩ := group_shallow_old_root_has_core_point G p hτ hp
  have hMove : dist (oldPoint G p₀) (oldPoint G p) ≤ 2*r := by
    rcases hCases with rfl | ⟨c,hpCap,hp₀Cap⟩
    · rw [dist_self]
      positivity
    · have hMove := dist_triangle (oldPoint G p₀) (newPoint G c) (oldPoint G p)
      rw [dist_comm (oldPoint G p₀) (newPoint G c)] at hMove
      have hA := hCap G c (oldPoint G p) (Or.inl ⟨p,hpCap,rfl⟩)
      have hB := hCap G c (oldPoint G p₀) (Or.inl ⟨p₀,hp₀Cap,rfl⟩)
      exact hMove.trans (by linarith)
  let S := 3*R+1+2*r
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hNew : ball (oldPoint G p) (3*R+1) ⊆ closedBall (oldPoint G p₀) S := by
    intro y hy
    apply mem_closedBall.mpr
    have hTri := dist_triangle y (oldPoint G p) (oldPoint G p₀)
    rw [dist_comm (oldPoint G p) (oldPoint G p₀)] at hTri
    exact hTri.trans (add_le_add (mem_ball.mp hy).le hMove)
  have hOldIncl : closedBall p₀ (C*(max 0 S+1)) ⊆ ball p (τ+(3*C+1)*(R+2*r+1)) := by
    intro q hq
    apply mem_ball.mpr
    have hDist := (dist_triangle q p₀ p).trans (add_le_add (mem_closedBall.mp hq)
      (by simpa only [dist_comm] using hOld))
    apply hDist.trans_lt
    rw [max_eq_right hS]
    dsimp only [S]
    nlinarith [mul_nonneg hC.le hr.le,mul_nonneg hC.le hR]
  exact hNew.trans ((hCore G p₀ hp₀ S).trans (retainedFilledCarrier_mono G hOldIncl))

/-- Exact restriction of the original filled ball, its ambient pair
distances and its area to the retained original old observation. -/
theorem group_filled_ball_preserved_in_shallow_old_window :
    ∃ D C₁ : ℝ, 0 < D ∧ 0 < C₁ ∧
      ∀ (G : Subgroup SL(2,ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ],
      ∀ (p : OrbitSurface G) (τ R : ℝ), 0 ≤ τ → 0 ≤ R → p ∈ groupRootDepthCore G τ →
        let X := groupPointed G (oldPoint G p)
        letI : MetricSpace X := X.metric
        let U : Set X := retainedFilledCarrier G (ball p (τ+C₁*(R+D+1)))
        let B := {x : X | intrinsicEDistWithin (groupActualWeight G) U X.root x ≤ ENNReal.ofReal R}
        B = closedBall X.root R ∧
          (∀ x ∈ B, ∀ y ∈ B,
            intrinsicEDistWithin (groupActualWeight G) U x y = ENNReal.ofReal (dist x y)) ∧
          (X.measure.restrict U).restrict B = X.measure.restrict (closedBall X.root R) := by
  obtain ⟨D,C₁,hD,hC,hCover⟩ := group_filled_buffer_inside_shallow_old_window
  refine ⟨D,C₁,hD,hC,?_⟩
  intro G iD iF p τ R hτ hR hp X U B
  let : DiscreteTopology G := iD
  let : IsCancelSMul G ℍ := iF
  let := X.metric
  let := X.measurable
  let := X.borel
  let F := groupConformalRealization G (oldPoint G p)
  have hU : ball X.root (3*R+1) ⊆ U := hCover G p τ R hτ hR hp
  obtain ⟨hSet,hPair⟩ := closedBall_eq_intrinsicWithin_and_same_pair_dist
    X F X.root U hR zero_lt_one hU
  change B = closedBall X.root R at hSet
  refine ⟨hSet,?_ ,?_⟩
  · rw [hSet]
    exact hPair
  · rw [hSet]
    have hSmall : closedBall X.root R ⊆ U :=
      (closedBall_subset_ball (by linarith)).trans hU
    rw [Measure.restrict_restrict isClosed_closedBall.measurableSet,inter_eq_left.mpr hSmall]

end WP.V5.Spectral.ActualFilledNormal
