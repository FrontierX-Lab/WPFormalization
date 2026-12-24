import Papers.WP.Proof.Geometry.CompactProperContinuity.UniformBalls
import Papers.WP.Proof.Geometry.CompactProperContinuity.CommonCost
import Papers.WP.Proof.Geometry.CompactBallRestriction.ShellLimit
import Papers.WP.Proof.Geometry.CompactBallRestriction.Convergence

/-! Ball restriction at a genuine geometric inward-density radius. Geometry
and the limiting null sphere are separate conditions, derived a.e. below. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace WP.V5.MeasuredGeometry.CompactGlobal
open WP.V5.MeasuredGeometry.CompactBallRestriction

theorem ball_images_hausdorff_le_of_margins (X Y : CompactPointedMeasured)
    (m : MetricSpace (X ⊕ Y)) (hm : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m)
    (r δ η δi δo : ℝ) (hδ : 0 < δ) (hη : 0 < η) (hδi : δ ≤ δi) (hδo : δ ≤ δo)
    (hin : ∀ y ∈ closedBall Y.root r, ∃ y' : Y, dist y' Y.root ≤ r-2*δi ∧ dist y y' < η)
    (hout : closedBall Y.root (r+2*δo) ⊆ thickening η (closedBall Y.root r))
    (hroot : letI := m; dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) ≤ δ)
    (hH : letI := m; hausdorffDist (range (Sum.inl : X → X ⊕ Y))
      (range (Sum.inr : Y → X ⊕ Y)) < δ) :
    letI := m; hausdorffDist ((Sum.inl : X → X ⊕ Y) '' closedBall X.root r)
      ((Sum.inr : Y → X ⊕ Y) '' closedBall Y.root r) ≤ η+δ := by
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  obtain ⟨iX,iY⟩ := hm
  have cX : IsCompact (range (Sum.inl : X → X ⊕ Y)) := by
    simpa only [image_univ] using isCompact_univ.image iX.continuous
  have cY : IsCompact (range (Sum.inr : Y → X ⊕ Y)) := by
    simpa only [image_univ] using isCompact_univ.image iY.continuous
  have hfin : hausdorffEDist (range (Sum.inl : X → X ⊕ Y))
      (range (Sum.inr : Y → X ⊕ Y)) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded
      ⟨_,X.root,rfl⟩ ⟨_,Y.root,rfl⟩ cX.isBounded cY.isBounded
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨x,hx,rfl⟩
    have hxWhole : (Sum.inl x : X ⊕ Y) ∈ range (Sum.inl : X → X ⊕ Y) := ⟨x,rfl⟩
    obtain ⟨_,⟨y,rfl⟩,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hxWhole hH hfin
    have hy : y ∈ closedBall Y.root (r+2*δo) := by
      have h1 := dist_triangle (Sum.inr y : X ⊕ Y) (Sum.inl x) (Sum.inr Y.root)
      have h2 := dist_triangle (Sum.inl x : X ⊕ Y) (Sum.inl X.root) (Sum.inr Y.root)
      rw [iY.dist_eq,dist_comm (Sum.inr y)] at h1
      rw [iX.dist_eq] at h2
      change dist x X.root ≤ r at hx
      change dist y Y.root ≤ r+2*δo
      linarith
    obtain ⟨y',hy',hyy'⟩ := mem_thickening_iff.mp (hout hy)
    refine ⟨Sum.inr y',⟨y',hy',rfl⟩,?_⟩
    have ht := dist_triangle (Sum.inl x : X ⊕ Y) (Sum.inr y) (Sum.inr y')
    rw [iY.dist_eq] at ht
    linarith
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨y',hy',hyy'⟩ := hin y hy
    have hyWhole : (Sum.inr y' : X ⊕ Y) ∈ range (Sum.inr : Y → X ⊕ Y) := ⟨y',rfl⟩
    obtain ⟨_,⟨x,rfl⟩,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hyWhole hH hfin
    have hx : x ∈ closedBall X.root r := by
      have h1 := dist_triangle (Sum.inl x : X ⊕ Y) (Sum.inr y') (Sum.inl X.root)
      have h2 := dist_triangle (Sum.inr y' : X ⊕ Y) (Sum.inr Y.root) (Sum.inl X.root)
      rw [iX.dist_eq] at h1
      rw [iY.dist_eq,dist_comm (Sum.inr Y.root)] at h2
      change dist x X.root ≤ r
      linarith
    refine ⟨Sum.inl x,⟨x,hx,rfl⟩,?_⟩
    have ht := dist_triangle (Sum.inr y : X ⊕ Y) (Sum.inr y') (Sum.inl x)
    rw [iY.dist_eq,dist_comm (Sum.inr y')] at ht
    linarith

theorem exists_restriction_modulus_of_inward_density (Y : CompactPointedMeasured)
    (r : ℝ≥0) (hr : 0 < r)
    (hdense : closedBall Y.root (r : ℝ) ⊆ closure (ball Y.root (r : ℝ)))
    (hnull : NullRadialBoundary Y.toPointedMeasured r) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : CompactPointedMeasured,
      compactGHP X.toPointedMeasured Y.toPointedMeasured < δ →
      compactGHP (closedBallSpace X.toPointedMeasured r) (closedBallSpace Y.toPointedMeasured r) < ε := by
  let η := ε/2
  have hη : 0 < η := half_pos hε
  obtain ⟨δi,hδi,_,hin⟩ := exists_uniform_inward_margin Y.root r η hr hη hdense
  obtain ⟨δo,hδo,hout⟩ := exists_uniform_outer_margin Y.root r η hη
  have hs : Tendsto (fun δ : ℝ => (Y.measure (radialShell Y.root r δ)).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (radialShell_mass_tendsto_zero Y.measure Y.root r hnull)
  have ht : Tendsto (fun δ : ℝ => η+3*δ+(Y.measure (radialShell Y.root r δ)).toReal)
      (𝓝[>] 0) (𝓝 η) := by
    have h3 : Tendsto (fun δ : ℝ => η+3*δ) (𝓝[>] 0) (𝓝 (η+3*0)) :=
      (by fun_prop : Continuous (fun δ : ℝ => η+3*δ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero,add_zero] using h3.add hs
  have hi : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < δi := nhdsWithin_le_nhds (Iio_mem_nhds hδi)
  have ho : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < δo := nhdsWithin_le_nhds (Iio_mem_nhds hδo)
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hi,ho,hbound⟩ := (hp.and (hi.and (ho.and (ht.eventually (Iio_mem_nhds (half_lt_self hε)))))).exists
  refine ⟨δ,hδ,?_⟩
  intro X hX
  obtain ⟨_,⟨m,hm,rfl⟩,hcost⟩ :=
    (csInf_lt_iff (CompactMeasuredComparison.ghp_cost_set_bddBelow X Y)
      (CompactMeasuredComparison.ghp_cost_set_nonempty X Y)).mp hX
  have hball : letI := m; hausdorffDist ((Sum.inl : X → X ⊕ Y) '' closedBall X.root (r : ℝ))
      ((Sum.inr : Y → X ⊕ Y) '' closedBall Y.root (r : ℝ)) ≤ η+δ := by
    let _ : MetricSpace (X ⊕ Y) := m
    let _ : MeasurableSpace (X ⊕ Y) := RadialClass.originalSumBorel X.toPointedMeasured Y.toPointedMeasured
    have hroot : dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) ≤ δ := by
      have hH := hausdorffDist_nonneg (s:=range (Sum.inl : X → X ⊕ Y)) (t:=range (Sum.inr : Y → X ⊕ Y))
      have hL : 0 ≤ levyProkhorovDist
          (X.measure.map (Sum.inl : X → X ⊕ Y)) (Y.measure.map (Sum.inr : Y → X ⊕ Y)) := ENNReal.toReal_nonneg
      change dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root)+_+_ < δ at hcost
      linarith
    have hH : hausdorffDist (range (Sum.inl : X → X ⊕ Y)) (range (Sum.inr : Y → X ⊕ Y)) < δ := by
      have hR : 0 ≤ dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root) := dist_nonneg
      have hL : 0 ≤ levyProkhorovDist
          (X.measure.map (Sum.inl : X → X ⊕ Y)) (Y.measure.map (Sum.inr : Y → X ⊕ Y)) := ENNReal.toReal_nonneg
      change dist (Sum.inl X.root : X ⊕ Y) (Sum.inr Y.root)+_+_ < δ at hcost
      linarith
    exact ball_images_hausdorff_le_of_margins X Y m hm r δ η δi δo hδ hη hi.le ho.le hin hout hroot hH
  have hb := ballGHP_le_of_common_cost_and_ball_hausdorff X Y m hm r δ (η+δ) hδ hcost hball
  exact hb.trans_lt (by linarith)

theorem compact_ball_restriction_of_inward_density (Xn : ℕ → CompactPointedMeasured)
    (X : CompactPointedMeasured) (r : ℝ≥0) (hr : 0 < r)
    (hdense : closedBall X.root (r : ℝ) ⊆ closure (ball X.root (r : ℝ)))
    (hnull : NullRadialBoundary X.toPointedMeasured r)
    (hconv : Tendsto (fun n => compactGHP (Xn n).toPointedMeasured X.toPointedMeasured) atTop (𝓝 0)) :
    Tendsto (fun n => compactGHP (closedBallSpace (Xn n).toPointedMeasured r)
      (closedBallSpace X.toPointedMeasured r)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun _ => ha.trans_le (compactGHP_nonneg_any _ _))
  · intro ε hε
    obtain ⟨δ,hδ,hm⟩ := exists_restriction_modulus_of_inward_density X r hr hdense hnull ε hε
    filter_upwards [hconv.eventually (Iio_mem_nhds hδ)] with n hn
    exact hm (Xn n) hn

end WP.V5.MeasuredGeometry.CompactGlobal
