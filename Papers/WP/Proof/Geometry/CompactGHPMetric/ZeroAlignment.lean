import Papers.WP.Proof.Geometry.CompactGHPMetric.LimitCorrespondence
import Papers.WP.Proof.Geometry.CompactMeasuredComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter TopologicalSpace MeasureTheory
open scoped Topology ENNReal

namespace WP.V5.MeasuredGeometry

private def crossDistance (X Y : CompactPointedMeasured)
    (m : MetricSpace (X ⊕ Y)) (x : X) (y : Y) : ℝ :=
  @dist (X ⊕ Y) m.toDist (Sum.inl x) (Sum.inr y)

private theorem small_ambient_facts (X Y : CompactPointedMeasured) (m : MetricSpace (X ⊕ Y))
    (ε : ℝ) (h : commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m < ε) :
    let _ : MetricSpace (X ⊕ Y) := m
    crossDistance X Y m X.root Y.root < ε ∧
      hausdorffDist (range (Sum.inl : X → X ⊕ Y)) (range (Sum.inr : Y → X ⊕ Y)) < ε := by
  dsimp only
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : MeasurableSpace (X ⊕ Y) := @borel (X ⊕ Y) instTopologicalSpaceSum
  let H := hausdorffDist (range (Sum.inl : X → X ⊕ Y)) (range (Sum.inr : Y → X ⊕ Y))
  let D := levyProkhorovDist (X.measure.map Sum.inl : Measure (X ⊕ Y)) (Y.measure.map Sum.inr)
  change crossDistance X Y m X.root Y.root + H + D < ε at h
  have hH : 0 ≤ H := hausdorffDist_nonneg
  have hR : 0 ≤ crossDistance X Y m X.root Y.root := dist_nonneg
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  exact ⟨by linarith,by linarith⟩

/-- Vanishing original compact rooted GHP cost fixes one rooted isometry
and aligns every sufficiently close cross pair in arbitrarily good
compatible sum metrics. This determines the limiting physical carrier
before using the measure clause of the cost. -/
theorem compact_ghp_zero_alignment (X Y : CompactPointedMeasured)
    (hZero : compactGHP X.toPointedMeasured Y.toPointedMeasured = 0) :
    ∃ e : X ≃ᵢ Y, e X.root = Y.root ∧ ∀ η > 0,
      ∃ r ∈ Ioo (0 : ℝ) η, ∃ m : MetricSpace (X ⊕ Y),
        CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m ∧
        commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m < r ∧
        ∀ (x : X) (y : Y), @dist (X ⊕ Y) m.toDist (Sum.inl x) (Sum.inr y) ≤ r →
          dist (e x) y < η := by
  let _ : CompactSpace X := X.compact
  let _ : CompactSpace Y := Y.compact
  let _ : Nonempty X := ⟨X.root⟩
  let _ : Nonempty Y := ⟨Y.root⟩
  let r (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hPos n : 0 < r n := pow_pos (by norm_num) _
  have hR : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hMeters (n : ℕ) : ∃ m : MetricSpace (X ⊕ Y),
      CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m ∧
      commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m < r n := by
    have hr : compactGHP X.toPointedMeasured Y.toPointedMeasured < r n := hZero ▸ hPos n
    obtain ⟨v,⟨m,hm,rfl⟩,hv⟩ := (csInf_lt_iff (CompactMeasuredComparison.ghp_cost_set_bddBelow X Y)
      (CompactMeasuredComparison.ghp_cost_set_nonempty X Y)).mp hr
    exact ⟨m,hm,hv⟩
  choose m hm hCost using hMeters
  let A (n : ℕ) := {u : X × Y | crossDistance X Y (m n) u.1 u.2 ≤ r n}
  have hClosed (n : ℕ) : IsClosed (A n) := by
    let _ : MetricSpace (X ⊕ Y) := m n
    let _ : TopologicalSpace (X ⊕ Y) := (m n).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let hCompat : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured (m n) := hm n
    have hLeft : Isometry (Sum.inl : X → X ⊕ Y) := hCompat.1
    have hRight : Isometry (Sum.inr : Y → X ⊕ Y) := hCompat.2
    exact isClosed_le ((hLeft.continuous.comp continuous_fst).dist
      (hRight.continuous.comp continuous_snd)) continuous_const
  have hRoot (n : ℕ) : (X.root, Y.root) ∈ A n :=
    (small_ambient_facts X Y (m n) (r n) (hCost n)).1.le
  let C (n : ℕ) : NonemptyCompacts (X × Y) :=
    ⟨⟨A n,(hClosed n).isCompact⟩,⟨_,hRoot n⟩⟩
  have hCover (n : ℕ) :
      (∀ x : X, ∃ y : Y, (x,y) ∈ C n) ∧ (∀ y : Y, ∃ x : X, (x,y) ∈ C n) := by
    let _ : MetricSpace (X ⊕ Y) := m n
    let _ : TopologicalSpace (X ⊕ Y) := (m n).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let l : X → X ⊕ Y := Sum.inl
    let v : Y → X ⊕ Y := Sum.inr
    have hl : Isometry l := (hm n).1
    have hv : Isometry v := (hm n).2
    have hH : hausdorffDist (range l) (range v) < r n := (small_ambient_facts X Y (m n) (r n) (hCost n)).2
    have hFin := hausdorffEDist_ne_top_of_nonempty_of_bounded
      (range_nonempty l) (range_nonempty v) (isCompact_range hl.continuous).isBounded
      (isCompact_range hv.continuous).isBounded
    constructor
    · intro x
      obtain ⟨_,⟨y,rfl⟩,h⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_range_self x) hH hFin
      exact ⟨y,h.le⟩
    · intro y
      obtain ⟨_,⟨x,rfl⟩,h⟩ := exists_dist_lt_of_hausdorffDist_lt' (mem_range_self y) hH hFin
      exact ⟨x,h.le⟩
  have hDist (n : ℕ) (u v : X × Y) (hu : u ∈ C n) (hv : v ∈ C n) :
      |dist u.1 v.1 - dist u.2 v.2| ≤ 2 * r n := by
    let _ : MetricSpace (X ⊕ Y) := m n
    let l : X → X ⊕ Y := Sum.inl
    let t : Y → X ⊕ Y := Sum.inr
    have hl : Isometry l := (hm n).1
    have ht : Isometry t := (hm n).2
    change dist (l u.1) (t u.2) ≤ r n at hu
    change dist (l v.1) (t v.2) ≤ r n at hv
    have h1 := dist_triangle4 (l u.1) (t u.2) (t v.2) (l v.1)
    have h2 := dist_triangle4 (t u.2) (l u.1) (l v.1) (t v.2)
    rw [hl.dist_eq, ht.dist_eq, dist_comm (t v.2)] at h1
    rw [hl.dist_eq, ht.dist_eq, dist_comm (t u.2)] at h2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hStrip : Tendsto (fun n => 2 * r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hR.const_mul 2
  obtain ⟨e,k,hk,he,hAlign⟩ := rooted_isometry_of_vanishing_correspondence X.root Y.root C hRoot
    (fun n => (hCover n).1) (fun n => (hCover n).2) (fun n => 2 * r n) hStrip hDist
  refine ⟨e,he,?_⟩
  intro η hη
  have hRadius := (hR.comp hk.tendsto_atTop).eventually (gt_mem_nhds hη)
  obtain ⟨n,hn,hAlign'⟩ := (hRadius.and (hAlign η hη)).exists
  exact ⟨r (k n),⟨hPos _,hn⟩,m (k n),hm (k n),hCost (k n),fun x y h => hAlign' (x,y) h⟩

end WP.V5.MeasuredGeometry
