import Papers.WP.Proof.Geometry.ActualCuspCutoff.BorelHyperbolicSegment
import Papers.WP.Proof.Geometry.OriginalGeodesicEndUniqueness
import Mathlib.Topology.MetricSpace.Sequences

/-! The previously normalized physical segment is jointly continuous and
equivariant by the intrinsic distance characterization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.BorderedClassics
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.V5.Spectral.PlanarCutoffs

private theorem eq_of_real_between_dist {p q x y : ℝ}
    (hx : x ∈ uIcc p q) (hy : y ∈ uIcc p q)
    (h : dist p x = dist p y) : x = y := by
  rcases le_total p q with hle | hge
  · rw [uIcc_of_le hle] at hx hy
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.1),
      abs_of_nonpos (sub_nonpos.mpr hy.1)] at h
    linarith only [h]
  · rw [uIcc_of_ge hge] at hx hy
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2),
      abs_of_nonneg (sub_nonneg.mpr hy.2)] at h
    linarith only [h]

theorem eq_of_hyperbolic_between_dist {p q x y : ℍ}
    (hx : dist p x + dist x q = dist p q)
    (hy : dist p y + dist y q = dist p q)
    (h : dist p x = dist p y) : x = y := by
  obtain ⟨P, hp, hq⟩ := canonical_exists_pair_vertical p q
  have hP := isometry_smul ℍ P
  obtain ⟨hx0, hx'⟩ := FiniteCut.vertical_metric_between (P • p) (P • q) (P • x) hp hq
    (by simpa only [hP.dist_eq] using hx)
  obtain ⟨hy0, hy'⟩ := FiniteCut.vertical_metric_between (P • p) (P • q) (P • y) hp hq
    (by simpa only [hP.dist_eq] using hy)
  apply hP.injective
  apply UpperHalfPlane.ext_re_im (hx0.trans hy0.symm)
  apply Real.log_injOn_pos (P • x).im_pos (P • y).im_pos
  apply eq_of_real_between_dist hx' hy'
  rw [← UpperHalfPlane.dist_of_re_eq (hp.trans hx0.symm),
    ← UpperHalfPlane.dist_of_re_eq (hp.trans hy0.symm), hP.dist_eq, hP.dist_eq]
  exact h

abbrev physicalSegment (x y : ℍ) (t : unitInterval) : ℍ :=
  borelHyperbolicSegment x y (t : ℝ)

@[simp] theorem physicalSegment_zero (x y : ℍ) : physicalSegment x y 0 = x :=
  (borelHyperbolicSegment_spec x y).1

@[simp] theorem physicalSegment_one (x y : ℍ) : physicalSegment x y 1 = y :=
  (borelHyperbolicSegment_spec x y).2.1

theorem physicalSegment_dist (x y : ℍ) (s t : unitInterval) :
    dist (physicalSegment x y s) (physicalSegment x y t) = dist (s : ℝ) (t : ℝ) * dist x y :=
  (borelHyperbolicSegment_spec x y).2.2.2.1 s t

private theorem physicalSegment_dist_left (x y : ℍ) (t : unitInterval) :
    dist x (physicalSegment x y t) = (t : ℝ) * dist x y := by
  simpa only [physicalSegment_zero, Real.dist_eq, show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_sub,
    abs_neg, abs_of_nonneg t.property.1] using physicalSegment_dist x y 0 t

private theorem physicalSegment_dist_right (x y : ℍ) (t : unitInterval) :
    dist (physicalSegment x y t) y = (1 - (t : ℝ)) * dist x y := by
  simpa only [physicalSegment_one, Real.dist_eq, show ((1 : unitInterval) : ℝ) = 1 from rfl,
    abs_of_nonpos (sub_nonpos.mpr t.property.2), neg_sub] using physicalSegment_dist x y t 1

theorem physicalSegment_eq_of_dist (x y q : ℍ) (t : unitInterval)
    (hx : dist x q = (t : ℝ) * dist x y) (hy : dist q y = (1 - (t : ℝ)) * dist x y) :
    q = physicalSegment x y t := by
  apply eq_of_hyperbolic_between_dist (p := x) (q := y)
  · rw [hx, hy]
    ring
  · rw [physicalSegment_dist_left, physicalSegment_dist_right]
    ring
  · rw [hx, physicalSegment_dist_left]

theorem physicalSegment_smul (g : SL(2, ℝ)) (x y : ℍ) (t : unitInterval) :
    physicalSegment (g • x) (g • y) t = g • physicalSegment x y t := by
  symm
  apply physicalSegment_eq_of_dist
  · rw [(isometry_smul ℍ g).dist_eq, (isometry_smul ℍ g).dist_eq, physicalSegment_dist_left]
  · rw [(isometry_smul ℍ g).dist_eq, (isometry_smul ℍ g).dist_eq, physicalSegment_dist_right]

theorem physicalSegment_mem (C : Set ℍ) (hc : GeodesicallyConvex C) {x y : ℍ}
    (hx : x ∈ C) (hy : y ∈ C) (t : unitInterval) : physicalSegment x y t ∈ C := by
  obtain ⟨P, hp, hq⟩ := canonical_exists_pair_vertical x y
  let a := Real.log (P • x).im
  let b := Real.log (P • y).im
  let A := conjugateAxis P⁻¹
  have hx' : A a = x := by
    change P⁻¹ • axis a = x
    rw [show axis a = P • x from UpperHalfPlane.ext_re_im hp.symm (Real.exp_log (P • x).im_pos),
      inv_smul_smul]
  have hy' : A b = y := by
    change P⁻¹ • axis b = y
    rw [show axis b = P • y from UpperHalfPlane.ext_re_im hq.symm (Real.exp_log (P • y).im_pos),
      inv_smul_smul]
  have he : originalAxisSegment P x y (t : ℝ) = physicalSegment x y t := by
    have h := originalAxisSegment_spec P x y hp hq
    apply physicalSegment_eq_of_dist
    · simpa only [h.1, zero_sub, abs_neg, abs_of_nonneg t.property.1] using
        h.2.2.2.1 0 (t : ℝ)
    · simpa only [h.2.1, abs_of_nonpos (sub_nonpos.mpr t.property.2), neg_sub] using
        h.2.2.2.1 (t : ℝ) 1
  rw [← he]
  apply hc A (isometry_conjugateAxis P⁻¹) a b (hx' ▸ hx) (hy' ▸ hy)
  rw [← segment_eq_uIcc]
  refine ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.property.2, t.property.1,
    by ring, ?_⟩
  change (1 - (t : ℝ)) * a + (t : ℝ) * b = a + (t : ℝ) * (b - a)
  ring

theorem continuous_physicalSegment :
    Continuous (fun p : (ℍ × ℍ) × unitInterval => physicalSegment p.1.1 p.1.2 p.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro x p hx
  let z (n : ℕ) := physicalSegment (x n).1.1 (x n).1.2 (x n).2
  let a := physicalSegment p.1.1 p.1.2 p.2
  change Tendsto z atTop (𝓝 a)
  by_contra h
  have hdist (n : ℕ) := physicalSegment_dist_left (x n).1.1 (x n).1.2 (x n).2
  have hRight (n : ℕ) := physicalSegment_dist_right (x n).1.1 (x n).1.2 (x n).2
  have hP1 : Tendsto (fun n => (x n).1.1) atTop (𝓝 p.1.1) :=
    ((continuous_fst.comp continuous_fst).tendsto p).comp hx
  have hP2 : Tendsto (fun n => (x n).1.2) atTop (𝓝 p.1.2) :=
    ((continuous_snd.comp continuous_fst).tendsto p).comp hx
  have hPt : Tendsto (fun n => ((x n).2 : ℝ)) atTop (𝓝 (p.2 : ℝ)) :=
    ((continuous_subtype_val.comp continuous_snd).tendsto p).comp hx
  have hLeftLimit : Tendsto (fun n => dist (x n).1.1 (z n)) atTop
      (𝓝 ((p.2 : ℝ) * dist p.1.1 p.1.2)) := by
    simp only [z, hdist]
    exact hPt.mul (hP1.dist hP2)
  have hNear : ∀ᶠ n in atTop, z n ∈ closedBall p.1.1
      (2 + (p.2 : ℝ) * dist p.1.1 p.1.2) := by
    have hSum := hLeftLimit.add (hP1.dist
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => p.1.1) atTop (𝓝 p.1.1)))
    have hBound := hSum.eventually (gt_mem_nhds (show
      (p.2 : ℝ) * dist p.1.1 p.1.2 + dist p.1.1 p.1.1 <
        2 + (p.2 : ℝ) * dist p.1.1 p.1.2 by rw [dist_self]; linarith))
    filter_upwards [hBound] with n hn
    change dist (z n) p.1.1 ≤ _
    exact (dist_triangle (z n) (x n).1.1 p.1.1).trans
      (by simpa only [dist_comm (z n) (x n).1.1] using hn.le)
  have hFar : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop, ε ≤ dist (z n) a := by
    rw [Metric.tendsto_nhds] at h
    push Not at h
    obtain ⟨ε, hε, he⟩ := h
    exact ⟨ε, hε, by simpa only [Filter.Frequently, not_le] using he⟩
  obtain ⟨ε, hε, hFar⟩ := hFar
  let B := closedBall p.1.1 (2 + (p.2 : ℝ) * dist p.1.1 p.1.2)
  let T := B ∩ {y : ℍ | ε ≤ dist y a}
  have hCompact : IsCompact T :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hf : ∃ᶠ n in atTop, z n ∈ T := hFar.and_eventually hNear |>.mono
    (fun _ h => ⟨h.2, h.1⟩)
  obtain ⟨y, hy, φ, hφ, hz⟩ := hCompact.tendsto_subseq' hf
  have hP1φ := hP1.comp hφ.tendsto_atTop
  have hP2φ := hP2.comp hφ.tendsto_atTop
  have hzx : dist p.1.1 y = (p.2 : ℝ) * dist p.1.1 p.1.2 :=
    tendsto_nhds_unique (hP1φ.dist hz) (hLeftLimit.comp hφ.tendsto_atTop)
  have hLimR : Tendsto (fun n => dist (z n) (x n).1.2) atTop
      (𝓝 ((1 - (p.2 : ℝ)) * dist p.1.1 p.1.2)) := by
    simp only [z, hRight]
    exact (tendsto_const_nhds.sub hPt).mul (hP1.dist hP2)
  have hzy : dist y p.1.2 = (1 - (p.2 : ℝ)) * dist p.1.1 p.1.2 :=
    tendsto_nhds_unique (hz.dist hP2φ) (hLimR.comp hφ.tendsto_atTop)
  have hyEq : y = a := physicalSegment_eq_of_dist _ _ _ _ hzx hzy
  have hya : ε ≤ dist y a := hy.2
  exact hε.not_ge (by simpa only [hyEq, dist_self] using hya)

end WP.V5.Stage1.BorderedClassics
