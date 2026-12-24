import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRayStability

/-! A disjoint arm stays a positive distance from the entire compact
cropped ray. Continuity is only required in the quotient metric. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped unitInterval

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

variable {q : Observation} {N m : ℕ} {a L R : ℝ} {y : ℝ → I}

private theorem ray_lipschitz (hq : MetricBounds q.1)
    (ha : 0 < a) (he : (N : ℝ) * a = depth q.1.1.2)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) N) (hv : v ∈ Icc (0 : ℝ) N) :
    q.1.2 (ray q.1.1.2 (u * a), ray q.1.1.2 (v * a)) ≤ |u - v| * a := by
  have h (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) N) (ht : t ∈ Icc (0 : ℝ) N) (hst : s ≤ t) :
      q.1.2 (ray q.1.1.2 (s * a), ray q.1.1.2 (t * a)) ≤ t * a - s * a :=
    (hq.2.2.2.2 _ _).trans (ray_cost (mul_nonneg hs.1 ha.le)
      (mul_le_mul_of_nonneg_right hst ha.le)
      ((mul_le_mul_of_nonneg_right ht.2 ha.le).trans he.le))
  rcases le_total u v with h' | h'
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h'), sub_mul]
    exact h u v hu hv h'
  rw [hq.2.2.1, abs_of_nonneg (sub_nonneg.mpr h'), sub_mul]
  exact h v u hv hu h'

private theorem side_lipschitz (hq : MetricBounds q.1)
    (ha : 0 < a) (hy : ∀ r t, 0 ≤ r → r ≤ t → t ≤ R → q.1.2 (y r, y t) = t - r)
    {u v : ℝ} (hu : |u - m| * a ≤ R) (hv : |v - m| * a ≤ R) :
    q.1.2 (y (|u - m| * a), y (|v - m| * a)) ≤ |u - v| * a := by
  have h : abs (|u - m| - |v - m|) ≤ |u - v| := by
    simpa using abs_abs_sub_abs_le_abs_sub (u - (m : ℝ)) (v - m)
  have hh := mul_le_mul_of_nonneg_right h ha.le
  rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha, sub_mul] at hh
  rcases le_total (|u - m| * a) (|v - m| * a) with h' | h'
  · rw [hy _ _ (by positivity) h' hv]
    exact (abs_sub_le_iff.mp hh).2
  rw [hq.2.2.1, hy _ _ (by positivity) h' hu]
  exact (abs_sub_le_iff.mp hh).1

theorem positive_gap (hq : MetricBounds q.1)
    (ha : 0 < a) (he : (N : ℝ) * a = depth q.1.1.2)
    (hy : ∀ r t, 0 ≤ r → r ≤ t → t ≤ R → q.1.2 (y r, y t) = t - r)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ N → L + 1 ≤ |t - m| → |t - m| * a ≤ R →
      0 < q.1.2 (ray q.1.1.2 (t * a), y (|t - m| * a))) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t ≤ N → L + 1 ≤ |t - m| → |t - m| * a ≤ R →
      δ ≤ q.1.2 (ray q.1.1.2 (t * a), y (|t - m| * a)) := by
  let T := Icc (0 : ℝ) N ∩ {t | L + 1 ≤ |t - m|} ∩ {t | |t - m| * a ≤ R}
  let F (t : ℝ) := q.1.2 (ray q.1.1.2 (t * a), y (|t - m| * a))
  have ht : IsCompact T :=
    (isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))).inter_right
      (isClosed_le (by fun_prop) continuous_const)
  have hl : LipschitzOnWith ⟨2 * a, by positivity⟩ F T := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hg (u v : ℝ) (hu : u ∈ T) (hv : v ∈ T) : F u - F v ≤ 2 * a * |u - v| := by
      have h₁ := ray_lipschitz hq ha he hu.1.1 hv.1.1
      have h₂ := side_lipschitz hq ha hy hu.2 hv.2
      rw [hq.2.2.1] at h₂
      have h₃ := hq.2.2.2.1 (ray q.1.1.2 (u * a)) (ray q.1.1.2 (v * a)) (y (|u - m| * a))
      have h₄ := hq.2.2.2.1 (ray q.1.1.2 (v * a)) (y (|v - m| * a)) (y (|u - m| * a))
      unfold F
      linarith only [h₁, h₂, h₃, h₄]
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨hg u v hu hv, by rw [abs_sub_comm u]; exact hg v u hv hu⟩
  by_cases hne : T.Nonempty
  · obtain ⟨t, ht, hl⟩ := ht.exists_isMinOn hne hl.continuousOn
    exact ⟨F t, h t ht.1.1.1 ht.1.1.2 ht.1.2 ht.2, fun _ h₁ h₂ h₃ h₄ =>
      hl (show _ ∈ T from ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩)⟩
  exact ⟨1, one_pos, fun t h₁ h₂ h₃ h₄ => (hne ⟨t, ⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩).elim⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
