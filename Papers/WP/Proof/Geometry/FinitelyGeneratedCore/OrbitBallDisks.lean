import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.RegularOrbitBall

/-! The physical disks meeting a regular patch boundary have common interior. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FGCore

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet

/-- The same genuine hyperbolic metric ball has this Euclidean center in
the original upper-half-plane coordinate. -/
def poincareDiskCenter (p : ℍ) (r : ℝ) : ℂ :=
  ⟨p.re,p.im * Real.cosh r⟩

/-- The Euclidean signed square-radius difference is the exact
hyperbolic cosh-distance difference with a positive factor. -/
theorem poincareDisk_sqDist_sub_sqRadius (p x : ℍ) (r : ℝ) :
    dist (x : ℂ) (poincareDiskCenter p r) ^ 2 - (p.im * Real.sinh r)^2 =
      2 * x.im * p.im * (Real.cosh (dist x p) - Real.cosh r) := by
  rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    UpperHalfPlane.cosh_dist']
  change (x.re - p.re) * (x.re - p.re) +
      (x.im - p.im * Real.cosh r) * (x.im - p.im * Real.cosh r) -
      (p.im * Real.sinh r)^2 = _
  field_simp [x.im_ne_zero,p.im_ne_zero]
  linear_combination (p.im^2) * (Real.cosh_sq_sub_sinh_sq r)

/-- Target closed disks are interpreted in the literal original chart. -/
theorem mem_poincareClosedDisk_iff (p x : ℍ) {r : ℝ} (hr : 0 ≤ r) :
    (x : ℂ) ∈ closedBall (poincareDiskCenter p r) (p.im * Real.sinh r) ↔
      x ∈ closedBall p r := by
  have hsign (t : ℝ) : 2 * x.im * p.im * t ≤ 0 ↔ t ≤ 0 := by
    nth_rw 1 [← mul_zero (2 * x.im * p.im)]
    exact mul_le_mul_iff_of_pos_left (mul_pos (mul_pos (by norm_num) x.im_pos) p.im_pos)
  rw [mem_closedBall,mem_closedBall,←sq_le_sq₀ dist_nonneg
      (mul_nonneg p.im_pos.le (Real.sinh_nonneg_iff.mpr hr)),
    ←sub_nonpos, poincareDisk_sqDist_sub_sqRadius, hsign, sub_nonpos,
    Real.cosh_le_cosh,abs_of_nonneg dist_nonneg,abs_of_nonneg hr]

/-- The interior of each real ball uses the same Euclidean disk. -/
theorem mem_poincareOpenDisk_iff (p x : ℍ) {r : ℝ} (hr : 0 ≤ r) :
    (x : ℂ) ∈ ball (poincareDiskCenter p r) (p.im * Real.sinh r) ↔
      x ∈ ball p r := by
  have hsign (t : ℝ) : 2 * x.im * p.im * t < 0 ↔ t < 0 := by
    nth_rw 1 [← mul_zero (2 * x.im * p.im)]
    exact mul_lt_mul_iff_of_pos_left (mul_pos (mul_pos (by norm_num) x.im_pos) p.im_pos)
  rw [mem_ball,mem_ball,←sq_lt_sq₀ dist_nonneg
      (mul_nonneg p.im_pos.le (Real.sinh_nonneg_iff.mpr hr)),
    ←sub_neg, poincareDisk_sqDist_sub_sqRadius, hsign, sub_neg,
    Real.cosh_lt_cosh,abs_of_nonneg dist_nonneg,abs_of_nonneg hr]

/-- Two distinct non-antipodal contacting centers have an original metric
midpoint in both open balls. -/
private theorem exists_mem_two_open_balls {p q : ℍ} {r : ℝ} (h : dist p q < 2 * r) :
    ∃ x : ℍ, x ∈ ball p r ∧ x ∈ ball q r := by
  obtain ⟨γ,hγ,⟨a,ha⟩,⟨b,hb⟩,_⟩ := kleinSegment_isometric_line p q
  let t := (a + b) / 2
  refine ⟨γ t,?_ ,?_⟩
  · rw [mem_ball,←ha,hγ.dist_eq,Real.dist_eq]
    have he : t - a = (b - a) / 2 := by dsimp [t]; ring
    rw [he,abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h' := h
    rw [←ha,←hb,hγ.dist_eq,dist_comm a b,Real.dist_eq] at h'
    linarith
  · rw [mem_ball,←hb,hγ.dist_eq,Real.dist_eq]
    have he : t - b = (a - b) / 2 := by dsimp [t]; ring
    rw [he,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h' := h
    rw [←ha,←hb,hγ.dist_eq,Real.dist_eq] at h'
    linarith

/-- At a regular frontier point, the one or two contacting real disks
admit a shared strict interior point in the same planar chart. -/
theorem regular_frontier_contacts_have_common_interior {ι : Type*}
    (F : Finset ι) (hNon : F.Nonempty) (hSmall : F.card ≤ 2) (c : ι → ℍ)
    (x : ℍ) (r : ℝ) (hr : 0 < r) (hContact : ∀ p ∈ F, dist x (c p) = r)
    (hPair : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → dist (c p) (c q) ≠ 2 * r) :
    ∃ y : ℍ, ∀ p ∈ F, (y : ℂ) ∈ ball (poincareDiskCenter (c p) r) ((c p).im * Real.sinh r) := by
  classical
  have hPos := Finset.card_pos.mpr hNon
  have hCard : F.card = 1 ∨ F.card = 2 := by omega
  rcases hCard with hOne | hTwo
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hOne
    refine ⟨c a,?_⟩
    intro p hp
    have he : p = a := Finset.mem_singleton.mp hp
    subst p
    exact (mem_poincareOpenDisk_iff (c a) (c a) hr.le).mpr (mem_ball_self hr)
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hTwo
    have hA := hContact a (by simp)
    have hB := hContact b (by simp)
    have hLe : dist (c a) (c b) ≤ 2*r := by
      have hTri := dist_triangle (c a) x (c b)
      rw [dist_comm (c a) x,hA,hB] at hTri
      linarith
    obtain ⟨y,ha,hb⟩ := exists_mem_two_open_balls
      (lt_of_le_of_ne hLe (hPair a (by simp) b (by simp) hab))
    refine ⟨y,fun p hp => (mem_poincareOpenDisk_iff (c p) y hr.le).mpr ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact ha
    · have he : p = b := Finset.mem_singleton.mp h
      exact he ▸ hb

end WP.V5.Stage1.FGCore
