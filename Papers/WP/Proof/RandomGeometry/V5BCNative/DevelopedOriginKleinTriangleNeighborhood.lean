import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinTriangle

/-! Near any finite point of a common ideal side, its two attached tiles
are the two closed half-neighborhoods of the original geodesic. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set Metric Filter
open scoped Topology
open WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

/-- The three oriented halfplanes give the exact closed triangle. -/
theorem klein_triangle_hull_iff (a b c q : ℂ) (h : 0 < orient a b c) :
    q ∈ convexHull ℝ ({a,b,c}:Set ℂ) ↔
      0 ≤ orient a b q ∧ 0 ≤ orient b c q ∧ 0 ≤ orient c a q := by
  constructor
  · intro hq
    have h₁ : 0 ≤ orient b c a := by rw [←orient_cyclic a b c]; exact h.le
    have h₂ : 0 ≤ orient c a b := by rw [orient_cyclic c a b]; exact h.le
    refine ⟨convexHull_orient_nonneg a b _ ?_ q hq,
      convexHull_orient_nonneg b c _ ?_ q hq,convexHull_orient_nonneg c a _ ?_ q hq⟩
    · intro z hz
      rcases hz with rfl | rfl | rfl <;> simp [h.le]
    · intro z hz
      rcases hz with rfl | rfl | rfl <;> simp [h₁]
    · intro z hz
      rcases hz with rfl | rfl | rfl <;> simp [h₂]
  · rintro ⟨h₁,h₂,h₃⟩
    exact triangle_of_orient a b c q h h₁ h₂ h₃

private theorem klein_triangle_orient_continuous (a b : ℂ) :
    Continuous (orient a b) := by
  unfold orient cross
  fun_prop

private theorem klein_mem_openSide_of_hull (a b c q : ℂ) (hArea : 0 < orient a b c)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hq : ‖q‖ < 1)
    (hHull : q ∈ convexHull ℝ ({a,b,c}:Set ℂ)) (hSide : orient a b q = 0) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ q = (1-s) • a+s • b := by
  let D := orient a b c
  let s := orient c a q / D
  have hD : D ≠ 0 := hArea.ne'
  have hs := (klein_triangle_hull_iff a b c q hArea).mp hHull
  have h₀ : 0 ≤ s := div_nonneg hs.2.2 hArea.le
  have hsum : orient c a q+orient b c q = D := by
    have h := hSide
    simp only [D,orient,cross,Complex.sub_re,Complex.sub_im] at h ⊢
    linear_combination -h
  have h₁ : s ≤ 1 := by
    change orient c a q / D ≤ 1
    rw [div_le_one hArea]
    linarith only [hsum,hs.2.1]
  have hE : (1-s) • a+s • b = q := by
    apply Complex.ext <;>
      simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    all_goals
      dsimp only [s]
      field_simp [hD]
      have h := hSide
      simp only [D,orient,cross,Complex.sub_re,Complex.sub_im] at h ⊢
    · linear_combination -(c.re-a.re)*h
    · linear_combination -(c.im-a.im)*h
  have hQ₀ : q ≠ a := fun he => (by rw [he,ha] at hq; exact (lt_irrefl 1) hq)
  have hQ₁ : q ≠ b := fun he => (by rw [he,hb] at hq; exact (lt_irrefl 1) hq)
  refine ⟨s,lt_of_le_of_ne h₀ (Ne.symm ?_),lt_of_le_of_ne h₁ ?_,hE.symm⟩
  · intro he
    exact hQ₀ (by simpa [he] using hE.symm)
  · intro he
    exact hQ₁ (by simpa [he] using hE.symm)

/-- Two actual ideal triangles with the same side and opposite interiors
fill a neighborhood of every finite point on that side, with the original
orientation giving the exact membership on both halves. -/
theorem klein_triangle_pair_covers_near (a b c d q : ℂ)
    (hA : 0 < orient a b c) (hB : 0 < orient b a d)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hq : ‖q‖ < 1)
    (hHull : q ∈ convexHull ℝ ({a,b,c}:Set ℂ)) (hSide : orient a b q = 0) :
    ∃ ε > 0, ∀ p ∈ ball q ε,
      (p ∈ convexHull ℝ ({a,b,c}:Set ℂ) ↔ 0 ≤ orient a b p) ∧
      (p ∈ convexHull ℝ ({b,a,d}:Set ℂ) ↔ orient a b p ≤ 0) := by
  obtain ⟨s,hs₀,hs₁,hpos⟩ := klein_mem_openSide_of_hull a b c q hA ha hb hq hHull hSide
  have he : (1-s)+s = 1 := by ring
  have hBC : 0 < orient b c q := by
    rw [hpos,orient_combo _ _ _ _ _ _ he,orient_self_left,mul_zero,add_zero,←orient_cyclic a]
    exact mul_pos (sub_pos.mpr hs₁) hA
  have hCA : 0 < orient c a q := by
    rw [hpos,orient_combo _ _ _ _ _ _ he,orient_self_right,mul_zero,zero_add,orient_cyclic c a b]
    exact mul_pos hs₀ hA
  have hAD : 0 < orient a d q := by
    rw [hpos,orient_combo _ _ _ _ _ _ he,orient_self_left,mul_zero,zero_add,←orient_cyclic b]
    exact mul_pos hs₀ hB
  have hDB : 0 < orient d b q := by
    rw [hpos,orient_combo _ _ _ _ _ _ he,orient_self_right,mul_zero,add_zero,orient_cyclic d b a]
    exact mul_pos (sub_pos.mpr hs₁) hB
  have hNear (x y : ℂ) (h : 0 < orient x y q) : {p | 0 < orient x y p} ∈ 𝓝 q :=
    (isOpen_lt continuous_const (klein_triangle_orient_continuous x y)).mem_nhds h
  have hn := inter_mem (inter_mem (hNear b c hBC) (hNear c a hCA))
      (inter_mem (hNear a d hAD) (hNear d b hDB))
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨ε,hε,fun p hp => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hBall hp
  change 0 < orient b c p at h₁
  change 0 < orient c a p at h₂
  change 0 < orient a d p at h₃
  change 0 < orient d b p at h₄
  rw [klein_triangle_hull_iff a b c p hA,klein_triangle_hull_iff b a d p hB,orient_reverse]
  simp [h₁.le,h₂.le,h₃.le,h₄.le]

end WP.V5.Brownian.BC
