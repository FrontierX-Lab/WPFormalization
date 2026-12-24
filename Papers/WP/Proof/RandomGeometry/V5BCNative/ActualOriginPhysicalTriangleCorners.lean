import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalIdealTrianglePairing
import Mathlib.Analysis.Convex.Extreme

/-! A positively oriented triangle hull recovers its actual cyclic corners.
This identifies the finite rotations needed when a route changes sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

private theorem two_triangle_chords_meet_at_corner (a b c z : ℂ) (hPos : 0 < orient a b c)
    (hAB : orient a b z = 0) (hCA : orient c a z = 0) : z = a := by
  let u := b-a
  let v := c-a
  let w := z-a
  have hUV : cross u v ≠ 0 := hPos.ne'
  have hUW : cross u w = 0 := hAB
  have hVW : cross v w = 0 := by
    have h : orient c a z = -cross v w := by
      simp only [orient,v,w,cross,Complex.sub_re,Complex.sub_im]
      ring
    rw [h,neg_eq_zero] at hCA
    exact hCA
  have hr : cross u v * w.re = 0 := by
    unfold cross at hUW hVW ⊢
    linear_combination v.re * hUW - u.re * hVW
  have hi : cross u v * w.im = 0 := by
    unfold cross at hUW hVW ⊢
    linear_combination v.im * hUW - u.im * hVW
  apply Complex.ext
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left hUV)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hUV)

/-- An original oriented ideal corner is an extreme point of its own
literal physical triangle. -/
theorem actual_origin_triangle_first_corner_extreme (a b c : ℂ) (hPos : 0 < orient a b c) :
    a ∈ (convexHull ℝ ({a,b,c} : Set ℂ)).extremePoints ℝ := by
  let T := convexHull ℝ ({a,b,c} : Set ℂ)
  have hAB (z : ℂ) (hz : z ∈ T) : 0 ≤ orient a b z := by
    apply convexHull_orient_nonneg a b _ _ z hz
    rintro _ (rfl | rfl | rfl) <;> simp [hPos.le]
  have hCAB : 0 < orient c a b := (orient_cyclic c a b).symm ▸ hPos
  have hCA (z : ℂ) (hz : z ∈ T) : 0 ≤ orient c a z := by
    apply convexHull_orient_nonneg c a _ _ z hz
    rintro _ (rfl | rfl | rfl) <;> simp [hCAB.le]
  refine ⟨subset_convexHull ℝ _ (Or.inl rfl),?_⟩
  intro x hx y hy hxy
  obtain ⟨r,s,hr,hs,hrs,he⟩ := hxy
  have hX₁ := orient_combo a b x y r s hrs
  rw [he,orient_self_left] at hX₁
  have hX₂ := orient_combo c a x y r s hrs
  rw [he,orient_self_right] at hX₂
  have hz₁ : orient a b x = 0 := by
    have hj := (add_eq_zero_iff_of_nonneg (mul_nonneg hr.le (hAB x hx))
      (mul_nonneg hs.le (hAB y hy))).mp hX₁.symm
    exact (mul_eq_zero.mp hj.1).resolve_left hr.ne'
  have hz₂ : orient c a x = 0 := by
    have hj := (add_eq_zero_iff_of_nonneg (mul_nonneg hr.le (hCA x hx))
      (mul_nonneg hs.le (hCA y hy))).mp hX₂.symm
    exact (mul_eq_zero.mp hj.1).resolve_left hr.ne'
  exact two_triangle_chords_meet_at_corner a b c x hPos hz₁ hz₂

private theorem actual_origin_triangle_cyclic_set (a b c : ℂ) :
    ({a,b,c} : Set ℂ) = {b,c,a} := by
  ext u
  simp [or_comm,or_left_comm]

/-- Exact physical hull equality preserves the cyclic order of the original
three corners up to rotation. -/
theorem actual_origin_equal_oriented_triangle_hulls_cyclic (a b c x y z : ℂ)
    (hABC : 0 < orient a b c) (hXYZ : 0 < orient x y z)
    (hHull : convexHull ℝ ({a,b,c} : Set ℂ) = convexHull ℝ ({x,y,z} : Set ℂ)) :
    (x = a ∧ y = b ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨ (x = c ∧ y = a ∧ z = b) := by
  have hR₁ := actual_origin_triangle_cyclic_set x y z
  have hR₂ := (actual_origin_triangle_cyclic_set x y z).trans
    (actual_origin_triangle_cyclic_set y z x)
  have hx : x ∈ ({a,b,c} : Set ℂ) := extremePoints_convexHull_subset <|
    hHull.symm ▸ actual_origin_triangle_first_corner_extreme x y z hXYZ
  have hy : y ∈ ({a,b,c} : Set ℂ) := extremePoints_convexHull_subset <|
    hHull.symm ▸ hR₁.symm ▸ actual_origin_triangle_first_corner_extreme y z x
      ((orient_cyclic x y z) ▸ hXYZ)
  have hz : z ∈ ({a,b,c} : Set ℂ) := extremePoints_convexHull_subset <|
    hHull.symm ▸ hR₂.symm ▸ actual_origin_triangle_first_corner_extreme z x y
      ((orient_cyclic z x y).symm ▸ hXYZ)
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    simp only [orient,cross,Complex.sub_re,Complex.sub_im,sub_self,zero_mul,mul_zero,
      Complex.zero_re,Complex.zero_im,lt_self_iff_false] at hXYZ
  all_goals first
    | exact Or.inl ⟨rfl,rfl,rfl⟩
    | exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
    | exact Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
    | exfalso
      simp only [orient,cross,Complex.sub_re,Complex.sub_im] at hABC
      nlinarith only [hABC,hXYZ]

end WP.V5.Brownian.BC
