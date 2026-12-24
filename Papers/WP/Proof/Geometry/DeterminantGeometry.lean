import Mathlib

noncomputable section
open Set

namespace WP.Geometry.EuclideanConvexFan

def cross (v w : ℂ) : ℝ := v.re * w.im - v.im * w.re

def orient (a b c : ℂ) : ℝ := cross (b - a) (c - a)

@[simp] theorem cross_self (v : ℂ) : cross v v = 0 := by unfold cross; ring
@[simp] theorem cross_zero_left (v : ℂ) : cross 0 v = 0 := by simp [cross]
@[simp] theorem cross_zero_right (v : ℂ) : cross v 0 = 0 := by simp [cross]
theorem cross_swap (v w : ℂ) : cross v w = -cross w v := by unfold cross; ring
@[simp] theorem cross_add_right (v w z : ℂ) : cross v (w + z) = cross v w + cross v z := by
  simp only [cross, Complex.add_re, Complex.add_im]
  ring
@[simp] theorem cross_smul_right (r : ℝ) (v w : ℂ) : cross v (r • w) = r * cross v w := by
  simp only [cross, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring
@[simp] theorem cross_smul_left (r : ℝ) (v w : ℂ) : cross (r • v) w = r * cross v w := by
  simp only [cross, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring
@[simp] theorem orient_self_left (a b : ℂ) : orient a b a = 0 := by simp [orient]
@[simp] theorem orient_self_right (a b : ℂ) : orient a b b = 0 := by simp [orient]
theorem orient_cyclic (a b c : ℂ) : orient a b c = orient b c a := by
  simp only [orient, cross, Complex.sub_re, Complex.sub_im]
  ring
theorem orient_reverse (a b c : ℂ) : orient b a c = -orient a b c := by
  simp only [orient, cross, Complex.sub_re, Complex.sub_im]
  ring

theorem orient_combo (a b x y : ℂ) (s t : ℝ) (hst : s + t = 1) :
    orient a b (s • x + t • y) = s * orient a b x + t * orient a b y := by
  have he : (s • x + t • y) - a = s • (x - a) + t • (y - a) := by
    rw [smul_sub, smul_sub]
    have hh : s • a + t • a = a := by rw [← add_smul, hst, one_smul]
    linear_combination hh
  rw [orient, he, cross_add_right, cross_smul_right, cross_smul_right]
  rfl

theorem convex_orient_nonneg (a b : ℂ) : Convex ℝ {z | 0 ≤ orient a b z} := by
  intro x hx y hy s t hs ht hst
  change 0 ≤ orient a b (s • x + t • y)
  rw [orient_combo a b x y s t hst]
  exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)

theorem convexHull_orient_nonneg (a b : ℂ) (S : Set ℂ)
    (hS : ∀ z ∈ S, 0 ≤ orient a b z) :
    ∀ z ∈ convexHull ℝ S, 0 ≤ orient a b z :=
  convexHull_min hS (convex_orient_nonneg a b)

theorem mem_triangle_of_weights (a b c : ℂ) (s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    (1 - s - t) • a + s • b + t • c ∈ convexHull ℝ {a, b, c} := by
  apply mem_convexHull_of_exists_fintype (ι := Fin 3)
    ![1 - s - t, s, t] ![a, b, c]
  · intro i
    fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_succ, add_assoc]

theorem triangle_of_orient (a b c z : ℂ) (habc : 0 < orient a b c)
    (hab : 0 ≤ orient a b z) (hbc : 0 ≤ orient b c z) (hca : 0 ≤ orient c a z) :
    z ∈ convexHull ℝ {a, b, c} := by
  let D := orient a b c
  let s := orient c a z / D
  let t := orient a b z / D
  have hD : 0 < D := habc
  have hs : 0 ≤ s := div_nonneg hca hD.le
  have ht : 0 ≤ t := div_nonneg hab hD.le
  have hsum : orient c a z + orient a b z + orient b c z = D := by
    dsimp only [D, orient, cross]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  have hst : s + t ≤ 1 := by
    dsimp only [s, t]
    rw [← add_div, div_le_one hD]
    linarith
  have he : (1 - s - t) • a + s • b + t • c = z := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul]
    all_goals
      dsimp only [s, t]
      field_simp [hD.ne']
      dsimp only [D, orient, cross]
      simp only [Complex.sub_re, Complex.sub_im]
      ring
  rw [← he]
  exact mem_triangle_of_weights a b c s t hs ht hst

def crossCLM (v : ℂ) : ℂ →L[ℝ] ℝ :=
  v.re • Complex.imCLM - v.im • Complex.reCLM

@[simp] theorem crossCLM_apply (v z : ℂ) : crossCLM v z = cross v z := by
  simp [crossCLM, cross]

theorem crossCLM_surjective (v : ℂ) (hv : v ≠ 0) : Function.Surjective (crossCLM v) := by
  have hn : v.re ^ 2 + v.im ^ 2 ≠ 0 := by
    intro h
    have hr : v.re = 0 := by nlinarith [sq_nonneg v.im, sq_nonneg v.re]
    have hi : v.im = 0 := by nlinarith [sq_nonneg v.im, sq_nonneg v.re]
    exact hv (Complex.ext hr hi)
  intro r
  refine ⟨(r / (v.re ^ 2 + v.im ^ 2)) • (Complex.I * v), ?_⟩
  simp only [crossCLM_apply, cross_smul_right]
  have he : cross v (Complex.I * v) = v.re ^ 2 + v.im ^ 2 := by
    simp [cross, Complex.mul_re, Complex.mul_im]
    ring
  rw [he]
  exact div_mul_cancel₀ r hn

theorem interior_orient_pos (a b z : ℂ) (hab : a ≠ b)
    (hz : z ∈ interior {w | 0 ≤ orient a b w}) : 0 < orient a b z := by
  have ho : IsOpenMap (fun w : ℂ => crossCLM (b - a) (w - a)) :=
    ((crossCLM (b - a)).isOpenMap (crossCLM_surjective _ (sub_ne_zero.mpr hab.symm))).comp
      (Homeomorph.subRight a).isOpenMap
  have hm : z ∈ interior ((fun w : ℂ => crossCLM (b - a) (w - a)) ⁻¹' Ici 0) := by
    simpa only [Ici, preimage_ofPred_eq, crossCLM_apply, orient] using hz
  have h := ho.interior_preimage_subset_preimage_interior hm
  simpa only [interior_Ici, mem_preimage, mem_Ioi, crossCLM_apply, orient] using h

end WP.Geometry.EuclideanConvexFan
