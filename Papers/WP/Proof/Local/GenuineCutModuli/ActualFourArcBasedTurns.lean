import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local based turns of an ordered four-arc diagram are closed
under rotating the three adjacent curves and reversing their order.
Every automorphism stays in the original subgroup of automorphisms. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut.FourBoundary

variable {G : Type*} [Group G]

/-- One based pair of turns. Products are written in contour order,
so the two transformations twist opposite sides. -/
structure BasedTurns (M : Subgroup (MulAut G)) (a b c : G) where
  u : M
  v : M
  ua : u.val a = a
  ub : u.val b = b
  uc : u.val c = a * b * c * (a * b)⁻¹
  va : v.val a = a
  vn : v.val (b * c) = b * c
  vc : v.val c = b * c * c * (b * c)⁻¹

namespace BasedTurns

variable {M : Subgroup (MulAut G)} {a b c : G} (P : BasedTurns M a b c)

theorem inv_fixed (f : M) (a : G) (ha : f.val a = a) : (f⁻¹ : M).val a = a := by
  apply f.val.injective
  exact (f.val.apply_symm_apply a).trans ha.symm

theorem inv_conj (f : M) {x y : G} (hx : f.val x = x)
    (hy : f.val y = x * y * x⁻¹) : (f⁻¹ : M).val y = x⁻¹ * y * x := by
  apply f.val.injective
  change f.val (f.val.symm y) = _
  rw [f.val.apply_symm_apply, map_mul, map_mul, map_inv, hx, hy]
  group

theorem vb : P.v.val b = b * c * b * (b * c)⁻¹ := by
  have h := P.vn
  rw [map_mul, P.vc] at h
  apply mul_right_cancel (b := b * c * c * (b * c)⁻¹)
  rw [h]
  group

theorem vc' : P.v.val c = b * c * b⁻¹ := by
  rw [P.vc]
  group

theorem inv_vb : (P.v⁻¹ : M).val b = c⁻¹ * b * c := by
  rw [inv_conj P.v P.vn P.vb]
  group

theorem inv_vc' : (P.v⁻¹ : M).val (b * c * b⁻¹) = c := by
  rw [← P.vc']
  exact P.v.val.symm_apply_apply _

private theorem left_next_fixed : (P.v⁻¹ : M).val (a⁻¹ * (b * c)⁻¹) =
    a⁻¹ * (b * c)⁻¹ := by
  rw [map_mul, map_inv, map_inv, inv_fixed P.v _ P.va, inv_fixed P.v _ P.vn]

/-- Reverse the ordered pair using the other diagonal. -/
def swap : BasedTurns M a (a⁻¹ * (b * c)⁻¹) (b * c * b⁻¹) where
  u := P.v⁻¹
  v := P.u⁻¹
  ua := inv_fixed P.v _ P.va
  ub := P.left_next_fixed
  uc := by
    rw [P.inv_vc']
    group
  va := inv_fixed P.u _ P.ua
  vn := by
    rw [show a⁻¹ * (b * c)⁻¹ * (b * c * b⁻¹) = a⁻¹ * b⁻¹ by group,
      map_mul, map_inv, map_inv, inv_fixed P.u _ P.ua, inv_fixed P.u _ P.ub]
  vc := by
    have h := inv_conj P.u
      (show P.u.val (a * b) = a * b by rw [map_mul, P.ua, P.ub]) P.uc
    rw [map_mul, map_mul, map_inv, inv_fixed P.u _ P.ub, h]
    group

/-- Rotate the three actual adjacent labels. The compensating
conjugation changes the basepoint without changing the outer marking. -/
def rotate (hM : ∀ d : G, MulAut.conj d ∈ M) : BasedTurns M a (a⁻¹ * (b * c)⁻¹) b := by
  let j : M := ⟨MulAut.conj a⁻¹, hM _⟩
  let w : M := j * (P.v⁻¹ * P.u)
  have hw (g : G) : w.val g = a⁻¹ * (P.v⁻¹ : M).val (P.u.val g) * a := by
    change a⁻¹ * (P.v⁻¹ : M).val (P.u.val g) * (a⁻¹)⁻¹ = _
    rw [inv_inv]
  have wa : w.val a = a := by
    rw [hw, P.ua, inv_fixed P.v _ P.va]
    group
  have wc : w.val c = c := by
    rw [hw, P.uc, show a * b * c * (a * b)⁻¹ = a * (b * c * b⁻¹) * a⁻¹ by group,
      map_mul, map_mul, map_inv, inv_fixed P.v _ P.va, P.inv_vc']
    group
  refine ⟨P.v⁻¹, w, inv_fixed P.v _ P.va, P.left_next_fixed, ?_, wa, ?_, ?_⟩
  · rw [P.inv_vb]
    group
  · rw [show a⁻¹ * (b * c)⁻¹ * b = a⁻¹ * c⁻¹ by group, map_mul, map_inv, map_inv, wa, wc]
  · rw [hw, P.ub, P.inv_vb]
    group

end BasedTurns
end WP.V5.GenuineChildCut.FourBoundary

end

/-! Changing the first panel and reversing the cyclic orientation.
The compensating inner automorphisms use the two actual waist elements.
No identification of mapping classes is needed. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut.FourBoundary.BasedTurns

variable {G : Type*} [Group G] {M : Subgroup (MulAut G)} {a b c : G}
  (P : BasedTurns M a b c) (inner : ∀ g : G, MulAut.conj g ∈ M)

private def changeOrigin (g : G) : M := ⟨MulAut.conj g, inner g⟩

private theorem changed (g : G) (f : M) (x : G) :
    (changeOrigin inner g * f).val x = g * f.val x * g⁻¹ := rfl

theorem ud : P.u.val (a * b * c)⁻¹ =
    a * b * (a * b * c)⁻¹ * (a * b)⁻¹ := by
  rw [map_inv, map_mul, map_mul, P.ua, P.ub, P.uc]
  group

theorem vd : P.v.val (a * b * c)⁻¹ = (a * b * c)⁻¹ := by
  rw [mul_assoc, map_inv, map_mul, P.va, P.vn]

/-- Cyclically start at the next consecutive meridian. -/
def shift : BasedTurns M b c (a * b * c)⁻¹ where
  u := changeOrigin inner (b * c) * P.v⁻¹
  v := P.u⁻¹
  ua := by
    rw [changed, inv_conj P.v P.vn P.vb]
    group
  ub := by
    rw [changed, inv_conj P.v P.vn P.vc]
    group
  uc := by rw [changed, inv_fixed P.v _ P.vd]
  va := inv_fixed P.u _ P.ub
  vn := by
    rw [show c * (a * b * c)⁻¹ = (a * b)⁻¹ by group, map_inv,
      inv_fixed P.u _ (show P.u.val (a * b) = a * b by rw [map_mul, P.ua, P.ub])]
  vc := by
    rw [inv_conj P.u (show P.u.val (a * b) = a * b by rw [map_mul, P.ua, P.ub]) P.ud]
    group

/-- Reverse and invert the cyclic word, exchanging the two waists
while keeping the same unoriented third curve. -/
def reverseOrder : BasedTurns M c⁻¹ b⁻¹ a⁻¹ where
  u := changeOrigin inner (b * c)⁻¹ * P.v
  v := changeOrigin inner (a * b)⁻¹ * P.u
  ua := by rw [changed, map_inv, P.vc]; group
  ub := by rw [changed, map_inv, P.vb]; group
  uc := by rw [changed, map_inv, P.va]; group
  va := by rw [changed, map_inv, P.uc]; group
  vn := by rw [changed, map_mul, map_inv, map_inv, P.ua, P.ub]; group
  vc := by rw [changed, map_inv, P.ua]; group

/-- Extract true single-turn actions from the reversed pair
of chamber readouts. -/
def ofQuartet {a b c : G} (u v : M)
    (hua : u.val a⁻¹ = a⁻¹) (hum : u.val (a * b) = a * b)
    (hud : u.val (a * b * c) = a * b * (a * b * c) * (a * b)⁻¹)
    (hva : v.val a = a) (hvn : v.val (b * c) = b * c)
    (hvb : v.val b = b * c * b * (b * c)⁻¹) : BasedTurns M a b c := by
  have ha : u.val a = a := inv_injective ((map_inv u.val _).symm.trans hua)
  have hb : u.val b = b := by
    rw [map_mul, ha] at hum
    exact mul_left_cancel hum
  have hc : u.val c = a * b * c * (a * b)⁻¹ := by
    rw [map_mul, hum] at hud
    apply mul_left_cancel (a := a * b)
    rw [hud]
    group
  have hc' : v.val c = b * c * c * (b * c)⁻¹ := by
    rw [map_mul, hvb] at hvn
    apply mul_left_cancel (a := b * c * b * (b * c)⁻¹)
    rw [hvn]
    group
  exact ⟨u, v, ha, hb, hc, hva, hvn, hc'⟩

end WP.V5.GenuineChildCut.FourBoundary.BasedTurns

end

/-! Two trace-two factors of a positive hyperbolic diagonal move its
vertical axis across itself. The two witnessing heights are genuine
points of the upper half-plane. -/

noncomputable section
set_option autoImplicit false

open Matrix
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut.FourCusp

private theorem positive_diagonal_entries {r s a b c d : ℝ}
    (hr : 1 < r) (hs : s < 1) (ht : 2 < r + s)
    (hdet : a * d - b * c = 1) (ha : a + d = 2) (hb : d * r + a * s = 2) :
    0 < a ∧ 0 < d ∧ b * c < 0 := by
  have hx : 0 < a := by
    apply pos_of_mul_pos_left _ (sub_nonneg.mpr (le_trans hs.le hr.le))
    nlinarith only [hb, congrArg (· * r) ha, hr]
  have hy : 0 < d := by
    apply pos_of_mul_pos_left _ (sub_nonneg.mpr (le_trans hs.le hr.le))
    nlinarith only [hb, congrArg (· * s) ha, hs]
  have hne : a ≠ d := by
    intro h
    have u : a = 1 := by linarith only [ha, h]
    have v : d = 1 := by linarith only [ha, h]
    rw [u, v, one_mul, one_mul] at hb
    exact ht.ne hb.symm
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  exact ⟨hx, hy, by nlinarith only [hdet, hp, congrArg (fun v : ℝ => v ^ 2) ha]⟩

/-- The horizontal numerator has a simple positive-height zero. -/
theorem positive_vertical_root {a b c d : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hbc : b * c < 0) :
    ∃ y : ℝ, 0 < y ∧ b * d + (a * y) * (c * y) = 0 ∧
      b * d + (a * (2 * y)) * (c * (2 * y)) ≠ 0 := by
  have hb : b ≠ 0 := left_ne_zero_of_mul hbc.ne
  have hc : c ≠ 0 := right_ne_zero_of_mul hbc.ne
  have hp : 0 < -(b * d) / (a * c) := by
    rcases mul_neg_iff.mp hbc with h | h
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos h.1 hd))
        (mul_neg_of_pos_of_neg ha h.2)
    · exact div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos h.1 hd)) (mul_pos ha h.2)
  let y := Real.sqrt (-(b * d) / (a * c))
  have hy := Real.sq_sqrt hp.le
  have he : (a * y) * (c * y) = -(b * d) := by
    calc
      _ = y ^ 2 * (a * c) := by ring
      _ = _ := by rw [show y ^ 2 = _ from hy, div_mul_cancel₀ _ (mul_ne_zero ha.ne' hc)]
  refine ⟨y, Real.sqrt_pos.mpr hp, by rw [he, add_neg_cancel], ?_⟩
  rw [show a * (2 * y) * (c * (2 * y)) = 4 * (a * y * (c * y)) by ring, he,
    show b * d + 4 * -(b * d) = -3 * (b * d) by ring]
  exact mul_ne_zero (by norm_num) (mul_ne_zero hb hd.ne')

private theorem vertical_re (A : SL(2, ℝ)) (y : ℝ) (hy : 0 < y) :
    (A • (UpperHalfPlane.mk ⟨0, y⟩ hy)).re =
      (A 0 1 * A 1 1 + A 0 0 * y * (A 1 0 * y)) /
      (A 1 1 * A 1 1 + A 1 0 * y * (A 1 0 * y)) := by
  rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply, Complex.div_re,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.normSq_apply, mul_zero, zero_mul, sub_zero, add_zero,
    zero_add, add_div, zero_div]
  exact add_comm _ _

theorem vertical_crossing_of_trace_two (A B : SL(2, ℝ))
    (ha : trace A.val = 2) (hb : trace B.val = 2)
    (r : ℝ) (hr : 1 < r) (hr₀ : r ≠ 0)
    (h : A * B = Matrix.SpecialLinearGroup.diag2 r hr₀) :
    ∃ z w : ℍ, z.re = 0 ∧ w.re = 0 ∧ (A • z).re = 0 ∧ (A • w).re ≠ 0 := by
  have hs : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have ht : 2 < r + r⁻¹ := by
    nlinarith only [mul_neg_of_pos_of_neg (sub_pos.mpr hr) (sub_neg.mpr hs),
      mul_inv_cancel₀ hr₀]
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa only [det_fin_two] using A.property
  have he : B = A⁻¹ * Matrix.SpecialLinearGroup.diag2 r hr₀ := by
    rw [← h, inv_mul_cancel_left]
  have hs' : A 1 1 * r + A 0 0 * r⁻¹ = 2 := by
    rw [he] at hb
    change trace (A.val.adjugate * (Matrix.SpecialLinearGroup.diag2 r hr₀).val) = 2 at hb
    simpa [Matrix.adjugate_fin_two, Matrix.SpecialLinearGroup.diag2_coe', trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two] using hb
  rw [trace_fin_two] at ha
  obtain ⟨hu, hv, hw⟩ := positive_diagonal_entries hr hs ht hd ha hs'
  obtain ⟨y, hy, h₀, h₁⟩ := positive_vertical_root hu hv hw
  have h₂ : 0 < 2 * y := mul_pos zero_lt_two hy
  refine ⟨UpperHalfPlane.mk ⟨0, y⟩ hy, UpperHalfPlane.mk ⟨0, 2 * y⟩ h₂, rfl, rfl, ?_, ?_⟩
  · rw [vertical_re, h₀, zero_div]
  · rw [vertical_re]
    exact div_ne_zero h₁ (add_pos_of_pos_of_nonneg (mul_pos hv hv) (mul_self_nonneg _)).ne'

end WP.V5.GenuineChildCut.FourCusp

end
