import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! The valence-one vertex is the square of the upper half-plane, slit
along its genuine outgoing ray. The square root of the arclength coordinate
makes the two zero rails retain the same original positive ray. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.GeodesicNeighborhood

private def terminalDartRoot (b : Bool) (s r : ℝ) : ℂ :=
  ((if b then Real.sqrt s else -Real.sqrt s : ℝ) : ℂ) + r * Complex.I

/-- The two sides of a terminal dart are literal upper-half-plane square
coordinates, sharing the negative ray as their common seam. -/
def terminalDartCap (b : Bool) (s r : ℝ) : ℂ := terminalDartRoot b s r ^ 2

private theorem terminalDartRoot_re (b : Bool) (s r : ℝ) :
    (terminalDartRoot b s r).re = if b then Real.sqrt s else -Real.sqrt s := by
  simp [terminalDartRoot]

private theorem terminalDartRoot_im (b : Bool) (s r : ℝ) :
    (terminalDartRoot b s r).im = r := by simp [terminalDartRoot]

/-- Both terminal sides retain the literal outgoing ray at the zero
spine, and both match on the same radial seam. -/
theorem terminalDartCap_floor_and_seam :
    (∀ (b : Bool) (s : ℝ), 0 ≤ s → terminalDartCap b s 0 = s) ∧
      ∀ r : ℝ, terminalDartCap true 0 r = terminalDartCap false 0 r := by
  constructor
  · intro b s hs
    have h : terminalDartRoot b s 0 =
        ((if b then Real.sqrt s else -Real.sqrt s : ℝ) : ℂ) := by simp [terminalDartRoot]
    rw [terminalDartCap,h,←Complex.ofReal_pow]
    congr 1
    cases b <;> simp [Real.sq_sqrt hs]
  · intro r
    simp [terminalDartCap,terminalDartRoot]

/-- On positive radial levels, equal terminal collar points have equal
longitudinal parameters and heights. Different sides meet only at the
literal common end seam. -/
theorem terminalDartCap_fibres (b c : Bool) {s t r q : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 < r) (hq : 0 < q)
    (h : terminalDartCap b s r = terminalDartCap c t q) :
    s = t ∧ r = q ∧ (b = c ∨ s = 0) := by
  let x := terminalDartRoot b s r
  let y := terminalDartRoot c t q
  have he : x^2 = y^2 := h
  have hZero : (x-y) * (x+y) = 0 := by linear_combination he
  have hXY : x = y := by
    rcases mul_eq_zero.mp hZero with h₁ | h₂
    · exact sub_eq_zero.mp h₁
    · have hIm := congrArg Complex.im h₂
      change (terminalDartRoot b s r + terminalDartRoot c t q).im = (0 : ℂ).im at hIm
      rw [Complex.add_im,terminalDartRoot_im,terminalDartRoot_im,Complex.zero_im] at hIm
      exfalso
      linarith only [hIm,hr,hq]
  have hIm := congrArg Complex.im hXY
  change (terminalDartRoot b s r).im = (terminalDartRoot c t q).im at hIm
  rw [terminalDartRoot_im,terminalDartRoot_im] at hIm
  have hRe := congrArg Complex.re hXY
  change (terminalDartRoot b s r).re = (terminalDartRoot c t q).re at hRe
  rw [terminalDartRoot_re,terminalDartRoot_re] at hRe
  have hi (a : Bool) (v : ℝ) (hv : 0 ≤ v) :
      (if a then Real.sqrt v else -Real.sqrt v)^2 = v := by
    cases a <;> simp [Real.sq_sqrt hv]
  have hst := congrArg (fun q : ℝ => q^2) hRe
  rw [hi b s hs,hi c t ht] at hst
  refine ⟨hst,hIm,?_⟩
  by_cases hbc : b = c
  · exact Or.inl hbc
  · right
    subst t
    have hSqrt : Real.sqrt s = 0 := by
      cases b <;> cases c
      · exact False.elim (hbc rfl)
      · change -Real.sqrt s = Real.sqrt s at hRe
        linarith only [hRe]
      · change Real.sqrt s = -Real.sqrt s at hRe
        linarith only [hRe]
      · exact False.elim (hbc rfl)
    rw [←Real.sq_sqrt hs,hSqrt]
    norm_num

/-- At positive radial levels the terminal cap is disjoint from the
outgoing spine, which in these coordinates is the nonnegative real ray. -/
theorem terminalDartCap_avoids_spine (b : Bool) (s r : ℝ) (hr : 0 < r) :
    ¬((terminalDartCap b s r).im = 0 ∧ 0 ≤ (terminalDartCap b s r).re) := by
  rintro ⟨hIm,hRe⟩
  let v := terminalDartRoot b s r
  have hv : v.im = r := terminalDartRoot_im b s r
  change (v^2).im = 0 at hIm
  rw [pow_two,Complex.mul_im,hv] at hIm
  have hR : v.re = 0 := by
    have hh : 2*r*v.re = 0 := by linear_combination hIm
    exact (mul_eq_zero.mp hh).resolve_left (by positivity)
  change 0 ≤ (v^2).re at hRe
  rw [pow_two,Complex.mul_re,hR,hv] at hRe
  nlinarith only [hRe,sq_pos_of_pos hr]

/-- Every small planar point lies in a small terminal chart. The two
written bounds allow the same cyclic collar width to be chosen uniformly
with the positive-width ordinary vertex sectors. -/
theorem exists_terminalDartCap_preimage (z : ℂ) :
    ∃ (b : Bool) (s r : ℝ), 0 ≤ s ∧ 0 ≤ r ∧ terminalDartCap b s r = z ∧
      s ≤ ‖z‖ ∧ r^2 ≤ ‖z‖ := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < (2 : ℕ))
  let v := if 0 ≤ w.im then w else -w
  have hvIm : 0 ≤ v.im := by
    dsimp only [v]
    split_ifs with hh
    · exact hh
    · rw [Complex.neg_im]
      exact neg_nonneg.mpr (le_of_not_ge hh)
  have hvSq : v^2 = z := by
    dsimp only [v]
    split_ifs <;> simp [hw]
  let s := v.re^2
  let b := decide (0 ≤ v.re)
  have hRoot : terminalDartRoot b s v.im = v := by
    apply Complex.ext
    · rw [terminalDartRoot_re]
      dsimp only [b,s]
      rw [Real.sqrt_sq_eq_abs]
      split_ifs with hh
      · rw [abs_of_nonneg (of_decide_eq_true hh)]
      · have hn : ¬0 ≤ v.re := fun h => hh (decide_eq_true h)
        rw [abs_of_neg (lt_of_not_ge hn),neg_neg]
    · exact terminalDartRoot_im b s v.im
  have hNorm : ‖z‖ = v.re^2 + v.im^2 := by
    rw [←hvSq,norm_pow,Complex.sq_norm,Complex.normSq_apply]
    ring
  refine ⟨b,s,v.im,sq_nonneg _,hvIm,?_,?_,?_⟩
  · rw [terminalDartCap,hRoot,hvSq]
  · rw [hNorm]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [hNorm]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- A whole open ball about the vertex lies in any prescribed positive
terminal cap widths. This is the required local coverage at valence one. -/
theorem terminalDartCap_small_ball (a b : ℝ) (hb : 0 < b) (z : ℂ)
    (hz : ‖z‖ < min a (b^2)) :
    ∃ (side : Bool) (s r : ℝ), 0 ≤ s ∧ s < a ∧ 0 ≤ r ∧ r < b ∧
      terminalDartCap side s r = z := by
  obtain ⟨side,s,r,hs,hr,he,hsa,hrb⟩ := exists_terminalDartCap_preimage z
  have hs' := hsa.trans_lt (hz.trans_le (min_le_left _ _))
  have hr' : r < b := by
    by_contra! hn
    have h := mul_self_le_mul_self hb.le hn
    nlinarith only [h,hrb,hz.trans_le (min_le_right _ _)]
  exact ⟨side,s,r,hs,hs',hr,hr',he⟩

end WP.V5.Stage1.GeodesicNeighborhood
