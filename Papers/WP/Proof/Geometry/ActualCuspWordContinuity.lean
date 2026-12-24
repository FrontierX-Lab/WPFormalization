import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A trace-square test for fixed simple cusp arcs. It uses only the
length spectrum of fixed words, so a family of continuously varying
conjugators or a global coherent choice of lifts is unnecessary. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open Set

variable {G : Type*} [Group G]

/-- Square of the lower-left entry in the unit cusp frame. -/
def cuspWordSquare (Q : G → ℝ) (p a : G) : ℝ := (Q (a * p) + Q (a * p⁻¹) - 2 * Q a) / 2

/-- Signed relative position of a word and its neighbouring cusp translate. -/
def cuspWordShift (Q : G → ℝ) (p a : G) : ℝ :=
  (Q (a * p) - Q (a * p⁻¹)) / (4 * cuspWordSquare Q p a)

/-- Ordered product of the two factors in a real Möbius crossing. -/
def cuspWordCrossing (Q : G → ℝ) (p a b : G) : ℝ :=
  (1 + (cuspWordSquare Q p (a⁻¹ * b) * cuspWordSquare Q p (b * a) -
    cuspWordSquare Q p b * cuspWordSquare Q p (a⁻¹ * b * a)) / cuspWordSquare Q p a ^ 2) / 2

def cuspArcTest (Q : G → ℝ) (p a : G) : Prop :=
  cuspWordSquare Q p a ≠ 0 ∧ cuspWordShift Q p a ∈ Ioo (0 : ℝ) 1 ∧
    ∀ b, cuspWordCrossing Q p a b ∉ Ioo (0 : ℝ) 1

variable {X : Type*} [TopologicalSpace X] (Q : X → G → ℝ)
  (hQ : ∀ a, Continuous fun x => Q x a) (p : G)

include hQ in
theorem continuous_cuspWordSquare (a : G) :
    Continuous fun x => cuspWordSquare (Q x) p a :=
  (((hQ _).add (hQ _)).sub (continuous_const.mul (hQ a))).div_const _

include hQ in
theorem continuous_cuspWordShift (a : G) (ha : ∀ x, cuspWordSquare (Q x) p a ≠ 0) :
    Continuous fun x => cuspWordShift (Q x) p a :=
  ((hQ _).sub (hQ _)).div (continuous_const.mul (continuous_cuspWordSquare Q hQ p a))
    fun x => mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (ha x)

include hQ in
theorem continuous_cuspWordCrossing (a b : G)
    (ha : ∀ x, cuspWordSquare (Q x) p a ≠ 0) :
    Continuous fun x => cuspWordCrossing (Q x) p a b := by
  have h := continuous_cuspWordSquare Q hQ p
  exact (continuous_const.add ((((h _).mul (h _)).sub ((h _).mul (h _))).div
    ((h a).pow 2) (fun x => pow_ne_zero _ (ha x)))).div_const _

variable [PreconnectedSpace X]

private theorem same_open_interval {f : X → ℝ} (hf : Continuous f)
    (h₀ : ∀ x y, f x = 0 → f y = 0) (h₁ : ∀ x y, f x = 1 → f y = 1)
    (x y : X) (hx : f x ∈ Ioo 0 1) : f y ∈ Ioo 0 1 := by
  constructor
  · by_contra! h
    obtain ⟨z, hz⟩ := intermediate_value_univ₂ hf (continuous_const (y := (0 : ℝ))) h hx.1.le
    exact hx.1.ne' (h₀ z x hz)
  · by_contra! h
    obtain ⟨z, hz⟩ := intermediate_value_univ₂ hf (continuous_const (y := (1 : ℝ))) hx.2.le h
    exact hx.2.ne (h₁ z x hz)

include hQ in
/-- Crossing walls are precisely identities in the fixed peripheral
subgroup. On a connected parameter space the complete set of tests is
therefore constant even when the matrix lifts vary discontinuously. -/
theorem cuspArcTest_iff_of_connected
    (hc : ∀ a x, cuspWordSquare (Q x) p a = 0 ↔ ∃ n : ℤ, a = p ^ n)
    (hs : ∀ a x, cuspWordSquare (Q x) p a ≠ 0 →
      cuspWordShift (Q x) p a ≠ 0 ∧ cuspWordShift (Q x) p a ≠ 1)
    (he : ∀ a b x, cuspWordSquare (Q x) p a ≠ 0 →
      let P := cuspWordCrossing (Q x) p a b
      let C := cuspWordSquare (Q x) p
      P ^ 2 * C a ^ 2 = C (a⁻¹ * b) * C (b * a) ∧
        (1 - P) ^ 2 * C a ^ 2 = C b * C (a⁻¹ * b * a))
    (a : G) (x y : X) : cuspArcTest (Q x) p a ↔ cuspArcTest (Q y) p a := by
  have hc' (g : G) (u v : X) :
      cuspWordSquare (Q u) p g = 0 ↔ cuspWordSquare (Q v) p g = 0 :=
    (hc g u).trans (hc g v).symm
  by_cases h : cuspWordSquare (Q x) p a = 0
  · simp [cuspArcTest, h, (hc' a x y).mp h]
  have ha (z : X) : cuspWordSquare (Q z) p a ≠ 0 := mt (hc' a z x).mp h
  have hi := continuous_cuspWordShift Q hQ p a ha
  have hshift (u v : X) := same_open_interval hi
    (fun r _ h₀ => ((hs a r (ha r)).1 h₀).elim)
    (fun r _ h₁ => ((hs a r (ha r)).2 h₁).elim) u v
  have hw (b : G) (u v : X) :
      cuspWordCrossing (Q u) p a b ∈ Ioo 0 1 → cuspWordCrossing (Q v) p a b ∈ Ioo 0 1 := by
    let P (r : X) := cuspWordCrossing (Q r) p a b
    have h₀ (r : X) : P r = 0 ↔ cuspWordSquare (Q r) p (a⁻¹ * b) = 0 ∨
        cuspWordSquare (Q r) p (b * a) = 0 := by
      rw [← mul_eq_zero, ← (he a b r (ha r)).1, mul_eq_zero]
      simp [P, ha r]
    have h₁ (r : X) : P r = 1 ↔ cuspWordSquare (Q r) p b = 0 ∨
        cuspWordSquare (Q r) p (a⁻¹ * b * a) = 0 := by
      rw [← mul_eq_zero, ← (he a b r (ha r)).2, mul_eq_zero]
      rw [sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, or_iff_left (ha r)]
      exact eq_comm
    exact same_open_interval (continuous_cuspWordCrossing Q hQ p a b ha)
      (fun r s hz => (h₀ s).mpr ((or_congr (hc' _ r s) (hc' _ r s)).mp ((h₀ r).mp hz)))
      (fun r s hz => (h₁ s).mpr ((or_congr (hc' _ r s) (hc' _ r s)).mp ((h₁ r).mp hz))) u v
  exact ⟨fun hx => ⟨ha y, hshift x y hx.2.1, fun b => mt (hw b y x) (hx.2.2 b)⟩,
    fun hy => ⟨ha x, hshift y x hy.2.1, fun b => mt (hw b x y) (hy.2.2 b)⟩⟩

end WP.Geometry.HyperbolicGaps
