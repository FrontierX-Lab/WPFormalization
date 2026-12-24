import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! An open interval of truly intersecting vertical geodesics for
every real special-linear element whose bottom-left entry and trace
are nonzero. The intersection point is obtained by solving the actual
Möbius equation in the upper half-plane. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open Filter Set Metric
open scoped UpperHalfPlane MatrixGroups Topology

def verticalPoint (x y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨x, y⟩, hy⟩

private theorem real_smul (A : SL(2, ℝ)) (z : ℍ) :
    (A • z).re =
      ((A 0 0 * z.re + A 0 1) * (A 1 0 * z.re + A 1 1) + A 0 0 * z.im * (A 1 0 * z.im)) /
        ((A 1 0 * z.re + A 1 1) ^ 2 + (A 1 0 * z.im) ^ 2) := by
  rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_specialLinearGroup_apply, Complex.div_re,
    ← add_div]
  simp [Complex.normSq_apply, sq]

theorem vertical_frame_coordinate (p z : ℍ) :
    (p.toSL2R • z).re = p.re + p.im * z.re := by
  have hs := Real.sqrt_pos.mpr p.im_pos
  rw [real_smul]
  let q := Real.sqrt p.im
  change ((q * z.re + p.re / q) * (0 * z.re + 1 / q) + q * z.im * (0 * z.im)) /
    ((0 * z.re + 1 / q) ^ 2 + (0 * z.im) ^ 2) = _
  calc
    _ = p.re + q ^ 2 * z.re := by
      simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by decide : 2 ≠ 0)]
      have hq : q ≠ 0 := hs.ne'
      field_simp
      ring
    _ = _ := by rw [show q ^ 2 = p.im from Real.sq_sqrt p.im_pos.le]

def crosses (A : SL(2, ℝ)) (u : ℝ) : Prop :=
  A 1 0 ≠ 0 ∧ (A 0 0 - A 1 0 * u) * (A 1 0 * u + A 1 1) ∈ Ioo 0 1

private theorem vertical_height {a b c d u : ℝ} (hc : c ≠ 0) (hdet : a * d - b * c = 1)
    (ht : (a - c * u) * (c * u + d) ∈ Ioo 0 1) :
    ∃ y : ℝ, 0 < y ∧
      ((a * u + b) * (c * u + d) + a * y * (c * y)) /
        ((c * u + d) ^ 2 + (c * y) ^ 2) = u := by
  let s := c * u + d
  let t := (a - c * u) * s
  have hs : s ≠ 0 := right_ne_zero_of_mul ht.1.ne'
  have ht₀ : 0 < t := ht.1
  have ht₁ : 0 < 1 - t := sub_pos.mpr ht.2
  let y := Real.sqrt (s ^ 2 * (1 - t) / (t * c ^ 2))
  have hi : 0 < s ^ 2 * (1 - t) / (t * c ^ 2) :=
    div_pos (mul_pos (sq_pos_of_ne_zero hs) ht₁) (mul_pos ht₀ (sq_pos_of_ne_zero hc))
  have hy : 0 < y := Real.sqrt_pos.mpr hi
  have hsq : y ^ 2 * (t * c ^ 2) = s ^ 2 * (1 - t) :=
    (eq_div_iff (mul_ne_zero ht₀.ne' (pow_ne_zero _ hc))).mp (Real.sq_sqrt hi.le)
  have hd : 0 < (c * u + d) ^ 2 + (c * y) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (sq_nonneg _)
  refine ⟨y, hy, (div_eq_iff hd.ne').mpr ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hs hc)
  unfold t s at hsq
  unfold s
  linear_combination hsq - (c * u + d) ^ 2 * hdet

theorem crosses_intersection {A : SL(2, ℝ)} {u : ℝ} (h : crosses A u) :
    ∃ z : ℍ, z.re = u ∧ (A • z).re = u := by
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  obtain ⟨y, hy, he⟩ := vertical_height h.1 hd h.2
  refine ⟨verticalPoint u y hy, rfl, ?_⟩
  rw [real_smul]
  exact he

private theorem crossing_coordinate {a c d : ℝ} (hc : c ≠ 0) (ht : a + d ≠ 0) :
    ∃ u, (a - c * u) * (c * u + d) ∈ Ioo (0 : ℝ) 1 := by
  let s := a + d
  let q := 1 + s ^ 2
  have hq : 0 < q := by unfold q; positivity
  have hs : 0 < s ^ 2 := sq_pos_of_ne_zero ht
  let u := (a - s / q) / c
  refine ⟨u, ?_⟩
  have he : (a - c * u) * (c * u + d) = (s ^ 2 / q) ^ 2 := by
    rw [show c * u = a - s / q from mul_div_cancel₀ _ hc]
    field_simp
    unfold q s
    ring
  rw [he]
  exact ⟨pow_pos (div_pos hs hq) _,
    pow_lt_one₀ (div_nonneg hs.le hq.le) ((div_lt_one hq).mpr (lt_one_add _)) (by decide)⟩

theorem isOpen_crosses : IsOpen {p : SL(2, ℝ) × ℝ | crosses p.1 p.2} := by
  have hm : Continuous (fun A : SL(2, ℝ) => (A : Matrix (Fin 2) (Fin 2) ℝ)) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous
  have hc (i j : Fin 2) : Continuous (fun p : SL(2, ℝ) × ℝ => p.1 i j) :=
    (hm.comp continuous_fst).matrix_elem i j
  exact (isOpen_ne_fun (hc 1 0) continuous_const).inter
    (isOpen_Ioo.preimage (((hc 0 0).sub ((hc 1 0).mul continuous_snd)).mul
      (((hc 1 0).mul continuous_snd).add (hc 1 1))))

/-- A single positive-radius interval works for all sufficiently late
members of a convergent sequence of real Möbius transformations. -/
theorem crossing_interval {A : SL(2, ℝ)} (hc : A 1 0 ≠ 0) (ht : Matrix.trace A.val ≠ 0)
    {B : ℕ → SL(2, ℝ)} (hb : Tendsto B atTop (𝓝 A)) :
    ∃ b r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ u ∈ closedBall b r, crosses (B n) u := by
  rw [Matrix.trace_fin_two] at ht
  obtain ⟨b, h⟩ := crossing_coordinate hc ht
  have hn := isOpen_crosses.mem_nhds (x := (A, b)) ⟨hc, h⟩
  rw [nhds_prod_eq] at hn
  obtain ⟨U, hU, V, hV, hm⟩ := Filter.mem_prod_iff.mp hn
  obtain ⟨r, hr, hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  refine ⟨b, r, hr, ?_⟩
  filter_upwards [hb.eventually hU] with n hn
  exact fun u hu => hm (show (B n, u) ∈ U ×ˢ V from ⟨hn, hi hu⟩)

end WP.Geometry.HyperbolicGaps
