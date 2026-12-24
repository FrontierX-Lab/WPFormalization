import Papers.WP.Proof.Geometry.ActualPantsReflectionLengths
import Papers.WP.Proof.Geometry.FiniteDisjointReflectionChamber

/-! The original hyperbolic half-planes for the three prescribed pants mirrors. -/

noncomputable section

open scoped UpperHalfPlane MatrixGroups Topology Matrix
open Set

namespace WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.ConvexDomain

def semicircleFrame (a R : ℝ) (hR : 0 < R) : SL(2, ℝ) :=
  endpointFrame (a - R) (a + R) (by linarith)

private theorem semicircleFrame_re (a R : ℝ) (hR : 0 < R) (z : ℍ) :
    ∃ k : ℝ, 0 < k ∧
      ((semicircleFrame a R hR)⁻¹ • z).re = k * (R ^ 2 - ((z.re - a) ^ 2 + z.im ^ 2)) := by
  have hD : a + R - (a - R) = 2 * R := by ring
  unfold semicircleFrame
  rw [specialLinear_smul_re, endpointFrame_inv_val]
  change
    ∃ k : ℝ, 0 < k ∧
      ((1 * z.re + -(a - R)) * (-(1 / (a + R - (a - R))) * z.re +
        (a + R) / (a + R - (a - R))) + 1 * -(1 / (a + R - (a - R))) * z.im ^ 2) /
        ((-(1 / (a + R - (a - R))) * z.re + (a + R) / (a + R - (a - R))) ^ 2 +
          (-(1 / (a + R - (a - R))) * z.im) ^ 2) =
        k * (R ^ 2 - ((z.re - a) ^ 2 + z.im ^ 2))
  rw [hD]
  let d := (-(1 / (2 * R)) * z.re + (a + R) / (2 * R)) ^ 2 +
    (-(1 / (2 * R)) * z.im) ^ 2
  have hd : 0 < d := by
    apply add_pos_of_nonneg_of_pos (sq_nonneg _)
    exact sq_pos_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero (by positivity)))
      z.im_pos.ne')
  refine ⟨(2 * R * d)⁻¹, inv_pos.mpr (by positivity), ?_⟩
  change _ / d = _
  rw [div_eq_iff hd.ne']
  field_simp [hR.ne', hd.ne']
  ring

private theorem quarterTurn_inv_re_nonpos_iff (z : ℍ) :
    (Classification.quarterTurn⁻¹ • z).re ≤ 0 ↔ 0 ≤ z.re := by
  have ha : Classification.quarterTurn⁻¹ 0 0 = 0 := by
    rw [Classification.quarterTurn_inv_val]
    rfl
  have hd : Classification.quarterTurn⁻¹ 1 1 = 0 := by
    rw [Classification.quarterTurn_inv_val]
    rfl
  obtain ⟨he, hp⟩ := antidiagonal_re Classification.quarterTurn⁻¹ ha hd z
  rw [he, div_le_iff₀ hp, zero_mul, neg_nonpos]

theorem semicircleFrame_closed_negative (a R : ℝ) (hR : 0 < R) (z : ℍ) :
    ((semicircleFrame a R hR)⁻¹ • z).re ≤ 0 ↔
      R ^ 2 ≤ (z.re - a) ^ 2 + z.im ^ 2 := by
  obtain ⟨k, hk, he⟩ := semicircleFrame_re a R hR z
  rw [he]
  constructor
  · intro h
    exact le_of_not_gt fun hh => (mul_pos hk (sub_pos.mpr hh)).not_ge h
  · exact fun h => mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr h)

theorem semicircleFrame_reversed_closed_negative (a R : ℝ) (hR : 0 < R) (z : ℍ) :
    (((semicircleFrame a R hR) * Classification.quarterTurn)⁻¹ • z).re ≤ 0 ↔
      (z.re - a) ^ 2 + z.im ^ 2 ≤ R ^ 2 := by
  rw [mul_inv_rev, mul_smul, quarterTurn_inv_re_nonpos_iff]
  obtain ⟨k, hk, he⟩ := semicircleFrame_re a R hR z
  rw [he, mul_nonneg_iff_of_pos_left hk, sub_nonneg]

/-- The frames point toward the region between the two concentric mirrors
and outside the third circle. -/
def prescribedPantsMirrorFrames (R₀ R₁ r x : ℝ)
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hr : 0 < r) : Fin 3 → SL(2, ℝ) :=
  ![semicircleFrame 0 R₀ hR₀ * Classification.quarterTurn,
    semicircleFrame 0 R₁ hR₁,
    semicircleFrame x r hr * Classification.quarterTurn]

/-- All three complete closed exterior half-planes are disjoint upstairs,
including the case where two mirrors meet at an ideal endpoint. -/
theorem prescribedPantsMirrorFrames_disjoint (R₀ R₁ r x : ℝ)
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hr : 0 < r)
    (hRing : R₀ < R₁) (hInner : R₀ + r ≤ x) (hOuter : x + r ≤ R₁) :
    Pairwise fun i j =>
      Disjoint {z : ℍ | ((prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr i)⁻¹ • z).re ≤ 0}
        {z : ℍ | ((prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr j)⁻¹ • z).re ≤ 0} := by
  have h01 (z : ℍ) (h0 : z.re ^ 2 + z.im ^ 2 ≤ R₀ ^ 2)
      (h1 : R₁ ^ 2 ≤ z.re ^ 2 + z.im ^ 2) : False := by
    nlinarith [mul_pos (sub_pos.mpr hRing) (add_pos hR₀ hR₁)]
  have h02 (z : ℍ) (h0 : z.re ^ 2 + z.im ^ 2 ≤ R₀ ^ 2)
      (h2 : (z.re - x) ^ 2 + z.im ^ 2 ≤ r ^ 2) : False := by
    have hy := sq_pos_of_ne_zero z.im_pos.ne'
    have hz0 : |z.re| < R₀ := by
      apply (sq_lt_sq₀ (abs_nonneg _) hR₀.le).mp
      rw [sq_abs]
      linarith
    have hz2 : |z.re - x| < r := by
      apply (sq_lt_sq₀ (abs_nonneg _) hr.le).mp
      rw [sq_abs]
      linarith
    linarith [le_abs_self z.re, neg_abs_le (z.re - x)]
  have h12 (z : ℍ) (h1 : R₁ ^ 2 ≤ z.re ^ 2 + z.im ^ 2)
      (h2 : (z.re - x) ^ 2 + z.im ^ 2 ≤ r ^ 2) : False := by
    have hx : 0 < x := by linarith
    have hz2 : |z.re - x| < r := by
      apply (sq_lt_sq₀ (abs_nonneg _) hr.le).mp
      rw [sq_abs]
      linarith [sq_pos_of_ne_zero z.im_pos.ne']
    have hz2' : z.re - x < r := (le_abs_self _).trans_lt hz2
    have hs : (x + r) ^ 2 ≤ R₁ ^ 2 := (sq_le_sq₀ (by positivity) hR₁.le).mpr hOuter
    nlinarith [mul_lt_mul_of_pos_left hz2' hx]
  let P := prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr
  have h0 (z : ℍ) : ((P 0)⁻¹ • z).re ≤ 0 ↔ z.re ^ 2 + z.im ^ 2 ≤ R₀ ^ 2 := by
    rw [show P 0 = semicircleFrame 0 R₀ hR₀ * Classification.quarterTurn from rfl]
    simpa only [sub_zero] using semicircleFrame_reversed_closed_negative 0 R₀ hR₀ z
  have h1 (z : ℍ) : ((P 1)⁻¹ • z).re ≤ 0 ↔ R₁ ^ 2 ≤ z.re ^ 2 + z.im ^ 2 := by
    rw [show P 1 = semicircleFrame 0 R₁ hR₁ from rfl]
    simpa only [sub_zero] using semicircleFrame_closed_negative 0 R₁ hR₁ z
  have h2 (z : ℍ) : ((P 2)⁻¹ • z).re ≤ 0 ↔ (z.re - x) ^ 2 + z.im ^ 2 ≤ r ^ 2 :=
    semicircleFrame_reversed_closed_negative x r hr z
  intro i j hij
  rw [Set.disjoint_left]
  intro z hi hj
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact h01 z ((h0 z).mp hi) ((h1 z).mp hj)
  · exact h02 z ((h0 z).mp hi) ((h2 z).mp hj)
  · exact h01 z ((h0 z).mp hj) ((h1 z).mp hi)
  · exact hij rfl
  · exact h12 z ((h1 z).mp hi) ((h2 z).mp hj)
  · exact h02 z ((h0 z).mp hj) ((h2 z).mp hi)
  · exact h12 z ((h1 z).mp hj) ((h2 z).mp hi)
  · exact hij rfl

/-- A specified point on the vertical axis is strictly inside all three
chosen half-planes. -/
theorem prescribedPantsMirrorFrames_nonempty (R₀ R₁ r x : ℝ)
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hr : 0 < r)
    (hRing : R₀ < R₁) (hInner : R₀ + r ≤ x) :
    ∃ z : ℍ, ∀ i, 0 < ((prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr i)⁻¹ • z).re := by
  let y := (R₀ + R₁) / 2
  have hy : 0 < y := by dsimp [y]; positivity
  have hy₀ : R₀ < y := by dsimp [y]; linarith
  have hy₁ : y < R₁ := by dsimp [y]; linarith
  let z : ℍ := ⟨⟨0, y⟩, hy⟩
  refine ⟨z, fun i => lt_of_not_ge ?_⟩
  fin_cases i
  · change ¬(((semicircleFrame 0 R₀ hR₀) * Classification.quarterTurn)⁻¹ • z).re ≤ 0
    rw [semicircleFrame_reversed_closed_negative]
    change (0 - 0) ^ 2 + y ^ 2 ≤ R₀ ^ 2 → False
    intro hz
    nlinarith [mul_pos (sub_pos.mpr hy₀) (add_pos hy hR₀)]
  · change ¬((semicircleFrame 0 R₁ hR₁)⁻¹ • z).re ≤ 0
    rw [semicircleFrame_closed_negative]
    change R₁ ^ 2 ≤ (0 - 0) ^ 2 + y ^ 2 → False
    intro hz
    nlinarith [mul_pos (sub_pos.mpr hy₁) (add_pos hR₁ hy)]
  · change ¬(((semicircleFrame x r hr) * Classification.quarterTurn)⁻¹ • z).re ≤ 0
    rw [semicircleFrame_reversed_closed_negative]
    change (0 - x) ^ 2 + y ^ 2 ≤ r ^ 2 → False
    intro hz
    have hrx : r < x := by linarith
    nlinarith [mul_pos (sub_pos.mpr hrx) (add_pos (hr.trans hrx) hr), sq_nonneg y]

end WP.V5.Local.BorderedSource
