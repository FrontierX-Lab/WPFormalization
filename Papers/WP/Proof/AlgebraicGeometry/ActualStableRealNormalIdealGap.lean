import Papers.WP.Proof.Geometry.ActualRescaledRayDensity
import Papers.WP.Proof.Geometry.ActualVerticalRayCrossing

/-! A supporting geodesic leaves a definite interval missing in a convergent frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology

def polynomial (A : SL(2, ℝ)) (x : ℝ) :=
  (A 0 0 * x + A 0 1) * (A 1 0 * x + A 1 1)

theorem missing (A : SL(2, ℝ)) : ∃ x, polynomial A x < 0 := by
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  obtain ⟨y, hy, h⟩ : ∃ y : ℝ, y < 0 ∧ A 0 0 - y * A 1 0 ≠ 0 := by
    by_cases h : A 0 0 - -1 * A 1 0 = 0
    · refine ⟨-2, by norm_num, ?_⟩
      intro he
      have h₀ : A 0 0 = 0 := by linarith
      have h₁ : A 1 0 = 0 := by linarith
      simp [h₀, h₁] at hd
    exact ⟨-1, by norm_num, h⟩
  let x := (y * A 1 1 - A 0 1) / (A 0 0 - y * A 1 0)
  have h₁ : A 1 0 * x + A 1 1 = 1 / (A 0 0 - y * A 1 0) := by
    have h' : A 0 0 - A 1 0 * y ≠ 0 := by rwa [mul_comm (A 1 0)]
    unfold x
    field_simp
    linarith
  have h₂ : A 0 0 * x + A 0 1 = y * (A 1 0 * x + A 1 1) := by
    have h' : A 0 0 - A 1 0 * y ≠ 0 := by rwa [mul_comm (A 1 0)]
    unfold x
    field_simp
    ring
  refine ⟨x, ?_⟩
  rw [polynomial, h₂, mul_assoc, ← sq, h₁]
  exact mul_neg_of_neg_of_pos hy (sq_pos_of_ne_zero (one_div_ne_zero h))

theorem interval {A : SL(2, ℝ)} {F : ℕ → SL(2, ℝ)} (h : Tendsto F atTop (𝓝 A)) :
    ∃ b r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ u ∈ closedBall b r, polynomial (F n) u < 0 := by
  have hm : Continuous (fun B : SL(2, ℝ) => (B : Matrix (Fin 2) (Fin 2) ℝ)) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous
  have hc (i j : Fin 2) : Continuous (fun p : SL(2, ℝ) × ℝ => p.1 i j) :=
    (hm.comp continuous_fst).matrix_elem i j
  have hp : Continuous (fun p : SL(2, ℝ) × ℝ => polynomial p.1 p.2) :=
    (((hc 0 0).mul continuous_snd).add (hc 0 1)).mul (((hc 1 0).mul continuous_snd).add
      (hc 1 1))
  obtain ⟨b, hb⟩ := missing A
  have hn := (isOpen_lt hp continuous_const).mem_nhds (x := (A, b)) hb
  rw [nhds_prod_eq] at hn
  obtain ⟨U, hU, V, hV, hm⟩ := Filter.mem_prod_iff.mp hn
  obtain ⟨r, hr, hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  refine ⟨b, r, hr, ?_⟩
  filter_upwards [h.eventually hU] with n hn
  exact fun u hu => hm (show (F n, u) ∈ U ×ˢ V from ⟨hn, hi hu⟩)

theorem test (A : SL(2, ℝ)) (z : ℍ) (h : 0 ≤ (A • z).re) :
    0 ≤ polynomial A z.re + A 0 0 * z.im * (A 1 0 * z.im) := by
  rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_specialLinearGroup_apply, Complex.div_re,
    ← add_div] at h
  have hn := UpperHalfPlane.denom_ne_zero (A : GL (Fin 2) ℝ) z
  have H := (le_div_iff₀ (Complex.normSq_pos.mpr hn)).mp h
  simpa [polynomial, UpperHalfPlane.denom, UpperHalfPlane.num] using H

end WP.Geometry.HyperbolicGaps.Normal
