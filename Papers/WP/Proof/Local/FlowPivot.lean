import Papers.WP.Proof.Local.FlowBruhat

/-! Bounded factors for the two ends of a long deck transformation. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.ConformalWitness.Hopf
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar

private theorem pivot (a : SL(2, ℝ)) :
    ∃ b : SL(2, ℝ), ∃ l ∈ ({1, turn} : Set PSL2), ∃ r ∈ ({1, turn} : Set PSL2),
      (QuotientGroup.mk a : PSL2) = l * QuotientGroup.mk b * r ∧
      |b 1 0| ≤ |b 0 0| ∧ |b 0 1| ≤ |b 0 0| ∧ |b 1 1| ≤ |b 0 0| := by
  have hu : (QuotientGroup.mk turnSL : PSL2) = turn := rfl
  rcases le_total (max |a 1 0| |a 1 1|) (max |a 0 0| |a 0 1|) with h | h
  · rcases le_total |a 0 1| |a 0 0| with e | e
    · rw [max_eq_left e, max_le_iff] at h
      exact ⟨a, 1, by simp, 1, by simp, by simp, h.1, e, h.2⟩
    · rw [max_eq_right e, max_le_iff] at h
      refine ⟨a * turnSL, 1, by simp, turn, by simp, ?_, ?_⟩
      · simp [QuotientGroup.mk_mul, hu, mul_assoc]
      · rw [Matrix.SpecialLinearGroup.coe_mul]
        simpa [turnSL, Matrix.mul_apply, Fin.sum_univ_two] using And.intro h.2 (And.intro e h.1)
  · rcases le_total |a 1 1| |a 1 0| with e | e
    · rw [max_eq_left e, max_le_iff] at h
      refine ⟨turnSL * a, turn, by simp, 1, by simp, ?_, ?_⟩
      · simp [QuotientGroup.mk_mul, hu, ← mul_assoc]
      · rw [Matrix.SpecialLinearGroup.coe_mul]
        simpa [turnSL, Matrix.mul_apply, Fin.sum_univ_two] using And.intro h.1 (And.intro e h.2)
    · rw [max_eq_right e, max_le_iff] at h
      refine ⟨turnSL * a * turnSL, turn, by simp, turn, by simp, ?_, ?_⟩
      · simp only [QuotientGroup.mk_mul, hu, ← mul_assoc, turn_mul_turn, one_mul]
        rw [mul_assoc, turn_mul_turn, mul_one]
      · simp only [Matrix.SpecialLinearGroup.coe_mul]
        simpa [turnSL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] using
          And.intro h.2 (And.intro e h.1)

theorem pivot_decomposition (g : PSL2) :
    ∃ l ∈ ({1, turn} : Set PSL2), ∃ r ∈ ({1, turn} : Set PSL2),
      ∃ s ∈ Icc (-1 : ℝ) 1, ∃ v ∈ Icc (-1 : ℝ) 1, ∃ t : ℝ, -2 ≤ t ∧
        g = (l * dn s) * motion t * (up v * r) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨b, l, hl, r, hr, e, h1, h2, h3⟩ := pivot a
  have hd : b 0 0 * b 1 1 - b 0 1 * b 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using b.det_coe
  have h : 1 / 2 ≤ |b 0 0| := by
    have h4 := abs_sub (b 0 0 * b 1 1) (b 0 1 * b 1 0)
    rw [hd, abs_one, abs_mul, abs_mul] at h4
    have he := mul_le_mul h2 h1 (abs_nonneg _) (abs_nonneg _)
    have hf := mul_le_mul_of_nonneg_left h3 (abs_nonneg (b 0 0))
    nlinarith [abs_nonneg (b 0 0)]
  have hp : 0 < |b 0 0| := by linarith
  have hrange (x : ℝ) (hx : |x| ≤ |b 0 0|) : x / b 0 0 ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    rw [abs_div, div_le_iff₀ hp, one_mul]
    exact hx
  refine ⟨l, hl, r, hr, _, hrange _ h1, _, hrange _ h2, 2 * Real.log |b 0 0|, ?_, ?_⟩
  · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hlog
    have hi : |b 0 0|⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
    linarith
  · rw [e, split_at_pivot b (abs_pos.mp hp)]
    simp only [mul_assoc]

end WP.V5.Local.ConformalWitness.Hopf
