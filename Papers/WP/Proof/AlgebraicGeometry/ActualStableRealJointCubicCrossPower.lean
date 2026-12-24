import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistGapPower

/-! Comparison of scales on two annuli. The angular cost consumes at most half the exponent. -/

noncomputable section
set_option autoImplicit false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path

theorem cross_exp_power (N : ℕ) {κ B A : ℝ} (hκ : 0 < κ) (hB : 0 < B) (hA : 0 < A) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ s m q z : ℝ, 0 < s → s < δ → 0 < m →
      m ≤ 3 * s ^ 2 → s / 2 ≤ q → 0 ≤ z →
      z * Real.exp (8 * κ / Real.sqrt (2 * m)) < B →
      Real.exp (A / Real.sqrt (2 * q)) * z ≤ C * m ^ N := by
  let T := 4 * B * (2 * N).factorial / (8 * (κ / 2)) ^ (2 * N)
  have hT : 0 < T := by unfold T; positivity
  refine ⟨κ ^ 2 / A ^ 2,T * 2 ^ N,by positivity,by positivity,?_⟩
  intro s m q z hs hs' hm hm' hq hz he
  have hq' : 0 < q := (half_pos hs).trans_le hq
  let L := Real.sqrt (2 * m)
  let l := Real.sqrt (2 * q)
  have hL : 0 < L := by unfold L; positivity
  have hl : 0 < l := by unfold l; positivity
  have hL' : L ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  have hl' : l ^ 2 = 2 * q := Real.sq_sqrt (by positivity)
  have ha := (lt_div_iff₀ (sq_pos_of_pos hA)).mp hs'
  have hc : A / l ≤ 4 * κ / L := by
    rw [div_le_div_iff₀ hl hL]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,hl',hL']
    calc
      _ ≤ A ^ 2 * (2 * (3 * s ^ 2)) := by gcongr
      _ = 6 * s * (s * A ^ 2) := by ring
      _ ≤ 6 * s * κ ^ 2 := by gcongr
      _ ≤ (4 * κ) ^ 2 * (s / 2) := by nlinarith [mul_pos hs (sq_pos_of_pos hκ)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hcmp : A / l + 8 * (κ / 2) / L ≤ 8 * κ / L :=
    (add_le_add hc le_rfl).trans_eq (by ring)
  have hd : (Real.exp (A / l) * z) / 2 * Real.exp (8 * (κ / 2) / L) < 2 * B := by
    calc
      _ = z * Real.exp (A / l + 8 * (κ / 2) / L) / 2 := by rw [Real.exp_add]; ring
      _ ≤ z * Real.exp (8 * κ / L) / 2 := by gcongr
      _ < 2 * B := by change z * Real.exp (8 * κ / L) < B at he; linarith
  have h := waist_gap_power (2 * N) (half_pos hκ) hL (by positivity) hd
  rw [pow_mul L,hL',mul_pow (2 : ℝ) m,← mul_assoc] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path
