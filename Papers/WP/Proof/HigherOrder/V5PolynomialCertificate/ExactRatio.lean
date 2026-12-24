import Papers.WP.Proof.HigherOrder.V5PolynomialCertificate.ActualRatio

/-! The actual loss-r ratio, with one exp(t) after normalization, and the
literal child marking bounds at order i+r <= K. No whole-certificate or
canonical coefficient result is assumed here. -/
set_option maxHeartbeats 3000000
noncomputable section
namespace WP.V5.PolynomialCertificate
open WP.HigherOrder WP.HigherOrder.ComplexCanonical PowerSeries

theorem ratioSeries_exact_polynomial_bound (R : ℂ → ℂ) (z : ℂ) (F : ComplexCanonical.HierarchyJet)
    (p u s n K : ℕ) (S : ℝ) (hr : 1 ≤ 2*u+s) (hn : n+(2*u+s) ≤ K)
    (hS : (K : ℝ) ≤ S) (c g : WP.HigherOrder.Series)
    (hc : ∀ k, 0 ≤ PowerSeries.coeff k c) (hg : ∀ k, 0 ≤ PowerSeries.coeff k g)
    (hcusp : ∀ b ∈ Finset.range (2*u+s), ∀ i ≤ n,
      ‖PowerSeries.coeff i (F.cusp (p-s+b))‖ ≤ S^(2*i)*PowerSeries.coeff i c)
    (hgenus : ∀ b ∈ Finset.range u, ∀ i ≤ n,
      ‖PowerSeries.coeff i (F.genus (p+2*b))‖ ≤ S^(2*i)*PowerSeries.coeff i g) :
    ‖PowerSeries.coeff (n+(2*u+s)) (ratioSeries R z F p u s)‖ ≤
      ‖kernelA R z‖^(2*u+s)*S^(2*n)*
        PowerSeries.coeff n ((PowerSeries.exp ℝ)*(c^(2*u+s)*g^u)) := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg K).trans hS
  have hone : ∀ i, 0 ≤ PowerSeries.coeff i (1 : WP.HigherOrder.Series) := by
    intro i
    rw [PowerSeries.coeff_one]
    split_ifs <;> norm_num
  have hf : ∀ i ≤ n, ‖PowerSeries.coeff i (1 : PowerSeries ℂ)‖ ≤
      S^(2*i)*PowerSeries.coeff i (1 : WP.HigherOrder.Series) := by
    intro i _hi
    by_cases hi : i=0
    · subst i; simp
    · simp [PowerSeries.coeff_one, hi]
  have hcore := actual_ratioCore_child_polynomial_weight F p u s n K S hr hn hS
    c g 1 1 hc hg hone hcusp hgenus hf
  have hshift : ComplexCanonical.complexityShift ((2*u+s : ℕ) : ℂ)
      (1 : PowerSeries ℂ) = 1 := by
    unfold ComplexCanonical.complexityShift
    simpa only [map_one] using
      (PowerSeries.subst_C (a:=ComplexCanonical.shiftVariable ((2*u+s : ℕ) : ℂ)) (1 : ℂ))
  rw [hshift, mul_one, mul_one] at hcore
  have hser : ratioSeries R z F p u s = PowerSeries.C ((kernelA R z)^(2*u+s))*
      (PowerSeries.X^(2*u+s)*ratioCoreSeries F p u s) := by
    dsimp [ComplexCanonical.ratioSeries, ComplexCanonical.ratioCoreSeries]
    rw [mul_pow, ← map_pow]
    ring
  rw [hser, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul, norm_mul, norm_pow]
  have hmult := mul_le_mul_of_nonneg_left hcore
    (pow_nonneg (norm_nonneg (kernelA R z)) (2*u+s))
  convert hmult using 1
  ring

theorem ratioSeries_scalar_order_exact_bound (R : ℂ → ℂ) (z : ℂ) (F : ComplexCanonical.HierarchyJet)
    (M : ℝ) (hM : 1 ≤ M) (p u s n K : ℕ) (hp : 1 ≤ p) (hs : s<p)
    (hr : 1 ≤ 2*u+s) (hn : n+(2*u+s) ≤ K) (S : ℝ)
    (hS : scalarOrderWeight M K p ≤ S) (c g : WP.HigherOrder.Series)
    (hc : ∀ k, 0 ≤ PowerSeries.coeff k c) (hg : ∀ k, 0 ≤ PowerSeries.coeff k g)
    (hcusp : ∀ i ≤ K-1, ∀ q, 1 ≤ q →
      ‖PowerSeries.coeff i (F.cusp q)‖ ≤ scalarOrderWeight M i q^(2*i)*PowerSeries.coeff i c)
    (hgenus : ∀ i ≤ K-1, ∀ q, 1 ≤ q →
      ‖PowerSeries.coeff i (F.genus q)‖ ≤ scalarOrderWeight M i q^(2*i)*PowerSeries.coeff i g) :
    ‖PowerSeries.coeff (n+(2*u+s)) (ratioSeries R z F p u s)‖ ≤
      ‖kernelA R z‖^(2*u+s)*S^(2*n)*
        PowerSeries.coeff n ((PowerSeries.exp ℝ)*(c^(2*u+s)*g^u)) := by
  have hM0 : 0 ≤ M := by linarith
  have hKS : (K : ℝ) ≤ S := by
    have hm := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg (α:=ℝ) K)
    dsimp only [scalarOrderWeight] at hS
    linarith [Nat.cast_nonneg (α:=ℝ) p]
  apply ratioSeries_exact_polynomial_bound R z F p u s n K S hr hn hKS c g hc hg
  · intro b hb i hi
    have hb' := Finset.mem_range.mp hb
    have hq : 1 ≤ p-s+b := by omega
    have hscale : scalarOrderWeight M i (p-s+b) ≤ S :=
      (scalar_order_weight_shift M hM i K p (p-s+b) (2*u+s) (by omega) (by omega)).trans hS
    exact (hcusp i (by omega) (p-s+b) hq).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by unfold scalarOrderWeight; positivity) hscale _) (hc i))
  · intro b hb i hi
    have hb' := Finset.mem_range.mp hb
    have hq : 1 ≤ p+2*b := by omega
    have hscale : scalarOrderWeight M i (p+2*b) ≤ S :=
      (scalar_order_weight_shift M hM i K p (p+2*b) (2*u+s) (by omega) (by omega)).trans hS
    exact (hgenus i (by omega) (p+2*b) hq).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by unfold scalarOrderWeight; positivity) hscale _) (hg i))

end WP.V5.PolynomialCertificate
