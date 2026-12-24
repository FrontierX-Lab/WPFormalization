import Papers.WP.Proof.Marked.DilatonMoments
import Papers.WP.Proof.HigherOrder.FirstScalarCoefficients

/-! Genuine absolute exponential moments of the original signed dilaton
coefficients, uniformly on the closed physical interval. -/
noncomputable section
open Set
namespace WP.HigherOrder.V5
lemma dilaton_exponential_abs_moment (σ : ℝ) (hσ : σ < Real.log 2) :
    ∃ Cm : ℝ, 0 < Cm ∧ ∀ Y ∈ Icc (0:ℝ) y₀,
      Summable (fun l : ℕ => |bCoeff Y (l+1)| *Real.exp (σ*((l+1:ℕ):ℝ))) ∧
      (∑' l : ℕ, |bCoeff Y (l+1)| *Real.exp (σ*((l+1:ℕ):ℝ))) ≤ Cm := by
  obtain ⟨B,hB,hbound⟩ := barH_radius_two_coefficient_bound
  let r : ℝ := Real.exp σ/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    have he : Real.exp σ < 2 := by
      calc Real.exp σ < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hσ
           _ = 2 := Real.exp_log (by norm_num)
    dsimp [r]
    linarith
  have hs : HasSum (fun l : ℕ => r^l) (1-r)⁻¹ :=
    hasSum_geometric_of_abs_lt_one (by rw [abs_of_pos hr]; exact hr1)
  let D : ℝ := B*Real.exp σ/3
  let Cm : ℝ := D/(1-r)
  have hD : 0 < D := by dsimp [D]; positivity
  have hCm : 0 < Cm := by dsimp [Cm]; exact div_pos hD (by linarith)
  refine ⟨Cm,hCm,?_⟩
  intro Y hY
  have hb (l : ℕ) : |bCoeff Y (l+1)| ≤ B/3/(2:ℝ)^l := by
    rw [bCoeff_eq_canonicalDilatonCoefficient]
    simp only [canonicalDilatonCoefficient,show 1 ≤ l+1 by omega,ite_true,Nat.add_sub_cancel,
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact (div_le_div_of_nonneg_right (hbound Y hY l) (by norm_num : (0:ℝ)≤3)).trans_eq (by ring)
  have hexp (l : ℕ) : Real.exp (σ*((l+1:ℕ):ℝ)) = Real.exp σ*(Real.exp σ)^l := by
    push_cast
    rw [show σ*((l:ℝ)+1)=(l:ℝ)*σ+σ by ring,Real.exp_add,Real.exp_nat_mul]
    ring
  have hpoint (l : ℕ) : |bCoeff Y (l+1)| *Real.exp (σ*((l+1:ℕ):ℝ)) ≤ D*r^l := by
    apply (mul_le_mul_of_nonneg_right (hb l) (Real.exp_pos _).le).trans_eq
    rw [hexp]
    dsimp only [D,r]
    rw [div_pow]
    ring
  have hmajor : Summable (fun l : ℕ => D*r^l) := hs.summable.mul_left D
  have hsum : Summable (fun l : ℕ => |bCoeff Y (l+1)| *Real.exp (σ*((l+1:ℕ):ℝ))) :=
    Summable.of_nonneg_of_le (fun l => by positivity) hpoint hmajor
  refine ⟨hsum,?_⟩
  calc
    _ ≤ ∑' l : ℕ, D*r^l := hsum.tsum_le_tsum hpoint hmajor
    _ = D*(1-r)⁻¹ := (hs.mul_left D).tsum_eq
    _ = Cm := by dsimp [Cm]; ring

lemma weighted_child_error_bound (Y σ D Cm E : ℝ) (hD : 0 ≤ D)
    (e : ℕ → ℝ)
    (he : ∀ l, |e l| ≤ D*Real.exp (σ*((l+1:ℕ):ℝ)))
    (hs : HasSum (fun l : ℕ => (A Y)⁻¹*bCoeff Y (l+1)*e l) E)
    (hm : Summable (fun l : ℕ => |bCoeff Y (l+1)| * Real.exp (σ*((l+1:ℕ):ℝ))))
    (hmb : (∑' l : ℕ, |bCoeff Y (l+1)| *Real.exp (σ*((l+1:ℕ):ℝ))) ≤ Cm) :
    |E| ≤ |(A Y)⁻¹| *D*Cm := by
  have hpoint (l : ℕ) : ‖(A Y)⁻¹*bCoeff Y (l+1)*e l‖ ≤
      (|(A Y)⁻¹| *D)*(|bCoeff Y (l+1)| *Real.exp (σ*((l+1:ℕ):ℝ))) := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (he l) (by positivity)).trans_eq (by ring)
  calc
    |E| = ‖∑' l : ℕ, (A Y)⁻¹*bCoeff Y (l+1)*e l‖ := by rw [hs.tsum_eq,Real.norm_eq_abs]
    _ ≤ ∑' l : ℕ, ‖(A Y)⁻¹*bCoeff Y (l+1)*e l‖ := norm_tsum_le_tsum_norm hs.summable.norm
    _ ≤ ∑' l : ℕ, (|(A Y)⁻¹| *D)*(|bCoeff Y (l+1)| *Real.exp (σ*((l+1:ℕ):ℝ))) :=
      hs.summable.norm.tsum_le_tsum hpoint (hm.mul_left _)
    _ = (|(A Y)⁻¹| *D)*(∑' l : ℕ, |bCoeff Y (l+1)| *Real.exp (σ*((l+1:ℕ):ℝ))) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hmb (mul_nonneg (abs_nonneg _) hD)
end WP.HigherOrder.V5
