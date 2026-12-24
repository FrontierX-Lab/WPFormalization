import Papers.WP.Proof.Analysis.Painleve.CCH.PairVolterraAnalytic
import Papers.WP.Proof.Analysis.Painleve.CCH.PairVolterraAlgebra

/-! Exact real-segment identities for the radical reconstruction. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory

lemma complexSegmentIntegral_ofReal (f : ℂ → ℂ) (a b : ℝ) :
    complexSegmentIntegral f (a : ℂ) (b : ℂ) = ∫ t : ℝ in a..b, f (t : ℂ) := by
  have he := intervalIntegral.smul_integral_comp_add_mul (fun t : ℝ => f (t : ℂ))
    (a := (0 : ℝ)) (b := 1) (b - a) a
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at he
  convert he using 1
  simp only [complexSegmentIntegral, Complex.real_smul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [mul_comm (t : ℂ)]

/-- The genuine radical reconstruction on the positive real axis. -/
def pairRealValue (ρ : ℝ) (A B : ℂ → ℂ) (x : ℝ) : ℂ :=
  (Real.sqrt (x / ρ) : ℂ) * A x + B x

lemma pairRealValue_continuousOn {ρ : ℝ} (_hρ : 0 ≤ ρ) {A B : ℂ → ℂ}
    (hA : ContinuousOn A (closedBall (0 : ℂ) ρ))
    (hB : ContinuousOn B (closedBall (0 : ℂ) ρ)) :
    ContinuousOn (pairRealValue ρ A B) (Icc 0 ρ) := by
  have hm : MapsTo (fun x : ℝ => (x : ℂ)) (Icc 0 ρ) (closedBall (0 : ℂ) ρ) := by
    intro x hx
    simpa only [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  exact ((by fun_prop : ContinuousOn (fun x : ℝ => (Real.sqrt (x / ρ) : ℂ)) (Icc 0 ρ)).mul
    (hA.comp Complex.continuous_ofReal.continuousOn hm)).add
      (hB.comp Complex.continuous_ofReal.continuousOn hm)

lemma pairRealValue_anchor {ρ : ℝ} (hρ : ρ ≠ 0) (A B : ℂ → ℂ) :
    pairRealValue ρ A B ρ = A ρ + B ρ := by
  simp [pairRealValue, div_self hρ]

lemma pairRealValue_fraction {ρ x t : ℝ} (ht : 0 ≤ t) (A B : ℂ → ℂ) :
    pairRealValue ρ A B (t * x) =
      (Real.sqrt (x / ρ) : ℂ) * ((Real.sqrt t : ℂ) * A ((t : ℂ) * (x : ℂ))) +
      B ((t : ℂ) * (x : ℂ)) := by
  unfold pairRealValue
  rw [show t * x / ρ = t * (x / ρ) by ring, Real.sqrt_mul ht,
    Complex.ofReal_mul, Complex.ofReal_mul]
  ring

lemma pairReal_memory_zero {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : x ∈ Icc 0 ρ)
    {k A B : ℂ → ℂ} (hk : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hA : ContinuousOn A (closedBall (0 : ℂ) ρ))
    (hB : ContinuousOn B (closedBall (0 : ℂ) ρ)) :
    (∫ s : ℝ in 0..x, k ((s : ℂ) - x) * pairRealValue ρ A B s) =
      (x : ℂ) * (Real.sqrt (x / ρ) : ℂ) * pairKernelAverage k Real.sqrt A x +
      (x : ℂ) * pairKernelAverage k (fun _ => 1) B x := by
  have hm : (x : ℂ) ∈ closedBall (0 : ℂ) ρ := by
    simpa only [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have hI₁ := pairKernelAverage_intervalIntegrable hρ hk Real.continuous_sqrt.continuousOn hA hm
  have hI₂ := pairKernelAverage_intervalIntegrable hρ hk (w := fun _ => 1) continuousOn_const hB hm
  have he := intervalIntegral.smul_integral_comp_mul_left
    (fun s : ℝ => k ((s : ℂ) - x) * pairRealValue ρ A B s) (a := 0) (b := 1) x
  simp only [mul_zero, mul_one, Complex.real_smul] at he
  rw [← he]
  have hrewrite : (∫ s : ℝ in 0..1, k ((x * s : ℝ) - x) * pairRealValue ρ A B (x * s)) =
      (Real.sqrt (x / ρ) : ℂ) * pairKernelAverage k Real.sqrt A x + pairKernelAverage k (fun _ => 1) B x := by
    rw [pairKernelAverage, pairKernelAverage, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hI₁.const_mul _) hI₂]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : 0 ≤ t := (show t ∈ Icc (0 : ℝ) 1 by simpa only [uIcc_of_le zero_le_one] using ht).1
    dsimp only
    rw [mul_comm x t, pairRealValue_fraction ht0]
    simp only [Complex.ofReal_mul, Complex.ofReal_one, one_mul]
    rw [show (t : ℂ) * (x : ℂ) - (x : ℂ) = ((t : ℂ) - 1) * (x : ℂ) by ring]
    ring
  rw [hrewrite]
  ring

lemma pairReal_memory_anchor {ρ : ℝ} (hρ : ρ ≠ 0) (k A B : ℂ → ℂ) (x : ℂ) :
    (∫ s : ℝ in 0..ρ, k ((s : ℂ) - x) * pairRealValue ρ A B s) =
      pairAnchorAverage ρ k A B x := by
  have he := intervalIntegral.smul_integral_comp_mul_left
    (fun s : ℝ => k ((s : ℂ) - x) * pairRealValue ρ A B s) (a := 0) (b := 1) ρ
  simp only [mul_zero, mul_one, Complex.real_smul] at he
  rw [← he, pairAnchorAverage]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht0 : 0 ≤ t := (show t ∈ Icc (0 : ℝ) 1 by simpa only [uIcc_of_le zero_le_one] using ht).1
  dsimp only
  rw [mul_comm ρ t, pairRealValue_fraction ht0]
  simp only [div_self hρ, Real.sqrt_one, Complex.ofReal_one, one_mul, Complex.ofReal_mul]
  rw [mul_comm (t : ℂ)]

lemma pairReal_memory_intervalIntegrable {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : x ∈ Icc 0 ρ)
    {k A B : ℂ → ℂ} (hk : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hA : ContinuousOn A (closedBall (0 : ℂ) ρ))
    (hB : ContinuousOn B (closedBall (0 : ℂ) ρ)) :
    IntervalIntegrable (fun s : ℝ => k ((s : ℂ) - x) * pairRealValue ρ A B s) volume 0 ρ := by
  have hm : MapsTo (fun s : ℝ => (s : ℂ) - x) (Icc 0 ρ) (closedBall (0 : ℂ) (2 * ρ)) := by
    intro s hs
    dsimp only
    rw [mem_closedBall, dist_zero_right, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, hx.1, hx.2]
  exact ((hk.comp (by fun_prop) hm).mul (pairRealValue_continuousOn hρ hA hB)).intervalIntegrable_of_Icc hρ

lemma pairReal_memory_decomposition {ρ x : ℝ} (hρ : 0 < ρ) (hx : x ∈ Icc 0 ρ)
    {k A B : ℂ → ℂ} (hk : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hA : ContinuousOn A (closedBall (0 : ℂ) ρ))
    (hB : ContinuousOn B (closedBall (0 : ℂ) ρ)) :
    (∫ s : ℝ in ρ..x, k ((s : ℂ) - x) * pairRealValue ρ A B s) =
      (x : ℂ) * (Real.sqrt (x / ρ) : ℂ) * pairKernelAverage k Real.sqrt A x +
      (x : ℂ) * pairKernelAverage k (fun _ => 1) B x - pairAnchorAverage ρ k A B x := by
  have hi := pairReal_memory_intervalIntegrable hρ.le hx hk hA hB
  have hix : IntervalIntegrable (fun s : ℝ => k ((s : ℂ) - x) * pairRealValue ρ A B s) volume 0 x :=
    hi.mono_set (by simpa only [uIcc_of_le hx.1, uIcc_of_le hρ.le] using Icc_subset_Icc le_rfl hx.2)
  rw [← intervalIntegral.integral_interval_sub_left hix hi,
    pairReal_memory_zero hρ.le hx hk hA hB, pairReal_memory_anchor hρ.ne' k A B x]

end WP.Analysis.PainleveBorel
