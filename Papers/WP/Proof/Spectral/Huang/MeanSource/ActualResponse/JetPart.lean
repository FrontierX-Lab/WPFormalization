import Papers.WP.Proof.Spectral.Huang.Mean.SmoothPolynomialCertificate.NormTools
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ActualResponse
open Set Real Finset CriticalMeanProof SmoothCertificate
open WP.V5.Task2.CriticalMoving
open scoped _root_.Topology

/-- Leibniz plus the actual cutoff plateau bounds every low-piece jet.
Above R the function is locally zero, including at the source endpoint a. -/
theorem cutoff_low_jet_bound (a R r1:ℝ) (ha:0≤a) (hr1R:r1<R)
    (χ:ℝ→ℝ) (hχ:ContDiff ℝ (⊤:ℕ∞) χ)
    (hone:∀ x∈Icc r1 (a+1),χ x=1) (m:ℕ) (p:Polynomial ℝ) (Z:ℝ) (hZ:0≤Z)
    (hp:∀ (j : ℕ), j ≤ m → ∀ x ∈ Icc 0 R,|iteratedDeriv j (fun y=>p.eval y) x|≤Z) :
    JetBound m a (fun x=>(1-χ x)*p.eval x)
      ((2:ℝ)^m*compactDerivativeNorm a m (fun x=>1-χ x)*Z) := by
  have hpcont : ContDiff ℝ (⊤:ℕ∞) (fun x=>p.eval x) := by
    simpa using p.contDiff_aeval (𝕜:=ℝ) (⊤:ℕ∞)
  let f:ℝ→ℝ := fun x=>1-χ x
  have hf:ContDiff ℝ (⊤:ℕ∞) f := contDiff_const.sub hχ
  let K:ℝ := compactDerivativeNorm a m f
  have hK:0≤K := SmoothCertificate.norm_nonneg a ha m f hf
  refine ⟨by change 0≤(2:ℝ)^m*K*Z;positivity,?_⟩
  intro j hj x hx
  change |iteratedDeriv j (fun y=>f y*p.eval y) x|≤(2:ℝ)^m*K*Z
  by_cases hxR:x≤R
  · have hpjet (i:ℕ) (hi:i≤j) : |iteratedDeriv i (fun y=>p.eval y) x|≤Z :=
      hp i (hi.trans hj) x ⟨hx.1,hxR⟩
    have hfjet (i:ℕ) (hi:i≤j) : |iteratedDeriv i f x|≤K :=
      deriv_le_norm a m f hf i (hi.trans hj) x hx
    have he := iteratedDeriv_fun_mul (n:=j) (x:=x)
      (hf.contDiffAt.of_le (by simp)) (hpcont.contDiffAt.of_le (by simp))
    rw [he]
    calc
      _ ≤ ∑ i∈range (j+1),|(j.choose i:ℝ)*iteratedDeriv i f x*iteratedDeriv (j-i) (fun y=>p.eval y) x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i∈range (j+1),(j.choose i:ℝ)*K*Z := by
        apply sum_le_sum
        intro i hi
        have hij:i≤j := Nat.le_of_lt_succ (mem_range.mp hi)
        rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hfjet i hij) (Nat.cast_nonneg _))
          (hpjet (j-i) (Nat.sub_le _ _)) (abs_nonneg _) (by positivity)
      _ = (2:ℝ)^j*K*Z := by
        rw [←sum_mul,←sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose j
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hZ
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj) hK
  · have hlocal : (fun y=>f y*p.eval y)=ᶠ[𝓝 x] (fun _=>0) := by
      filter_upwards [Ioo_mem_nhds (hr1R.trans (lt_of_not_ge hxR)) (by linarith [hx.2] : x<a+1)] with y hy
      have hh := hone y ⟨hy.1.le,hy.2.le⟩
      simp only [f,hh,sub_self,zero_mul]
    have hh := hlocal.iteratedDeriv_eq j
    rw [hh]
    simp only [iteratedDeriv_fun_const_zero,abs_zero]
    positivity

end WP.V5.Spectral.ActualResponse
