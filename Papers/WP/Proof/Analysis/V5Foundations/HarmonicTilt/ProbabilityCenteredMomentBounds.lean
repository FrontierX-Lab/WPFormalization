import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltUniformMoments
/-! Elementary first/second centered moment bounds used to instantiate the
uniform Fourier argument. No probability estimate is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open Set

lemma probability_mean_shifted_bound (q:ℕ→ℝ) (μ D:ℝ) (hq:∀n,0 ≤ q n)
    (hm:HasSum (fun n:ℕ => (n:ℝ)*q n) μ)
    (hs:Summable (fun n:ℕ => ((n:ℝ)+2)*q n)) (hb:(∑'n:ℕ,((n:ℝ)+2)*q n) ≤ D) :
    0 ≤ μ ∧ μ ≤ D := by
  have hlow : (0:ℝ) ≤ ∑'n:ℕ,(n:ℝ)*q n := tsum_nonneg (fun n:ℕ => mul_nonneg (Nat.cast_nonneg n) (hq n))
  rw [hm.tsum_eq] at hlow
  refine ⟨hlow,?_⟩
  calc
    _ = ∑'n:ℕ,(n:ℝ)*q n := hm.tsum_eq.symm
    _ ≤ ∑'n:ℕ,((n:ℝ)+2)*q n := Summable.tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_right (by linarith : (n:ℝ) ≤ (n:ℝ)+2) (hq n)) hm.summable hs
    _ ≤ D := hb

lemma probability_variance_shifted_bound (q:ℕ→ℝ) (μ v D:ℝ) (hq:∀n,0 ≤ q n)
    (h0:HasSum q 1) (hm:HasSum (fun n:ℕ => (n:ℝ)*q n) μ)
    (hv:HasSum (fun n:ℕ => ((n:ℝ)-μ)^2*q n) v)
    (hs:Summable (fun n:ℕ => ((n:ℝ)+2)^2*q n))
    (hb:(∑'n:ℕ,((n:ℝ)+2)^2*q n) ≤ D) : v ≤ D := by
  have hraw : HasSum (fun n:ℕ => (n:ℝ)^2*q n) (v+μ^2) := by
    have he := (hv.add (hm.mul_left (2*μ))).sub (h0.mul_left (μ^2))
    convert he using 1
    · ext n;ring
    · ring
  have hle : v+μ^2 ≤ D := by
    calc
      _ = ∑'n:ℕ,(n:ℝ)^2*q n := hraw.tsum_eq.symm
      _ ≤ ∑'n:ℕ,((n:ℝ)+2)^2*q n := Summable.tsum_le_tsum
        (fun n => mul_le_mul_of_nonneg_right (by nlinarith [show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg n]) (hq n)) hraw.summable hs
      _ ≤ D := hb
  nlinarith [sq_nonneg μ]

lemma probability_variance_two_atoms_lower (q:ℕ→ℝ) (μ v c:ℝ) (hc:0 ≤ c)
    (hq:∀n,0 ≤ q n) (hv:HasSum (fun n:ℕ => ((n:ℝ)-μ)^2*q n) v)
    (h0:c ≤ q 0) (h1:c ≤ q 1) : c/2 ≤ v := by
  have hb := Summable.sum_le_tsum ({0,1}:Finset ℕ)
    (fun n _ => mul_nonneg (sq_nonneg _) (hq n)) hv.summable
  rw [hv.tsum_eq] at hb
  have he : μ^2*q 0+(1-μ)^2*q 1 ≤ v := by simpa using hb
  have he0 := mul_le_mul_of_nonneg_left h0 (sq_nonneg μ)
  have he1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (1-μ))
  have hmin := mul_nonneg hc (sq_nonneg (μ-1/2))
  nlinarith

lemma probability_centered_moment_bound (q:ℕ→ℝ) (μ M D:ℝ) (hM:0 ≤ M)
    (hq:∀n,0 ≤ q n) (hμ:|μ| ≤ M) (k:ℕ)
    (hs:Summable (fun n:ℕ => ((n:ℝ)+2)^k*q n))
    (hb:(∑'n:ℕ,((n:ℝ)+2)^k*q n) ≤ D) :
    Summable (fun n:ℕ => |(n:ℝ)-μ|^k*q n) ∧
      (∑'n:ℕ,|(n:ℝ)-μ|^k*q n) ≤ (M+1)^k*D := by
  have hpoint (n:ℕ) : |(n:ℝ)-μ|^k*q n ≤ (M+1)^k*(((n:ℝ)+2)^k*q n) := by
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have ha : |(n:ℝ)-μ| ≤ (n:ℝ)+M := by
      have htri := abs_sub (n:ℝ) μ
      rw [abs_of_nonneg hn] at htri
      linarith
    have ha' : |(n:ℝ)-μ| ≤ (M+1)*((n:ℝ)+2) := by
      have hmn := mul_nonneg hM hn
      nlinarith
    have hp := pow_le_pow_left₀ (abs_nonneg _) ha' k
    rw [mul_pow] at hp
    convert mul_le_mul_of_nonneg_right hp (hq n) using 1
    ring
  have hS : Summable (fun n:ℕ => |(n:ℝ)-μ|^k*q n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg (abs_nonneg _) _) (hq n)) hpoint (hs.mul_left ((M+1)^k))
  refine ⟨hS,?_⟩
  calc
    _ ≤ ∑'n:ℕ,(M+1)^k*(((n:ℝ)+2)^k*q n) := Summable.tsum_le_tsum hpoint hS (hs.mul_left _)
    _ = (M+1)^k*(∑'n:ℕ,((n:ℝ)+2)^k*q n) := tsum_mul_left
    _ ≤ (M+1)^k*D := mul_le_mul_of_nonneg_left hb (by positivity)

end WP.V5.FoundationsTiltedSaddleProof
