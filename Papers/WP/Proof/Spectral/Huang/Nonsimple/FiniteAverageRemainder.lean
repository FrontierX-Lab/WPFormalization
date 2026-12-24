import Mathlib

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open Finset

/-- Exact finite algebra and norm estimate for a nonnegative averaging factor
at most one. -/
theorem finite_average_remainder {α:Type*}[Fintype α](J:Finset ℕ)(d g M:ℝ)
    (hd:0 ≤ d)(hd1:d ≤ 1)(I:α→ℝ)(a:α→ℕ→ℝ)
    (hb:∀p,|I p-∑j∈J,a p j/g^j| ≤ M) :
    |d*∑p,I p-∑j∈J,(d*∑p,a p j)/g^j| ≤ (Fintype.card α:ℝ)*M := by
  classical
  have he : d*∑p,I p-∑j∈J,(d*∑p,a p j)/g^j =
      d*∑p,(I p-∑j∈J,a p j/g^j) := by
    rw [sum_sub_distrib,sum_comm,mul_sub,mul_sum]
    congr 1
    simp only [mul_sum,sum_div,mul_div_assoc]
  rw [he,abs_mul,abs_of_nonneg hd]
  calc
    _ ≤ d*∑p,|I p-∑j∈J,a p j/g^j| := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hd
    _ ≤ ∑p,|I p-∑j∈J,a p j/g^j| := mul_le_of_le_one_left (sum_nonneg (fun p _=>abs_nonneg _)) hd1
    _ ≤ ∑_p:α,M := sum_le_sum (fun p _=>hb p)
    _ = _ := by simp

end WP.V5.Spectral.RetainedProof
