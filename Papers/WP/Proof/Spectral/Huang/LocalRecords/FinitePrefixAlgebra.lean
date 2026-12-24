import Mathlib
noncomputable section
namespace WP.V5.Spectral.RetainedProof
open Finset

/-- Exact finite reindexing of one shifted inverse-genus prefix. All divisions
are literal real divisions; the identity also holds at g=0. -/
theorem shifted_prefix_sum (R δ : ℕ) (hδ : 1 ≤ δ) (hδR : δ ≤ R)
    (A g : ℝ) (q : ℕ→ℝ) :
    (A*g^δ)⁻¹*(∑v∈range (R-δ+1),q v/g^v) =
      ∑j∈Icc 1 R,if δ ≤ j then A⁻¹*q (j-δ)/g^j else 0 := by
  have he : (A*g^δ)⁻¹*(∑v∈range (R-δ+1),q v/g^v) =
      ∑v∈range (R-δ+1),A⁻¹*q v/g^(δ+v) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro v hv
    simp only [pow_add,mul_inv_rev]
    ring
  have hi : (∑v∈range (R-δ+1),A⁻¹*q v/g^(δ+v)) =
      ∑j∈Icc δ R,A⁻¹*q (j-δ)/g^j := by
    apply sum_bij (fun v _=>δ+v)
    · intro v hv
      simp only [mem_range] at hv
      simp only [mem_Icc]
      omega
    · intro v hv w hw hh
      omega
    · intro j hj
      simp only [mem_Icc] at hj
      refine ⟨j-δ,?_,?_⟩
      · simp only [mem_range]
        omega
      · omega
    · intro v hv
      rw [Nat.add_sub_cancel_left]
  have hs : (Icc 1 R).filter (fun j=>δ ≤ j)=Icc δ R := by
    ext j
    simp only [mem_filter,mem_Icc]
    omega
  rw [he,hi,←hs,sum_filter]

/-- A finite family of genuine shifted prefixes has genus-independent
coefficients obtained by literal finite summation. No expansion estimate is
assumed or produced by this algebraic identity. -/
theorem weighted_prefix_sum {ι:Type*} [Fintype ι] (R:ℕ) (δ:ι→ℕ)
    (hδ:∀i,1 ≤ δ i) (hδR:∀i,δ i ≤ R) (A w:ι→ℝ) (g:ℝ) (q:ι→ℕ→ℝ) :
    (∑i,w i*((A i*g^(δ i))⁻¹*(∑v∈range (R-δ i+1),q i v/g^v))) =
      ∑j∈Icc 1 R,(∑i,w i*(if δ i ≤ j then (A i)⁻¹*q i (j-δ i) else 0))/g^j := by
  have hi (i:ι) :
      w i*((A i*g^(δ i))⁻¹*(∑v∈range (R-δ i+1),q i v/g^v)) =
        ∑j∈Icc 1 R,w i*(if δ i ≤ j then (A i)⁻¹*q i (j-δ i) else 0)/g^j := by
    rw [shifted_prefix_sum R (δ i) (hδ i) (hδR i),mul_sum]
    apply sum_congr rfl
    intro j hj
    split_ifs <;> ring
  simp_rw [hi]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_div]

end WP.V5.Spectral.RetainedProof
