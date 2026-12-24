import Papers.WP.Proof.HigherOrder.V5ArbitraryDegreePath
import Papers.WP.Proof.HigherOrder.V5AllocatedMergerPathBound

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma allocated_arbitrary_path_norm_bound (P : PsiTheory) (z : ℂ) (role : LinearAllocation)
    (k q L : ℕ) (C Z R σ0 σ : ℝ) (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hR : 0 ≤ R)
    (hσ0 : 0 < σ0) (hσ : σ0 ≤ σ) (d : List ℕ) (v : ℕ → List ℕ)
    (dir : ℕ → ℕ) (n : ℕ) (hv : IsDegreePath v dir n d)
    (hpoint : ∀ s < n,
      ‖allocatedLinearTerm P z (v s) (dir s) k q role‖ ≤
        C*(2*((v s).sum:ℝ)+(v s).length+1)*Z^L*Real.exp (σ*(v s).sum)*R) :
    allocatedPathNorm P z v dir n k q role ≤
      (2*C/(Real.exp σ0-1))*((d.sum:ℝ)+d.length+1)*Z^L*Real.exp (σ*d.sum)*R := by
  have hsum := degree_path_weighted_exponential_sum v dir n d hv σ0 σ hσ0 hσ
  unfold allocatedPathNorm
  calc
    _ ≤ ∑ s ∈ Finset.range n,
        C*(2*((v s).sum:ℝ)+(v s).length+1)*Z^L*Real.exp (σ*(v s).sum)*R :=
      Finset.sum_le_sum (fun s hs => hpoint s (Finset.mem_range.mp hs))
    _ = (C*Z^L*R)*(∑ s ∈ Finset.range n,
        (2*((v s).sum:ℝ)+(v s).length+1)*Real.exp (σ*(v s).sum)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _hs
      ring
    _ ≤ (C*Z^L*R)*(2*((d.sum:ℝ)+d.length+1)/(Real.exp σ0-1)*Real.exp (σ*d.sum)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end WP.HigherOrder.V5
