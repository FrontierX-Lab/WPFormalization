import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining2.PathSumDefinitions
import Papers.WP.Proof.HigherOrder.V5GevreyPathWeights

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder.Remaining2

lemma degree_path_sum_eq_step (v : ℕ → List ℕ) (dir : ℕ → ℕ) (n : ℕ) (d : List ℕ)
    (hv : IsDegreePath v dir n d) :
    (∀ s : ℕ, s ≤ n → (v s).sum = s) ∧ n = d.sum := by
  have hstep : ∀ s : ℕ, s ≤ n → (v s).sum = s := by
    intro s
    induction s with
    | zero => intro _;rw [hv.1];simp
    | succ s ih =>
      intro hs
      have hsn : s < n := by omega
      obtain ⟨_hlen,hdir,hraise⟩ := hv.2.2 s hsn
      rw [hraise,raiseDegree_sum (v s) (dir s) hdir,ih (by omega)]
  refine ⟨hstep,?_⟩
  simpa only [hv.2.1] using (hstep n le_rfl).symm

lemma degree_path_weighted_exponential_sum (v : ℕ → List ℕ) (dir : ℕ → ℕ)
    (n : ℕ) (d : List ℕ) (hv : IsDegreePath v dir n d) (σ0 σ : ℝ)
    (hσ0 : 0 < σ0) (hσ : σ0 ≤ σ) :
    (∑ s ∈ Finset.range n, (2*((v s).sum:ℝ)+(v s).length+1)*Real.exp (σ*(v s).sum)) ≤
      2*((d.sum:ℝ)+d.length+1)/(Real.exp σ0-1)*Real.exp (σ*d.sum) := by
  obtain ⟨hstep,hn⟩ := degree_path_sum_eq_step v dir n d hv
  have he : (∑ s ∈ Finset.range n, (2*((v s).sum:ℝ)+(v s).length+1)*Real.exp (σ*(v s).sum)) =
      ∑ s ∈ Finset.range d.sum, (2*(s:ℝ)+d.length+1)*Real.exp (σ*s) := by
    rw [←hn]
    apply Finset.sum_congr rfl
    intro s hs
    have hsn := Finset.mem_range.mp hs
    rw [(hv.2.2 s hsn).1,hstep s hsn.le]
  rw [he]
  exact linear_geometric_path_sum_bound hσ0 hσ d.sum d.length

end WP.HigherOrder.V5
