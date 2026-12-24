import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtension.DyadicBounds

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.WeightedExtension
open Set Filter Polynomial WP.V5.Task2.CriticalMoving
open scoped _root_.Topology

section
variable (a : ℝ) (ha : 0<a) (r : ℕ) (C : ℝ) (hC : 0<C)
    (rate : ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → ∀ Q : ℕ, 1≤Q → ∀ x∈Icc 0 a,
      |(shiftedChebyshevTruncation a f Q).eval x-f x| ≤
        (C*compactDerivativeNorm a (r+4) f)/(Q:ℝ)^(r+2))
    (A : ℝ) (hA : 0≤A) (F : Polynomial ℝ →ₗ[ℝ] ℝ)
    (bound : ∀ (Q : ℕ) (p : Polynomial ℝ) (Z : ℝ), 1≤Q →
      (Polynomial.X*p).natDegree≤Q → 0≤Z → (∀ x∈Icc 0 a,|p.eval x|≤Z) →
        |F p|≤A*(Q:ℝ)^r*Z)
include ha hC rate hA bound

lemma extension_tendsto (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Tendsto (sequence a F f) atTop (𝓝 (extension a F f)) := by
  apply CauchySeq.tendsto_limUnder
  exact cauchySeq_of_le_geometric (1/2) _ (by norm_num)
    (dyadic_increment_bound a ha r C hC rate A hA F bound f hf)

lemma extension_bound (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    |extension a F f| ≤
      A*((C+1)+2*2^(r+1)*C)*compactDerivativeNorm a (r+4) f := by
  let N := compactDerivativeNorm a (r+4) f
  have hl := extension_tendsto a ha r C hC rate A hA F bound f hf
  have hd := dist_le_of_le_geometric_of_tendsto₀ (1/2)
    (A*2^(r+1)*C*N) (by norm_num)
    (dyadic_increment_bound a ha r C hC rate A hA F bound f hf) hl
  have hd' : |extension a F f-sequence a F f 0|≤2*(A*2^(r+1)*C*N) := by
    rw [Real.dist_eq,abs_sub_comm] at hd
    exact hd.trans_eq (by ring)
  have h0 := initial_bound a ha r C hC rate A hA F bound f hf
  calc
    _ ≤ |extension a F f-sequence a F f 0|+|sequence a F f 0| := by
      calc
        _ = |(extension a F f-sequence a F f 0)+sequence a F f 0| := by congr 1;ring
        _ ≤ _ := abs_add_le _ _
    _ ≤ 2*(A*2^(r+1)*C*N)+A*(C+1)*N := add_le_add hd' h0
    _ = _ := by dsimp [N];ring

lemma extension_sub (f g : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    extension a F (fun x => f x-g x)=extension a F f-extension a F g := by
  have he : sequence a F (fun x => f x-g x)=fun k => sequence a F f k-sequence a F g k := by
    funext k
    simp only [sequence,truncation_sub a f g hf.continuous hg.continuous,map_sub]
  have hl := (extension_tendsto a ha r C hC rate A hA F bound f hf).sub
    (extension_tendsto a ha r C hC rate A hA F bound g hg)
  rw [←he] at hl
  exact tendsto_nhds_unique
    (extension_tendsto a ha r C hC rate A hA F bound _ (hf.sub hg)) hl
end

end WP.V5.Spectral.WeightedExtension
