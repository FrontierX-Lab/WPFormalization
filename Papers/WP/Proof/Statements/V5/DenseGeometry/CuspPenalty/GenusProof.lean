import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.GenusPoint

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry
open Set

/-- Complete original R.14, retaining every literal finite genus row and all source ranges. -/
theorem cusp_penalty_genus_sum_proved (P : PsiTheory) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ g₀ : ℕ, ∀ g n : ℕ,
      g₀ ≤ g → K * (g : ℝ) ≤ (n : ℝ) →
      ∀ h l v w : ℕ, 1 ≤ w → ∀ p : Fin w → ℕ, (∀ i, 1 ≤ p i) →
      1 ≤ complexity h (l + 2 * v + ∑ i, p i) →
      ∀ theta ∈ Icc (0 : ℝ) 1,
      allocationGenusSum P g n h l v w p theta ≤
        C * (n : ℝ) * parentSigma g n * C ^ (l + 2 * v + (∑ i, p i) + h) *
          Real.rpow (denseEpsilon g n)
            ((5 / 2 : ℝ) * ((h : ℝ) + (v : ℝ)) +
              (3 / 2 : ℝ) * (((∑ i, p i : ℕ) : ℝ) - 1)) := by
  obtain ⟨C,x₀,hC,hx0,hxc,hbound⟩ := GenusBridge.point_bound P
  obtain ⟨K,hK,hsaddle⟩ := GenusBridge.saddle_above x₀ hx0 hxc
  refine ⟨C,K,hC,hK,2,?_⟩
  intro g n hg hn h l v w hw p hp hd theta htheta
  exact hbound g n hg (hsaddle g n hg hn).2 h l v w hw p hp hd theta htheta


end WP.V5.DenseGeometry
