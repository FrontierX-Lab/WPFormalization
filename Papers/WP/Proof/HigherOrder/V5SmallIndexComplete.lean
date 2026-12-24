import Papers.WP.Proof.HigherOrder.V5ActualFinitePoissonRatio
import Papers.WP.Proof.Analysis.V5SmallIndexQuotientError
import Papers.WP.Proof.Analysis.V5SmallIndexActualQPositive

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter
open scoped Topology

theorem small_index_finite_model_expansion_proved (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (K : ℕ) (hK : 1 ≤ K) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ g : ℕ, H ≤ (complexity g p:ℝ) →
      let h : ℝ := complexity g p
      let s₁ : ℝ := 2
      let s₂ : ℝ := iteratedDeriv 2 extractionS 0/2
      let d₁ : ℝ := deriv (extractionB p) 0
      ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
        (∀ᶠ u : ℝ in 𝓝 0, F u = (finiteMarkedModelValue P g p K u:ℂ)) ∧
        ∀ k : ℕ, (k:ℝ) ≤ Real.rpow h (1/4:ℝ) →
          |(k.factorial:ℝ)*realCoeff F k/((markedModel g p 0/Real.pi)*(s₁*h)^k)-
            (1+((s₂/s₁^2)*(k:ℝ)*((k:ℝ)-1)+(d₁/s₁)*(k:ℝ)+
              markedCoefficient P p 1 0)/h)| ≤ C*((k:ℝ)+1)^4/h^2 ∧
          |(k.factorial:ℝ)*extractionQ g p k/((markedModel g p 0/Real.pi)*(s₁*h)^k)-
            (1+((s₂/s₁^2)*(k:ℝ)*((k:ℝ)-1)+(d₁/s₁)*(k:ℝ))/h)| ≤
              C*((k:ℝ)+1)^4/h^2 := by
  obtain ⟨CM,HM,hCM,hHM,hmodel⟩ := actual_finite_model_small_index P p hp K hK
  obtain ⟨r,CR,HR,hr,hCR,hHR,hratio⟩ := actual_finite_poisson_first_ratio P p hp K hK
  let ell : ℝ := markedCoefficient P p 1 0
  let α : ℝ := iteratedDeriv 2 extractionS 0/2/4
  let β : ℝ := deriv (extractionB p) 0/2
  let D : ℝ := |α|+|β|
  let CQ : ℝ := 2*(CM+CR*(1+4*D)+|ell| *D)
  let C : ℝ := CM+CQ
  let H : ℝ := max HM (max HR (max 1 (max (4/r^2) (2*(|ell|+2*CR)))))
  have hD : 0 ≤ D := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hCQ : 0 < CQ := by dsimp only [CQ];positivity
  have hC : 0 < C := add_pos hCM hCQ
  have hH : 0 < H := hHM.trans_le (le_max_left _ _)
  refine ⟨C,H,hC,hH,?_⟩
  intro g hg
  dsimp only
  let h : ℝ := complexity g p
  have hgM : HM ≤ h := (le_max_left _ _).trans hg
  have hgR : HR ≤ h := ((le_max_left _ _).trans (le_max_right _ _)).trans hg
  have hrest : max 1 (max (4/r^2) (2*(|ell|+2*CR))) ≤ h :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hg
  have hh : 1 ≤ h := (le_max_left _ _).trans hrest
  have hhp : 0 < h := zero_lt_one.trans_le hh
  have hlradius : 4/r^2 ≤ h := ((le_max_left _ _).trans (le_max_right _ _)).trans hrest
  have hlarge : 2*(|ell|+2*CR) ≤ h := ((le_max_right _ _).trans (le_max_right _ _)).trans hrest
  obtain ⟨F,hF,hFr,hMF⟩ := hmodel g hgM
  refine ⟨F,hF,hFr,?_⟩
  intro k hk
  have hbM := hMF k hk
  have hbR := hratio g hgR F hF hFr k (WP.Analysis.V5.quarter_window_ratio_in_radius h r hh hr hlradius k hk)
  let a : ℝ := α*(k:ℝ)*((k:ℝ)-1)+β*(k:ℝ)
  let M : ℝ := (k.factorial:ℝ)*realCoeff F k/((markedModel g p 0/Real.pi)*(2*h)^k)
  let q : ℝ := (k.factorial:ℝ)*extractionQ g p k/((markedModel g p 0/Real.pi)*(2*h)^k)
  let R : ℝ := realCoeff F k/extractionQ g p k
  have hrel : M = q*R := by
    have hQ : extractionQ g p k ≠ 0 := (WP.Analysis.V5.actual_extractionQ_positive g p k hhp).ne'
    dsimp only [M,q,R]
    field_simp
  have hMb : |M-(1+(a+ell)/h)| ≤ CM*((k:ℝ)+1)^4/h^2 := hbM
  have hRb : |R-(1+ell/h)| ≤ CR*((k:ℝ)+1)/h^2 := hbR
  have hq := WP.Analysis.V5.small_index_quotient_error h k ell a M q R CM CR D hh hCM.le hCR.le hD
    hlarge (quarter_window_quadratic_bound h hh k hk)
    (WP.Analysis.V5.quadratic_correction_bound α β k) hMb hRb hrel
  have hbudget : 0 ≤ ((k:ℝ)+1)^4/h^2 := by positivity
  constructor
  · have hb : |M-(1+(a+ell)/h)| ≤ C*((k:ℝ)+1)^4/h^2 := hMb.trans (by
      have he : CM ≤ C := by dsimp only [C];linarith
      convert! mul_le_mul_of_nonneg_right he hbudget using 1 <;> ring)
    norm_num only [pow_two] at hb ⊢
    exact hb
  · have hb : |q-(1+a/h)| ≤ C*((k:ℝ)+1)^4/h^2 := hq.trans (by
      have he : CQ ≤ C := by dsimp only [C];linarith
      convert! mul_le_mul_of_nonneg_right he hbudget using 1 <;> ring)
    norm_num only [pow_two] at hb ⊢
    exact hb

end WP.HigherOrder.V5
