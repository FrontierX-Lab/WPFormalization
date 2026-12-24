import Papers.WP.Proof.Volumes.UniformLeadingGaussianCharts
import Papers.WP.Proof.Volumes.LocalComparisonModel
set_option maxHeartbeats 2200000
noncomputable section
namespace WP.HigherOrder.V5
open Set

lemma uniform_actual_leading_model_domain (P:PsiTheory) (p:ℕ) (hp:1 ≤ p) :
    ∃ c:ℝ, 0 < c ∧ ∀ g k:ℕ, Stable g p → ∀ x∈Ioo (0:ℝ) xCritical,
      (k:ℝ)=(complexity g p:ℝ)*Psi x →
      0 < min (complexity g p:ℝ) (k:ℝ) →
      ∃ J:ℂ→ℂ, IsLocalFiniteMarkedModel P g p k 0 x
        (c*Real.sqrt (min (complexity g p:ℝ) (k:ℝ))) J := by
  obtain ⟨c,C,D,hc,-,-,hcharts⟩ := uniform_actual_leading_gaussian_charts P p hp
  refine ⟨c,hc,?_⟩
  intro g k hs x hx hk hM
  have hh:(0:ℝ) < complexity g p := hM.trans_le (min_le_left _ _)
  have hMe:min (complexity g p:ℝ) ((complexity g p:ℝ)*Psi x)=min (complexity g p:ℝ) (k:ℝ) := by rw [←hk]
  obtain ⟨hchart,-⟩ := hcharts g hs hh x hx (by rw [hMe];exact hM)
  rw [hMe] at hchart
  obtain ⟨L,A,hLa,-,-,-,-,hAa,-,-,htrace⟩ := hchart
  refine ⟨fun w=>Complex.exp (L w)*A w,⟨fun w hw=>(hLa w hw).cexp.mul (hAa w hw),?_⟩⟩
  intro u hu
  obtain ⟨hxt,he⟩ := htrace u hu
  refine ⟨hxt,?_⟩
  change Complex.exp (L (u:ℂ))*A (u:ℂ)=_
  rw [he]
  unfold localFiniteMarkedTrace
  simp only [realFiniteMarkedFactor,zero_add,Finset.sum_range_one,markedCoefficient_zero,pow_zero,
    div_one,mul_one]
  have hkc:(k:ℂ)=(((complexity g p:ℝ)*Psi x:ℝ):ℂ) := by exact_mod_cast hk
  rw [hkc]
end WP.HigherOrder.V5
