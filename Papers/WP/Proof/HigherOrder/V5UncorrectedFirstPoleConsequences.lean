import Papers.WP.Proof.HigherOrder.V5UncorrectedFirstPoleBounds
import Papers.WP.Proof.HigherOrder.V5PoleMinimumScale
noncomputable section
namespace WP.HigherOrder.V5
open WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Repr2 Set

lemma uncorrected_first_critical_bounds (P : PsiTheory) (p : ℕ) (hp : 1  ≤  p) :
    ∃ C η:ℝ, 0 < C ∧ 0 < η ∧ η < xCritical ∧ ∀ x∈Ioo (xCritical-η) xCritical,
      |gaussianModelCoefficient p 1 x|  ≤  C ∧ |uncorrectedPoissonQuotient p 1 x|  ≤  C := by
  obtain ⟨C,hC,hbound⟩ := uncorrected_first_quotient_uniform P p hp
  let a:ℝ := xCritical/2
  have hxc := WP.Analysis.xCritical_pos_parameter
  have ha : a∈Ioo (0:ℝ) xCritical := ⟨by dsimp [a];positivity,by dsimp [a];linarith⟩
  have hψ : 0 < Psi a := WP.V5.Stage1.NormalizedRadius.actual_mean_pos a ha
  let Cp:ℝ := C+1/(12*Psi a)
  have hCp : 0 < Cp := by dsimp [Cp];positivity
  refine ⟨Cp,a,hCp,ha.1,ha.2,?_⟩
  intro x hx
  have hax : a < x := by dsimp [a] at *;linarith [hx.1]
  have hxx : x∈Ioo (0:ℝ) xCritical := ⟨ha.1.trans hax,hx.2⟩
  have hψx : Psi a  ≤  Psi x := (WP.Analysis.Psi_strictMonoOn ha hxx hax).le
  have hψxp : 0 < Psi x := hψ.trans_le hψx
  have hinv : 1/(12*Psi x)  ≤  1/(12*Psi a) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hψx (by norm_num))
  have hCb : C ≤ Cp := by
    exact le_add_of_nonneg_right (by positivity : 0 ≤ 1/(12*Psi a))
  refine ⟨?_,(hbound x hxx).trans hCb⟩
  have he : gaussianModelCoefficient p 1 x=uncorrectedPoissonQuotient p 1 x-1/(12*Psi x) := by
    rw [uncorrected_poisson_quotient_first]
    ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (hbound x hxx)
    (by rw [abs_of_pos (by positivity : 0 < 1/(12*Psi x))];exact hinv)).trans_eq rfl)

lemma uncorrected_first_residual_and_scaled (P : PsiTheory) (p : ℕ) (hp : 1  ≤  p) :
    ∃ C:ℝ, 0 < C ∧
      (∀ x∈Ioo (0:ℝ) xCritical, |uncorrectedPoissonQuotient p 1 x|  ≤ 
        C*(1+Real.rpow (Psi x) (1-(1:ℝ)))) ∧
      (∀ g:ℕ, Stable g p → ∀ x∈Ioo (0:ℝ) xCritical,
        1 ≤ (complexity g p:ℝ)*Psi x →
          |uncorrectedPoissonQuotient p 1 x/(complexity g p:ℝ)^1|  ≤  C/(complexity g p:ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := uncorrected_first_quotient_uniform P p hp
  refine ⟨C,hC,?_,?_⟩
  · intro x hx
    have hz : Real.rpow (Psi x) (1-(1:ℝ))=1 := by
      norm_num only [sub_self]
      exact Real.rpow_zero _
    rw [hz]
    exact (hbound x hx).trans (by linarith)
  · intro g hs x hx _
    have hhNat : 1 ≤ complexity g p := by unfold Stable at hs;unfold complexity;omega
    have hh : (0:ℝ) < (complexity g p:ℝ) := by exact_mod_cast (show 0 < complexity g p by omega)
    rw [pow_one,abs_div,abs_of_pos hh]
    exact div_le_div_of_nonneg_right (hbound x hx) hh.le

lemma stable_fourth_root_minimum_inverse_scale (g p k:ℕ) (hs:Stable g p)
    (hk:Real.rpow (complexity g p:ℝ) (1/4:ℝ) ≤ (k:ℝ)) :
    1/(min (complexity g p:ℝ) (k:ℝ))^4 ≤ 1/(complexity g p:ℝ) := by
  have hhNat : 1 ≤ complexity g p := by unfold Stable at hs;unfold complexity;omega
  exact fourth_root_minimum_inverse_scale _ _ (by exact_mod_cast hhNat) hk
end WP.HigherOrder.V5
