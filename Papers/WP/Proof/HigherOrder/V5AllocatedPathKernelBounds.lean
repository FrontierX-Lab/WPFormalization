import Papers.WP.Proof.HigherOrder.V5ActualPathChildSummability
import Papers.WP.Proof.HigherOrder.V5ExponentialKernel

noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma merger_child_kernel_norm_bound (ρ σ1 K : ℝ) (hρ : 0 < ρ)
    (hgap : Real.exp σ1 < ρ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : PsiTheory) (z : ℂ),
      (∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff kernelReferenceRoot l z‖ ≤ K/ρ^l) →
      ∀ σ : ℝ, 0 ≤ σ → σ ≤ σ1 → ∀ (k : ℕ) (E : ℝ), 0 ≤ E →
      ∀ (tail : List ℕ) (t other : ℕ), other < tail.length →
      (∀ d : List ℕ, d.length = tail.length →
        ‖ComplexCanonical.profileCoefficient P kernelReferenceRoot z d k‖ ≤ E*Real.exp (σ*d.sum)) →
      ‖mergerChildSum P z tail t k other‖ ≤ C*E*Real.exp (σ*(t::tail).sum) := by
  obtain ⟨C,hC,hop⟩ := exponential_coefficient_sum_bound hρ hgap hK 0
  refine ⟨C,hC,?_⟩
  intro P z hw σ hσ hσ1 k E hE tail t other hother hprofile
  let f : ℕ → PowerSeries ℂ := fun l => PowerSeries.C
    (if 1 ≤ t+tail[other]!+l then ComplexCanonical.profileCoefficient P kernelReferenceRoot z
      ((t+tail[other]!+l-1)::tail.eraseIdx other) k else 0)
  have hpoint (l : ℕ) : ‖PowerSeries.coeff 0 (f l)‖ ≤
      E*((l:ℝ)+1)^0*Real.exp (σ*((t::tail).sum+l)) := by
    by_cases hl : 1 ≤ t+tail[other]!+l
    · let d := (t+tail[other]!+l-1)::tail.eraseIdx other
      have hlen : d.length = tail.length := by
        simp only [d,List.length_cons,List.length_eraseIdx_of_lt hother]
        omega
      have hsum : d.sum ≤ (t::tail).sum+l := by
        obtain ⟨he,_⟩ := sum_eraseIdx_component tail other hother
        dsimp [d]
        omega
      simp only [f,PowerSeries.coeff_C,ite_true,ite_eq_left hl,pow_zero,mul_one]
      apply (hprofile d hlen).trans
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) hσ)) hE
    · simp only [f,PowerSeries.coeff_C,ite_true,ite_eq_right hl,norm_zero,pow_zero,mul_one]
      positivity
  have hb := (hop _ hw σ hσ1 (t::tail).sum 0 E hE f hpoint).2
  simpa only [ComplexCanonical.coefficientSum,PowerSeries.coeff_mk,PowerSeries.coeff_C_mul,
    f,PowerSeries.coeff_C,ite_true,mul_ite,mul_zero,mergerChildSum,mergerChildSummand] using hb

lemma nonseparating_child_kernel_norm_bound (ρ σ1 K : ℝ) (hρ : 0 < ρ)
    (hgap : Real.exp σ1 < ρ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : PsiTheory) (z : ℂ),
      (∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff kernelReferenceRoot l z‖ ≤ K/ρ^l) →
      ∀ σ : ℝ, 0 ≤ σ → σ ≤ σ1 → ∀ (k : ℕ) (E : ℝ), 0 ≤ E →
      ∀ (tail : List ℕ) (t : ℕ),
      (∀ d : List ℕ, d.length = tail.length+2 →
        ‖ComplexCanonical.profileCoefficient P kernelReferenceRoot z d k‖ ≤ E*Real.exp (σ*d.sum)) →
      ‖nonseparatingChildSum P z tail t k‖ ≤ C*((t::tail).sum+1)*E*Real.exp (σ*(t::tail).sum) := by
  obtain ⟨C,hC,hop⟩ := exponential_coefficient_sum_bound hρ hgap hK 1
  refine ⟨C,hC,?_⟩
  intro P z hw σ hσ hσ1 k E hE tail t hprofile
  let D : ℕ := (t::tail).sum
  let f : ℕ → PowerSeries ℂ := fun l => PowerSeries.C
    (∑ u ∈ Finset.range (t+l-1), ComplexCanonical.profileCoefficient P kernelReferenceRoot z
      (u::(t+l-2-u)::tail) k)
  have hpoint (l : ℕ) : ‖PowerSeries.coeff 0 (f l)‖ ≤
      (((D:ℝ)+1)*E)*((l:ℝ)+1)^1*Real.exp (σ*(D+l)) := by
    simp only [f,PowerSeries.coeff_C,ite_true]
    have hcount : ((t+l-1:ℕ):ℝ) ≤ ((D:ℝ)+1)*((l:ℝ)+1) := by
      have ht : ((t+l-1:ℕ):ℝ) ≤ (t:ℝ)+l := by exact_mod_cast (show t+l-1 ≤ t+l by omega)
      dsimp [D]
      simp only [Nat.cast_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (Nat.cast_nonneg (α := ℝ) l),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) tail.sum) (Nat.cast_nonneg (α := ℝ) l),
        Nat.cast_nonneg (α := ℝ) tail.sum]
    have hsum : ‖∑ u ∈ Finset.range (t+l-1), ComplexCanonical.profileCoefficient P kernelReferenceRoot z
          (u::(t+l-2-u)::tail) k‖ ≤ ((t+l-1:ℕ):ℝ)*(E*Real.exp (σ*(D+l))) := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _u ∈ Finset.range (t+l-1), E*Real.exp (σ*(D+l)) := by
          apply Finset.sum_le_sum
          intro u hu
          have hlen : (u::(t+l-2-u)::tail).length = tail.length+2 := by simp only [List.length_cons]
          have hdeg : (u::(t+l-2-u)::tail).sum ≤ D+l := by
            have hu' := Finset.mem_range.mp hu
            dsimp [D]
            omega
          exact (hprofile _ hlen).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg) hσ)) hE)
        _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    calc
      _ ≤ (((D:ℝ)+1)*((l:ℝ)+1))*(E*Real.exp (σ*(D+l))) :=
        hsum.trans (mul_le_mul_of_nonneg_right hcount (by positivity))
      _ = _ := by rw [pow_one];ring
  have hb := (hop _ hw σ hσ1 D 0 (((D:ℝ)+1)*E) (by positivity) f hpoint).2
  have he : ComplexCanonical.coefficientSum (fun l => PowerSeries.C
      (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*f l) =
      PowerSeries.C (nonseparatingChildSum P z tail t k) := by
    ext n
    by_cases hn : n=0
    · subst n
      simp only [ComplexCanonical.coefficientSum,PowerSeries.coeff_mk,PowerSeries.coeff_C_mul,
        f,PowerSeries.coeff_C,ite_true,nonseparatingChildSum,nonseparatingChildSummand]
    · simp only [ComplexCanonical.coefficientSum,PowerSeries.coeff_mk,PowerSeries.coeff_C_mul,
        f,PowerSeries.coeff_C,ite_eq_right hn,mul_zero,tsum_zero]
  rw [he,PowerSeries.coeff_C,ite_eq_left rfl] at hb
  exact hb.trans_eq (by dsimp [D];push_cast;ring)

end WP.HigherOrder.V5
