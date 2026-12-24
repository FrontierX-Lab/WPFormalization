import Papers.WP.Proof.HigherOrder.V5ExponentialPathSupFinite
import Papers.WP.Proof.HigherOrder.V5ExponentialKernel

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma actual_path_child_norm_summable (P : PsiTheory) (σ : ℝ) (hσ : 0 < σ)
    (hσρ : σ < Real.log kernelReferenceRadius) :
    (∀ tail : List ℕ, ∀ t k other : ℕ, other < tail.length → ∀ z ∈ kernelReferenceDomain,
      Summable (fun l => ‖mergerChildSummand P z tail t k other l‖)) ∧
    (∀ tail : List ℕ, ∀ t k : ℕ, ∀ z ∈ kernelReferenceDomain,
      Summable (fun l => ‖nonseparatingChildSummand P z tail t k l‖)) := by
  obtain ⟨C,B,m,hC,hB,hm,hprofile,_hscalar⟩ := reference_exponential_coefficient_bounds P σ hσ hσρ
  obtain ⟨K,Amax,hcontrol⟩ := WP.V5.PolynomialCertificate.kernel_control_on_reference_domain P
  rcases hcontrol with ⟨_hopen,_hconv,_hsub,_hcover,hρ,hK,_hInf,_hAmax,_hAb,hw,_hdil,_hsmall⟩
  have hρp : 0 < kernelReferenceRadius := zero_lt_one.trans hρ
  have hgap : Real.exp σ < kernelReferenceRadius := (Real.lt_log_iff_exp_lt hρp).mp hσρ
  obtain ⟨C0,_hC0,hgeom0⟩ := exponential_geometric_moment hρp hgap hK 0
  obtain ⟨C1,_hC1,hgeom1⟩ := exponential_geometric_moment hρp hgap hK 1
  constructor
  · intro tail t k other hother z hz
    let D : ℕ := (t::tail).sum
    let H : ℝ := C*B^k*(tail.length+m*k)^k
    have hH : 0 ≤ H := by dsimp [H];positivity
    have hseries : Summable (fun l : ℕ =>
        (H*Real.exp (σ*D))*(‖WP.Analysis.complexWeightCoeff kernelReferenceRoot l z‖*Real.exp (σ*l))) := by
      have he := ((hgeom0 _ (hw z hz) σ le_rfl).1).mul_left (H*Real.exp (σ*D))
      simpa only [pow_zero,one_mul] using he
    apply Summable.of_nonneg_of_le (fun l => norm_nonneg _) _ hseries
    intro l
    by_cases hl : 1 ≤ t+tail[other]!+l
    · let child := (t+tail[other]!+l-1)::tail.eraseIdx other
      have hlen : child.length = tail.length := by
        simp only [child,List.length_cons,List.length_eraseIdx_of_lt hother]
        omega
      have hsum : child.sum ≤ D+l := by
        obtain ⟨herase,_⟩ := sum_eraseIdx_component tail other hother
        dsimp [child,D]
        omega
      have hb := hprofile k child z hz
      rw [hlen] at hb
      have hbc : ‖ComplexCanonical.profileCoefficient P kernelReferenceRoot z child k‖ ≤
          H*Real.exp (σ*(D+l)) := by
        apply hb.trans
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) hσ.le)) hH
      rw [mergerChildSummand,ite_eq_left hl,norm_mul]
      calc
        _ ≤ ‖WP.Analysis.complexWeightCoeff kernelReferenceRoot l z‖*(H*Real.exp (σ*(D+l))) :=
          mul_le_mul_of_nonneg_left hbc (norm_nonneg _)
        _ = _ := by rw [mul_add,Real.exp_add];ring
    · rw [mergerChildSummand,ite_eq_right hl,norm_zero]
      positivity
  · intro tail t k z hz
    let D : ℕ := (t::tail).sum
    let H : ℝ := C*B^k*(tail.length+2+m*k)^k
    have hH : 0 ≤ H := by dsimp [H];positivity
    have hseries : Summable (fun l : ℕ =>
        (H*((D:ℝ)+1)*Real.exp (σ*D))*
          (((l:ℝ)+1)^1*‖WP.Analysis.complexWeightCoeff kernelReferenceRoot l z‖*Real.exp (σ*l))) :=
      ((hgeom1 _ (hw z hz) σ le_rfl).1).mul_left (H*((D:ℝ)+1)*Real.exp (σ*D))
    apply Summable.of_nonneg_of_le (fun l => norm_nonneg _) _ hseries
    intro l
    have hcount : ((t+l-1:ℕ):ℝ) ≤ ((D:ℝ)+1)*((l:ℝ)+1) := by
      have ht : ((t+l-1:ℕ):ℝ) ≤ (t:ℝ)+l := by exact_mod_cast (show t+l-1 ≤ t+l by omega)
      dsimp [D]
      simp only [Nat.cast_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (Nat.cast_nonneg (α := ℝ) l),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) tail.sum) (Nat.cast_nonneg (α := ℝ) l),
        Nat.cast_nonneg (α := ℝ) tail.sum]
    have hsum : ‖∑ u ∈ Finset.range (t+l-1), ComplexCanonical.profileCoefficient P kernelReferenceRoot z
          (u::(t+l-2-u)::tail) k‖ ≤ ((t+l-1:ℕ):ℝ)*(H*Real.exp (σ*(D+l))) := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _u ∈ Finset.range (t+l-1), H*Real.exp (σ*(D+l)) := by
          apply Finset.sum_le_sum
          intro u hu
          have hlen : (u::(t+l-2-u)::tail).length = tail.length+2 := by simp only [List.length_cons]
          have hdeg : (u::(t+l-2-u)::tail).sum ≤ D+l := by
            have hu' := Finset.mem_range.mp hu
            dsimp [D]
            omega
          have hb := hprofile k (u::(t+l-2-u)::tail) z hz
          rw [hlen,Nat.cast_add,Nat.cast_ofNat] at hb
          apply hb.trans
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg) hσ.le)) hH
        _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [nonseparatingChildSummand,norm_mul]
    calc
      _ ≤ ‖WP.Analysis.complexWeightCoeff kernelReferenceRoot l z‖*
          (((D:ℝ)+1)*((l:ℝ)+1)*(H*Real.exp (σ*(D+l)))) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact hsum.trans (mul_le_mul_of_nonneg_right hcount (by positivity))
      _ = _ := by rw [mul_add σ (D:ℝ) (l:ℝ),Real.exp_add,pow_one];ring

end WP.HigherOrder.V5
