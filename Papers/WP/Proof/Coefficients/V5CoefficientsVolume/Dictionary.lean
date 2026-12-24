import Papers.WP.Proof.Statements.V5.CoefficientsWindows.CoefficientDefinitions
import Papers.WP.Proof.Geometry.Bridge

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume
open WP.External WP.Coefficients

lemma mixed_dictionary_identification (P : PsiTheory) (R : IntersectionRealization.{u} P)
    (g k : ℕ) (hg : 1≤g) (hk : k≤3*g-2) :
    mixedJ P g k=(R.classes g 1).integral
      ((R.classes g 1).kappa₁^(3*g-2-k)*(R.classes g 1).psi 0^k) := by
  let d : Fin 1 → ℕ := fun _ => k
  have hN : dimension g 1=3*g-2 := by unfold dimension; omega
  have hs : Stable g 1 := by unfold Stable; omega
  have hd : ∑ i,d i≤dimension g 1 := by simpa [d,hN] using hk
  have hh := Geometry.geometricBracket_eq_model P R g 1 d hs hd
  have hof : List.ofFn d=[k] := by simp [d,List.ofFn_succ]
  rw [hof] at hh
  change geometricBracket (R.classes g 1) d=bracketB P g k at hh
  unfold geometricBracket at hh
  rw [ite_eq_left ⟨hs,hd⟩] at hh
  dsimp only [mixedIntegral,d] at hh
  simp only [Fin.prod_univ_one,Fin.sum_univ_one,hN] at hh
  have ho : (oddFactorial k : ℝ)≠0 := by exact_mod_cast oddFactorial_ne_zero k
  have hp : (2*Real.pi^2 : ℝ)^(3*g-2-k)≠0 := by positivity
  have h4 : (4 : ℝ)^k≠0 := by positivity
  have hf : ((3*g-2-k).factorial : ℝ)≠0 := by positivity
  unfold mixedJ
  rw [←hh]
  field_simp

theorem coefficient_dictionary_proof (P : PsiTheory) (R : IntersectionRealization.{u} P)
    (g k : ℕ) (hg : 1≤g) (hk : k≤3*g-2) :
    mixedJ P g k = (R.classes g 1).integral
      ((R.classes g 1).kappa₁^(3*g-2-k)*(R.classes g 1).psi 0^k) ∧
    boundaryA P g k = (oddFactorial k : ℝ)*(2*Real.pi^2)^(3*g-2-k) /
      ((3*g-2-k).factorial : ℝ) * mixedJ P g k ∧
    bracketB P g k = (4 : ℝ)^k * boundaryA P g k := by
  refine ⟨mixed_dictionary_identification P R g k hg hk,?_,?_⟩
  · have ho : (oddFactorial k : ℝ)≠0 := by exact_mod_cast oddFactorial_ne_zero k
    have hp : (2*Real.pi^2 : ℝ)^(3*g-2-k)≠0 := by positivity
    have h4 : (4 : ℝ)^k≠0 := by positivity
    have hf : ((3*g-2-k).factorial : ℝ)≠0 := by positivity
    unfold boundaryA mixedJ
    field_simp
  · unfold boundaryA
    exact (mul_div_cancel₀ _ (by positivity : (4 : ℝ)^k≠0)).symm

theorem coefficient_adjacent_dictionary_proof (P : PsiTheory) (g k : ℕ)
    (hg : 1≤g) (hk : k<3*g-2) :
    boundaryA P g k/boundaryA P g (k+1) =
      (2*Real.pi^2)/((2*(k : ℝ)+3)*(3*g-2-k : ℕ)) *
        (mixedJ P g k/mixedJ P g (k+1)) := by
  rw [boundaryA_adjacent_eq_four_bracketAdjacentRatio,bracketAdjacentRatio_eq_mixedJ P g k hg hk]
  have hw : oneBoundaryRatioWeight g k≠0 := (oneBoundaryRatioWeight_pos g k hk).ne'
  generalize mixedJ P g k/mixedJ P g (k+1)=q
  change 4*(Real.pi^2*q/(2*oneBoundaryRatioWeight g k))=
    (2*Real.pi^2)/oneBoundaryRatioWeight g k*q
  field_simp
  ring

end WP.V5.CoefficientsVolume
