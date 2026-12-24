import Papers.WP.Proof.Volumes.FirstCorrection.CanonicalFirstLimit
import Papers.WP.Proof.Volumes.FirstCorrection.MarkedFirstFromScalarJets
import Papers.WP.Proof.Volumes.FirstCorrection.SecondGenusZero

/-! The classical first fixed-cusp correction from the genuine canonical
KdV jets and the independent unmarked expansion. -/
noncomputable section
namespace WP.HigherOrder
open Filter
open scoped Topology

lemma markedCoefficient_two_first_exact_proved (P : PsiTheory) :
    markedCoefficient P 2 1 0=1/6+1/(3*Real.pi^2) := by
  have he := markedCoefficient_one_scalar_identity P 2 (by omega)
  rw [genusCoefficient_two_second_zero, cuspCoefficient_two_second_zero,
    cuspCoefficient_two_first_zero, genusCoefficient_two_first_zero,
    cuspCoefficient_three_second_zero, cuspCoefficient_three_first_zero] at he
  have ht : 2*markedCoefficient P 2 1 0=2*(1/6+1/(3*Real.pi^2)) := by
    calc
      _ = _ := he
      _ = _ := by field_simp [Real.pi_ne_zero]; ring
  linarith

theorem unmarked_first_exact_proved (P : PsiTheory) :
    unmarkedCoefficient P 1=7/6-17/(3*Real.pi^2) := by
  have hn := markedCoefficient_next_first P 1 (by omega)
  rw [cuspCoefficient_one P 1 0 ⟨le_rfl,y₀_pos.le⟩] at hn
  have hL := markedCoefficient_two_first_exact_proved P
  calc
    unmarkedCoefficient P 1 =
        markedCoefficient P 2 1 0-transportBeta 0 0-transportBeta 1 0 := by
      rw [unmarked_first_algebra_independent]
      norm_num only [Nat.reduceAdd] at hn
      linarith
    _ = _ := by
      rw [hL,transportBeta_zero_parameter_proved,transportBeta_zero_parameter_proved]
      norm_num
      field_simp [Real.pi_ne_zero]
      ring

lemma leadingVolume_zero_factorial_independent (g : ℕ) (hg : 2≤g) :
    leadingVolume g 0=
      (2*g-3).factorial*(4*Real.pi^2)^(2*g-3)/Real.sqrt (Real.pi*g) := by
  have he : 2*(g:ℝ)-2=((2*g-3:ℕ):ℝ)+1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [leadingVolume,ite_true,he,Real.Gamma_nat_eq_factorial]

/-- Exact original External.FixedCuspsFirstCorrection target. -/
theorem fixed_zero_cusps_first_correction_proof (P : PsiTheory) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun g : ℕ => (g : ℝ) *
        (volumeModel P g 0 /
          ((2*g-3).factorial*(4*Real.pi^2)^(2*g-3)/Real.sqrt (Real.pi*g)) / c - 1))
        atTop (𝓝 (7/12-17/(6*Real.pi^2))) := by
  refine ⟨1,by norm_num,?_⟩
  have ht := unmarked_first_canonical_limit P
  rw [unmarked_first_exact_proved] at ht
  have he : (7/6-17/(3*Real.pi^2))/2=7/12-17/(6*Real.pi^2) := by ring
  rw [he] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 2] with g hg
  rw [leadingVolume_zero_factorial_independent g hg,div_one]

end WP.HigherOrder
