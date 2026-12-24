import Papers.WP.Proof.Analysis.SecondOrderSequence
import Papers.WP.Proof.HigherOrder.MarkedRelativeGevrey
import Papers.WP.Proof.HigherOrder.CanonicalSymmetryFromRemainder
import Papers.WP.Proof.HigherOrder.RecursiveRemainderProof

/-! Actual canonical second-order scalar limits, obtained from the proved
uniform remainders. No classical fixed-cusp correction is used. -/
noncomputable section
namespace WP.HigherOrder
open Filter
open scoped Topology

def actualMarkedRatio (P : PsiTheory) (g p : ℕ) : ℝ :=
  Real.pi*markedF P g p 0/markedModel g p 0

lemma actualMarkedRatio_secondOrder (P : PsiTheory) (p : ℕ) (hp : 1≤p) :
    Analysis.SecondOrderSequence (fun g => (complexity g p:ℝ))
      (fun g => actualMarkedRatio P g p) (markedCoefficient P p 1 0)
        (markedCoefficient P p 2 0) := by
  obtain ⟨C,B,c,H,hC,hB,hc,hH,herr⟩ := actual_marked_relative_uniform_gevrey_two P p hp
  have hs := Analysis.complexity_real_tendsto_atTop p
  apply Analysis.SecondOrderSequence.of_remainder (C:=C*B^3*36) hs
  filter_upwards [hs.eventually (eventually_ge_atTop H),
    hs.eventually (eventually_ge_atTop ((2/c)^2))] with g hg hlarge
  have hh : 0<(complexity g p:ℝ) := hH.trans_le hg
  have hwindow : (2:ℝ)≤c*Real.sqrt (complexity g p:ℝ) := by
    have ht := mul_le_mul_of_nonneg_left hlarge (sq_nonneg c)
    have he : c^2*(2/c)^2=4 := by field_simp; norm_num
    rw [he] at ht
    have := Real.sq_sqrt hh.le
    have := mul_nonneg hc.le (Real.sqrt_nonneg (complexity g p:ℝ))
    nlinarith
  have he := herr g 2 hg (by simpa using hwindow) 0 ⟨le_rfl,y₀_pos⟩
  norm_num [Finset.sum_range_succ,markedCoefficient_zero,XR_zero] at he
  exact he

lemma actualCusp_secondOrder (P : PsiTheory) (p : ℕ) (hp : 1≤p) :
    Analysis.SecondOrderSequence (fun g => (complexity g p:ℝ))
      (fun g => cuspCorrection P g p 0) (cuspCoefficient P 0 p 1)
        (cuspCoefficient P 0 p 2) := by
  have he := (scalar_has_canonical_expansions_of_recursiveRemainder P
    (canonical_uniform_recursive_remainders P) p hp 0 ⟨le_rfl,y₀_pos.le⟩).1
  obtain ⟨D,hD,G,herr⟩ := he 2
  apply Analysis.SecondOrderSequence.of_remainder (C:=D)
    (Analysis.complexity_real_tendsto_atTop p)
  filter_upwards [eventually_ge_atTop G] with g hg
  simpa [Finset.sum_range_succ,cuspCoefficient_zero] using (herr g hg).2

lemma actualGenus_secondOrder (P : PsiTheory) (p : ℕ) (hp : 1≤p) :
    Analysis.SecondOrderSequence (fun g => (complexity g p:ℝ))
      (fun g => genusCorrection P g p 0) (genusCoefficient P 0 p 1)
        (genusCoefficient P 0 p 2) := by
  have he := (scalar_has_canonical_expansions_of_recursiveRemainder P
    (canonical_uniform_recursive_remainders P) p hp 0 ⟨le_rfl,y₀_pos.le⟩).2
  obtain ⟨D,hD,G,herr⟩ := he 2
  apply Analysis.SecondOrderSequence.of_remainder (C:=D)
    (Analysis.complexity_real_tendsto_atTop p)
  filter_upwards [eventually_ge_atTop G] with g hg
  simpa [Finset.sum_range_succ,genusCoefficient_zero] using (herr g hg).2

end WP.HigherOrder
