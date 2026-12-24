import Papers.WP.Proof.Coefficients.V5VolumeFinalComponents.FiniteGenusError
import Papers.WP.Proof.Volumes.IndependentCuspRatios
import Papers.WP.Proof.Volumes.DiagonalLargeGenus
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.Diagonal

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume.FinalComponents
open Set Filter WP.Analysis WP.External WP.Task2.CoefficientsWindows
open scoped Topology

lemma numerical_accumulated_error (P : PsiTheory) :
    ∃ ε : ℕ→ℝ,Tendsto ε atTop (𝓝 0) ∧ (∀ g : ℕ,0≤ε g) ∧
      ∀ g : ℕ,2≤g → ∀ n : ℕ,|actualAccumulatedError P g n|≤(n:ℝ)*ε g := by
  obtain ⟨C,hC,G,hvol⟩ := volume_ratios_cusp_all_independent P
  have hzero := tendsto_const_div_atTop_nhds_zero_nat C
  obtain ⟨G₀,hG₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop G).and ((eventually_ge_atTop 2).and
      ((diagonal_closed_volume_eventually_pos P).and
        (hzero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))))))
  let B : ℕ→ℝ := fun g => if hg : 1≤g then Classical.choose (fixed_genus_accumulated_error_bound P g hg) else 1
  have hB (g : ℕ) (hg : 1≤g) : 0<B g ∧ ∀ n : ℕ,|actualAccumulatedError P g n|≤(n:ℝ)*B g := by
    dsimp only [B]
    rw [dite_eq_left hg]
    exact Classical.choose_spec (fixed_genus_accumulated_error_bound P g hg)
  let ε : ℕ→ℝ := fun g => if G₀≤g then (2*C+2)/(g:ℝ) else B g
  refine ⟨ε,?_,?_,?_⟩
  · apply (tendsto_const_div_atTop_nhds_zero_nat (2*C+2)).congr'
    filter_upwards [eventually_ge_atTop G₀] with g hg
    simp only [ε,ite_eq_left hg]
  · intro g
    dsimp only [ε]
    split_ifs
    · positivity
    · by_cases hg : 1≤g
      · exact (hB g hg).1.le
      · simp only [B,dite_eq_right hg]
        norm_num
  · intro g hg n
    dsimp only [ε]
    split_ifs with hlarge
    · obtain ⟨hgV,hg2,hclosed,hsmall⟩ := hG₀ g hlarge
      have hsteps : ∀ j : ℕ,|Real.log (normalizedVolume P g (j+1))-Real.log (normalizedVolume P g j)-
          chainCuspLogProfile ((j:ℝ)/g)|≤(2*C+2)/(g:ℝ) := by
        intro j
        exact diagonal_cusp_log_increment_error P g j hg2 hclosed C hC.le hsmall.le (hvol g hgV j)
      exact chain_log_increment_sum (fun j => Real.log (normalizedVolume P g j))
        (fun j => chainCuspLogProfile ((j:ℝ)/g)) ((2*C+2)/(g:ℝ)) (by positivity) hsteps n
    · exact (hB g (by omega)).2 n

theorem geometric_diagonal_accumulated_error_proof (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ C : ℝ,0<C ∧ ∃ ε : ℕ→ℝ,Tendsto ε atTop (𝓝 0) ∧
      (∀ g : ℕ,0≤ε g) ∧ ∀ g : ℕ,2≤g → ∀ n : ℕ,
        |Real.log (geometricNormalizedVolume P G g n)-Real.log (geometricNormalizedVolume P G g 0)-
          (∑ j∈Finset.range n,chainCuspLogProfile ((j:ℝ)/g))|≤
            (n:ℝ)*ε g+C*(1+Real.log (1+(n:ℝ)/g)) := by
  obtain ⟨ε,he,hpos,hbound⟩ := numerical_accumulated_error P
  refine ⟨1,zero_lt_one,ε,he,hpos,?_⟩
  intro g hg n
  rw [geometric_normalized_eq P G g n (by unfold Stable;omega),
    geometric_normalized_eq P G g 0 (by unfold Stable;omega)]
  have hlog : 0≤Real.log (1+(n:ℝ)/g) := Real.log_nonneg (by have := div_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) g);linarith)
  exact (hbound g hg n).trans (by nlinarith)

end WP.V5.CoefficientsVolume.FinalComponents
