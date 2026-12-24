import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.DoubleSum
import Papers.WP.Proof.Marked.ExternalStringUniformError

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume
open Set Filter WP.External WP.Task2.CoefficientsWindows WP.BoundaryConvolution
open scoped Topology

lemma critical_normalized_insertion (P : PsiTheory) (g p : ℕ) (hg : 2≤g) (hp : 1≤p)
    (L : Fin p→ℝ) (hL : ∀ i,0≤L i) :
    normalizedBoundaryInsertion P g p L y₀=∏ i,boundaryFactor y₀ (L i) := by
  classical
  rw [←(critical_boundary_double_sum p L hL).tsum_eq]
  unfold normalizedBoundaryInsertion
  apply tsum_congr
  intro ab
  by_cases hb : ab.2=0
  · have he : List.ofFn ab.2=List.replicate p 0 := by rw [hb];exact List.ofFn_const p 0
    rw [he,profile_replicate_zero P g p hp (by unfold Stable;omega) y₀ ⟨y₀_pos.le,le_rfl⟩,one_mul]
  · simp only [critical_boundary_weight,ite_eq_right hb,mul_zero]

theorem closed_parameter_boundary_real_proof (P : PsiTheory) (p : ℕ) (hp : 1≤p)
    (L₀ : ℝ) (hL₀ : 0≤L₀) :
    ∃ C : ℝ, 0<C ∧ ∃ G : ℕ, ∀ g : ℕ, G≤g → 2≤g →
      ∀ Y∈Icc (0 : ℝ) y₀, ∀ L : Fin p → ℝ, (∀ i, L i∈Icc 0 L₀) →
        |normalizedBoundaryInsertion P g p L Y / (∏ i, boundaryFactor Y (L i))-1| ≤
          C/(g : ℝ) := by
  obtain ⟨C,hC,hbound⟩ := stringBoundaryAmplitude_uniform_real_axis P p hp L₀ hL₀
  refine ⟨C,hC,0,?_⟩
  intro g _ hg Y hY L hL
  by_cases he : Y=y₀
  · subst Y
    rw [critical_normalized_insertion P g p hg hp L (fun i => (hL i).1)]
    have hp' : (∏ i,boundaryFactor y₀ (L i))≠0 := Finset.prod_ne_zero_iff.mpr
      (fun i _ => (boundaryFactor_pos y₀ (L i)).ne')
    simp only [div_self hp',sub_self,abs_zero]
    exact div_nonneg hC.le (Nat.cast_nonneg _)
  · have hi : Y∈Ico (0:ℝ) y₀ := ⟨hY.1,lt_of_le_of_ne hY.2 he⟩
    rw [insertion_double_sum P g p hg hp L Y hi]
    simpa only [div_mul_eq_div_div,lengthTime] using hbound g (by omega) Y hi L hL

end WP.V5.CoefficientsVolume
