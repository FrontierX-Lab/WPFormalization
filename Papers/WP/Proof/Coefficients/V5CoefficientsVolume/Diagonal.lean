import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.GeometricGenerating
import Papers.WP.Proof.Volumes.DiagonalChainProof

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume
open Set Filter WP.External WP.Task2.CoefficientsWindows
open scoped Topology

lemma geometric_normalized_eq (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (hs : Stable g n) :
    geometricNormalizedVolume P G g n=normalizedVolume P g n := by
  unfold geometricNormalizedVolume normalizedVolume
  rw [Geometry.cuspVolume_eq_volumeModel P G g n hs]

theorem geometric_full_diagonal_chain_proof (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) :
    (∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ g n : ℕ, Stable g n → N≤2*g+n →
      |Real.log (geometricNormalizedVolume P G g n)-((2*(g : ℝ)+n)/2)*
        chainProfile ((n : ℝ)/(2*g+n))| ≤ ε*(2*g+n)) ∧
    (∀ ε : ℝ, 0<ε → ∃ G₀ : ℕ, ∀ N : ℕ, G₀≤N → 2≤N →
      ∀ j : ℕ, j≤N →
        |Real.log (cuspVolume G (N-j) (2*j)/cuspVolume G N 0)/(N : ℝ)-
          chainProfile ((j : ℝ)/N)| ≤ ε) := by
  obtain ⟨hfull,hchain⟩ := diagonal_chain_proof P
  constructor
  · intro ε hε
    obtain ⟨N,hN⟩ := hfull ε hε
    refine ⟨N,?_⟩
    intro g n hs hNgn
    rw [geometric_normalized_eq P G g n hs]
    exact hN g n hs hNgn
  · intro ε hε
    obtain ⟨G₀,hG₀⟩ := hchain ε hε
    refine ⟨G₀,?_⟩
    intro N hN hN2 j hj
    have hs : Stable (N-j) (2*j) := by unfold Stable;omega
    have hs0 : Stable N 0 := by unfold Stable;omega
    rw [Geometry.cuspVolume_eq_volumeModel P G (N-j) (2*j) hs,
      Geometry.cuspVolume_eq_volumeModel P G N 0 hs0]
    exact hG₀ N hN hN2 j hj

theorem geometric_large_genus_diagonal_proof (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) :
    ∀ ε : ℝ, 0<ε → ∃ g₀ : ℕ, 2≤g₀ ∧ ∀ g : ℕ, g₀≤g → ∀ n : ℕ,
      |Real.log (geometricNormalizedVolume P G g n)-((2*(g : ℝ)+n)/2)*
        chainProfile ((n : ℝ)/(2*g+n))|≤ε*(2*g+n) := by
  obtain ⟨C,hC,G₀,hV⟩ := volume_ratios P
  have hcusp : ∃ C : ℝ,0<C ∧ ∃ G : ℕ,∀ g≥G,∀ n : ℕ,
      |(volumeModel P g (n+1)/(2*g*volumeModel P g n))/profileC ((n:ℝ)/g)-1|≤C/g :=
    ⟨C,hC,G₀,fun g hg n => ((hV g hg).1 n).2⟩
  intro ε hε
  obtain ⟨g₀,hg₀⟩ := diagonal_large_genus_of_cusp_ratios P hcusp ε hε
  refine ⟨max g₀ 2,le_max_right _ _,?_⟩
  intro g hg n
  have hs : Stable g n := by unfold Stable;have := (le_max_right g₀ 2).trans hg;omega
  rw [geometric_normalized_eq P G g n hs]
  exact hg₀ g ((le_max_left _ _).trans hg) n

end WP.V5.CoefficientsVolume
