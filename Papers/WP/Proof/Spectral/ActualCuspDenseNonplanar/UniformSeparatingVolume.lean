import Papers.WP.Proof.Spectral.ActualCuspDenseNonplanar.FixedSeparatingVolume

/-! A finite fixed-genus patch upgrades the existing all-n large-genus
separating-sum bound. The cusp threshold and constant precede EVERY g>=2. -/
noncomputable section
set_option autoImplicit false
universe u v
open scoped BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
open WP WP.External WP.RandomGeometry

theorem all_positive_genus_separating_volume_bound (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, N ≤ n →
      primitiveSeparatingVolumeSum P g n ≤ C := by
  classical
  obtain ⟨K, hK, B, hb⟩ := primitive_separating_volume_sum_uniform P
  have hsmall : ∀ i : Fin B, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      primitiveSeparatingVolumeSum P (max 2 i.val) n ≤ C :=
    fun i => fixed_genus_separating_volume_bound P G (max 2 i.val) (le_max_left _ _)
  choose Cs hCs Ns hNs hbound using hsmall
  let C := K + ∑ i : Fin B, Cs i
  let N := 1 + ∑ i : Fin B, Ns i
  have hsum : 0 ≤ ∑ i : Fin B, Cs i := Finset.sum_nonneg (fun i _ => (hCs i).le)
  refine ⟨C, by dsimp [C]; linarith, N, by dsimp [N]; omega, ?_⟩
  intro g hg n hn
  by_cases hgb : B ≤ g
  · have hgR : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
    exact (hb g hgb n).trans ((div_le_self hK.le hgR).trans (by dsimp [C]; linarith))
  · let i : Fin B := ⟨g, by omega⟩
    have hiN : Ns i ≤ ∑ i : Fin B, Ns i := Finset.single_le_sum
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hiC : Cs i ≤ ∑ i : Fin B, Cs i := Finset.single_le_sum
      (fun j _ => (hCs j).le) (Finset.mem_univ i)
    have h := hbound i n (by dsimp [N] at hn; omega)
    have hmax : max 2 i.val = g := max_eq_right hg
    rw [hmax] at h
    exact h.trans (by dsimp [C]; linarith)

end WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
