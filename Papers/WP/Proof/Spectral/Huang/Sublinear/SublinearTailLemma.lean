import Papers.WP.Proof.Spectral.Huang.Sublinear.ActualCarrierTails
import Papers.WP.Proof.Spectral.Huang.Raw.SublinearSeparatingTail

/-! Lemma S.1 with common constants for (S.1), its boundary version,
and the ordered separating estimate (S.2). -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral

open WP WP.External
open WP.V5.RootFunctional
open RawFollowup SublinearSeparating
open scoped BigOperators

universe u v

private theorem tail_grade_mono {C D t : ℕ} (hCD : C ≤ D) (hD : 1 ≤ D) (ht : 1 ≤ t) :
    ((C * t : ℕ) : ℝ) ^ (C * t) ≤ ((D * t : ℕ) : ℝ) ^ (D * t) := by
  have hmul := Nat.mul_le_mul_right t hCD
  have hbase : (1 : ℝ) ≤ ((D * t : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hD ht
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmul) _).trans
    (pow_le_pow_right₀ hbase hmul)

/-- Original Lemma S.1 estimates with the same absolute constants throughout. -/
theorem sublinear_carrier_and_ordered_separating_tails :
    ∃ C n₀ : ℕ, 4 ≤ C ∧ 2 ≤ n₀ ∧
      (∀ (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (g n h a k R : ℕ),
        let m := carrierComplexity h a k
        let t := R + 1 + m
        let bound := (((C * t : ℕ) : ℝ) ^ (C * t)) *
          (((n : ℝ) + 1) ^ (R + 2) / (g : ℝ) ^ (R + 1))
        1 ≤ m → n₀ ≤ n → C * (n + t ^ 2) ≤ g →
        complementaryVolumeTail G g n h a k R ≤ bound ∧
          ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
            complementaryBoundaryTail G g n h a k R x ≤
              ((1 + ∑ i, x i) ^ k * Real.exp (∑ i, x i)) * bound) ∧
      (∀ (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (g n r : ℕ),
        1 ≤ r → n₀ ≤ n → C * (n + r ^ 2) ≤ g → ∀ L : ℝ, 0 ≤ L →
        orderedSeparatingTail G g n r L ≤
          (((C * r : ℕ) : ℝ) ^ (C * r)) *
            ((n + 1 : ℝ) ^ (r + 1) / (g : ℝ) ^ r) * Real.exp L) := by
  obtain ⟨C, N, hC, hN, hCarrier⟩ := sublinear_complementary_carrier_tail
  obtain ⟨M, D, _, _, hSeparating⟩ := sublinear_ordered_separating_tail_bound
  let K := max C D
  have hCK : C ≤ K := le_max_left _ _
  have hDK : D ≤ K := le_max_right _ _
  have hK : 1 ≤ K := (show 1 ≤ C by omega).trans hCK
  refine ⟨K, max N M, hC.trans hCK, hN.trans (le_max_left _ _), ?_, ?_⟩
  · intro P G g n h a k R
    dsimp only
    intro hm hn hg
    let t := R + 1 + carrierComplexity h a k
    have hGen : C * (n + t ^ 2) ≤ g :=
      (Nat.mul_le_mul_right (n + t ^ 2) hCK).trans hg
    obtain ⟨hCusp, hBoundary⟩ := hCarrier P G g n h a k R hm ((le_max_left _ _).trans hn) hGen
    have ht : 1 ≤ t := by dsimp [t]; omega
    have hb := mul_le_mul_of_nonneg_right (tail_grade_mono hCK hK ht)
      (show 0 ≤ (((n : ℝ) + 1) ^ (R + 2) / (g : ℝ) ^ (R + 1)) by positivity)
    refine ⟨hCusp.trans hb, ?_⟩
    intro x hx
    have hsum : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
    exact (hBoundary x hx).trans (mul_le_mul_of_nonneg_left hb (by positivity))
  · intro P G g n r hr hn hg L hL
    have hGen : (D : ℝ) * ((n + r ^ 2 : ℕ) : ℝ) ≤ g := by
      exact_mod_cast ((Nat.mul_le_mul_right (n + r ^ 2) hDK).trans hg)
    exact (hSeparating P G g n r hr ((le_max_right _ _).trans hn) hGen L hL).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (tail_grade_mono hDK hK hr) (by positivity))
        (Real.exp_nonneg L))

end WP.V5.Spectral
