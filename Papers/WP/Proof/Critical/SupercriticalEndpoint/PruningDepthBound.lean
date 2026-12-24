import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDepthLaw

/-! The two expectations in the bound (Q.3) on the original WP law. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set WP.Analysis WP.RandomGeometry WP.External WP.Critical WP.V5.DenseGeometry
open scoped ENNReal

universe u v w z

namespace WP.V5.EndpointCuts

/-- The ordered ancestry count obeys the two bounds of (Q.3), uniformly in
the number of waists `s + 1` and in the admissible length cutoff. -/
theorem qAncestryAllStatistic_mean_bound
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (T : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H T) :
    ∃ A D B C : ℝ, 0 < A ∧ 0 < D ∧ 0 < B ∧ 0 < C ∧
      ∀ g n : ℕ, 3 ≤ g → D * (g : ℝ) ≤ n →
        A ≤ min (2 * (g : ℝ) - 1) ((n - 1 : ℕ) : ℝ) →
        ∀ s : ℕ, ∀ δ ∈ Icc (0 : ℝ) 1,
          let x := primitiveSaddleX g n
          let mean := (∫⁻ X, qAncestryAllStatistic T s δ X ∂wpProbability G g n)
          mean ≤ ENNReal.ofReal (3 * (n : ℝ) / x *
            (δ ^ 2 * Real.exp δ / (2 * physicalP)) ^ (s + 1) *
            (markedF P 0 2 x) ^ s * markedF P 0 1 x) ∧
          mean ≤ ENNReal.ofReal (B * (n : ℝ) * (C * δ ^ 2) ^ (s + 1)) := by
  obtain ⟨A₁, hA₁, hcoeff⟩ := qAncestryCoefficientSum_le P
  obtain ⟨A₂, D, B, C, hA₂, hD, hB, hC, hbound⟩ := qAncestryNumericalBound_le P
  refine ⟨max A₁ A₂, D, B, C, hA₁.trans_le (le_max_left _ _), hD, hB, hC, ?_⟩
  intro g n hg hd ha s δ hδ
  have hmean := qAncestryAllStatistic_mean_le T (n := n) MI hg s hδ.1
  refine ⟨hmean.trans (ENNReal.ofReal_le_ofReal ?_),
    hmean.trans (ENNReal.ofReal_le_ofReal (hbound g n (by omega) hd
      ((le_max_right _ _).trans ha) s δ hδ))⟩
  let x := primitiveSaddleX g n
  let w := (δ ^ 2 * Real.exp δ / (2 * physicalP)) ^ (s + 1)
  change w * qAncestryCoefficientSum P g n s ≤
    3 * (n : ℝ) / x * w * (markedF P 0 2 x) ^ s * markedF P 0 1 x
  have hw : 0 ≤ w := by dsimp [w, physicalP]; positivity
  calc
    _ ≤ w * (3 * (n : ℝ) / x * (markedF P 0 2 x) ^ s * markedF P 0 1 x) :=
      mul_le_mul_of_nonneg_left (hcoeff g n (by omega) ((le_max_left _ _).trans ha) s) hw
    _ = _ := by ring

end WP.V5.EndpointCuts
