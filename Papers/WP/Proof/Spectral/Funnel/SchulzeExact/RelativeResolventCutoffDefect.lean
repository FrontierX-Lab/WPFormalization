import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LocalizedResolventDifference
import Mathlib.Tactic.Abel

/-! Exact resolvent cancellation for the compact piece and the actual
elementary ends, expressed with a bounded graph defect. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.SchulzeExact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- A localized parametrix that solves the genuine closed equation up to
its compact transition defect differs from the original inverse by the
inverse applied to that defect. -/
theorem partial_resolvent_sub_cutoff_parametrix (A : H →ₗ.[ℂ] H) (z : ℂ)
    (R M Q : H →L[ℂ] H)
    (hInv : ∀ u : A.domain, R (A u - z • (u : H)) = (u : H))
    (hM : ∀ f, ∃ hu : M f ∈ A.domain, A ⟨M f, hu⟩ - z • M f = f + Q f) :
    R - M = -(R.comp Q) := by
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨hu, hEq⟩ := hM f
  have h := hInv ⟨M f, hu⟩
  change R (A ⟨M f, hu⟩ - z • M f) = M f at h
  rw [hEq, map_add] at h
  change R f - M f = -(R (Q f))
  rw [← h]
  abel

/-- The difference of original resolvents with the end model differences
removed splits into a compact interior contribution and two transition
defect terms. The defects appear with a resolvent difference on one
factor in each term. -/
theorem partial_relative_resolvent_cutoff_decomposition (A : H →ₗ.[ℂ] H) (z w : ℂ)
    (R S M N I J Q P : H →L[ℂ] H)
    (hR : ∀ u : A.domain, R (A u - z • (u : H)) = (u : H))
    (hS : ∀ u : A.domain, S (A u - w • (u : H)) = (u : H))
    (hM : ∀ f, ∃ hu : M f ∈ A.domain, A ⟨M f, hu⟩ - z • M f = f + Q f)
    (hN : ∀ f, ∃ hu : N f ∈ A.domain, A ⟨N f, hu⟩ - w • N f = f + P f) :
    (R - S) - ((M - I) - (N - J)) =
      (I - J) - (R - S).comp P - R.comp (Q - P) := by
  have hz := partial_resolvent_sub_cutoff_parametrix A z R M Q hR hM
  have hw := partial_resolvent_sub_cutoff_parametrix A w S N P hS hN
  apply ContinuousLinearMap.ext
  intro f
  have hz' := congrArg (fun T : H →L[ℂ] H => T f) hz
  have hw' := congrArg (fun T : H →L[ℂ] H => T f) hw
  change R f - M f = -(R (Q f)) at hz'
  change S f - N f = -(S (P f)) at hw'
  change (R f - S f) - ((M f - I f) - (N f - J f)) =
      (I f - J f) - (R (P f) - S (P f)) - R (Q f - P f)
  have hzM : M f = R f + R (Q f) := by
    calc
      M f = R f - (R f - M f) := by abel
      _ = _ := by rw [hz', sub_neg_eq_add]
  have hwN : N f = S f + S (P f) := by
    calc
      N f = S f - (S f - N f) := by abel
      _ = _ := by rw [hw', sub_neg_eq_add]
  rw [map_sub, hzM, hwN]
  abel

end WP.V5.Spectral.SchulzeExact
