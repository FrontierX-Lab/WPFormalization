import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A compactly observed resolvent converges from transported graph tests.
Each actual surface may retain its own Hilbert space, so the pinched end
does not require a global identification of the underlying surfaces. -/

noncomputable section
set_option autoImplicit false

open Filter Metric
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

variable {P E C : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : P → Type*} [∀ p, NormedAddCommGroup (H p)] [∀ p, NormedSpace ℂ (H p)]

/-- Transporting each compact test and its shifted graph companion suffices
to compare the actual resolvents on a fixed compact observation. The norm
of the transported residual is calculated on each literal surface. -/
theorem localized_resolvent_tendsto_of_transported_core (l : Filter P) (p₀ : P)
    (R : ∀ p, H p →L[ℂ] H p) (Q : ∀ p, H p →L[ℂ] E) (y : ∀ p, H p)
    (u f : ∀ p, C → H p) (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hQ₀ : ‖Q p₀‖ ≤ B) (hR₀ : ‖R p₀‖ ≤ M)
    (hBound : ∀ᶠ p in l, ‖Q p‖ ≤ B ∧ ‖R p‖ ≤ M)
    (hApprox : ∀ δ > (0 : ℝ), ∃ c, ‖y p₀ - f p₀ c‖ < δ)
    (hResidual : ∀ c, Tendsto (fun p => ‖y p - f p c‖) l (𝓝 ‖y p₀ - f p₀ c‖))
    (hObserved : ∀ c, Tendsto (fun p => Q p (u p c)) l (𝓝 (Q p₀ (u p₀ c))))
    (hInv₀ : ∀ c, R p₀ (f p₀ c) = u p₀ c)
    (hInv : ∀ c, ∀ᶠ p in l, R p (f p c) = u p c) :
    Tendsto (fun p => Q p (R p (y p))) l (𝓝 (Q p₀ (R p₀ (y p₀)))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K := 3 * (B * M) + 1
  let δ := ε / K
  have hK : 0 < K := by dsimp only [K]; positivity
  have hδ : 0 < δ := div_pos hε hK
  obtain ⟨c,hc⟩ := hApprox δ hδ
  have hNear := Metric.tendsto_nhds.mp (hResidual c) δ hδ
  have hSeen := Metric.tendsto_nhds.mp (hObserved c) δ hδ
  filter_upwards [hBound,hInv c,hNear,hSeen] with p hp hInvP hNearP hSeenP
  have hResP : ‖y p - f p c‖ ≤ 2 * δ := by
    have h : |‖y p - f p c‖ - ‖y p₀ - f p₀ c‖| < δ := by
      simpa only [dist_eq_norm,Real.norm_eq_abs] using hNearP
    linarith only [lt_of_le_of_lt (le_abs_self _) h,hc]
  have hObs : ‖Q p (u p c) - Q p₀ (u p₀ c)‖ < δ := by
    simpa only [dist_eq_norm] using hSeenP
  have hNorm (q : P) (hq : ‖Q q‖ ≤ B) (hr : ‖R q‖ ≤ M) (x : H q) :
      ‖Q q (R q x)‖ ≤ (B * M) * ‖x‖ := by
    calc
      _ ≤ B * ‖R q x‖ := ((Q q).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
      _ ≤ B * (M * ‖x‖) := mul_le_mul_of_nonneg_left
        (((R q).le_opNorm _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))) hB
      _ = _ := (mul_assoc _ _ _).symm
  have hDecomp : Q p (R p (y p)) - Q p₀ (R p₀ (y p₀)) =
      Q p (R p (y p - f p c)) - Q p₀ (R p₀ (y p₀ - f p₀ c)) +
        (Q p (u p c) - Q p₀ (u p₀ c)) := by
    rw [map_sub,map_sub,map_sub,map_sub,hInvP,hInv₀]
    abel
  have hScale : K * δ = ε := by
    dsimp only [δ]
    field_simp [hK.ne']
  rw [dist_eq_norm,hDecomp]
  calc
    _ ≤ (‖Q p (R p (y p - f p c))‖ + ‖Q p₀ (R p₀ (y p₀ - f p₀ c))‖) +
        ‖Q p (u p c) - Q p₀ (u p₀ c)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ < ((B * M) * (2 * δ) + (B * M) * δ) + δ := by
      apply add_lt_add_of_le_of_lt _ hObs
      exact add_le_add ((hNorm p hp.1 hp.2 _).trans
        (mul_le_mul_of_nonneg_left hResP (mul_nonneg hB hM)))
        ((hNorm p₀ hQ₀ hR₀ _).trans (mul_le_mul_of_nonneg_left hc.le (mul_nonneg hB hM)))
    _ = ε := by rw [← hScale]; dsimp only [K]; ring

end WP.V5.Spectral.SchulzeExact
