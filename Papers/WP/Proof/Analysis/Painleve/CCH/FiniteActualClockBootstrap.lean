import Papers.WP.Proof.Analysis.Painleve.CCH.ActualMiddleAngularReadiness

/-! Finite actual-return bootstrap: the neighborhood bound is proved by prefix induction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveClockBootstrap
open Complex Set Filter Metric MeasureTheory
open PainleveAngularReturn PainleveMiddleClockPhase PainleveRealClockPhase PainleveGlobalSlowFlow
open PainleveClockDomain PainleveGlobalPeriods PainleveBulkAdiabatic PainleveCompactReturn
open PainlevePositivePrefix PainleveNativeElliptic PainleveNativeActual
open scoped _root_.Topology

def clockShadowBound (T D E ρ : ℝ) : ℝ := E * T * Real.exp (D * T) / ρ

lemma euler_comparison_recurrence {ρ D A B : ℝ} (hρ : 0 < ρ) (_hD : 0 ≤ D)
    {U V U' V' FU FV : PrefixState}
    (hA : ‖U' - U - (1 / ρ : ℝ) • FU‖ ≤ A / ρ ^ 2)
    (hB : ‖V' - V - (1 / ρ : ℝ) • FV‖ ≤ B / ρ ^ 2)
    (hLip : ‖FU - FV‖ ≤ D * ‖U - V‖) :
    ‖U' - V'‖ ≤ (1 + D / ρ) * ‖U - V‖ + (A + B) / ρ ^ 2 := by
  let P := U' - U - (1 / ρ : ℝ) • FU
  let Q := V' - V - (1 / ρ : ℝ) • FV
  have he : U' - V' = P + (U - V) + (1 / ρ : ℝ) • (FU - FV) - Q := by
    dsimp [P, Q]
    rw [smul_sub]
    abel
  have hF : ‖(1 / ρ : ℝ) • (FU - FV)‖ ≤ D / ρ * ‖U - V‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / ρ)]
    calc
      _ ≤ (1 / ρ) * (D * ‖U - V‖) := by gcongr
      _ = _ := by ring
  rw [he]
  calc
    _ ≤ ‖P + (U - V) + (1 / ρ : ℝ) • (FU - FV)‖ + ‖Q‖ := norm_sub_le _ _
    _ ≤ (‖P + (U - V)‖ + ‖(1 / ρ : ℝ) • (FU - FV)‖) + ‖Q‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ ((‖P‖ + ‖U - V‖) + ‖(1 / ρ : ℝ) • (FU - FV)‖) + ‖Q‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ ((A / ρ ^ 2 + ‖U - V‖) + D / ρ * ‖U - V‖) + B / ρ ^ 2 := by gcongr
    _ = _ := by ring

/-- Local genuine step supply proves every certified actual iterate and its tube. -/
theorem finite_actual_clock_bootstrap {T ρ r D A B C : ℝ} (hT : 0 ≤ T) (hρ : 0 < ρ)
    (_hr : 0 < r) (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (next : ℂ → ℂ) (x : ℂ) (W : ℕ → PrefixState)
    (hOrd : OrdinaryUpperEntrance x) (hInitial : compactScaledState ρ x = W 0)
    (m : ℕ) (hm : (m : ℝ) ≤ T * ρ)
    (hSmall : clockShadowBound T D (A + B) ρ ≤ r)
    (hReady : ∀ k < m, ∀ u : ℂ, OrdinaryUpperEntrance u →
      ‖compactScaledState ρ u - W k‖ ≤ r → ActualCompactStep C u (next u))
    (hEuler : ∀ k < m, ∀ u : ℂ, OrdinaryUpperEntrance u →
      ‖compactScaledState ρ u - W k‖ ≤ r → ActualCompactStep C u (next u) →
      ‖compactScaledState ρ (next u) - compactScaledState ρ u -
        (1 / ρ : ℝ) • slowField (compactScaledState ρ u)‖ ≤ A / ρ ^ 2)
    (hModel : ∀ k < m, ‖W (k + 1) - W k - (1 / ρ : ℝ) • slowField (W k)‖ ≤ B / ρ ^ 2)
    (hLip : ∀ k < m, ∀ u : ℂ, ‖compactScaledState ρ u - W k‖ ≤ r →
      ‖slowField (compactScaledState ρ u) - slowField (W k)‖ ≤
        D * ‖compactScaledState ρ u - W k‖) :
    (∀ k ≤ m, OrdinaryUpperEntrance (compactOrbit next x k) ∧
      ‖compactScaledState ρ (compactOrbit next x k) - W k‖ ≤ clockShadowBound T D (A + B) ρ) ∧
    (∀ k < m, ActualCompactStep C (compactOrbit next x k) (compactOrbit next x (k + 1))) := by
  let e := fun k => ‖compactScaledState ρ (compactOrbit next x k) - W k‖
  have he₀ : e 0 = 0 := by simp only [e, compactOrbit_zero, hInitial, sub_self, norm_zero]
  have hBound : ∀ k ≤ m, ∀ j ≤ k,
      OrdinaryUpperEntrance (compactOrbit next x j) ∧ e j ≤ clockShadowBound T D (A + B) ρ := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      have he : j = 0 := by omega
      rw [he, he₀]
      refine ⟨by simpa only [compactOrbit_zero] using hOrd, ?_⟩
      unfold clockShadowBound
      positivity
    | succ k ih =>
      intro hkm j hj
      have hk : k ≤ m := by omega
      have hkm' : k < m := by omega
      have hPrefix := ih hk
      have hNear : e k ≤ r := (hPrefix k le_rfl).2.trans hSmall
      have hStep := hReady k hkm' _ (hPrefix k le_rfl).1 hNear
      have hRec : ∀ l < k + 1, e (l + 1) ≤ (1 + D / ρ) * e l + (A + B) / ρ ^ 2 := by
        intro l hl
        have hlk : l ≤ k := by omega
        have hlm : l < m := by omega
        have hO := (hPrefix l hlk).1
        have hN : e l ≤ r := (hPrefix l hlk).2.trans hSmall
        have hS := hReady l hlm _ hO hN
        have hE := hEuler l hlm _ hO hN hS
        have hF := euler_comparison_recurrence hρ hD hE (hModel l hlm) (hLip l hlm _ hN)
        simpa only [e, compactOrbit_succ] using hF
      have hErr := finite_euler_recurrence hT hD (add_nonneg hA hB) hρ e
        (fun _ => norm_nonneg _) he₀ (k + 1)
        ((Nat.cast_le.mpr hkm).trans hm) hRec (k + 1) le_rfl
      by_cases hjk : j ≤ k
      · exact hPrefix j hjk
      · have he : j = k + 1 := by omega
        rw [he]
        refine ⟨?_, hErr⟩
        simpa only [compactOrbit_succ] using hStep.ordinary
  refine ⟨fun k hk => hBound k hk k le_rfl, ?_⟩
  intro k hk
  have hp := hBound k hk.le k le_rfl
  have hs := hReady k hk _ hp.1 (hp.2.trans hSmall)
  simpa only [compactOrbit_succ] using hs

end WP.Analysis.PainleveClockBootstrap
