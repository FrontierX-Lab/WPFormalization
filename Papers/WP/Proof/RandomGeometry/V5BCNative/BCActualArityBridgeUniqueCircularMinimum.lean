import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeIntervalMinima
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCArityBridgeCircularRotation

/-! The actual centered Wiener bridge has an almost surely unique minimum on the time circle. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set WP.Probability.Wiener
open scoped NNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev ArityPath := C(ArityTime, ℝ)
private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev W : Measure WienerPath := standardWienerPathLaw.toMeasure
private abbrev Circle := AddCircle (1 : ℝ)
private local instance positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def t₀ : ArityTime := ⟨0, le_rfl, zero_le_one⟩
private def t₁ : ArityTime := ⟨1, zero_le_one, le_rfl⟩

private abbrev Cut := {q : ℚ × ℚ × ℚ // 0 ≤ q.1 ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2 ∧ q.2.2 < 1}

private def cutLeft (q : Cut) : ArityTime :=
  ⟨q.val.1, by exact_mod_cast q.2.1, by exact_mod_cast
    (q.2.2.1.trans (q.2.2.2.1.trans q.2.2.2.2)).le⟩

private def cutMiddle (q : Cut) : ArityTime :=
  ⟨q.val.2.1, by exact_mod_cast q.2.1.trans q.2.2.1.le, by exact_mod_cast
    (q.2.2.2.1.trans q.2.2.2.2).le⟩

private def cutRight (q : Cut) : ArityTime :=
  ⟨q.val.2.2, by exact_mod_cast q.2.1.trans (q.2.2.1.trans q.2.2.2.1).le, by exact_mod_cast
    q.2.2.2.2.le⟩

private theorem gap_cover {s t : ArityTime} (hst : s < t) (ht : (t : ℝ) < 1) :
    ∃ q : Cut, s ≤ cutLeft q ∧ cutMiddle q ≤ t ∧ t ≤ cutRight q := by
  obtain ⟨b, hs, hb⟩ := exists_rat_btwn (show (s : ℝ) < (t : ℝ) from hst)
  obtain ⟨c, hbc, hc⟩ := exists_rat_btwn hb
  obtain ⟨d, hd, h1⟩ := exists_rat_btwn ht
  have hb0 : 0 ≤ b := by exact_mod_cast s.2.1.trans hs.le
  have hbc' : b < c := by exact_mod_cast hbc
  have hcd' : c < d := by exact_mod_cast hc.trans hd
  have hd1 : d < 1 := by exact_mod_cast h1
  exact ⟨⟨(b, c, d), hb0, hbc', hcd', hd1⟩, hs.le, hc.le, hd.le⟩

/-- Distinct physical times in the half-open unit interval cannot both minimize the actual
centered arity bridge. The half-open choice uses one representative of the circular endpoint. -/
theorem actualCenteredArityBridge_ae_unique_half_open_minimum :
    ∀ᵐ B ∂W, ∀ s t : ArityTime, (s : ℝ) < 1 → (t : ℝ) < 1 →
      (∀ u : ArityTime, actualMarkedBridgeCenteredWiener B s ≤
        actualMarkedBridgeCenteredWiener B u) →
      (∀ u : ArityTime, actualMarkedBridgeCenteredWiener B t ≤
        actualMarkedBridgeCenteredWiener B u) → s = t := by
  have h (q : Cut) :=
    actualArityBridge_separated_intervals_no_two_minima
      (b := cutLeft q) (c := cutMiddle q) (d := cutRight q)
      (by change (q.val.1 : ℝ) < (q.val.2.1 : ℝ); exact_mod_cast q.2.2.1)
      (by change (q.val.2.1 : ℝ) ≤ (q.val.2.2 : ℝ); exact_mod_cast q.2.2.2.1.le)
      (by change (q.val.2.2 : ℝ) < 1; exact_mod_cast q.2.2.2.2)
  have hAll := ae_all_iff.2 h
  filter_upwards [hAll] with B hB
  intro s t hs ht hS hT
  rcases lt_trichotomy s t with hst | he | hts
  · obtain ⟨q, hL, hM, hR⟩ := gap_cover hst ht
    exact False.elim (hB q s t hL hM hR hS hT)
  · exact he
  · obtain ⟨q, hL, hM, hR⟩ := gap_cover hts hs
    exact False.elim (hB q t s hL hM hR hT hS)

private theorem actualCenteredArityBridge_ae_pinned :
    ∀ᵐ B ∂W, actualMarkedBridgeCenteredWiener B t₀ = 0 ∧
      actualMarkedBridgeCenteredWiener B t₁ = 0 := by
  have hStart : ∀ᵐ B ∂W, B 0 = 0 := by
    have h := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.hasLaw_eval 0
    rw [gaussianReal_zero_var] at h
    exact h.ae_eq_of_dirac
  filter_upwards [hStart] with B hB
  constructor
  · change Real.sqrt _ * (B ((0 : ℝ).toNNReal) - 0 * B 1) = 0
    simp [hB]
  · change Real.sqrt _ * (B ((1 : ℝ).toNNReal) - 1 * B 1) = 0
    simp

private def representative (u : Circle) : ArityTime :=
  let x := AddCircle.equivIco (1 : ℝ) 0 u
  ⟨x, x.2.1, by simpa only [zero_add] using x.2.2.le⟩

private theorem representative_lt_one (u : Circle) : (representative u : ℝ) < 1 := by
  simpa only [representative, zero_add] using (AddCircle.equivIco (1 : ℝ) 0 u).2.2

private theorem representative_circle (u : Circle) : ((representative u : ℝ) : Circle) = u :=
  AddCircle.coe_equivIco

private theorem periodic_eq_of_pinned (x : ArityPath) (h0 : x t₀ = 0) (h1 : x t₁ = 0)
    (t : ArityTime) : actualArityBridgePeriodic x (t : ℝ) = x t := by
  rw [actualArityBridgePeriodic_apply]
  change x t - ((1 - (t : ℝ)) * x t₀ + (t : ℝ) * x t₁) = x t
  simp [h0, h1]

/-- The actual centered Wiener candidate has a unique minimum as a continuous circular path. -/
theorem actualCenteredArityBridge_ae_unique_circular_minimum :
    ∀ᵐ B ∂W, ∃! u : Circle, ∀ v : Circle,
      actualArityBridgePeriodic (actualMarkedBridgeCenteredWiener B) u ≤
        actualArityBridgePeriodic (actualMarkedBridgeCenteredWiener B) v := by
  filter_upwards [actualCenteredArityBridge_ae_unique_half_open_minimum,
    actualCenteredArityBridge_ae_pinned] with B hU hEnds
  let X := actualMarkedBridgeCenteredWiener B
  let Y := actualArityBridgePeriodic X
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set Circle).Nonempty) Y.continuous.continuousOn
  have hRead (v : Circle) : Y v = X (representative v) :=
    (congrArg Y (representative_circle v).symm).trans (periodic_eq_of_pinned X hEnds.1 hEnds.2 _)
  have hMin (v : Circle) (hv : ∀ w : Circle, Y v ≤ Y w) :
      ∀ t : ArityTime, X (representative v) ≤ X t := by
    intro t
    rw [← hRead v, ← periodic_eq_of_pinned X hEnds.1 hEnds.2 t]
    exact hv _
  refine ⟨u, fun v => hu (mem_univ v), ?_⟩
  intro v hv
  have hEq := hU (representative v) (representative u)
    (representative_lt_one v) (representative_lt_one u)
    (hMin v hv) (hMin u (fun w => hu (mem_univ w)))
  rw [← representative_circle v, ← representative_circle u, hEq]

end WP.V5.Brownian.BC.OrdinaryOffspring
