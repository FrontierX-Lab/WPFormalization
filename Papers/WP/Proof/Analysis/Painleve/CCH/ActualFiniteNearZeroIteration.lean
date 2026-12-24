import Papers.WP.Proof.Analysis.Painleve.CCH.NearZeroReturnIncrementCone

/-! Guarded actual returns, with a proved finite first-height stop and ordinary continuation. -/
noncomputable section
namespace WP.Analysis.PainleveFiniteBulk
open Complex Set Filter Metric MeasureTheory
open PainleveNearZeroReturn PainleveCompactReturn PainlevePositivePrefix PainlevePositiveSuffix
open PainleveCriticalSegment PainleveNativeElliptic PainleveNote9FullDomain
open PainleveBorel PainleveNativeEnergy PainleveNativeActual PainleveOriginalContour
open scoped Topology

def guardedBulkStep (ζ : ℝ) (x : ℂ) : ℂ :=
  if (actualNativeEnergy .upper x).im < ζ then bulkStep x else x

def bulkOrbit (ζ : ℝ) (x : ℂ) (k : ℕ) : ℂ := (guardedBulkStep ζ)^[k] x

def bulkOrbitEnergy (ζ : ℝ) (x : ℂ) (k : ℕ) : ℂ :=
  actualNativeEnergy .upper (bulkOrbit ζ x k)

lemma bulkOrbit_zero (ζ : ℝ) (x : ℂ) : bulkOrbit ζ x 0 = x := rfl

lemma bulkOrbit_succ (ζ : ℝ) (x : ℂ) (k : ℕ) :
    bulkOrbit ζ x (k + 1) = guardedBulkStep ζ (bulkOrbit ζ x k) :=
  Function.iterate_succ_apply' _ _ _

lemma bulkOrbit_step {ζ : ℝ} {x : ℂ} {k : ℕ}
    (hLow : (bulkOrbitEnergy ζ x k).im < ζ) (hx : BulkAdmissible (bulkOrbit ζ x k)) :
    ActualBulkStep (bulkOrbit ζ x k) (bulkOrbit ζ x (k + 1)) := by
  simp only [bulkOrbitEnergy] at hLow
  rw [bulkOrbit_succ, guardedBulkStep, ite_eq_left hLow]
  exact bulkStep_spec hx

lemma bulkOrbit_stop {ζ : ℝ} {x : ℂ} {k : ℕ} (hHigh : ζ ≤ (bulkOrbitEnergy ζ x k).im) :
    bulkOrbit ζ x (k + 1) = bulkOrbit ζ x k := by
  simp only [bulkOrbitEnergy] at hHigh
  rw [bulkOrbit_succ, guardedBulkStep, ite_eq_right (not_lt.mpr hHigh)]

lemma actual_step_preserves_energy_cone {x y : ℂ} (h : ActualBulkStep x y)
    (hx : |(actualNativeEnergy .upper x).re| ≤ (actualNativeEnergy .upper x).im) :
    |(actualNativeEnergy .upper y).re| ≤ (actualNativeEnergy .upper y).im := by
  have hdelta : 0 ≤ (actualNativeEnergy .upper y - actualNativeEnergy .upper x).im :=
    (by positivity : 0 ≤ 2 / ‖x‖).trans h.energy_lower
  have he : (actualNativeEnergy .upper y).re = (actualNativeEnergy .upper x).re +
      (actualNativeEnergy .upper y - actualNativeEnergy .upper x).re := by simp
  rw [he]
  have hh := (abs_add_le _ _).trans (add_le_add hx h.energy_cone)
  simp only [Complex.sub_im] at hdelta hh
  linarith

lemma actual_step_scaled_increase {x y : ℂ} {ρ : ℝ} (h : ActualBulkStep x y) (hρ : 0 < ρ)
    (hlo : ρ / 2 ≤ ‖x‖) (hup : ‖x‖ ≤ 2 * ρ) :
    1 / ρ ≤ (actualNativeEnergy .upper y - actualNativeEnergy .upper x).im ∧
      (actualNativeEnergy .upper y - actualNativeEnergy .upper x).im ≤ 40 / ρ := by
  have hx : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hlo
  refine ⟨?_, ?_⟩
  · exact ((div_le_div_iff₀ hρ hx).mpr (by linarith)).trans h.energy_lower
  · exact h.energy_upper.trans ((div_le_div_iff₀ hx hρ).mpr (by linarith))

lemma actual_step_logarithmic_time {x y : ℂ} {ρ : ℝ} {k : ℕ}
    (h : ActualBulkStep x y) (hρ : 0 < ρ)
    (henergy : ((k : ℝ) + 1) / ρ ≤ (actualNativeEnergy .upper x).im) :
    ‖y - x‖ ≤ 51200 * (1 + Real.log (ρ / ((k : ℝ) + 1))) := by
  have he : 0 < ((k : ℝ) + 1) / ρ := by positivity
  have hn : ((k : ℝ) + 1) / ρ ≤ ‖actualNativeEnergy .upper x‖ :=
    henergy.trans (Complex.im_le_norm _)
  have hnp : 0 < ‖actualNativeEnergy .upper x‖ := he.trans_le hn
  have hi : 1 / ‖actualNativeEnergy .upper x‖ ≤ ρ / ((k : ℝ) + 1) := by
    exact (one_div_le_one_div_of_le he hn).trans_eq (by field_simp)
  have hlog := Real.log_le_log (one_div_pos.mpr hnp) hi
  exact h.time_bound.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) hlog) (show (0 : ℝ) ≤ 51200 by norm_num))

lemma finite_orbit_phase_budget {ζ ρ : ℝ} (hζ : 0 < ζ) (hρ : 0 < ρ)
    (hbudget : 51200 * (2 * ζ + 4 * Real.sqrt (2 * ζ)) ≤ 1 / 100000)
    (X : ℕ → ℂ) (m : ℕ) (hm : (m : ℝ) ≤ 2 * ζ * ρ)
    (hstep : ∀ k < m, ‖X (k + 1) - X k‖ ≤
      51200 * (1 + Real.log (ρ / ((k : ℝ) + 1)))) : ‖X m - X 0‖ ≤ ρ / 100000 := by
  apply (cumulative_step_norm X m).trans
  calc
    _ ≤ ∑ k ∈ Finset.range m, 51200 * (1 + Real.log (ρ / ((k : ℝ) + 1))) := by
      apply Finset.sum_le_sum
      intro k hk
      exact hstep k (Finset.mem_range.mp hk)
    _ = 51200 * (∑ k ∈ Finset.range m, (1 + Real.log (ρ / ((k : ℝ) + 1)))) := by
      rw [Finset.mul_sum]
    _ ≤ 51200 * ((2 * ζ + 4 * Real.sqrt (2 * ζ)) * ρ) :=
      mul_le_mul_of_nonneg_left (finite_log_return_scaled_budget hρ hζ.le m hm) (by norm_num)
    _ = (51200 * (2 * ζ + 4 * Real.sqrt (2 * ζ))) * ρ := by ring
    _ ≤ (1 / 100000 : ℝ) * ρ := mul_le_mul_of_nonneg_right hbudget hρ.le
    _ = _ := by ring

set_option maxHeartbeats 800000 in
-- Normal admissibility is reconstructed from the proved numerical bounds and ordinary jet.
lemma bulk_admissible_from_bounds {ζ ρ : ℝ} {z : ℂ} (hζ : 0 < ζ)
    (hζRadius : 8 * ζ ≤ bulkRadius) (hρ : 2 ≤ ρ) (hT : 2 * bulkThreshold ≤ ρ)
    (hρζ : 80 / ζ ≤ ρ)
    (hgeom : z.im < 0 ∧ |z.re| ≤ (1 / 1000 : ℝ) * (-z.im) ∧
      ρ / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * ρ)
    (hcone : |(actualNativeEnergy .upper z).re| ≤ (actualNativeEnergy .upper z).im)
    (hLow : 3 / ρ ≤ (actualNativeEnergy .upper z).im)
    (hUp : (actualNativeEnergy .upper z).im ≤ ζ + 40 / ρ)
    (ha : AnalyticAt ℂ (actualNativeSolution .upper) z)
    (hh : actualNativeSolution .upper z = -4)
    (hv : deriv (actualNativeSolution .upper) z =
      positivePieceRoot 0 (actualNativeEnergy .upper z) 0) : BulkAdmissible z := by
  have hρp : 0 < ρ := by linarith
  have hsIm : 0 < (actualNativeEnergy .upper z).im := lt_of_lt_of_le (by positivity) hLow
  have hsNorm : 0 < ‖actualNativeEnergy .upper z‖ :=
    hsIm.trans_le (Complex.im_le_norm _)
  have hratio : 80 / ρ ≤ ζ := by
    apply (div_le_iff₀ hρp).mpr
    nlinarith [(div_le_iff₀ hζ).mp hρζ]
  have hsn := complex_cone_norm hcone
  have hSmall : ‖actualNativeEnergy .upper z‖ ≤ bulkRadius := by
    calc
      _ ≤ 2 * (actualNativeEnergy .upper z).im := hsn
      _ ≤ 2 * (ζ + 40 / ρ) := by linarith
      _ = 2 * ζ + 80 / ρ := by ring
      _ ≤ bulkRadius := by linarith
  have hproduct : 1 < ‖z‖ * ‖actualNativeEnergy .upper z‖ := by
    have hl := hLow.trans (Complex.im_le_norm _)
    have hp := mul_le_mul hgeom.2.2.1 hl (by positivity) (norm_nonneg z)
    have he : (ρ / 2) * (3 / ρ) = (3 / 2 : ℝ) := by field_simp
    rw [he] at hp
    linarith
  refine ⟨⟨hsNorm, hSmall, hcone, by linarith [hgeom.2.2.1], hgeom.1, hgeom.2.1, hproduct⟩,
    by linarith [hgeom.2.2.1], ha, hh, hv⟩


set_option maxHeartbeats 2000000 in
-- The induction proves normal admissibility before every guarded step; fallback is never borrowed.
theorem actual_bulk_prefix_bounds {ζ : ℝ} {x₀ : ℂ}
    (hζ : 0 < ζ) (hζRadius : 8 * ζ ≤ bulkRadius) (hζsmall : ζ ≤ 1 / 16)
    (hbudget : 51200 * (2 * ζ + 4 * Real.sqrt (2 * ζ)) ≤ 1 / 100000)
    (hρ : 2 ≤ ‖x₀‖) (hT : 2 * bulkThreshold ≤ ‖x₀‖) (hρζ : 80 / ζ ≤ ‖x₀‖)
    (hIm : x₀.im < 0) (hphase : |x₀.re| ≤ (1 / 4000 : ℝ) * (-x₀.im))
    (hcone : |(actualNativeEnergy .upper x₀).re| ≤ (actualNativeEnergy .upper x₀).im)
    (hSmall : ‖actualNativeEnergy .upper x₀‖ ≤ ζ / 4)
    (hLower : 3 ≤ ‖x₀‖ * (actualNativeEnergy .upper x₀).im)
    (ha : AnalyticAt ℂ (actualNativeSolution .upper) x₀)
    (hh : actualNativeSolution .upper x₀ = -4)
    (hv : deriv (actualNativeSolution .upper) x₀ =
      positivePieceRoot 0 (actualNativeEnergy .upper x₀) 0) :
    ∀ k : ℕ, k ≤ bulkHorizon ζ ‖x₀‖ →
      (∀ r < k, ‖bulkOrbit ζ x₀ (r + 1) - bulkOrbit ζ x₀ r‖ ≤
        51200 * (1 + Real.log (‖x₀‖ / ((r : ℝ) + 1)))) ∧
      ‖bulkOrbit ζ x₀ k - x₀‖ ≤ ‖x₀‖ / 100000 ∧
      BulkAdmissible (bulkOrbit ζ x₀ k) ∧
      3 / ‖x₀‖ ≤ (bulkOrbitEnergy ζ x₀ k).im ∧
      (bulkOrbitEnergy ζ x₀ k).im ≤ ζ + 40 / ‖x₀‖ ∧
      (ζ ≤ (bulkOrbitEnergy ζ x₀ k).im ∨
        ((k : ℝ) + 3) / ‖x₀‖ ≤ (bulkOrbitEnergy ζ x₀ k).im) := by
  let ρ := ‖x₀‖
  let X := bulkOrbit ζ x₀
  let S := bulkOrbitEnergy ζ x₀
  have hρp : 0 < ρ := by dsimp only [ρ]; linarith
  have hHorizon : 2 / ζ ≤ ρ := by
    have hh' : 2 / ζ ≤ 80 / ζ := div_le_div_of_nonneg_right (by norm_num) hζ.le
    exact hh'.trans hρζ
  have hM := (bulkHorizon_bounds hζ hHorizon).2.2
  have hGeom (j : ℕ) (hd : ‖X j - x₀‖ ≤ ρ / 100000) :
      (X j).im < 0 ∧ |(X j).re| ≤ (1 / 1000 : ℝ) * (-(X j).im) ∧
        ρ / 2 ≤ ‖X j‖ ∧ ‖X j‖ ≤ 2 * ρ := bulk_phase_stability hIm hphase hd
  intro k
  induction k with
  | zero =>
      intro _
      have hL : 3 / ρ ≤ (S 0).im := by
        apply (div_le_iff₀ hρp).mpr
        change 3 ≤ (actualNativeEnergy .upper x₀).im * ‖x₀‖
        nlinarith
      have hU : (S 0).im ≤ ζ + 40 / ρ := by
        have hh' := (Complex.im_le_norm (actualNativeEnergy .upper x₀)).trans hSmall
        change (actualNativeEnergy .upper x₀).im ≤ ζ + 40 / ρ
        linarith [div_nonneg (show (0 : ℝ) ≤ 40 by norm_num) hρp.le]
      have hdisp : ‖X 0 - x₀‖ ≤ ρ / 100000 := by
        change ‖x₀ - x₀‖ ≤ _
        simp only [sub_self, norm_zero]
        positivity
      have hAd : BulkAdmissible (X 0) := bulk_admissible_from_bounds hζ hζRadius hρ hT hρζ
        (hGeom 0 hdisp) hcone hL hU ha hh hv
      exact ⟨by intro r hr; omega, hdisp, hAd, hL, hU, Or.inr (by simpa using hL)⟩
  | succ k ih =>
      intro hk₁
      have hk : k ≤ bulkHorizon ζ ρ := (Nat.le_succ k).trans hk₁
      obtain ⟨hist, hdisp, hAd, hLo, hUp, hStrong⟩ := ih hk
      have hg := hGeom k hdisp
      by_cases hLow : (S k).im < ζ
      · have hStep : ActualBulkStep (X k) (X (k + 1)) := bulkOrbit_step hLow hAd
        have hInc := actual_step_scaled_increase hStep hρp hg.2.2.1 hg.2.2.2
        have hOldStrong : ((k : ℝ) + 3) / ρ ≤ (S k).im :=
          hStrong.resolve_left (not_le.mpr hLow)
        have hTime : ‖X (k + 1) - X k‖ ≤
            51200 * (1 + Real.log (ρ / ((k : ℝ) + 1))) := by
          apply actual_step_logarithmic_time hStep hρp
          exact (div_le_div_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 3)
            hρp.le).trans hOldStrong
        have hist₁ : ∀ r < k + 1, ‖X (r + 1) - X r‖ ≤
            51200 * (1 + Real.log (ρ / ((r : ℝ) + 1))) := by
          intro r hr
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
          · exact hist r hr
          · exact hTime
        have hm₁ : ((k + 1 : ℕ) : ℝ) ≤ 2 * ζ * ρ := (Nat.cast_le.mpr hk₁).trans hM
        have hd₁ : ‖X (k + 1) - x₀‖ ≤ ρ / 100000 :=
          finite_orbit_phase_budget hζ hρp hbudget X (k + 1) hm₁ hist₁
        have hg₁ := hGeom (k + 1) hd₁
        have hc₁ : |(S (k + 1)).re| ≤ (S (k + 1)).im :=
          actual_step_preserves_energy_cone hStep hAd.1.2.2.1
        have hLow₁ : 3 / ρ ≤ (S (k + 1)).im := by
          have hI := hInc.1
          change 1 / ρ ≤ (S (k + 1) - S k).im at hI
          simp only [Complex.sub_im] at hI
          linarith [one_div_pos.mpr hρp]
        have hUp₁ : (S (k + 1)).im ≤ ζ + 40 / ρ := by
          have hI := hInc.2
          change (S (k + 1) - S k).im ≤ 40 / ρ at hI
          simp only [Complex.sub_im] at hI
          linarith
        have hStrong₁ : (((k + 1 : ℕ) : ℝ) + 3) / ρ ≤ (S (k + 1)).im := by
          have he : (((k + 1 : ℕ) : ℝ) + 3) / ρ = ((k : ℝ) + 3) / ρ + 1 / ρ := by
            push_cast
            ring
          rw [he]
          have hI := hInc.1
          change 1 / ρ ≤ (S (k + 1) - S k).im at hI
          simp only [Complex.sub_im] at hI
          linarith
        have hAd₁ : BulkAdmissible (X (k + 1)) := bulk_admissible_from_bounds
          hζ hζRadius hρ hT hρζ hg₁ hc₁ hLow₁ hUp₁ hStep.regular hStep.base_value hStep.base_jet
        exact ⟨hist₁, hd₁, hAd₁, hLow₁, hUp₁, Or.inr hStrong₁⟩
      · have hHigh : ζ ≤ (S k).im := le_of_not_gt hLow
        have hSame : X (k + 1) = X k := bulkOrbit_stop hHigh
        have hEnergySame : S (k + 1) = S k := congrArg (actualNativeEnergy .upper) hSame
        have hNonneg := bulk_log_step_nonnegative hζ hζsmall hHorizon
          (show k < bulkHorizon ζ ρ from lt_of_lt_of_le (Nat.lt_succ_self k) hk₁)
        have hTime : ‖X (k + 1) - X k‖ ≤
            51200 * (1 + Real.log (ρ / ((k : ℝ) + 1))) := by
          rw [hSame, sub_self, norm_zero]
          positivity
        have hist₁ : ∀ r < k + 1, ‖X (r + 1) - X r‖ ≤
            51200 * (1 + Real.log (ρ / ((r : ℝ) + 1))) := by
          intro r hr
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
          · exact hist r hr
          · exact hTime
        refine ⟨hist₁, ?_, ?_, ?_, ?_, Or.inl ?_⟩
        · change ‖X (k + 1) - x₀‖ ≤ ρ / 100000
          rwa [hSame]
        · change BulkAdmissible (X (k + 1))
          rwa [hSame]
        · change 3 / ρ ≤ (S (k + 1)).im
          rwa [hEnergySame]
        · change (S (k + 1)).im ≤ ζ + 40 / ρ
          rwa [hEnergySame]
        · change ζ ≤ (S (k + 1)).im
          rwa [hEnergySame]


def fixedBulkCompact (ζ : ℝ) : Set ℂ :=
  {s | ζ ≤ s.im ∧ s.im ≤ 2 * ζ ∧ |s.re| ≤ s.im}

lemma fixedBulkCompact_isCompact (ζ : ℝ) : IsCompact (fixedBulkCompact ζ) := by
  have hc : IsClosed (fixedBulkCompact ζ) :=
    (isClosed_le continuous_const Complex.continuous_im).inter
      ((isClosed_le Complex.continuous_im continuous_const).inter
        (isClosed_le Complex.continuous_re.abs Complex.continuous_im))
  apply (isCompact_closedBall (0 : ℂ) (4 * ζ)).of_isClosed_subset hc
  intro s hs
  have hn := complex_cone_norm hs.2.2
  apply mem_closedBall.mpr
  rw [dist_zero_right]
  linarith [hs.2.1]

lemma fixedBulkCompact_subset {ζ : ℝ} (hζ : 0 < ζ) (hRadius : 8 * ζ ≤ bulkRadius) :
    fixedBulkCompact ζ ⊆ compactReturnDomain := by
  intro s hs
  have hn := complex_cone_norm hs.2.2
  have hr := bulk_constants_spec.2.1.trans nearZeroRadius_small
  exact ⟨hζ.trans_le hs.1, by linarith [hs.2.1]⟩

lemma bulk_terminal_im_bound {x y : ℂ} (hIm : x.im < 0)
    (hphase : |x.re| ≤ (1 / 4000 : ℝ) * (-x.im))
    (hdisp : ‖y - x‖ ≤ ‖x‖ / 100000) : y.im ≤ -‖x‖ / 4 := by
  have hn := Complex.norm_le_abs_re_add_abs_im x
  rw [abs_of_neg hIm] at hn
  have hi := (abs_le.mp ((Complex.abs_im_le_norm (y - x)).trans hdisp)).2
  simp only [Complex.sub_im] at hi
  linarith

/-- Ordinary initial point and numerical seed bounds only; no orbit or domain invariance field. -/
def BulkInitialBudget (ζ R : ℝ) (x : ℂ) : Prop :=
  R ≤ ‖x‖ ∧ x.im < 0 ∧ |x.re| ≤ (1 / 4000 : ℝ) * (-x.im) ∧
    |(actualNativeEnergy .upper x).re| ≤ (actualNativeEnergy .upper x).im ∧
    ‖actualNativeEnergy .upper x‖ ≤ ζ / 4 ∧ 3 ≤ ‖x‖ * (actualNativeEnergy .upper x).im ∧
    AnalyticAt ℂ (actualNativeSolution .upper) x ∧ actualNativeSolution .upper x = -4 ∧
    deriv (actualNativeSolution .upper) x = positivePieceRoot 0 (actualNativeEnergy .upper x) 0

/-- A concluded finite actual lift and its first discrete energy-height hit. -/
def IsActualFiniteBulkExit (ζ : ℝ) (x : ℂ) (τ : ℕ) : Prop :=
  1 ≤ τ ∧ τ ≤ bulkHorizon ζ ‖x‖ ∧
    (∀ k < τ, (bulkOrbitEnergy ζ x k).im < ζ ∧ BulkAdmissible (bulkOrbit ζ x k) ∧
      ActualBulkStep (bulkOrbit ζ x k) (bulkOrbit ζ x (k + 1))) ∧
    (∀ k ≤ τ, ‖bulkOrbit ζ x k - x‖ ≤ ‖x‖ / 100000) ∧
    BulkAdmissible (bulkOrbit ζ x τ) ∧ bulkOrbitEnergy ζ x τ ∈ fixedBulkCompact ζ ∧
    ‖x‖ / 2 ≤ ‖bulkOrbit ζ x τ‖ ∧ ‖bulkOrbit ζ x τ‖ ≤ 2 * ‖x‖ ∧
    (bulkOrbit ζ x τ).im ≤ -‖x‖ / 4

set_option maxHeartbeats 1500000 in
-- The finite horizon forces a height hit, and Nat.find chooses its actual first index.
theorem actual_bulk_first_height_stop {ζ R : ℝ} {x : ℂ}
    (hζ : 0 < ζ) (hRadius : 8 * ζ ≤ bulkRadius) (hζsmall : ζ ≤ 1 / 16)
    (hbudget : 51200 * (2 * ζ + 4 * Real.sqrt (2 * ζ)) ≤ 1 / 100000)
    (hR₂ : 2 ≤ R) (hRT : 2 * bulkThreshold ≤ R) (hRζ : 80 / ζ ≤ R)
    (hx : BulkInitialBudget ζ R x) : ∃ τ : ℕ, IsActualFiniteBulkExit ζ x τ := by
  classical
  have hρ : 2 ≤ ‖x‖ := hR₂.trans hx.1
  have hT : 2 * bulkThreshold ≤ ‖x‖ := hRT.trans hx.1
  have hρζ : 80 / ζ ≤ ‖x‖ := hRζ.trans hx.1
  have hρp : 0 < ‖x‖ := by linarith
  have hρH : 2 / ζ ≤ ‖x‖ :=
    (div_le_div_of_nonneg_right (show (2 : ℝ) ≤ 80 by norm_num) hζ.le).trans hρζ
  have hprefix := actual_bulk_prefix_bounds hζ hRadius hζsmall hbudget hρ hT hρζ
    hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2.1
    hx.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.2
  let M := bulkHorizon ζ ‖x‖
  have hM := hprefix M le_rfl
  have hHighM : ζ ≤ (bulkOrbitEnergy ζ x M).im := by
    rcases hM.2.2.2.2.2 with hh | hh
    · exact hh
    · have hf := (bulkHorizon_bounds hζ hρH).2.1
      have hζM : ζ < ((M : ℝ) + 3) / ‖x‖ := by
        apply (lt_div_iff₀ hρp).mpr
        change ζ * ‖x‖ < (M : ℝ) + 3
        linarith
      exact hζM.le.trans hh
  have hex : ∃ j : ℕ, ζ ≤ (bulkOrbitEnergy ζ x j).im := ⟨M, hHighM⟩
  let τ := Nat.find hex
  have hτ : ζ ≤ (bulkOrbitEnergy ζ x τ).im := Nat.find_spec hex
  have hτM : τ ≤ M := Nat.find_min' hex hHighM
  have hτpositive : 1 ≤ τ := by
    by_contra hh
    have he : τ = 0 := by omega
    rw [he] at hτ
    have hs := (Complex.im_le_norm (actualNativeEnergy .upper x)).trans hx.2.2.2.2.1
    change ζ ≤ (actualNativeEnergy .upper x).im at hτ
    linarith
  have hsτ := hprefix τ hτM
  have hUpτ : (bulkOrbitEnergy ζ x τ).im ≤ 2 * ζ := by
    have hratio : 40 / ‖x‖ ≤ ζ := by
      apply (div_le_iff₀ hρp).mpr
      nlinarith [(div_le_iff₀ hζ).mp hρζ]
    linarith [hsτ.2.2.2.2.1]
  have hdisp := hsτ.2.1
  have hg := bulk_phase_stability hx.2.1 hx.2.2.1 hdisp
  refine ⟨τ, hτpositive, hτM, ?_, ?_, hsτ.2.2.1,
    ⟨hτ, hUpτ, hsτ.2.2.1.1.2.2.1⟩, hg.2.2.1, hg.2.2.2,
      bulk_terminal_im_bound hx.2.1 hx.2.2.1 hdisp⟩
  · intro k hk
    have hLow : (bulkOrbitEnergy ζ x k).im < ζ :=
      lt_of_not_ge (Nat.find_min hex hk)
    have hAd := (hprefix k (hk.le.trans hτM)).2.2.1
    exact ⟨hLow, hAd, bulkOrbit_step hLow hAd⟩
  · intro k hk
    exact (hprefix k (hk.trans hτM)).2.1

theorem exists_actual_bulk_stopping_parameters : ∃ ζ R : ℝ,
    0 < ζ ∧ 8 * ζ ≤ bulkRadius ∧ ζ ≤ 1 / 16 ∧ 0 < R ∧
    IsCompact (fixedBulkCompact ζ) ∧ fixedBulkCompact ζ ⊆ compactReturnDomain ∧
    ∀ x : ℂ, BulkInitialBudget ζ R x → ∃ τ : ℕ, IsActualFiniteBulkExit ζ x τ := by
  obtain ⟨ζ, hζ, hRadius, hζsmall, hbudget⟩ :=
    small_height_phase_budget (by norm_num : (0 : ℝ) < 51200)
      (by norm_num : (0 : ℝ) < 1 / 100000) bulk_constants_spec.1
  let R := 2 * bulkThreshold + 80 / ζ + 2
  have hT := bulk_constants_spec.2.2.1
  have hRpos : 0 < R := by unfold R; positivity
  have hDiv : 0 < 80 / ζ := by positivity
  have hR₂ : 2 ≤ R := by dsimp only [R]; linarith
  have hRT : 2 * bulkThreshold ≤ R := by dsimp only [R]; linarith
  have hRζ : 80 / ζ ≤ R := by dsimp only [R]; linarith
  exact ⟨ζ, R, hζ, hRadius, hζsmall, hRpos, fixedBulkCompact_isCompact ζ,
    fixedBulkCompact_subset hζ hRadius, fun x hx =>
      actual_bulk_first_height_stop hζ hRadius hζsmall hbudget hR₂ hRT hRζ hx⟩

end WP.Analysis.PainleveFiniteBulk
