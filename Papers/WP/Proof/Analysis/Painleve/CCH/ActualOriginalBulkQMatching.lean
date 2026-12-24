import Papers.WP.Proof.Analysis.Painleve.CCH.ActualNearZeroQDrift

/-! Small-height splitting of the SAME actual finite near-zero passage. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveOriginalBulkQ
open Complex Set Filter Metric MeasureTheory Finset
open PainleveBulkAdiabatic PainleveBulkSchwarzPhase PainleveGlobalPeriods
open PainleveFiniteBulk PainleveCompactReturn PainleveNearZeroReturn
open PainlevePositivePrefix PainlevePositiveSuffix PainleveCriticalSegment
open PainleveNativeElliptic PainleveNote9FullDomain PainleveOriginalSchwarz
open PainleveNativeEnergy PainleveNativeActual PainleveOriginalContour
open PainleveInitialMatching PainleveEntranceSequence PainleveEntranceEnergy PainleveLogEntrance
open scoped _root_.Topology

def earlyRelativeBudget (η : ℝ) : ℝ := 51200 * (2 * η + 4 * Real.sqrt (2 * η))

lemma earlyRelativeBudget_zero : Tendsto earlyRelativeBudget (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous earlyRelativeBudget := by unfold earlyRelativeBudget; fun_prop
  simpa [earlyRelativeBudget] using hc.continuousAt.tendsto (x := (0 : ℝ))

lemma finite_prefix_relative_displacement {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η)
    (X : ℕ → ℂ) (m : ℕ) (hm : (m : ℝ) ≤ 2 * η * ρ)
    (hstep : ∀ k < m, ‖X (k + 1) - X k‖ ≤
      51200 * (1 + Real.log (ρ / ((k : ℝ) + 1)))) :
    ‖X m - X 0‖ ≤ earlyRelativeBudget η * ρ := by
  apply (cumulative_step_norm X m).trans
  calc
    _ ≤ ∑ k ∈ range m, 51200 * (1 + Real.log (ρ / ((k : ℝ) + 1))) :=
      sum_le_sum (fun k hk => hstep k (mem_range.mp hk))
    _ = 51200 * (∑ k ∈ range m, (1 + Real.log (ρ / ((k : ℝ) + 1)))) := by
      rw [Finset.mul_sum]
    _ ≤ 51200 * ((2 * η + 4 * Real.sqrt (2 * η)) * ρ) :=
      mul_le_mul_of_nonneg_left (finite_log_return_scaled_budget hρ hη m hm) (by norm_num)
    _ = _ := by unfold earlyRelativeBudget; ring

lemma exit_norm_bounds {ζ : ℝ} {x : ℂ} {τ k : ℕ}
    (he : IsActualFiniteBulkExit ζ x τ) (hk : k ≤ τ) :
    ‖x‖ / 2 ≤ ‖bulkOrbit ζ x k‖ ∧ ‖bulkOrbit ζ x k‖ ≤ 2 * ‖x‖ := by
  have hd := he.2.2.2.1 k hk
  have hh := (abs_le.mp ((abs_norm_sub_norm_le (bulkOrbit ζ x k) x).trans hd))
  constructor <;> linarith [norm_nonneg x]

lemma exit_admissible {ζ : ℝ} {x : ℂ} {τ k : ℕ}
    (he : IsActualFiniteBulkExit ζ x τ) (hk : k ≤ τ) : BulkAdmissible (bulkOrbit ζ x k) := by
  by_cases h : k = τ
  · subst k
    exact he.2.2.2.2.1
  · exact (he.2.2.1 k (lt_of_le_of_ne hk h)).2.1

lemma exit_energy_mono {ζ : ℝ} {x : ℂ} {τ j k : ℕ}
    (he : IsActualFiniteBulkExit ζ x τ) (hjk : j ≤ k) (hk : k ≤ τ) :
    (bulkOrbitEnergy ζ x j).im ≤ (bulkOrbitEnergy ζ x k).im := by
  have H : ∀ k, j ≤ k → k ≤ τ →
      (bulkOrbitEnergy ζ x j).im ≤ (bulkOrbitEnergy ζ x k).im := by
    intro k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro _; exact le_rfl
    | @succ k hjk ih =>
        intro hk
        have hstep := (he.2.2.1 k (by omega)).2.2
        have hinc : 0 ≤ (upperEnergy (bulkOrbit ζ x (k + 1)) -
            upperEnergy (bulkOrbit ζ x k)).im :=
          (by positivity : (0 : ℝ) ≤ 2 / ‖bulkOrbit ζ x k‖).trans hstep.energy_lower
        have hle : (bulkOrbitEnergy ζ x k).im ≤ (bulkOrbitEnergy ζ x (k + 1)).im := by
          simpa only [Complex.sub_im, sub_nonneg, bulkOrbitEnergy] using hinc
        exact (ih (by omega)).trans hle
  exact H k hjk hk

lemma exit_energy_linear_lower {ζ : ℝ} {x : ℂ} {τ : ℕ}
    (he : IsActualFiniteBulkExit ζ x τ) (hρ : 0 < ‖x‖)
    (hseed : 3 ≤ ‖x‖ * (upperEnergy x).im) :
    ∀ k, k ≤ τ → ((k : ℝ) + 3) / ‖x‖ ≤ (bulkOrbitEnergy ζ x k).im := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [bulkOrbitEnergy, bulkOrbit_zero, Nat.cast_zero, zero_add]
      exact (div_le_iff₀ hρ).mpr (by nlinarith)
  | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hs := (he.2.2.1 k (by omega)).2.2
      have hn := exit_norm_bounds he (show k ≤ τ by omega)
      have hi := (actual_step_scaled_increase hs hρ hn.1 hn.2).1
      change 1 / ‖x‖ ≤ (upperEnergy (bulkOrbit ζ x (k + 1)) -
        upperEnergy (bulkOrbit ζ x k)).im at hi
      rw [Complex.sub_im] at hi
      calc
        _ = ((k : ℝ) + 3) / ‖x‖ + 1 / ‖x‖ := by push_cast; ring
        _ ≤ (bulkOrbitEnergy ζ x k).im + 1 / ‖x‖ := by linarith
        _ ≤ _ := by simpa only [bulkOrbitEnergy] using (by linarith :
          (upperEnergy (bulkOrbit ζ x k)).im + 1 / ‖x‖ ≤
            (upperEnergy (bulkOrbit ζ x (k + 1))).im)

lemma exit_logarithmic_steps {ζ : ℝ} {x : ℂ} {τ : ℕ}
    (he : IsActualFiniteBulkExit ζ x τ) (hρ : 0 < ‖x‖)
    (hseed : 3 ≤ ‖x‖ * (upperEnergy x).im) :
    ∀ k < τ, ‖bulkOrbit ζ x (k + 1) - bulkOrbit ζ x k‖ ≤
      51200 * (1 + Real.log (‖x‖ / ((k : ℝ) + 1))) := by
  intro k hk
  apply actual_step_logarithmic_time (he.2.2.1 k hk).2.2 hρ
  apply (div_le_div_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ k + 3) hρ.le).trans
  exact exit_energy_linear_lower he hρ hseed k hk.le

lemma exit_energy_upper {ζ : ℝ} {x : ℂ} {τ k : ℕ} (hζ : 0 < ζ)
    (he : IsActualFiniteBulkExit ζ x τ) (hk : k ≤ τ) :
    (bulkOrbitEnergy ζ x k).im ≤ 2 * ζ := by
  by_cases h : k = τ
  · subst k
    exact he.2.2.2.2.2.1.2.1
  · exact ((he.2.2.1 k (lt_of_le_of_ne hk h)).1.le).trans (by linarith)

/-- A splitting index within the SAME original tau; neither the producer nor zeta is replaced. -/
theorem exists_same_passage_small_cut {ζ η : ℝ} {x : ℂ} {τ : ℕ}
    (hη : 0 < η) (hηζ : η ≤ ζ) (hρ : 0 < ‖x‖) (hρlarge : 80 / η ≤ ‖x‖)
    (hseed : 3 ≤ ‖x‖ * (upperEnergy x).im) (hsmall : ‖upperEnergy x‖ ≤ η / 4)
    (he : IsActualFiniteBulkExit ζ x τ) :
    ∃ j : ℕ, j ≤ τ ∧ (j : ℝ) ≤ 2 * η * ‖x‖ ∧
      ‖bulkOrbitEnergy ζ x j‖ ≤ 4 * η ∧
      ‖bulkOrbit ζ x j - x‖ ≤ earlyRelativeBudget η * ‖x‖ ∧
      ∀ k, j ≤ k → k ≤ τ → η ≤ (bulkOrbitEnergy ζ x k).im := by
  have hex : ∃ j : ℕ, η ≤ (bulkOrbitEnergy ζ x j).im :=
    ⟨τ, hηζ.trans he.2.2.2.2.2.1.1⟩
  let j := Nat.find hex
  have hj : η ≤ (bulkOrbitEnergy ζ x j).im := Nat.find_spec hex
  have hjτ : j ≤ τ := Nat.find_min' hex (hηζ.trans he.2.2.2.2.2.1.1)
  have hj0 : j ≠ 0 := by
    intro hjz
    rw [hjz] at hj
    change η ≤ (upperEnergy x).im at hj
    have hh := (Complex.im_le_norm (upperEnergy x)).trans hsmall
    linarith
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  rw [Nat.succ_eq_add_one] at hi
  have hiτ : i < τ := by omega
  have hiLow : (bulkOrbitEnergy ζ x i).im < η :=
    lt_of_not_ge (Nat.find_min hex (by omega : i < j))
  have hjCount : (j : ℝ) ≤ 2 * η * ‖x‖ := by
    have hl := exit_energy_linear_lower he hρ hseed i hiτ.le
    have hh := (div_lt_iff₀ hρ).mp (hl.trans_lt hiLow)
    rw [hi]
    push_cast
    nlinarith
  have hinc := (actual_step_scaled_increase (he.2.2.1 i hiτ).2.2 hρ
    (exit_norm_bounds he hiτ.le).1 (exit_norm_bounds he hiτ.le).2).2
  have hjUp : (bulkOrbitEnergy ζ x j).im ≤ 2 * η := by
    have hratio : 40 / ‖x‖ ≤ η := (div_le_iff₀ hρ).mpr (by
      have hh := (div_le_iff₀ hη).mp hρlarge
      nlinarith)
    rw [← hi] at hinc
    change (bulkOrbitEnergy ζ x j - bulkOrbitEnergy ζ x i).im ≤ 40 / ‖x‖ at hinc
    rw [Complex.sub_im] at hinc
    linarith
  have hnorm : ‖bulkOrbitEnergy ζ x j‖ ≤ 2 * (bulkOrbitEnergy ζ x j).im :=
    complex_cone_norm (exit_admissible he hjτ).1.2.2.1
  refine ⟨j, hjτ, hjCount, hnorm.trans (by linarith), ?_, ?_⟩
  · have hh := finite_prefix_relative_displacement hρ hη.le (bulkOrbit ζ x) j hjCount
      (fun k hk => exit_logarithmic_steps he hρ hseed k (hk.trans_le hjτ))
    simpa only [bulkOrbit_zero] using hh
  · intro k hjk hk
    exact hj.trans (exit_energy_mono he hjk hk)

end WP.Analysis.PainleveOriginalBulkQ
