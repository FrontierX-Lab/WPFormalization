import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianDensity
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeOffCenter

/-! The original word bridge conditioned on its exact two-coordinate lattice endpoint. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- Conditioning the product of original marked steps on its literal endpoint. -/
def actualMarkedBridgeConditioned (n : ℕ) (z : ℤ × ℤ) :
    Measure (Fin n → ℕ × ℕ) :=
  let μ := actualMarkedWordProbability n
  let E : Set (Fin n → ℕ × ℕ) := {x | actualMarkedWordSum x = z}
  (μ E)⁻¹ • μ.restrict E

/-- A positive original endpoint yields an actual probability law. -/
theorem actualMarkedBridgeConditioned_probability {n : ℕ} {z : ℤ × ℤ}
    (h : 0 < actualMarkedBridgePointMass n z) :
    IsProbabilityMeasure (actualMarkedBridgeConditioned n z) := by
  let μ := actualMarkedWordProbability n
  let E : Set (Fin n → ℕ × ℕ) := {x | actualMarkedWordSum x = z}
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  have hE : μ E ≠ 0 := by
    change 0 < (μ E).toReal at h
    intro he
    rw [he, ENNReal.toReal_zero] at h
    exact lt_irrefl _ h
  constructor
  change ((μ E)⁻¹ • μ.restrict E) univ = 1
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hE (measure_ne_top _ _)]

private theorem actualMarkedBridgeConditioned_real (n : ℕ) (z : ℤ × ℤ)
    (B : Set (Fin n → ℕ × ℕ)) :
    (actualMarkedBridgeConditioned n z).real B =
      (actualMarkedWordProbability n).real (B ∩ {x | actualMarkedWordSum x = z}) /
        actualMarkedBridgePointMass n z := by
  unfold actualMarkedBridgeConditioned actualMarkedBridgePointMass
  simp only [measureReal_def, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply B.to_countable.measurableSet, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]

private theorem continuous_actualMarkedBridgeGaussianDensity :
    Continuous actualMarkedBridgeGaussianDensity := by
  unfold actualMarkedBridgeGaussianDensity
  fun_prop

private theorem actualMarkedBridgeGaussianDensity_pos (u : ℝ × ℝ) :
    0 < actualMarkedBridgeGaussianDensity u := by
  unfold actualMarkedBridgeGaussianDensity
  exact div_pos (Real.exp_pos _) (by positivity [actualBCMarkedCovarianceDeterminant_pos])

/-- On any compact set of normalized endpoints, the original bridge
point mass is eventually bounded below by a positive multiple of one over its length. -/
theorem actualMarkedBridge_pointMass_uniform_lower_on {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ z : ℤ × ℤ, actualMarkedBridgeScaledEndpoint n z ∈ K →
        c ≤ (n : ℝ) * actualMarkedBridgePointMass n z := by
  obtain ⟨u, _, hu⟩ := hK.exists_isMinOn hKne
    continuous_actualMarkedBridgeGaussianDensity.continuousOn
  let c := actualMarkedBridgeGaussianDensity u / 2
  have hc : 0 < c := half_pos (actualMarkedBridgeGaussianDensity_pos u)
  refine ⟨c, hc, ?_⟩
  filter_upwards [actualMarkedBridge_uniform_gaussian_limit c hc] with n hn
  intro z hz
  have hlo := (abs_lt.mp (hn z)).1
  have hMin := hu hz
  change actualMarkedBridgeGaussianDensity u ≤
    actualMarkedBridgeGaussianDensity (actualMarkedBridgeScaledEndpoint n z) at hMin
  dsimp [c] at hlo ⊢
  linarith

private theorem actualMarkedBridge_conditioned_block_comparison {n j : ℕ} (z : ℤ × ℤ)
    {b C c δ : ℝ} (hB : 0 ≤ b) (hC : 0 ≤ C) (hc : 0 < c) (hδ : 0 < δ)
    (hn : 0 < n) (hJ : δ * (n : ℝ) ≤ j)
    (hP : c ≤ (n : ℝ) * actualMarkedBridgePointMass n z)
    (E : Set (Fin n → ℕ × ℕ))
    (hE : (actualMarkedWordProbability n).real (E ∩ {x | actualMarkedWordSum x = z}) ≤
      (C / (j : ℝ)) * b) :
    (actualMarkedBridgeConditioned n z).real E ≤ (C / (δ * c)) * b := by
  let p := actualMarkedBridgePointMass n z
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < p := pos_of_mul_pos_right (hc.trans_le hP) hn'.le
  have hDen : δ * c ≤ (j : ℝ) * p := by
    calc
      δ * c ≤ δ * ((n : ℝ) * p) := mul_le_mul_of_nonneg_left hP hδ.le
      _ = (δ * (n : ℝ)) * p := (mul_assoc _ _ _).symm
      _ ≤ (j : ℝ) * p := mul_le_mul_of_nonneg_right hJ hp.le
  rw [actualMarkedBridgeConditioned_real]
  change _ / p ≤ _
  calc
    _ ≤ ((C / (j : ℝ)) * b) / p := div_le_div_of_nonneg_right hE hp.le
    _ = (C / ((j : ℝ) * p)) * b := by rw [div_mul_eq_mul_div, div_div]; ring
    _ ≤ (C / (δ * c)) * b :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC (mul_pos hδ hc) hDen) hB

/-- Conditioning on the original joint endpoint changes the probability
of a first-block event by at most one uniform factor when the remaining
block has length at least a fixed positive fraction of the original word. -/
theorem actualMarkedBridge_firstBlock_conditioned_domination {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKne : K.Nonempty) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n : ℕ in atTop, ∀ m k : ℕ, m + k = n → δ * (n : ℝ) ≤ k →
      ∀ z : ℤ × ℤ, actualMarkedBridgeScaledEndpoint n z ∈ K →
        ∀ B : Set (Fin m → ℕ × ℕ),
          (actualMarkedBridgeConditioned (m + k) z).real
            {x | (actualMarkedWordPartition m k x).1 ∈ B} ≤
              L * (actualMarkedWordProbability m).real B := by
  obtain ⟨c, hc, hLow⟩ := actualMarkedBridge_pointMass_uniform_lower_on hK hKne
  obtain ⟨C, hC, hUp⟩ := actualMarkedBridge_pointMass_uniform_bound
  refine ⟨C / (δ * c), div_nonneg hC (mul_pos hδ hc).le, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hLow] with n hn hLow
  intro m k hSum hk z hz B
  subst n
  have hk₀ : 0 < k := by
    have hk' : 0 < (k : ℝ) := (mul_pos hδ (by exact_mod_cast hn)).trans_le hk
    exact_mod_cast hk'
  apply actualMarkedBridge_conditioned_block_comparison z measureReal_nonneg hC hc hδ hn hk
    (hLow z hz)
  rw [measureReal_def]
  change ((actualMarkedWordProbability (m + k))
    {x | (actualMarkedWordPartition m k x).1 ∈ B ∧ actualMarkedWordSum x = z}).toReal ≤ _
  rw [actualMarkedBridge_firstBlock]
  exact actualMarkedBridge_lintegral_terminal_bound m k B _ C hC hk₀ (hUp k hk₀)

/-- The final block of the original conditioned bridge has the same
uniform domination when the first block has positive macroscopic length. -/
theorem actualMarkedBridge_lastBlock_conditioned_domination {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKne : K.Nonempty) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n : ℕ in atTop, ∀ m k : ℕ, m + k = n → δ * (n : ℝ) ≤ m →
      ∀ z : ℤ × ℤ, actualMarkedBridgeScaledEndpoint n z ∈ K →
        ∀ B : Set (Fin k → ℕ × ℕ),
          (actualMarkedBridgeConditioned (m + k) z).real
            {x | (actualMarkedWordPartition m k x).2 ∈ B} ≤
              L * (actualMarkedWordProbability k).real B := by
  obtain ⟨c, hc, hLow⟩ := actualMarkedBridge_pointMass_uniform_lower_on hK hKne
  obtain ⟨C, hC, hUp⟩ := actualMarkedBridge_pointMass_uniform_bound
  refine ⟨C / (δ * c), div_nonneg hC (mul_pos hδ hc).le, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hLow] with n hn hLow
  intro m k hSum hm z hz B
  subst n
  have hm₀ : 0 < m := by
    have hm' : 0 < (m : ℝ) := (mul_pos hδ (by exact_mod_cast hn)).trans_le hm
    exact_mod_cast hm'
  apply actualMarkedBridge_conditioned_block_comparison z measureReal_nonneg hC hc hδ hn hm
    (hLow z hz)
  rw [measureReal_def]
  change ((actualMarkedWordProbability (m + k))
    {x | (actualMarkedWordPartition m k x).2 ∈ B ∧ actualMarkedWordSum x = z}).toReal ≤ _
  rw [actualMarkedBridge_lastBlock]
  exact actualMarkedBridge_lintegral_terminal_bound k m B _ C hC hm₀ (hUp m hm₀)

end WP.V5.Brownian.BC.OrdinaryOffspring
