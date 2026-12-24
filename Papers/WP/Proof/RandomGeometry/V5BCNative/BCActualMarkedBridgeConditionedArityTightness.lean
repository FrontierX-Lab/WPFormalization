import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeConditioning
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityBlockModulus
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeUnconditionedTightness

/-! Uniform eventual tightness of the original conditioned arity bridge paths. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev ArityPath := C(ArityTime, ℝ)

local instance conditionedArityPathMeasurableSpace : MeasurableSpace ArityPath := borel ArityPath
local instance conditionedArityPathBorelSpace : BorelSpace ArityPath := ⟨rfl⟩

/-- The original interpolation law under exact joint endpoint conditioning. -/
def actualMarkedBridgeArityPathLaw (n : ℕ) (z : ℤ × ℤ) : Measure ArityPath :=
  (actualMarkedBridgeConditioned n z).map actualMarkedWordArityPath

private theorem actualMarkedBridgeArityPath_compl_bound (m k : ℕ) (z : ℤ × ℤ)
    (hm : 0 < m) (hk : 0 < k) (hNm : m + k ≤ 3 * m) (hNk : m + k ≤ 3 * k)
    (hp : 0 < actualMarkedBridgePointMass (m + k) z) (L : ℝ) (hL : 0 < L)
    (D₁ D₂ C : ℝ) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hC : 0 ≤ C)
    (hFirst : ∀ B : Set (Fin m → ℕ × ℕ),
      (actualMarkedBridgeConditioned (m + k) z).real
        {x | (actualMarkedWordPartition m k x).1 ∈ B} ≤
          D₁ * (actualMarkedWordProbability m).real B)
    (hLast : ∀ B : Set (Fin k → ℕ × ℕ),
      (actualMarkedBridgeConditioned (m + k) z).real
        {x | (actualMarkedWordPartition m k x).2 ∈ B} ≤
          D₂ * (actualMarkedWordProbability k).real B)
    (hTail : ∀ j : ℕ,
      actualMarkedWordProbability j
        {x | actualMarkedWordArityPath x ∉ actualMarkedArityMeshBounded L} ≤
          ENNReal.ofReal (2 * C / L^4)) :
    actualMarkedBridgeArityPathLaw (m + k) z (closure (anchoredArityMeshBounded (260 * L)))ᶜ ≤
      ENNReal.ofReal ((2 * C * (D₁ + D₂)) / L^4) := by
  let μ := actualMarkedBridgeConditioned (m + k) z
  let : IsProbabilityMeasure μ := actualMarkedBridgeConditioned_probability hp
  let S := anchoredArityMeshBounded (260 * L)
  let E : Set (Fin (m + k) → ℕ × ℕ) := actualMarkedWordArityPath ⁻¹' (closure S)ᶜ
  let B₁ : Set (Fin m → ℕ × ℕ) :=
    {x | actualMarkedWordArityPath x ∉ actualMarkedArityMeshBounded L}
  let B₂ : Set (Fin k → ℕ × ℕ) :=
    {x | actualMarkedWordArityPath x ∉ actualMarkedArityMeshBounded L}
  let A₁ : Set (Fin (m + k) → ℕ × ℕ) := {x | (actualMarkedWordPartition m k x).1 ∈ B₁}
  let A₂ : Set (Fin (m + k) → ℕ × ℕ) := {x | (actualMarkedWordPartition m k x).2 ∈ B₂}
  have hSub : E ⊆ A₁ ∪ A₂ := by
    intro x hx
    by_contra h
    have hB₁ : actualMarkedWordArityPath (actualMarkedWordPartition m k x).1 ∈
        actualMarkedArityMeshBounded L := by
      by_contra h₁
      exact h (Or.inl h₁)
    have hB₂ : actualMarkedWordArityPath (actualMarkedWordPartition m k x).2 ∈
        actualMarkedArityMeshBounded L := by
      by_contra h₂
      exact h (Or.inr h₂)
    exact hx (subset_closure ⟨actualMarkedWordArityPath_zero x,
      actualMarkedWordArityPath_meshBounded_of_blocks hm hk hNm hNk x hL.le hB₁ hB₂⟩)
  have hTailReal (j : ℕ) : (actualMarkedWordProbability j).real
      {x | actualMarkedWordArityPath x ∉ actualMarkedArityMeshBounded L} ≤ 2 * C / L^4 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hTail j)
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * C / L^4)] using h
  have h₁ : μ.real A₁ ≤ D₁ * (2 * C / L^4) :=
    (hFirst B₁).trans (mul_le_mul_of_nonneg_left (hTailReal m) hD₁)
  have h₂ : μ.real A₂ ≤ D₂ * (2 * C / L^4) :=
    (hLast B₂).trans (mul_le_mul_of_nonneg_left (hTailReal k) hD₂)
  unfold actualMarkedBridgeArityPathLaw
  rw [Measure.map_apply (measurable_actualMarkedWordArityPath (m + k))
    isClosed_closure.measurableSet.compl]
  change μ E ≤ _
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ E) (by positivity)).2
  have hBound := ((measureReal_mono (μ := μ) hSub).trans (measureReal_union_le A₁ A₂)).trans
    (add_le_add h₁ h₂)
  exact hBound.trans_eq (by ring)

/-- For endpoints in a fixed compact centered set, the actual conditioned
arity bridge paths eventually assign arbitrarily large mass to a common compact set. -/
theorem actualMarkedBridgeArityPathLaw_eventually_tight {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKne : K.Nonempty) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : Set ArityPath, IsCompact M ∧
      ∀ᶠ n : ℕ in atTop, ∀ z : ℤ × ℤ, actualMarkedBridgeScaledEndpoint n z ∈ K →
        actualMarkedBridgeArityPathLaw n z Mᶜ ≤ ε := by
  intro ε hε
  by_cases hTop : ε = ∞
  · exact ⟨∅, isCompact_empty, Eventually.of_forall fun _ _ _ => hTop.symm ▸ le_top⟩
  have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hTop
  have hδ : 0 < (1 / 3 : ℝ) := by norm_num
  obtain ⟨D₁, hD₁, hEv₁⟩ :=
    actualMarkedBridge_firstBlock_conditioned_domination hK hKne (1 / 3) hδ
  obtain ⟨D₂, hD₂, hEv₂⟩ :=
    actualMarkedBridge_lastBlock_conditioned_domination hK hKne (1 / 3) hδ
  obtain ⟨c, hc, hPos⟩ := actualMarkedBridge_pointMass_uniform_lower_on hK hKne
  obtain ⟨C, hC, hTail⟩ := actualMarkedArityMeshBounded_compl_le
  let D := 2 * C * (D₁ + D₂)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let L := D / ε.toReal + 1
  have hL₁ : 1 ≤ L := le_add_of_nonneg_left (div_nonneg hD hε'.le)
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  let M := closure (anchoredArityMeshBounded (260 * L))
  have hM : IsCompact M := isCompact_closure_anchoredArityMeshBounded (by positivity)
  have hChoose : ENNReal.ofReal (D / L^4) ≤ ε := by
    rw [← ENNReal.ofReal_toReal hTop]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (pow_pos hL _)).2
    have hL4 : L ≤ L^4 := by
      calc
        L = L * 1^3 := by norm_num
        _ ≤ L * L^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hL₁ 3) hL.le
        _ = L^4 := by ring
    have hA : D ≤ ε.toReal * L := by
      dsimp [L]
      have hId : ε.toReal * (D / ε.toReal) = D := by field_simp [hε'.ne']
      linarith
    exact hA.trans (mul_le_mul_of_nonneg_left hL4 hε'.le)
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), hEv₁, hEv₂, hPos] with n hn hEv₁ hEv₂ hPos
  intro z hz
  let m := n / 2
  let k := n - m
  have hm : 0 < m := by dsimp [m]; omega
  have hk : 0 < k := by dsimp [k, m]; omega
  have hSum : m + k = n := by dsimp [k, m]; omega
  have hNm : n ≤ 3 * m := by dsimp [m]; omega
  have hNk : n ≤ 3 * k := by dsimp [k, m]; omega
  have hm' : (1 / 3 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
    have h : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hNm
    linarith
  have hk' : (1 / 3 : ℝ) * (n : ℝ) ≤ (k : ℝ) := by
    have h : (n : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hNk
    linarith
  have hp : 0 < actualMarkedBridgePointMass n z := by
    have h := hc.trans_le (hPos z hz)
    exact pos_of_mul_pos_right h (Nat.cast_nonneg _)
  have hp' : 0 < actualMarkedBridgePointMass (m + k) z := by rw [hSum]; exact hp
  have h := actualMarkedBridgeArityPath_compl_bound m k z hm hk (hSum.symm ▸ hNm)
    (hSum.symm ▸ hNk) hp' L hL D₁ D₂ C hD₁ hD₂ hC
    (hEv₁ m k hSum hk' z hz) (hEv₂ m k hSum hm' z hz) (hTail L hL)
  rw [hSum] at h
  exact h.trans hChoose

end WP.V5.Brownian.BC.OrdinaryOffspring
