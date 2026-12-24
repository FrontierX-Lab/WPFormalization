import Papers.WP.Proof.Local.MarkedCycleMesh

/-! Uniform bounds on actual cycle meshes for compact sets of endpoints. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

open private actualMarkedBridgeArityPath_compl_bound from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeConditionedArityTightness

local instance arityTailSpace : MeasurableSpace C(I, ℝ) := borel _
local instance arityTailBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

theorem cycle_mesh_tight (p : ProbabilityMeasure C(I, ℝ))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKne : K.Nonempty)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, ∀ z : ℤ × ℤ,
      actualMarkedBridgeScaledEndpoint n z ∈ K → z.1 = -1 →
      (actualMarkedBridgeCycleArityProbability p n z).toMeasure
        (actualMarkedArityMeshBounded M)ᶜ ≤ ENNReal.ofReal ε := by
  have hδ : 0 < (1 / 3 : ℝ) := by norm_num
  obtain ⟨D₁, hD₁, hEv₁⟩ :=
    actualMarkedBridge_firstBlock_conditioned_domination hK hKne (1 / 3) hδ
  obtain ⟨D₂, hD₂, hEv₂⟩ :=
    actualMarkedBridge_lastBlock_conditioned_domination hK hKne (1 / 3) hδ
  obtain ⟨c, hc, hPos⟩ := actualMarkedBridge_pointMass_uniform_lower_on hK hKne
  obtain ⟨C, hC, hTail⟩ := actualMarkedArityMeshBounded_compl_le
  let D := 2 * C * (D₁ + D₂)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let L := D / ε + 1
  have hL₁ : 1 ≤ L := le_add_of_nonneg_left (div_nonneg hD hε.le)
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hChoose : ENNReal.ofReal (D / L^4) ≤ ENNReal.ofReal ε := by
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (pow_pos hL _)).2
    have hL4 : L ≤ L^4 := by
      calc
        L = L * 1^3 := by norm_num
        _ ≤ L * L^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hL₁ 3) hL.le
        _ = L^4 := by ring
    have hA : D ≤ ε * L := by
      dsimp [L]
      have hId : ε * (D / ε) = D := by field_simp [hε.ne']
      linarith
    exact hA.trans (mul_le_mul_of_nonneg_left hL4 hε.le)
  refine ⟨130 * (260 * L), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), hEv₁, hEv₂, hPos] with n hn hEv₁ hEv₂ hPos
  intro z hz he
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
  exact (mesh_cycle_bound p (by omega) z hp he (by positivity : 0 ≤ 260 * L)).trans
    (h.trans hChoose)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
