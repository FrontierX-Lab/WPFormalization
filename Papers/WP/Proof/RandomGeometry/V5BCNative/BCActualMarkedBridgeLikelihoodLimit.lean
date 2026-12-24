import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeConditioning

/-! A uniform local limit for the exact endpoint likelihood of the original bridge. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The true Gaussian density of the original two marked increments has a global positive bound. -/
theorem actualMarkedBridgeGaussianDensity_uniform_bound :
    ∃ G : ℝ, 0 < G ∧ ∀ u : ℝ × ℝ, |actualMarkedBridgeGaussianDensity u| ≤ G := by
  let A := actualBCMarkedProjectionVariance (1, 0)
  let D := actualBCMarkedCovarianceDeterminant
  let V := D / A
  let K := actualBCMarkedCrossCovariance / A
  let T := 2 * Real.pi * Real.sqrt D
  have hA : 0 < A := actualBCMarkedProjectionVariance_pos _ (Or.inl one_ne_zero)
  have hD : 0 < D := actualBCMarkedCovarianceDeterminant_pos
  have hV : 0 < V := div_pos hD hA
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨1 / T, one_div_pos.mpr hT, fun u => ?_⟩
  change |Real.exp (-u.1^2 / (2 * A) - (u.2 - K * u.1)^2 / (2 * V)) / T| ≤ 1 / T
  rw [abs_of_pos (div_pos (Real.exp_pos _) hT)]
  apply div_le_div_of_nonneg_right _ hT.le
  apply Real.exp_le_one_iff.mpr
  have h1 : 0 ≤ u.1^2 / (2 * A) := by positivity
  have h2 : 0 ≤ (u.2 - K * u.1)^2 / (2 * V) := by positivity
  rw [neg_div]
  linarith

private theorem quotient_error {a b x y c G e : ℝ} (hc : 0 < c) (hb : c ≤ b) (hy : c ≤ y)
    (hG : 0 ≤ G) (hx : |x| ≤ G) (ha : |a - x| ≤ e) (hd : |b - y| ≤ e) :
    |a / b - x / y| ≤ e * (1 / c + G / (c * c)) := by
  have hb' := hc.trans_le hb
  have hy' := hc.trans_le hy
  have he : 0 ≤ e := (abs_nonneg _).trans ha
  have hbY : c * c ≤ b * y := mul_le_mul hb hy hc.le hb'.le
  have hEq : a / b - x / y = (a - x) / b + x * ((y - b) / (b * y)) := by
    field_simp [hb'.ne', hy'.ne']
    ring
  have h1 : |a - x| / b ≤ e / c :=
    (div_le_div_of_nonneg_right ha hb'.le).trans (div_le_div_of_nonneg_left he hc hb)
  have h2 : |y - b| / (b * y) ≤ e / (c * c) := by
    rw [abs_sub_comm y b]
    exact (div_le_div_of_nonneg_right hd (mul_pos hb' hy').le).trans
      (div_le_div_of_nonneg_left he (mul_pos hc hc) hbY)
  rw [hEq]
  calc
    _ ≤ |(a - x) / b| + |x * ((y - b) / (b * y))| := abs_add_le _ _
    _ = |a - x| / b + |x| * (|y - b| / (b * y)) := by
      rw [abs_div, abs_mul, abs_div, abs_of_pos hb', abs_of_pos (mul_pos hb' hy')]
    _ ≤ e / c + G * (e / (c * c)) :=
      add_le_add h1 (mul_le_mul hx h2 (div_nonneg (abs_nonneg _) (mul_pos hb' hy').le) hG)
    _ = _ := by ring

/-- The likelihood weight of an original prefix approaches the two-coordinate
Gaussian likelihood uniformly in its lattice sum and compact full endpoints. -/
theorem actualMarkedBridge_likelihoodRatio_uniform_limit {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKne : K.Nonempty) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (m k : ℕ), N ≤ k → δ * ((m + k : ℕ) : ℝ) ≤ (k : ℝ) →
      ∀ (z w : ℤ × ℤ), actualMarkedBridgeScaledEndpoint (m + k) z ∈ K →
        |actualMarkedBridgePointMass k (z - w) / actualMarkedBridgePointMass (m + k) z -
          ((m + k : ℕ) : ℝ) / (k : ℝ) *
            (actualMarkedBridgeGaussianDensity (actualMarkedBridgeScaledEndpoint k (z - w)) /
              actualMarkedBridgeGaussianDensity (actualMarkedBridgeScaledEndpoint (m + k) z))| <
          ε := by
  obtain ⟨C, hC, hLower⟩ := actualMarkedBridge_pointMass_uniform_lower_on hK hKne
  obtain ⟨G, hG, hBound⟩ := actualMarkedBridgeGaussianDensity_uniform_bound
  let c := C / 2
  have hc : 0 < c := half_pos hC
  let L := 1 / c + G / (c * c)
  have hL : 0 < L := by dsimp [L]; positivity
  let e := min c (ε * δ / (2 * L))
  have he : 0 < e := lt_min hc (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((actualMarkedBridge_uniform_gaussian_limit e he).and hLower)
  refine ⟨max 1 N, ?_⟩
  intro m k hk hFrac z w hz
  have hk0 : 0 < k := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hk)
  have hkN : N ≤ k := (le_max_right _ _).trans hk
  have hnN : N ≤ m + k := hkN.trans (Nat.le_add_left k m)
  let n := m + k
  let a := (k : ℝ) * actualMarkedBridgePointMass k (z - w)
  let b := (n : ℝ) * actualMarkedBridgePointMass n z
  let x := actualMarkedBridgeGaussianDensity (actualMarkedBridgeScaledEndpoint k (z - w))
  let y := actualMarkedBridgeGaussianDensity (actualMarkedBridgeScaledEndpoint n z)
  have hab : |a - x| < e := (hN k hkN).1 (z - w)
  have hby : |b - y| < e := (hN n hnN).1 z
  have hb : C ≤ b := (hN n hnN).2 z hz
  have hbc : c ≤ b := (by dsimp [c]; linarith : c ≤ C).trans hb
  have hy : c ≤ y := by
    have h := (abs_lt.mp hby).2.trans_le (min_le_left _ _)
    dsimp [c] at h hb ⊢
    linarith
  have hErr : |a / b - x / y| ≤ e * L :=
    quotient_error hc hbc hy hG.le (hBound _) hab.le hby.le
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk0
  have hnR : 0 < (n : ℝ) := by
    exact_mod_cast hk0.trans_le (Nat.le_add_left k m)
  have hp : 0 < actualMarkedBridgePointMass n z := pos_of_mul_pos_right
    (show 0 < b from hc.trans_le hbc) hnR.le
  have hScale : (n : ℝ) / (k : ℝ) ≤ 1 / δ := by
    apply (div_le_div_iff₀ hkR hδ).mpr
    simpa only [one_mul, mul_comm (n : ℝ) δ, n] using hFrac
  have hChange : actualMarkedBridgePointMass k (z - w) / actualMarkedBridgePointMass n z =
      (n : ℝ) / (k : ℝ) * (a / b) := by
    dsimp [a, b]
    field_simp [hkR.ne', hnR.ne', hp.ne']
  change |actualMarkedBridgePointMass k (z - w) / actualMarkedBridgePointMass n z -
    (n : ℝ) / (k : ℝ) * (x / y)| < ε
  rw [hChange, ← mul_sub, abs_mul, abs_of_pos (div_pos hnR hkR)]
  calc
    _ ≤ (1 / δ) * (e * L) :=
      mul_le_mul hScale hErr (abs_nonneg _) (one_div_pos.mpr hδ).le
    _ ≤ (1 / δ) * ((ε * δ / (2 * L)) * L) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le) (one_div_pos.mpr hδ).le
    _ = ε / 2 := by field_simp [hδ.ne', hL.ne']
    _ < ε := half_lt_self hε

end WP.V5.Brownian.BC.OrdinaryOffspring
