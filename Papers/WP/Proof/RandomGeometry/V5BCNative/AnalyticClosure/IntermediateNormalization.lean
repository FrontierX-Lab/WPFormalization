import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticClosure.BadTransportNumeric
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The literal intermediate size, distance and area normalizations in Y.7. -/
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace WP.V5.Brownian.AnalyticClosure

/-- Both of the original finite-surface normalizing ratios in Y.7, with the
same ceiling, the hyperbolic area `2π(mL−1)`, and the same `vWP`. -/
theorem actual_intermediate_distance_and_area_normalization (R α : ℝ) (hR : 0 < R) (hα : 0 < α) :
    Tendsto (fun L : ℝ => ((intermediateSize R α L : ℝ) ^ (1/4 : ℝ))/L) atTop (𝓝 (R/α)) ∧
    Tendsto (fun L : ℝ => 2*Real.pi*((intermediateSize R α L : ℝ)-1)/(vWP*L^4))
      atTop (𝓝 ((cWP*R/α)^4)) := by
  let a := R / α
  let g (L : ℝ) := (intermediateSize R α L : ℝ) / L^4
  have ha : 0 < a := div_pos hR hα
  have hInv : Tendsto (fun L : ℝ => (L^4)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0))
  have hAt : ∀ᶠ L : ℝ in atTop, 0 < L := eventually_gt_atTop 0
  have hBounds : ∀ᶠ L : ℝ in atTop, a^4 ≤ g L ∧ g L ≤ a^4 + (L^4)⁻¹ := by
    filter_upwards [hAt] with L hL
    let u := (R*L/α)^4
    have hu : u = a^4 * L^4 := by dsimp [u,a]; ring
    have hLow : u ≤ (intermediateSize R α L : ℝ) := Nat.le_ceil u
    have hUp : (intermediateSize R α L : ℝ) ≤ u+1 :=
      (Nat.ceil_lt_add_one (show 0 ≤ u from by dsimp [u]; positivity)).le
    have hden : 0 < L^4 := pow_pos hL 4
    refine ⟨(le_div_iff₀ hden).mpr (hu ▸ hLow), (div_le_iff₀ hden).mpr ?_⟩
    calc
      _ ≤ a^4*L^4+1 := hu ▸ hUp
      _ = _ := by field_simp [hden.ne']
  have hUp : Tendsto (fun L : ℝ => a^4 + (L^4)⁻¹) atTop (𝓝 (a^4)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hInv
  have hG : Tendsto g atTop (𝓝 (a^4)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
      (hBounds.mono fun _ h => h.1) (hBounds.mono fun _ h => h.2)
  constructor
  · have hRpow : Tendsto (fun L => (g L)^(1/4:ℝ)) atTop (𝓝 a) := by
      convert hG.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1/4)) using 1
      rw [←Real.rpow_natCast_mul ha.le]
      norm_num
    apply hRpow.congr'
    filter_upwards [hAt] with L hL
    dsimp only [g]
    rw [Real.div_rpow (Nat.cast_nonneg _) (pow_nonneg hL.le _),←Real.rpow_natCast_mul hL.le]
    norm_num
  · have hv : (2*Real.pi)/vWP = cWP^4 := by
      unfold vWP
      field_simp [Real.pi_ne_zero, actual_cWP_pos.ne']
    have hm : Tendsto (fun L : ℝ => cWP^4 * (g L - (L^4)⁻¹)) atTop (𝓝 ((cWP * R / α)^4)) := by
      have hh := (hG.sub hInv).const_mul (cWP^4)
      convert hh using 2
      dsimp only [a]
      ring
    apply hm.congr'
    filter_upwards [hAt] with L hL
    dsimp only [g]
    rw [←hv]
    ring

end WP.V5.Brownian.AnalyticClosure
