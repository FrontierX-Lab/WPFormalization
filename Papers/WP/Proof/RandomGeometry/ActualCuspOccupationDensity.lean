import Papers.WP.Proof.Geometry.ActualCuspOccupationEvent

/-! The deterministic higher-genus density limit in (20.5). The random
local-law step can identify this limit once the root event is transferred. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.RandomGeometry

open Filter
open scoped _root_.Topology

/-- The exact uniform-area cusp fraction has the printed density limit
whenever the cusp to genus ratio converges to a finite nonnegative number. -/
theorem cusp_occupation_finite_density_limit
    (genus cusps : ℕ → ℕ) (b lambda : ℝ) (hlambda : 0 ≤ lambda)
    (hg : Tendsto genus atTop atTop)
    (hn : Tendsto (fun j => (cusps j : ℝ) / (genus j : ℝ)) atTop (𝓝 lambda)) :
    Tendsto (fun j => b * (cusps j : ℝ) /
      (2 * Real.pi * (2 * (genus j : ℝ) + (cusps j : ℝ) - 2))) atTop
      (𝓝 (b * lambda / (2 * Real.pi * (2 + lambda)))) := by
  have hgR : Tendsto (fun j => (genus j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hg
  have hInv : Tendsto (fun j => ((genus j : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hgR
  have hSub : Tendsto (fun j => 2 / (genus j : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul (2 : ℝ)
  have hSum : Tendsto (fun j => 2 + (cusps j : ℝ) / (genus j : ℝ) -
      2 / (genus j : ℝ)) atTop (𝓝 (2 + lambda)) := by
    simpa only [sub_zero] using (hn.const_add (2 : ℝ)).sub hSub
  have hD : 2 * Real.pi * (2 + lambda) ≠ 0 := by positivity
  have hh := (hn.const_mul b).div (hSum.const_mul (2 * Real.pi)) hD
  apply hh.congr'
  filter_upwards [hg.eventually_ge_atTop 2] with j hj
  have hgj : 2 ≤ (genus j : ℝ) := by exact_mod_cast hj
  have hp : 0 < (genus j : ℝ) := by linarith
  have hs : 0 < 2 * (genus j : ℝ) + (cusps j : ℝ) - 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (cusps j)]
  have hs' : 0 < 2 + (cusps j : ℝ) / (genus j : ℝ) - 2 / (genus j : ℝ) := by
    have he : 2 + (cusps j : ℝ) / (genus j : ℝ) - 2 / (genus j : ℝ) =
        (2 * (genus j : ℝ) + (cusps j : ℝ) - 2) / (genus j : ℝ) := by
      field_simp [hp.ne']
    rw [he]
    exact div_pos hs hp
  change (b * ((cusps j : ℝ) / (genus j : ℝ))) /
    (2 * Real.pi * (2 + (cusps j : ℝ) / (genus j : ℝ) - 2 / (genus j : ℝ))) =
    b * (cusps j : ℝ) / (2 * Real.pi * (2 * (genus j : ℝ) + (cusps j : ℝ) - 2))
  field_simp [hp.ne', hs.ne', hs'.ne', Real.pi_ne_zero]

/-- At the planar density endpoint, normalize by the number of cusps.
This also covers the exact genus-zero sequence of finite WP spheres. -/
theorem cusp_occupation_infinite_density_limit
    (genus cusps : ℕ → ℕ) (b : ℝ)
    (hn : Tendsto cusps atTop atTop)
    (hg : Tendsto (fun j => (genus j : ℝ) / (cusps j : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => b * (cusps j : ℝ) /
      (2 * Real.pi * (2 * (genus j : ℝ) + (cusps j : ℝ) - 2))) atTop
      (𝓝 (b / (2 * Real.pi))) := by
  have hnR : Tendsto (fun j => (cusps j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hInv : Tendsto (fun j => ((cusps j : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnR
  have hSub : Tendsto (fun j => 2 / (cusps j : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul (2 : ℝ)
  have hSum : Tendsto (fun j => 2 * ((genus j : ℝ) / (cusps j : ℝ)) + 1 -
      2 / (cusps j : ℝ)) atTop (𝓝 1) := by
    simpa only [mul_zero, zero_add, sub_zero] using ((hg.const_mul (2 : ℝ)).add_const 1).sub hSub
  have hD : 2 * Real.pi * (1 : ℝ) ≠ 0 := by positivity
  have hB : Tendsto (fun _ : ℕ => b) atTop (𝓝 b) := tendsto_const_nhds
  have hh := hB.div
    (hSum.const_mul (2 * Real.pi)) hD
  simp only [mul_one] at hh
  apply hh.congr'
  filter_upwards [hn.eventually_ge_atTop 3] with j hj
  have hnj : 3 ≤ (cusps j : ℝ) := by exact_mod_cast hj
  have hp : 0 < (cusps j : ℝ) := by linarith
  have hs : 0 < 2 * (genus j : ℝ) + (cusps j : ℝ) - 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (genus j)]
  have he : 2 * ((genus j : ℝ) / (cusps j : ℝ)) + 1 - 2 / (cusps j : ℝ) =
      (2 * (genus j : ℝ) + (cusps j : ℝ) - 2) / (cusps j : ℝ) := by
    field_simp [hp.ne']
  change b / (2 * Real.pi * (2 * ((genus j : ℝ) / (cusps j : ℝ)) + 1 - 2 / (cusps j : ℝ))) =
    b * (cusps j : ℝ) / (2 * Real.pi * (2 * (genus j : ℝ) + (cusps j : ℝ) - 2))
  rw [he]
  field_simp [hp.ne', hs.ne', Real.pi_ne_zero]

end WP.V5.RandomGeometry
