import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselProjectedScale
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropDeltaBounds

/-! Transfer the proved coefficient bounds to the actual one-point row. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

open WP.External Progression
variable (P : PsiTheory) {g m k i : ℕ}
local notation "U₀" => PowerSeries.mk (row P g)

theorem row_base (hg : 2 ≤ g) : cf 0 (U₀) = crossU g := by
  have ht : deficit g [3 * g - 2] = 0 := by simp [deficit,dimension]
  have hk : kappaPsiSum P g [3 * g - 2] = pure P g [3 * g - 2] := by
    unfold kappaPsiSum
    generalize deficit g [3 * g - 2] = d at ht ⊢
    subst d
    simp [backgrounds_zero, backgroundDegrees]
  rw [coeff_mk, row, Nat.sub_zero, normalized_kappa_zero P g _
    (by simp [Stable]; omega) (by simp [dimension]), ht, pow_zero, one_mul,
    hk, WP.one_point P g (by omega)]
  simp only [crossU, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ring

theorem row_mono (i j : ℕ) (h : i ≤ j) :
    cf i (U₀) ≤ cf j (U₀) := by
  rw [coeff_mk, coeff_mk]
  exact row_grows P g h

theorem row_W (he : k + m = 3 * g - 2) : Progression.W P g k = cf m (K 0 * U₀) := by
  rw [W_act P he, act_eq]

theorem row_bounds {a b : ℝ} (hg : 2 ≤ g) (hm : k + m + 1 ≤ 3 * g - 2)
    (hb : Box P g k a b) :
    2 / 3 * a * cf m (U₀) ≤ cf m (deltaSeries g U₀) ∧
      cf m (deltaSeries g U₀) ≤ 2 / 3 * b * cf m (U₀) := by
  rw [coeff_mk]
  apply delta_bounds P (k := 3 * g - 2 - (m + 1)) hg (by omega)
  intro x y hx hy hz
  exact hb x y (by omega) hy hz

theorem row_control (hg : 2 ≤ g) (hm : k + m ≤ 3 * g - 2)
    (hb : Box P g k (-0.10) 0.24) : Controlled g (U₀) m := by
  intro j hj
  obtain ⟨hl,hu⟩ := row_bounds P (m := j) hg (by omega) hb
  constructor <;> linarith

theorem cross_lower (hg : 3 ≤ g) (hm : m ≤ 3 * g - 5)
    (hb : Box P g (3 * g - 2 - m) (-0.10) 0.24) :
    crossU g * crossShape T g m ≤ Progression.W P g (3 * g - 2 - m) := by
  have hh : 2 ≤ g := by omega
  have hc := row_control P (m := m) hh (by omega) hb
  rw [row_W P (m := m) (by omega), ← row_base P hh]
  exact hc.W_lower hh (by omega) (fun _ hj => Progression.W_coeff P hh (by omega))
    (fun i j hij _ => row_mono P i j hij)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
