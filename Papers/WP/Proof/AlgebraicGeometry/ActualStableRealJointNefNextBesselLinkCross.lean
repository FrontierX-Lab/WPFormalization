import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselLinkUpper
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselLowLaw
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossRows

/-! Cross-row upper bound, with a direct two-term argument in genus two. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

open WP.External Progression
variable (P : PsiTheory) {g m k i : ℕ}
local notation "U₀" => PowerSeries.mk (row P g)

theorem actual_upper (hg : 2 ≤ g) (hm : m ≤ 3 * g - 4)
    (hb : Box P g 2 (-0.10) (if g = 2 then 1 / 3 else 0.24)) :
    cf m (K 0 * U₀) ≤ cf 0 (U₀) * (1 - (m : ℝ) / crossWA g) * T (crossWP g) m := by
  by_cases he : g = 2
  · rw [ite_eq_left he] at hb
    subst g
    apply W_upper hg hm
    apply low_law (by omega)
    · rw [coeff_mk]
      exact (row_positive P hg 0).le
    intro j hj
    obtain ⟨hl,hu⟩ := row_bounds P (m := j) hg (by omega) hb
    rw [coeff_mk] at hl hu ⊢
    constructor <;> linarith [row_positive P hg j]
  rw [ite_eq_right he] at hb
  exact (row_control P (m := m) hg (by omega) hb).W_upper hg hm
    (fun _ hj => Progression.W_coeff P hg (by omega)) (fun i j hij _ => row_mono P i j hij)

theorem cross_upper (hg : 2 ≤ g)
    (hb : Box P g 2 (-0.10) (if g = 2 then 1 / 3 else 0.24)) :
    CrossRow T (crossWP g) (crossWA g) (crossU g) (3 * g - 2) (Progression.W P g) := by
  intro i hi
  by_cases hh : i ≤ 3 * g - 2
  · refine ⟨Progression.W_nonneg P hg hh, fun _ => ⟨hh, ?_, ?_⟩⟩
    · have hm : ((3 * g - 2 - i : ℕ) : ℝ) + 4 ≤ 3 * (g : ℝ) :=
        by exact_mod_cast (show 3 * g - 2 - i + 4 ≤ 3 * g by omega)
      unfold crossWA
      linarith
    rw [row_W P (m := 3 * g - 2 - i) (by omega), ← row_base P hg]
    exact actual_upper P hg (by omega) hb
  have hz : Progression.W P g i = 0 := by
    unfold Progression.W F
    exact Finset.sum_eq_zero fun j _ => by rw [q_high P (by omega : 3 * g - 2 < i + j), mul_zero]
  exact ⟨hz.ge,fun hn => (hn hz).elim⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
