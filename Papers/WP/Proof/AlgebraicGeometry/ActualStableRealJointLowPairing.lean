import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedSupport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTrinion

/-! Joint logarithmic and marked integration in dimension at most one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

def lowMixed (hd : WP.dimension g n ≤ 1) : ℕ → (Fin n → ℕ) → ℝ :=
  mixed hr (low_valuative hr hd)

theorem low_support (hd : WP.dimension g n ≤ 1) (m : ℕ) (d : Fin n → ℕ)
    (h : m + ∑ i, d i ≠ WP.dimension g n) :
    lowMixed hr hd m d = 0 :=
  mixed_support hr _ m d h

def lowLogarithmicDegree (hd : WP.dimension g n ≤ 1) : ℝ :=
  integrate hr (low_valuative hr hd) (kappa₁ hr)

def lowPsiDegree (hd : WP.dimension g n ≤ 1) (i : Fin n) : ℝ :=
  integrate hr (low_valuative hr hd) (marked hr i)

local notation "r₀" => (show 2 < 2 * 0 + 3 from by decide)

theorem trinion_comparison (m : ℕ) (d : Fin 3 → ℕ) :
    lowMixed r₀ (by decide) m d = WP.External.mixedIntegral threePoint m d :=
  (trinion_mixed m d).trans (threePoint_mixed m d).symm

theorem trinion_normalized : lowMixed r₀ (by decide) 0 0 = 1 := by
  rw [trinion_comparison, threePoint_mixed]
  simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
