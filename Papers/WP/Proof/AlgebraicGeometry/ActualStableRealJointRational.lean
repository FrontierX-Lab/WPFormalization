import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLowPairing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealRationalReduction

/-! Actual logarithmic and marked intersections for all stable genus-zero curves. -/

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

variable (r : 2 < 2 * 0 + n)

theorem rational_compact : CompactSpace (domains r).Orbits :=
  compact r (rational_valuative n)

def rationalPair : Top r →ₗ[ℝ] ℝ := fundamental r (rational_valuative n)

def rationalIntegral : Carrier r →ₗ[ℝ] ℝ := integrate r (rational_valuative n)

/-- No WP or compactness input is needed to integrate this mixed monomial. -/
def rationalMixed (m : ℕ) (d : Fin n → ℕ) : ℝ :=
  mixed r (rational_valuative n) m d

theorem rational_pair_independent {N : ℕ} (U : (domains r).FiniteCover N) :
    rationalPair r = U.pair (comparisons r) :=
  fundamental_eq r (rational_valuative n) U

theorem rational_mixed_support (m : ℕ) (d : Fin n → ℕ)
    (hd : m + ∑ i, d i ≠ WP.dimension 0 n) :
    rationalMixed r m d = 0 :=
  mixed_support r (rational_valuative n) m d hd

theorem rational_support (m : ℕ) (d : Fin n → ℕ) (hd : m + ∑ i, d i ≠ n - 3) :
    rationalMixed r m d = 0 := by
  apply rational_mixed_support
  simpa [WP.dimension] using hd

theorem rational_realized (ω : DegreeTwo r) (hw : ω = (2 * Real.pi ^ 2) • logarithmic r)
    (m : ℕ) (d : Fin n → ℕ) :
    WP.External.mixedIntegral (realized r (rational_valuative n) ω hw) m d =
      rationalMixed r m d :=
  realized_mixed r (rational_valuative n) ω hw m d

local notation "r₀" => (show 2 < 2 * 0 + 3 from by decide)

theorem rational_trinion (m : ℕ) (d : Fin 3 → ℕ) :
    rationalMixed r₀ m d = if m + ∑ i, d i = 0 then 1 else 0 :=
  trinion_mixed m d

theorem rational_normalized : rationalMixed r₀ 0 0 = 1 := trinion_normalized

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
