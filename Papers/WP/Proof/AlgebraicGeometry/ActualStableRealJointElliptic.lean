import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCompactSupport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealDenseSmooth

/-! Actual logarithmic and marked intersections for all stable genus-one curves. -/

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

variable (r : 2 < 2 * 1 + n)

theorem elliptic_compact : CompactSpace (domains r).Orbits :=
  compact_genus_le_one r (domains r) (comparisons r) (by decide)

def ellipticPair : Top r →ₗ[ℝ] ℝ := topPair r (elliptic_compact r)

def ellipticIntegral : Carrier r →ₗ[ℝ] ℝ := integrateOfCompact r (elliptic_compact r)

/-- No WP or compactness input is needed to integrate this mixed monomial. -/
def ellipticMixed (m : ℕ) (d : Fin n → ℕ) : ℝ :=
  compactMixed r (elliptic_compact r) m d

theorem elliptic_pair_independent {N : ℕ} (U : (domains r).FiniteCover N) :
    ellipticPair r = U.pair (comparisons r) :=
  topPair_eq r (elliptic_compact r) U

theorem elliptic_mixed_support (m : ℕ) (d : Fin n → ℕ)
    (hd : m + ∑ i, d i ≠ WP.dimension 1 n) :
    ellipticMixed r m d = 0 :=
  compactMixed_support r (elliptic_compact r) m d hd

theorem elliptic_support (m : ℕ) (d : Fin n → ℕ) (hd : m + ∑ i, d i ≠ n) :
    ellipticMixed r m d = 0 := by
  apply elliptic_mixed_support
  simpa [WP.dimension, Nat.add_comm] using hd

theorem elliptic_realized (ω : DegreeTwo r) (hw : ω = (2 * Real.pi ^ 2) • logarithmic r)
    (m : ℕ) (d : Fin n → ℕ) :
    WP.External.mixedIntegral (realizedOfCompact r (elliptic_compact r) ω hw) m d =
      ellipticMixed r m d :=
  realizedOfCompact_mixed r (elliptic_compact r) ω hw m d

local notation "r₁" => (show 2 < 2 * 1 + 1 from by decide)

theorem elliptic_one (m : ℕ) (d : Fin 1 → ℕ) :
    ellipticMixed r₁ m d = lowMixed r₁ (by decide) m d := rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
