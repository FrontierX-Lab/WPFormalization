import Papers.WP.Proof.Geometry.ActualCompactConvexPolygonGenus
import Papers.WP.Proof.Geometry.CompactConvexVertexFiberAngleTotals
import Papers.WP.Proof.Geometry.CompactConvexNoParabolic

/-! Same-Q geometric genus, genuine singular Euler, actual area and certified absence of cusps. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable (hconv : GeodesicallyConvex C) (hI : (interior C).Nonempty)
variable (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C))

/-- This is the original singular Betti Euler, now identified by the proved geometric pair. -/
theorem compact_geometric_bettiEuler :
    RationalRelativeDisk.bettiEuler (Space Γ C) =
      (2 : ℤ) - 2 * (compactPolygonGenus Γ C hInv hc hconv hI hgeo hQ : ℤ) -
        (compactBoundaryCount Γ C : ℤ) :=
  (compactStandardPairModel Γ C hInv hc hconv hI hgeo hQ).singular_euler

/-- The previously proved same-Q area result forces strict geometric stability. -/
theorem compact_geometric_stability :
    2 < 2 * compactPolygonGenus Γ C hInv hc hconv hI hgeo hQ + compactBoundaryCount Γ C := by
  have he := compact_geometric_bettiEuler Γ C hInv hc hconv hI hgeo hQ
  have hn := compact_convex_bettiEuler_negative Γ C hI.choose hInv hc hconv
    hI.choose_spec hgeo hQ
  omega

include C hInv hconv hI hQ in
/-- The actual primitive parabolic cusp classes are empty by the compact displacement proof. -/
theorem compact_actual_cusp_classes_empty : IsEmpty
    (WP.Geometry.HyperbolicCusps.ParabolicCuspClass Γ) :=
  isEmpty_parabolicCuspClass Γ C hI.choose hInv hconv (interior_subset hI.choose_spec) hQ

/-- The number refers to the actual original parabolic conjugacy classes, not an arbitrary label. -/
def compactCuspCount : ℕ := Nat.card (WP.Geometry.HyperbolicCusps.ParabolicCuspClass Γ)

include C hInv hconv hI hQ in
/-- Zero is a consequence of actual compact no-parabolic, not a supplied cusp premise. -/
theorem compact_cusp_count_zero : compactCuspCount Γ = 0 := by
  have := compact_actual_cusp_classes_empty Γ C hInv hconv hI hQ
  exact Nat.card_of_isEmpty

/-- Natural negative Euler for the original interface; stability makes this subtraction exact. -/
def compactNegativeEuler : ℕ :=
  2 * compactPolygonGenus Γ C hInv hc hconv hI hgeo hQ + compactBoundaryCount Γ C - 2

theorem compact_negativeEuler_pos :
    0 < compactNegativeEuler Γ C hInv hc hconv hI hgeo hQ := by
  have hs := compact_geometric_stability Γ C hInv hc hconv hI hgeo hQ
  unfold compactNegativeEuler
  omega

/-- Exact natural arithmetic, with the actual cusp cardinal certified zero. -/
theorem compact_negativeEuler_eq :
    compactNegativeEuler Γ C hInv hc hconv hI hgeo hQ + 2 =
      2 * compactPolygonGenus Γ C hInv hc hconv hI hgeo hQ + compactCuspCount Γ +
        compactBoundaryCount Γ C := by
  rw [compact_cusp_count_zero Γ C hInv hconv hI hQ]
  have hs := compact_geometric_stability Γ C hInv hc hconv hI hgeo hQ
  unfold compactNegativeEuler
  omega

/-- The natural interface number is the negative of the same original integer singular Euler. -/
theorem compact_negativeEuler_int :
    (compactNegativeEuler Γ C hInv hc hconv hI hgeo hQ : ℤ) =
      -RationalRelativeDisk.bettiEuler (Space Γ C) := by
  have hs := compact_geometric_stability Γ C hInv hc hconv hI hgeo hQ
  have he := compact_geometric_bettiEuler Γ C hInv hc hconv hI hgeo hQ
  unfold compactNegativeEuler
  rw [Nat.cast_sub (by omega : 2 ≤
    2 * compactPolygonGenus Γ C hInv hc hconv hI hgeo hQ + compactBoundaryCount Γ C)]
  push_cast
  rw [he]
  ring

/-- Original canonical area, same actual quotient, geometric genus and genuine Euler. -/
theorem compact_geometric_gauss_bonnet :
    canonicalArea Γ C univ = ENNReal.ofReal
      (2 * Real.pi * (compactNegativeEuler Γ C hInv hc hconv hI hgeo hQ : ℝ)) := by
  rw [canonicalArea_eq_neg_two_pi_bettiEuler Γ C hI.choose hInv hc hconv
    hI.choose_spec hgeo hQ]
  apply congrArg ENNReal.ofReal
  have hn : (compactNegativeEuler Γ C hInv hc hconv hI hgeo hQ : ℝ) =
      -(RationalRelativeDisk.bettiEuler (Space Γ C) : ℝ) := by
    exact_mod_cast compact_negativeEuler_int Γ C hInv hc hconv hI hgeo hQ
  rw [hn]
  ring

end WP.Geometry.HyperbolicModel.ConvexDomain
