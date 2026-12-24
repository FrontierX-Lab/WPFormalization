import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealDenseSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFundamentalPairing

/-! Unconditional fundamental and marked cotangent integrals in all stable genus one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology
variable (hr : 2 < 2 * 1 + n)

theorem elliptic_orbits_compact :
    CompactSpace (pieces (families hr) (WP.dimension 1 n)).Orbits :=
  compact_genus_le_one hr _ ((pieces (families hr) (WP.dimension 1 n)).pairs (atlas hr) hr)
    (by decide)

def ellipticPair : Top hr →ₗ[ℝ] ℝ := by
  let P := pieces (families hr) (WP.dimension 1 n)
  let R := P.pairs (atlas hr) hr
  let _ := elliptic_orbits_compact hr
  exact (Pieces.compactCover R).pair R

def ellipticIntegral : Carrier hr →ₗ[ℝ] ℝ :=
  (charts hr).C.integrateEven (WP.dimension 1 n) (ellipticPair hr)

def ellipticPsi (d : Fin n → ℕ) : ℝ :=
  letI : ∀ k, AddCommGroup ((charts hr).C.evenClass k) := fun k =>
    inferInstanceAs (AddCommGroup ((charts hr).C.closedFormQuotient (2 * k)))
  letI : CommRing (Carrier hr) := ring hr
  ellipticIntegral hr (∏ i, (marked hr i) ^ d i)

theorem elliptic_pair_independent {N : ℕ}
    (U : (pieces (families hr) (WP.dimension 1 n)).FiniteCover N) :
    ellipticPair hr = U.pair ((pieces (families hr) (WP.dimension 1 n)).pairs (atlas hr) hr) := by
  let P := pieces (families hr) (WP.dimension 1 n)
  let R := P.pairs (atlas hr) hr
  let _ := elliptic_orbits_compact hr
  exact U.pair_eq R (Pieces.compactCover R)

theorem elliptic_integral_eq (v : Valuative 1 n) :
    ellipticIntegral hr = integrate hr v := rfl

open scoped DirectSum

theorem elliptic_psi_support (d : Fin n → ℕ) (hd : ∑ i, d i ≠ WP.dimension 1 n) :
    ellipticPsi hr d = 0 := by
  let C := (charts hr).C
  let _ : ∀ k, AddCommGroup (C.evenClass k) := fun k =>
    inferInstanceAs (AddCommGroup (C.closedFormQuotient (2 * k)))
  let _ : ∀ k, AddCommMonoid (C.evenClass k) := fun k =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * k)))
  let _ : ∀ k, Module ℝ (C.evenClass k) := fun k =>
    inferInstanceAs (Module ℝ (C.closedFormQuotient (2 * k)))
  let _ : DirectSum.GCommRing C.evenClass := C.evenClassGCommRing
  let _ : DirectSum.GCommSemiring C.evenClass := (C.evenClassGCommRing).toGCommSemiring
  have h := evenCohomology_topDegree_support (k := 0) C.evenClass (ellipticPair hr)
    (psi hr ⟨0, by omega⟩) (psi hr) d (by rwa [Nat.zero_add])
  rw [pow_zero, one_mul] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal
