import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealRationalReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFundamentalPairing

/-! Unconditional fundamental and marked cotangent integrals in all stable genus zero. -/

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
variable (hr : 2 < 2 * 0 + n)

theorem rational_compact :
    CompactSpace (pieces (families hr) (WP.dimension 0 n)).Orbits :=
  compact_of_valuative hr _ (rational_valuative n)

def rationalPair : Top hr →ₗ[ℝ] ℝ := fundamental hr (rational_valuative n)

def rationalIntegral : Carrier hr →ₗ[ℝ] ℝ := integrate hr (rational_valuative n)

def rationalPsi (d : Fin n → ℕ) : ℝ :=
  letI : ∀ k, AddCommGroup ((charts hr).C.evenClass k) := fun k =>
    inferInstanceAs (AddCommGroup ((charts hr).C.closedFormQuotient (2 * k)))
  letI : CommRing (Carrier hr) := ring hr
  rationalIntegral hr (∏ i, (marked hr i) ^ d i)

theorem rational_pair_independent {N : ℕ}
    (U : (pieces (families hr) (WP.dimension 0 n)).FiniteCover N) :
    rationalPair hr = U.pair ((pieces (families hr) (WP.dimension 0 n)).pairs (atlas hr) hr) := by
  let P := pieces (families hr) (WP.dimension 0 n)
  let R := P.pairs (atlas hr) hr
  let _ := rational_compact hr
  exact U.pair_eq R (Pieces.compactCover R)

theorem rational_psi_eq (κ ω : DegreeTwo hr) (hw : ω = (2 * Real.pi ^ 2) • κ) (d : Fin n → ℕ) :
    WP.External.mixedIntegral (realized hr (rational_valuative n) κ ω hw) 0 d =
      rationalPsi hr d := by
  rw [WP.External.mixedIntegral, pow_zero, one_mul]
  rfl

open scoped DirectSum

theorem rational_psi_support (d : Fin n → ℕ) (hd : ∑ i, d i ≠ WP.dimension 0 n) :
    rationalPsi hr d = 0 := by
  let C := (charts hr).C
  let _ : ∀ k, AddCommGroup (C.evenClass k) := fun k =>
    inferInstanceAs (AddCommGroup (C.closedFormQuotient (2 * k)))
  let _ : ∀ k, AddCommMonoid (C.evenClass k) := fun k =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * k)))
  let _ : ∀ k, Module ℝ (C.evenClass k) := fun k =>
    inferInstanceAs (Module ℝ (C.closedFormQuotient (2 * k)))
  let _ : DirectSum.GCommRing C.evenClass := C.evenClassGCommRing
  let _ : DirectSum.GCommSemiring C.evenClass := (C.evenClassGCommRing).toGCommSemiring
  have h := evenCohomology_topDegree_support (k := 0) C.evenClass (rationalPair hr)
    (psi hr ⟨0, by omega⟩) (psi hr) d (by rwa [Nat.zero_add])
  rw [pow_zero, one_mul] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal
