import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointClosedPencil

/-! The pointed fibre at zero angle defect is governed by string and dilaton. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory

open Polynomial Leading

namespace ClosedFibre

variable {g : ℕ} (h : WP.Stable g 0)

local notation "D" => cohomologyData g 1
local notation "B₀" => cohomologyData g 0
local notation "N" => WP.dimension g 0
local notation "α" => (2 * Real.pi ^ 2)

open WP.External.TopPairing

theorem pull_one (D₁ : DMClasses.{0} g 1) (p m : ℕ) :
    D₁.integral (@mixedPull 0 p m 0 D₁.Carrier D₁.ring D₁.kappa₁ D₁.psi) =
      D₁.integral ((D₁.kappa₁ - D₁.psi 0) ^ m * D₁.psi 0 ^ p) := by
  simp only [mixedPull,FullInclusion.product,Fin.prod_univ_succ,Collision.prepend,
    Fin.cons_zero,Finset.univ_eq_empty,Finset.prod_empty,mul_one]

theorem pull_pair (p m : ℕ) :
    actualPull h p m 0 = (D).integral (((D).kappa₁ - (D).psi 0) ^ m * (D).psi 0 ^ p) := by
  have h₁ := Collision.stable_succ h
  rw [← pull_one,cohomologyData_stable h₁]
  change _ = (stableData h₁).integral
    (@mixedPull 0 p m 0 _ (stableData h₁).ring (stableData h₁).kappa₁ (stableData h₁).psi)
  rw [stableData_integral,stableData_logarithmic,stableData_marked]
  rfl

theorem base_pair (m : ℕ) :
    actualMixed h m 0 = (B₀).integral ((B₀).kappa₁ ^ m) := by
  have e : mixedIntegral (B₀) m 0 = actualMixed h m 0 := by
    rw [cohomologyData_stable h]
    exact classesFromCusp_mixed _ _ _ _ _
  rw [← e,mixedIntegral]
  simp

include h in
theorem string (m : ℕ) :
    (D).integral (((D).kappa₁ - (D).psi 0) ^ m) = 0 := by
  have e := actualPull_string h m 0
  rw [pull_pair] at e
  simpa using e

include h in
theorem dilaton (m : ℕ) :
    (D).integral (((D).kappa₁ - (D).psi 0) ^ m * (D).psi 0) =
      (2 * (g : ℝ) - 2) * (B₀).integral ((B₀).kappa₁ ^ m) := by
  have e := actualPull_dilaton h m 0
  rw [pull_pair,base_pair] at e
  simpa using e

end ClosedFibre
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
