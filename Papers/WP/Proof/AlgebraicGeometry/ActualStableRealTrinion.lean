import Papers.WP.Proof.AlgebraicGeometry.ActualComplexTrinionIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFundamentalPairing

/-! The valuative criterion and normalization of the pairing for three rational marks. -/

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
variable (hr : 2 < 2 * g + n)

theorem trinion_valuative : Valuative 0 3 := by
  intro V L _ _ _ _ _ _ _ _ D
  let B := originalRelativeTrinionStableFamily (Spec.algebraMap ℂ V)
  let f := Spec.algebraMap V L
  let a := actualStableTrinion_isTerminal (f ≫ Spec.algebraMap ℂ V)
  exact ⟨B,⟨a.from D ≫ inv (a.from (cartesianStableFamily B f))⟩⟩

local notation "r₀" => (show 2 < 2 * 0 + 3 from by decide)

set_option synthInstance.maxHeartbeats 120000 in
-- The even ring inherits the instances on the graded summands.
theorem trinion_integrate : integrate r₀ trinion_valuative 1 = 1 := by
  let _ := compact_of_valuative r₀ (pieces (families r₀) (WP.dimension 0 3)) trinion_valuative
  exact trinion_integral_one (atlas r₀)

variable (κ ω : DegreeTwo r₀) (hw : ω = (2 * Real.pi ^ 2) • κ)

theorem trinion_mixed (m : ℕ) (d : Fin 3 → ℕ) :
    WP.External.mixedIntegral (realized r₀ trinion_valuative κ ω hw) m d =
      if m + ∑ i, d i = 0 then 1 else 0 := by
  split
  next h =>
    obtain ⟨rfl, hs⟩ := Nat.add_eq_zero_iff.mp h
    have he (i : Fin 3) : d i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hs i (Finset.mem_univ i)
    simp only [WP.External.mixedIntegral, he, pow_zero, Finset.prod_const_one, one_mul]
    exact trinion_integrate
  next h => exact realized_support r₀ trinion_valuative κ ω hw m d h


end WP.AlgebraicGeometry.MarkedCurves.StableReal
