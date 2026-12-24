import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealCompactCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedFundamentalIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealIntersection

/-! A top pairing from the valuative existence condition on the original chart system. -/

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

variable (h : Valuative g n)

def fundamental (h : Valuative g n) : Top hr →ₗ[ℝ] ℝ := by
  let _ := compact_of_valuative hr (pieces (families hr) (WP.dimension g n)) h
  exact fundamentalIntegral (atlas hr) hr

def integrate (h : Valuative g n) : Carrier hr →ₗ[ℝ] ℝ :=
  (charts hr).C.integrateEven (WP.dimension g n) (fundamental hr h)

variable (κ ω : DegreeTwo hr) (hw : ω = (2 * Real.pi ^ 2) • κ)

def realized : WP.External.DMClasses.{0} g n :=
  classes hr (fundamental hr h) κ ω hw

theorem realized_integral : (realized hr h κ ω hw).integral = integrate hr h := rfl

theorem realized_psi (i : Fin n) : (realized hr h κ ω hw).psi i = marked hr i := rfl

theorem realized_support (m : ℕ) (d : Fin n → ℕ) (hd : m + ∑ i, d i ≠ WP.dimension g n) :
    WP.External.mixedIntegral (realized hr h κ ω hw) m d = 0 :=
  degree_support hr (fundamental hr h) κ ω hw m d hd


end WP.AlgebraicGeometry.MarkedCurves.StableReal
