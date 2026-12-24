import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasEvenIntegration
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealCohomology

/-! The actual stable even cohomology ring and its marked classes in the intersection interface. -/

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

open scoped DirectSum

abbrev Carrier (hr : 2 < 2 * g + n) := (charts hr).C.evenCohomologyRing

abbrev ring (hr : 2 < 2 * g + n) : CommRing (Carrier hr) :=
  (charts hr).C.evenCohomologyCommRing

abbrev algebra (hr : 2 < 2 * g + n) :
    letI := ring hr
    Algebra ℝ (Carrier hr) := (charts hr).C.evenCohomologyAlgebra

def marked (hr : 2 < 2 * g + n) (i : Fin n) : Carrier hr :=
  DirectSum.of (charts hr).C.evenClass 1 (psi hr i)

abbrev Top (hr : 2 < 2 * g + n) := (charts hr).C.evenClass (WP.dimension g n)
abbrev DegreeTwo (hr : 2 < 2 * g + n) := (charts hr).C.evenClass 1

variable (I : Top hr →ₗ[ℝ] ℝ) (κ ω : DegreeTwo hr) (h : ω = (2 * Real.pi ^ 2) • κ)

def classes : WP.External.DMClasses.{0} g n :=
  (charts hr).C.actualDMClasses I κ ω (psi hr) h

theorem classes_carrier : (classes hr I κ ω h).Carrier = Carrier hr := rfl

theorem classes_marked (i : Fin n) : (classes hr I κ ω h).psi i = marked hr i := rfl

theorem classes_integral (z : Carrier hr) :
    (classes hr I κ ω h).integral z = I (DirectSum.component ℝ ℕ
      (charts hr).C.evenClass (WP.dimension g n) z) := rfl

theorem degree_support (m : ℕ) (d : Fin n → ℕ) (hd : m + ∑ i, d i ≠ WP.dimension g n) :
    WP.External.mixedIntegral (classes hr I κ ω h) m d = 0 :=
  (classes hr I κ ω h).dimension_vanish m d hd

end WP.AlgebraicGeometry.MarkedCurves.StableReal
