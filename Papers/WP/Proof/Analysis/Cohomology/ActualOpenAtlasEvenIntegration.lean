import Papers.WP.Proof.Analysis.Cohomology.ActualEvenCohomologyTopDegreeSupport
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasEvenCohomologyRing
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasCohomologyDimension
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasTopIntegral
import Papers.WP.Proof.External.IntersectionTheory

/-! The integral of the actual even cohomology uses only the top summand.
Closed geometric representatives determine the distinguished degree-two classes. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators DirectSum

namespace WP.Geometry.Cohomology.OpenSmoothChartArrows

variable {ι A : Type} {d : ℕ} (C : OpenSmoothChartArrows ι A (Fin d → ℝ))

/-- A linear form pairing that annihilates genuine boundaries descends to the
actual quotient of closed forms. This includes degree zero. -/
def integrateQuotient (n : ℕ) (I : C.forms n →ₗ[ℝ] ℝ)
    (hI : C.exactForms n ≤ LinearMap.ker (I.comp (C.closedForms n).subtype)) :
    C.closedFormQuotient n →ₗ[ℝ] ℝ :=
  (C.exactForms n).liftQ (I.comp (C.closedForms n).subtype) hI

theorem integrateQuotient_mk {n : ℕ} (I : C.forms n →ₗ[ℝ] ℝ)
    (hI : C.exactForms n ≤ LinearMap.ker (I.comp (C.closedForms n).subtype))
    (z : C.closedForms n) : C.integrateQuotient n I hI ((C.exactForms n).mkQ z) = I z.val := rfl

/-- The actual Stokes identity is exactly the condition needed to descend in
positive degree. -/
theorem exactForms_le_ker_integral_succ {n : ℕ} (I : C.forms (n + 1) →ₗ[ℝ] ℝ)
    (hStokes : ∀ α, I (C.differential n α) = 0) :
    C.exactForms (n + 1) ≤ LinearMap.ker (I.comp (C.closedForms (n + 1)).subtype) := by
  rw [C.exactForms_succ]
  rintro _ ⟨α, rfl⟩
  exact hStokes α

/-- No form is a nonzero boundary in de Rham degree zero. -/
theorem exactForms_le_ker_integral_zero (I : C.forms 0 →ₗ[ℝ] ℝ) :
    C.exactForms 0 ≤ LinearMap.ker (I.comp (C.closedForms 0).subtype) := by
  rw [C.exactForms_zero]
  exact bot_le

/-- The even algebra pairing is obtained by selecting the chosen top summand. -/
def integrateEven (n : ℕ) (I : C.evenClass n →ₗ[ℝ] ℝ) :
    C.evenCohomologyRing →ₗ[ℝ] ℝ :=
  I.comp (DirectSum.component ℝ ℕ C.evenClass n)

/-- An even summand above the chart dimension consists of the zero class. -/
theorem evenClass_subsingleton {n : ℕ} (h : Module.finrank ℝ (Fin d → ℝ) < 2 * n) :
    Subsingleton (C.evenClass n) := by
  have hClosed (z : C.closedForms (2 * n)) : z = 0 :=
    Subtype.ext (C.forms_eq_zero_of_finrank_lt h z.val)
  refine ⟨fun a b => Submodule.Quotient.induction_on (C.exactForms (2 * n)) a ?_⟩
  intro a'
  refine Submodule.Quotient.induction_on (C.exactForms (2 * n)) b ?_
  intro b'
  exact congrArg (C.exactForms (2 * n)).mkQ ((hClosed a').trans (hClosed b').symm)

set_option synthInstance.maxHeartbeats 120000 in
-- The graded-ring instances unfold the closed-form quotient in every summand.
/-- Form the intersection interface from the actual even algebra, the integrated
fundamental pairing, and the geometric degree-two relation. -/
def actualDMClasses {g n : ℕ}
    (I : C.evenClass (WP.dimension g n) →ₗ[ℝ] ℝ)
    (κ ω : C.evenClass 1) (ψ : Fin n → C.evenClass 1)
    (hWolpert : ω = (2 * Real.pi ^ 2) • κ) : WP.External.DMClasses.{0} g n where
  Carrier := C.evenCohomologyRing
  ring := C.evenCohomologyCommRing
  algebra := C.evenCohomologyAlgebra
  psi i := DirectSum.of C.evenClass 1 (ψ i)
  kappa₁ := DirectSum.of C.evenClass 1 κ
  wpClass := DirectSum.of C.evenClass 1 ω
  integral := C.integrateEven (WP.dimension g n) I
  wolpert := by
    change (DirectSum.lof ℝ ℕ C.evenClass 1) ω =
      (2 * Real.pi ^ 2) • (DirectSum.lof ℝ ℕ C.evenClass 1) κ
    rw [hWolpert, map_smul]
  dimension_vanish m exponents h := by
    let _ : ∀ k, AddCommMonoid (C.evenClass k) := fun k =>
      inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * k)))
    let _ : ∀ k, Module ℝ (C.evenClass k) := fun k =>
      inferInstanceAs (Module ℝ (C.closedFormQuotient (2 * k)))
    let _ : DirectSum.GCommRing C.evenClass := C.evenClassGCommRing
    let _ : DirectSum.GCommSemiring C.evenClass := (C.evenClassGCommRing).toGCommSemiring
    exact evenCohomology_topDegree_support (k := m) C.evenClass I κ ψ exponents h

end WP.Geometry.Cohomology.OpenSmoothChartArrows

namespace WP.Geometry.Cohomology.OpenAtlasIntegralCutoff

variable {ι A : Type} [Fintype ι] {n : ℕ}
  {C : OpenSmoothChartArrows ι A (RealChartPoint (2 * n))}

/-- Integrate the actual top-degree cohomology class by the normalized sum
of integrals on the finite quotient charts. -/
def cohomologyTopIntegral (P : OpenAtlasIntegralCutoff C)
    (G : ι → Type) [∀ i, Fintype (G i)]
    (hStokes : C.exactForms (2 * n) ≤
      LinearMap.ker ((P.topIntegral G).comp (C.closedForms (2 * n)).subtype)) :
    C.evenClass n →ₗ[ℝ] ℝ := C.integrateQuotient (2 * n) (P.topIntegral G) hStokes

/-- The quotient integration has the original chart value on every top form. -/
theorem cohomologyTopIntegral_mk (P : OpenAtlasIntegralCutoff C)
    (G : ι → Type) [∀ i, Fintype (G i)]
    (hStokes : C.exactForms (2 * n) ≤
      LinearMap.ker ((P.topIntegral G).comp (C.closedForms (2 * n)).subtype))
    (z : C.closedForms (2 * n)) :
    P.cohomologyTopIntegral G hStokes ((C.exactForms (2 * n)).mkQ z) =
      P.topIntegral G z.val := rfl

end WP.Geometry.Cohomology.OpenAtlasIntegralCutoff
