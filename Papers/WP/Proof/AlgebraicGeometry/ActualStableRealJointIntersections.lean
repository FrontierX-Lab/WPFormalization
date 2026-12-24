import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPairing

/-! The mixed pairing and its conditional comparison to a separately supplied WP class. -/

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

open scoped DirectSum

abbrev ring (hr : 2 < 2 * g + n) : CommRing (Carrier hr) :=
  (charts hr).C.evenCohomologyCommRing

abbrev algebra (hr : 2 < 2 * g + n) :
    letI := ring hr
    Algebra ℝ (Carrier hr) := (charts hr).C.evenCohomologyAlgebra

variable (h : Valuative g n)

private def monomial {A : Type} [CommRing A] (k : A) (p : Fin n → A)
    (m : ℕ) (d : Fin n → ℕ) : A := k ^ m * ∏ i, p i ^ d i

/-- Integration of the actual Chern classes requires no comparison with a WP form. -/
def mixed (h : Valuative g n) (m : ℕ) (d : Fin n → ℕ) : ℝ :=
  integrate hr h (@monomial n (Carrier hr) (ring hr) (kappa₁ hr) (marked hr) m d)

variable (ω : DegreeTwo hr) (hw : ω = (2 * Real.pi ^ 2) • logarithmic hr)

def realized : WP.External.DMClasses.{0} g n :=
  (charts hr).C.actualDMClasses (fundamental hr h) (logarithmic hr) ω (psi hr) hw

theorem realized_integral : (realized hr h ω hw).integral = integrate hr h := rfl

theorem realized_psi (i : Fin n) : (realized hr h ω hw).psi i = marked hr i := rfl

theorem realized_kappa : (realized hr h ω hw).kappa₁ = kappa₁ hr := rfl

theorem realized_wp : (realized hr h ω hw).wpClass =
    DirectSum.of (charts hr).C.evenClass 1 ω := rfl

theorem realized_mixed (m : ℕ) (d : Fin n → ℕ) :
    WP.External.mixedIntegral (realized hr h ω hw) m d = mixed hr h m d := rfl

theorem realized_support (m : ℕ) (d : Fin n → ℕ) (hd : m + ∑ i, d i ≠ WP.dimension g n) :
    WP.External.mixedIntegral (realized hr h ω hw) m d = 0 :=
  (realized hr h ω hw).dimension_vanish m d hd

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
