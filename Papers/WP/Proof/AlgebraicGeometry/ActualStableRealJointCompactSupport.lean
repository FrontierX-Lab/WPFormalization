import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCompact

/-! The determinant and cotangent intersection pairing itself has the top-degree support law. -/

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

set_option synthInstance.maxHeartbeats 120000 in
-- The grading and quotient instances are read on all summands at once.
theorem compactMixed_support (h : CompactSpace (domains hr).Orbits) (m : ℕ) (d : Fin n → ℕ)
    (hd : m + ∑ i, d i ≠ WP.dimension g n) :
    compactMixed hr h m d = 0 := by
  let C := (charts hr).C
  let _ : ∀ k, AddCommMonoid (C.evenClass k) := fun k =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * k)))
  let _ : ∀ k, Module ℝ (C.evenClass k) := fun k =>
    inferInstanceAs (Module ℝ (C.closedFormQuotient (2 * k)))
  let _ : DirectSum.GCommRing C.evenClass := C.evenClassGCommRing
  let _ : DirectSum.GCommSemiring C.evenClass := (C.evenClassGCommRing).toGCommSemiring
  exact evenCohomology_topDegree_support (k := m) C.evenClass
    (topPair hr h) (logarithmic hr) (psi hr) d hd

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
