import Papers.WP.Proof.External.Classical.ActualRelabellingByMarkedCharts

/-! Geometric tests for the products of divisor classes with section corrections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped DirectSum

namespace WP.Geometry.Cohomology.OpenComplexLineConnection

variable {I A : Type} {d : ℕ} {C : OpenSmoothChartArrows I A (RealChartPoint d)}
    {L M : OpenComplexLineFrames C}

def inEvenRing (D : OpenComplexLineConnection C L) : C.evenCohomologyRing :=
  DirectSum.of C.evenClass 1 D.firstChernQuotient

set_option synthInstance.maxHeartbeats 160000 in
-- Use the quotient-module structures on every homogeneous summand.
set_option maxHeartbeats 1800000 in
-- The graded product transports the wedge along the equality of twice the degrees.
theorem mul_zero_of_disjoint_curvatures (D : OpenComplexLineConnection C L)
    (E : OpenComplexLineConnection C M)
    (h : ∀ i x, x ∈ C.chart i → D.curvature.val i x = 0 ∨ E.curvature.val i x = 0) :
    D.inEvenRing * E.inEvenRing = 0 := by
  let _ : ∀ i, AddCommMonoid (C.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * i)))
  let _ : DirectSum.GCommRing C.evenClass := C.evenClassGCommRing
  let _ : DirectSum.GCommSemiring C.evenClass := (C.evenClassGCommRing).toGCommSemiring
  let α : C.closedForms 2 := ⟨D.curvature, D.differential_curvature⟩
  let β : C.closedForms 2 := ⟨E.curvature, E.differential_curvature⟩
  have hw : C.closedWedge 2 2 α β = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext i x
    change actualRealContinuousWedge 2 2 (D.curvature.val i x) (E.curvature.val i x) = 0
    by_cases hx : x ∈ C.chart i
    · rcases h i x hx with hl | hr
      · rw [hl, map_zero]
        rfl
      · rw [hr, map_zero]
    · rw [E.curvature.property.2.1 i x hx, map_zero]
  unfold inEvenRing
  rw [DirectSum.of_mul_of]
  change DirectSum.of C.evenClass 2 ((C.exactForms 4).mkQ (C.closedWedge 2 2 α β)) = 0
  rw [hw, map_zero, map_zero]

/-- The bundle classes may use other connections. Only the chosen representatives
for checking the product need disjoint curvature. -/
theorem mul_zero_of_separate_representatives (D : OpenComplexLineConnection C L)
    (E : OpenComplexLineConnection C M) (D' : OpenComplexLineConnection C L)
    (E' : OpenComplexLineConnection C M)
    (h : ∀ i x, x ∈ C.chart i → D'.curvature.val i x = 0 ∨ E'.curvature.val i x = 0) :
    D.inEvenRing * E.inEvenRing = 0 := by
  unfold inEvenRing
  rw [D.firstChernQuotient_eq D', E.firstChernQuotient_eq E']
  exact D'.mul_zero_of_disjoint_curvatures E' h

end WP.Geometry.Cohomology.OpenComplexLineConnection
