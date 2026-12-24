import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetQuotient
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexEvenPullbackComponent

/-! The stable-curve projection pulls back even cohomology classes on the original chart rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff DirectSum

namespace LocalMap
variable {I J A B : Type} {d e : ℕ}
    {C : OpenSmoothChartArrows I A (Fin d → ℝ)}
    {D : OpenSmoothChartArrows J B (Fin e → ℝ)}
    (L : LocalMap C D)

set_option synthInstance.maxHeartbeats 160000 in
-- Coefficient modules on the graded direct sum are the even form quotients.
set_option maxHeartbeats 1750000 in
-- Identify the graded restriction on each actual quotient of closed forms.
theorem ring_bijective : Function.Bijective L.restrict.evenRingPullback := by
  constructor
  · intro x y h
    ext i
    change DirectSum.component ℝ ℕ C.evenClass i x = DirectSum.component ℝ ℕ C.evenClass i y
    apply (L.quotient_bijective (2 * i)).1
    rw [← L.restrict.pullbackEven_component,← L.restrict.pullbackEven_component]
    exact congrArg (DirectSum.component ℝ ℕ L.refined.evenClass i) h
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨s,rfl⟩ := hx
    obtain ⟨t,rfl⟩ := hy
    exact ⟨_,map_add _ s t⟩
  | of j a =>
    obtain ⟨b,hb⟩ := (L.quotient_bijective (2 * j)).2 a
    exact ⟨_, (L.restrict.evenRingPullback_of j b).trans
      (congrArg (DirectSum.of L.refined.evenClass j) hb)⟩

set_option synthInstance.maxHeartbeats 160000 in
-- Expand the graded structures of the chart cohomology rings.
set_option maxHeartbeats 1750000 in
-- Complete the comparison on the same summands.
def equiv : C.evenCohomologyRing ≃+* L.refined.evenCohomologyRing :=
  RingEquiv.ofBijective L.restrict.evenRingPullback L.ring_bijective

set_option synthInstance.maxHeartbeats 160000 in
-- Expand the graded structures of the chart cohomology rings.
set_option maxHeartbeats 1750000 in
-- Complete the comparison on the same summands.
/-- The pullback returns to the original source chart cohomology by the restriction isomorphism. -/
def pull : D.evenCohomologyRing →+* C.evenCohomologyRing :=
  L.equiv.symm.toRingHom.comp L.forget.evenRingPullback

set_option synthInstance.maxHeartbeats 160000 in
-- Expand the graded structures of the chart cohomology rings.
set_option maxHeartbeats 1750000 in
-- Complete the comparison on the same summands.
theorem pull_apply (a : D.evenCohomologyRing) :
    L.restrict.evenRingPullback (L.pull a) = L.forget.evenRingPullback a :=
  L.equiv.apply_symm_apply _

end LocalMap

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
