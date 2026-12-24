import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeMarkedIdeal
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A complete presentation of the relations in the actual marked-node ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

private def deltaX : B[X][Y] := Polynomial.C (Polynomial.X - Polynomial.C u)

private def deltaY : B[X][Y] := Y - Polynomial.C (Polynomial.C v)

private theorem bivariate_section_syzygy (p q : B[X][Y])
    (h : p * deltaX u + q * deltaY v = 0) :
    ∃ s : B[X][Y], p = deltaY v * s ∧ q = -(deltaX u * s) := by
  let E : B[X][Y] →+* B[X] := Polynomial.evalRingHom (Polynomial.C v)
  have hx : E (deltaX u) = Polynomial.X - Polynomial.C u := by simp [E, deltaX]
  have hy : E (deltaY v) = 0 := by simp [E, deltaY]
  have hp0 : E p * (Polynomial.X - Polynomial.C u) = 0 := by
    simpa only [map_add, map_mul, map_zero, hx, hy, mul_zero, add_zero] using
      congrArg E h
  have hp : E p = 0 := (Polynomial.monic_X_sub_C u).isRegular.right (by simpa using hp0)
  have hd : deltaY v ∣ p := Polynomial.dvd_iff_isRoot.mpr hp
  obtain ⟨s, hs⟩ := hd
  refine ⟨s,hs,?_⟩
  have hs0 : deltaY v * (deltaX u * s + q) = 0 := by
    calc
      deltaY v * (deltaX u * s + q) = p * deltaX u + q * deltaY v := by rw [hs]; ring
      _ = 0 := h
  have hreg : IsRegular (deltaY v) := (Polynomial.monic_X_sub_C (Polynomial.C v)).isRegular
  have hs1 : deltaX u * s + q = 0 := hreg.left (by simpa using hs0)
  exact eq_neg_of_add_eq_zero_right hs1

def nodeQuotient : B[X][Y] →+* OriginalRing u v :=
  Ideal.Quotient.mk (NodeTensor.equationIdeal B (u * v))

private theorem nodeQuotient_deltaX :
    nodeQuotient u v (deltaX u) = firstMarkEquation u v := by
  change nodeQuotient u v (Polynomial.C (Polynomial.X - Polynomial.C u)) =
    firstMarkEquation u v
  rw [map_sub, map_sub]
  rfl

private theorem nodeQuotient_deltaY :
    nodeQuotient u v (deltaY v) = secondMarkEquation u v := by
  rw [deltaY, map_sub]
  rfl

private theorem nodeEquation_eq :
    NodeTensor.equation B (u * v) =
      Polynomial.C (Polynomial.C v) * deltaX u + innerX B * deltaY v := by
  unfold NodeTensor.equation deltaX deltaY innerX outerY
  rw [map_sub, map_mul, map_mul]
  ring

/-- The two explicit native syzygies generate all relations in the actual ideal
of the chosen point of the node. -/
theorem markedNodeSyzygies_generate (p q : OriginalRing u v)
    (h : p * firstMarkEquation u v + q * secondMarkEquation u v = 0) :
    ∃ r s : OriginalRing u v,
      p = r * nodeQuotient u v (Polynomial.C (Polynomial.C v)) + s * secondMarkEquation u v ∧
      q = r * nodeQuotient u v (innerX B) - s * firstMarkEquation u v := by
  obtain ⟨p',rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨q',rfl⟩ := Ideal.Quotient.mk_surjective q
  have hLift : nodeQuotient u v (p' * deltaX u + q' * deltaY v) = 0 := by
    rw [map_add, map_mul, map_mul, nodeQuotient_deltaX, nodeQuotient_deltaY]
    exact h
  have hMem : p' * deltaX u + q' * deltaY v ∈ NodeTensor.equationIdeal B (u * v) :=
    Ideal.Quotient.eq_zero_iff_mem.mp hLift
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hMem
  let p₁ := p' - r * Polynomial.C (Polynomial.C v)
  let q₁ := q' - r * innerX B
  have hpq : p₁ * deltaX u + q₁ * deltaY v = 0 := by
    calc
      p₁ * deltaX u + q₁ * deltaY v =
          p' * deltaX u + q' * deltaY v - r * NodeTensor.equation B (u * v) := by
        rw [nodeEquation_eq]
        dsimp [p₁,q₁]
        ring
      _ = 0 := by rw [hr, sub_self]
  obtain ⟨s, hs, ht⟩ := bivariate_section_syzygy u v p₁ q₁ hpq
  refine ⟨nodeQuotient u v r, nodeQuotient u v s, ?_, ?_⟩
  · have e : p' = r * Polynomial.C (Polynomial.C v) + s * deltaY v := by
      dsimp [p₁] at hs
      linear_combination hs
    change nodeQuotient u v p' = _
    rw [e, map_add, map_mul, map_mul, nodeQuotient_deltaY]
  · have e : q' = r * innerX B - s * deltaX u := by
      dsimp [q₁] at ht
      linear_combination ht
    change nodeQuotient u v q' = _
    rw [e, map_sub, map_mul, map_mul, nodeQuotient_deltaX]

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
