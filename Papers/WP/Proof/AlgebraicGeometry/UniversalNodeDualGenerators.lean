import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeMarkedSyzygies
import Mathlib.Algebra.Polynomial.RingDivision

/-! Matrix relations that generate all coordinate pairs of the actual marked-node ideal dual. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

private theorem nodeEquation_regular (a : B) : IsRegular (NodeTensor.equation B a) := by
  rcases subsingleton_or_nontrivial B with _ | _
  · exact ⟨Function.injective_of_subsingleton _, Function.injective_of_subsingleton _⟩
  · let p : B[X][Y] :=
      Polynomial.C (Polynomial.X : B[X]) * Y - Polynomial.C (Polynomial.C a)
    have hLead : p.leadingCoeff = (Polynomial.X : B[X]) := by
      dsimp only [p]
      rw [Polynomial.leadingCoeff_sub_of_degree_lt
        (Polynomial.degree_C_lt_degree_C_mul_X (Polynomial.X_ne_zero)), Polynomial.leadingCoeff_C_mul_X]
    have hRegular : p.leadingCoeff ∈ nonZeroDivisors (Polynomial B) :=
      hLead.symm ▸ Polynomial.isRegular_X.mem_nonZeroDivisors
    exact isRegular_iff_mem_nonZeroDivisors.mpr
      (Polynomial.mem_nonZeroDivisors_of_leadingCoeff hRegular)

/-- The two coordinate pairs of the dual generators span every solution of the
actual marked ideal's relations, over an arbitrary original coefficient ring. -/
theorem markedNodeDualCoordinates_generate (a b : OriginalRing u v)
    (h₁ : nodeQuotient u v (Polynomial.C (Polynomial.C v)) * a +
      nodeQuotient u v (innerX B) * b = 0)
    (h₂ : secondMarkEquation u v * a - firstMarkEquation u v * b = 0) :
    ∃ p q : OriginalRing u v,
      a = p * nodeQuotient u v (innerX B) +
        q * nodeQuotient u v (Polynomial.C (Polynomial.C u)) ∧
      b = -(p * nodeQuotient u v (Polynomial.C (Polynomial.C v))) -
        q * nodeQuotient u v (outerY B) := by
  let F := NodeTensor.equation B (u * v)
  let U : B[X][Y] := Polynomial.C (Polynomial.C u)
  let V : B[X][Y] := Polynomial.C (Polynomial.C v)
  let X₀ := innerX B
  let Y₀ := outerY B
  let m := nodeQuotient u v
  have h₂' : m Y₀ * a + m U * b = 0 := by
    change (m Y₀ - m V) * a - (m X₀ - m U) * b = 0 at h₂
    linear_combination h₁+h₂
  obtain ⟨a',rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b',rfl⟩ := Ideal.Quotient.mk_surjective b
  have e₁ : m (V*a'+X₀*b') = 0 := by
    rw [map_add,map_mul,map_mul]
    exact h₁
  have e₂ : m (Y₀*a'+U*b') = 0 := by
    rw [map_add,map_mul,map_mul]
    exact h₂'
  have em₁ : V*a'+X₀*b' ∈ Ideal.span ({F} : Set B[X][Y]) :=
    Ideal.Quotient.eq_zero_iff_mem.mp e₁
  have em₂ : Y₀*a'+U*b' ∈ Ideal.span ({F} : Set B[X][Y]) :=
    Ideal.Quotient.eq_zero_iff_mem.mp e₂
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp em₁
  obtain ⟨s,hs⟩ := Ideal.mem_span_singleton'.mp em₂
  have hF : F = X₀*Y₀-U*V := by
    change X₀*Y₀-Polynomial.C (Polynomial.C (u*v)) = _
    rw [map_mul,map_mul]
  have hReg : IsRegular F := nodeEquation_regular (u*v)
  have haMul : F * (a' - (X₀*s-U*r)) = 0 := by
    rw [hF] at hr hs ⊢
    linear_combination U*hr-X₀*hs
  have hbMul : F * (b' - (Y₀*r-V*s)) = 0 := by
    rw [hF] at hr hs ⊢
    linear_combination V*hs-Y₀*hr
  have ha : a' = X₀*s-U*r := sub_eq_zero.mp (hReg.left (by simpa using haMul))
  have hb : b' = Y₀*r-V*s := sub_eq_zero.mp (hReg.left (by simpa using hbMul))
  refine ⟨m s,-(m r),?_,?_⟩
  · change m a' = _
    rw [ha,map_sub,map_mul,map_mul]
    ring
  · change m b' = _
    rw [hb,map_sub,map_mul,map_mul]
    ring

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
