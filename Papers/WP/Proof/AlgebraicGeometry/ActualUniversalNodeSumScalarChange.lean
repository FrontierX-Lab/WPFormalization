import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalNodeSumQuadratic
import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicDualizingFunctional

/-! The original nodal sum presentation and its monic residue commute
with actual coefficient substitution. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor

namespace WP.AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) {p : R[X]} (h : p.Monic)

section Nontrivial

variable [Nontrivial S]

/-- The top monic remainder on the actual finite algebra commutes
with arbitrary change of its coefficients. -/
theorem actualMonogenicDualizingFunctional_map (z : AdjoinRoot p) :
    actualMonogenicDualizingFunctional (h.map ρ)
      (AdjoinRoot.map ρ p (p.map ρ) (dvd_refl _) z) =
      ρ (actualMonogenicDualizingFunctional h z) := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
  change ((AdjoinRoot.modByMonicHom (h.map ρ)) ((AdjoinRoot.map ρ p (p.map ρ) (dvd_refl _))
    (AdjoinRoot.mk p q))).coeff ((p.map ρ).natDegree - 1) =
      ρ (((AdjoinRoot.modByMonicHom h) (AdjoinRoot.mk p q)).coeff (p.natDegree - 1))
  have hq : (AdjoinRoot.map ρ p (p.map ρ) (dvd_refl _)) (AdjoinRoot.mk p q) =
      AdjoinRoot.mk (p.map ρ) (q.map ρ) := by
    rw [AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map,
      ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]
  rw [hq, AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk, h.natDegree_map ρ,
    ← Polynomial.map_modByMonic ρ h, Polynomial.coeff_map]

end Nontrivial

namespace UniversalSmoothing

variable (R) (a : R)

private abbrev x := Ideal.Quotient.mk (equationIdeal R a) (innerX R)
private abbrev y := Ideal.Quotient.mk (equationIdeal R a) (outerY R)

/-- Actual coefficient base change preserves the literal projection by the
sum of the original universal node coordinates. -/
theorem actualUniversalNodeSumCoordinate_scalarChange :
    (coefficientChange ρ a).comp (actualUniversalNodeSumCoordinate R a) =
      (actualUniversalNodeSumCoordinate S (ρ a)).comp (Polynomial.mapRingHom ρ) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change coefficientChange ρ a
        (Polynomial.eval₂RingHom (coefficientHom a) (x R a + y R a) (C r)) =
      Polynomial.eval₂RingHom (coefficientHom (ρ a)) (x S (ρ a) + y S (ρ a))
        ((Polynomial.mapRingHom ρ) (C r))
    simp only [coe_eval₂RingHom, eval₂_C, Polynomial.coe_mapRingHom, Polynomial.map_C,
      coefficientChange_coeff]
  · change coefficientChange ρ a
        (Polynomial.eval₂RingHom (coefficientHom a) (x R a + y R a) X) =
      Polynomial.eval₂RingHom (coefficientHom (ρ a)) (x S (ρ a) + y S (ρ a))
        ((Polynomial.mapRingHom ρ) X)
    simp only [coe_eval₂RingHom, eval₂_X, Polynomial.coe_mapRingHom, Polynomial.map_X, map_add,
      coefficientChange_x, coefficientChange_y]


private theorem evalLinear {D E : Type} [CommRing D] [CommRing E] [Algebra D E]
    (u : D) (v : E) : aeval v (C (2 : D) * X - C u) = 2 * v - algebraMap D E u := by
  simp [map_ofNat]

private theorem quadratic_derivative {D : Type} [CommRing D] (u v : D) :
    derivative (X ^ 2 - (C u * X - C v)) = C (2 : D) * X - C u := by
  norm_num [derivative_pow, derivative_mul]

/-- Under the literal quadratic presentation the derivative at the original
first coordinate is the difference of the two original coordinates. -/
theorem actualUniversalNodeSumEquation_derivative_at_root :
    aeval (AdjoinRoot.root (actualUniversalNodeSumEquation R a))
      (actualUniversalNodeSumEquation R a).derivative =
      2 * AdjoinRoot.root (actualUniversalNodeSumEquation R a) -
        algebraMap (Polynomial R) (AdjoinRoot (actualUniversalNodeSumEquation R a)) X := by
  have hd : (actualUniversalNodeSumEquation R a).derivative =
      C (2 : Polynomial R) * (X : (Polynomial R)[X]) - C (X : Polynomial R) :=
    quadratic_derivative (X : Polynomial R) (C a)
  refine (congrArg (aeval (AdjoinRoot.root (actualUniversalNodeSumEquation R a))) hd).trans ?_
  exact evalLinear (X : Polynomial R) (AdjoinRoot.root (actualUniversalNodeSumEquation R a))

/-- In the actual nodal quotient the monic derivative is precisely
the difference of the branch coordinates. -/
theorem actualUniversalNodeSumEquation_derivative_in_node :
    (actualUniversalNodeSumQuadraticEquiv R a).symm
      (aeval (AdjoinRoot.root (actualUniversalNodeSumEquation R a))
        (actualUniversalNodeSumEquation R a).derivative) = x R a - y R a := by
  let e := actualUniversalNodeSumQuadraticEquiv R a
  have h : e.symm (algebraMap (Polynomial R) (AdjoinRoot (actualUniversalNodeSumEquation R a)) X) =
      x R a + y R a := by
    rw [← actualUniversalNodeSumQuadraticEquiv_ground R a]
    exact (e.symm_apply_apply _).trans (eval₂_X (coefficientHom a) (x R a + y R a))
  rw [actualUniversalNodeSumEquation_derivative_at_root]
  change e.symm (2 * AdjoinRoot.root (actualUniversalNodeSumEquation R a) -
    algebraMap (Polynomial R) (AdjoinRoot (actualUniversalNodeSumEquation R a)) X) = _
  rw [map_sub, map_mul, map_ofNat, actualUniversalNodeSumQuadraticEquiv_root, h]
  ring

end UniversalSmoothing
end WP.AlgebraicGeometry
