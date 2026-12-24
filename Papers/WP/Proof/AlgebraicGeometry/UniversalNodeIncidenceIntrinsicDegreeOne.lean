import Papers.WP.Proof.AlgebraicGeometry.GradedPolynomialQuotientTransitions
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExtendedGradedSymmetric

/-! The degree-one incidence algebra is exactly the image of the intrinsic marked ideal dual. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open WP.Geometry TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

local instance intrinsicOriginalRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev D := Module.Dual (A u v) (MarkedNodeIdeal u v)

variable (S : Type) [CommRing S] [Algebra (A u v) S] [Module.Flat (A u v) S]

private abbrev E := Module.Dual S (extendedMarkedNodeIdeal u v S)
private abbrev Q := ExtendedGradedIncidenceAlgebra u v S
private abbrev H := extendedGradedIncidenceGrading u v S

private abbrev rightGen := markedNodeDualFlatExtensionEquiv u v S
  ((1 : S) ⊗ₜ[A u v] markedNodeDualRight u v)
private abbrev leftGen := markedNodeDualFlatExtensionEquiv u v S
  ((1 : S) ⊗ₜ[A u v] markedNodeDualLeft u v)

private theorem extendedDual_mem_span (F : E u v S) :
    F ∈ Submodule.span S ({rightGen u v S, leftGen u v S} : Set (E u v S)) := by
  let P := Submodule.span S ({rightGen u v S, leftGen u v S} : Set (E u v S))
  let e := markedNodeDualFlatExtensionEquiv u v S
  have hT (t : S) (r : A u v) (z : D u v) :
      e (t ⊗ₜ[A u v] (r • z)) = (algebraMap (A u v) S r * t) • e ((1 : S) ⊗ₜ[A u v] z) := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
      TensorProduct.tmul_eq_smul_one_tmul, map_smul]
  have hRight : rightGen u v S ∈ P := Submodule.subset_span (by simp)
  have hLeft : leftGen u v S ∈ P := Submodule.subset_span (by simp)
  obtain ⟨x, rfl⟩ := e.surjective F
  change e x ∈ P
  induction x using TensorProduct.inductionOn with
  | tmul s F =>
    obtain ⟨a, b, hF⟩ := markedNodeDual_generatorsSpan u v F
    rw [hF, TensorProduct.tmul_add, map_add, hT, hT]
    exact P.add_mem (P.smul_mem _ hRight) (P.smul_mem _ hLeft)
  | add x y hx hy => rw [map_add]; exact P.add_mem hx hy

/-- In the actual flat incidence chart, the degree-one piece is the image of the true dual
under the original symmetric-algebra comparison. -/
theorem extendedIncidence_degreeOne_eq_intrinsicDualRange :
    LinearMap.range ((markedNodeDualExtendedGradedIncidenceIso u v S).toLinearMap.comp
      (SymmetricAlgebra.ι S (E u v S))) = H u v S 1 := by
  let e := (markedNodeDualExtendedGradedIncidenceIso u v S).toLinearMap.comp
    (SymmetricAlgebra.ι S (E u v S))
  let I := extendedGradedIncidenceIdeal u v S
  let V := H u v S 1
  have h0 : e (leftGen u v S) = Ideal.Quotient.mk I (MvPolynomial.X 0) :=
    markedNodeDualExtendedGradedIncidenceIso_left u v S
  have h1 : e (rightGen u v S) = Ideal.Quotient.mk I (MvPolynomial.X 1) :=
    markedNodeDualExtendedGradedIncidenceIso_right u v S
  have hSpan : V = Submodule.span S (Set.range fun i : Fin 2 => Ideal.Quotient.mk I (MvPolynomial.X i)) :=
    polynomialQuotient_component_one I
  have hv (i : Fin 2) : Ideal.Quotient.mk I (MvPolynomial.X i) ∈ V :=
    hSpan.symm ▸ Submodule.subset_span (Set.mem_range_self i)
  apply le_antisymm
  · rintro z ⟨F, rfl⟩
    obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.mp (extendedDual_mem_span u v S F)
    change e F ∈ V
    rw [← h, map_add, map_smul, map_smul, h1, h0]
    exact V.add_mem (V.smul_mem _ (hv 1)) (V.smul_mem _ (hv 0))
  · change V ≤ LinearMap.range e
    rw [hSpan, Submodule.span_le]
    rintro z ⟨i, rfl⟩
    fin_cases i
    · exact ⟨leftGen u v S, h0⟩
    · exact ⟨rightGen u v S, h1⟩

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
