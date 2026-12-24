import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeGradedIncidenceScalarChange
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProj

/-! The actual projective incidence morphism on a changed affine coefficient chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry WP.Geometry.NodeAlgebra
open scoped TensorProduct

universe w

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type w} [CommRing B] (u v : B)

local instance scalarChangeProjOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v

variable (S : Type w) [CommRing S] [Algebra (A u v) S]

local instance : CommRing (GradedIncidenceAlgebra u v) := Ideal.Quotient.commRing (gradedIncidenceIdeal u v)

private abbrev originalVariable (i : Fin 2) := Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.X i)
private abbrev changedVariable (i : Fin 2) := Ideal.Quotient.mk (extendedGradedIncidenceIdeal u v S) (MvPolynomial.X i)

/-- The canonical graded ring map on the genuine incidence presentation. -/
def gradedIncidenceAlgebraScalarChangeMap :
    gradedIncidenceGrading u v →+*ᵍ extendedGradedIncidenceGrading u v S where
  __ := (gradedIncidenceAlgebraScalarChange u v S).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  map_mem {n} {_a} ha := gradedIncidenceAlgebraScalarChange_mem u v S n 1 ha

/-- The two standard projective coordinates are preserved by the graded coefficient map. -/
theorem gradedIncidenceAlgebraScalarChangeMap_variable (i : Fin 2) :
    gradedIncidenceAlgebraScalarChangeMap u v S (originalVariable u v i) = changedVariable u v S i :=
  gradedIncidenceAlgebraScalarChange_variable u v S i

private theorem positive_mem_variables {n : ℕ} (hn : 0 < n) (p : MvPolynomial (Fin 2) S)
    (hp : p.IsHomogeneous n) : p ∈ Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) S)) := by
  classical
  rw [← Set.image_univ]
  apply MvPolynomial.mem_ideal_span_X_image.mpr
  intro m hm
  by_contra h
  push Not at h
  have hzero : m = 0 := Finsupp.ext fun i => h i (Set.mem_univ i)
  have hd : ∑ i, m i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hm)
  simp only [hzero, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero] at hd
  exact (Nat.ne_of_gt hn) hd.symm

private theorem changedIrrelevant_le_variables :
    (HomogeneousIdeal.irrelevant (extendedGradedIncidenceGrading u v S)).toIdeal ≤
      Ideal.span (Set.range (changedVariable u v S)) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn a ha
  obtain ⟨p, hp, e⟩ := ha
  change Ideal.Quotient.mk (extendedGradedIncidenceIdeal u v S) p = a at e
  subst a
  have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk (extendedGradedIncidenceIdeal u v S))
    (positive_mem_variables S hn p hp)
  change Ideal.Quotient.mk (extendedGradedIncidenceIdeal u v S) p ∈ Ideal.span
    (Set.range (fun i : Fin 2 => Ideal.Quotient.mk (extendedGradedIncidenceIdeal u v S) (MvPolynomial.X i)))
  simpa only [Ideal.map_span, ← Set.range_comp, Function.comp_def] using h

private theorem changedIrrelevant_le_map :
    HomogeneousIdeal.irrelevant (extendedGradedIncidenceGrading u v S) ≤
      (HomogeneousIdeal.irrelevant (gradedIncidenceGrading u v)).map (gradedIncidenceAlgebraScalarChangeMap u v S) := by
  apply toIdeal_le_toIdeal_iff.mp
  refine (changedIrrelevant_le_variables u v S).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  rw [← gradedIncidenceAlgebraScalarChangeMap_variable, HomogeneousIdeal.toIdeal_map]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one
    (gradedIncidence_variable_degreeOne u v i))

/-- Relative Proj of the actual changed homogeneous incidence presentation. -/
def extendedMarkedNodeIncidenceProj : Scheme := Proj (extendedGradedIncidenceGrading u v S)

/-- The canonical morphism from the changed projective chart to the original incidence Proj. -/
def extendedMarkedNodeIncidenceProj_toOriginal : extendedMarkedNodeIncidenceProj u v S ⟶ markedNodeIncidenceProj u v :=
  Proj.map (gradedIncidenceAlgebraScalarChangeMap u v S) (changedIrrelevant_le_map u v S)

/-- The original two degree-one affine opens pull back to the same coordinates on the changed Proj. -/
theorem extendedMarkedNodeIncidenceProj_preimage_open (i : Fin 2) :
    extendedMarkedNodeIncidenceProj_toOriginal u v S ⁻¹ᵁ markedNodeIncidenceProj_open u v i =
      Proj.basicOpen (extendedGradedIncidenceGrading u v S) (changedVariable u v S i) := by
  change Proj.map (gradedIncidenceAlgebraScalarChangeMap u v S) (changedIrrelevant_le_map u v S) ⁻¹ᵁ
    Proj.basicOpen (gradedIncidenceGrading u v) (originalVariable u v i) = _
  rw [Proj.map_preimage_basicOpen, gradedIncidenceAlgebraScalarChangeMap_variable]

/-- The two transported affine charts cover the changed projective scheme. -/
theorem extendedMarkedNodeIncidenceProj_cover :
    (⨆ i : Fin 2, Proj.basicOpen (extendedGradedIncidenceGrading u v S) (changedVariable u v S i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top (extendedGradedIncidenceGrading u v S) (changedVariable u v S)
    (changedIrrelevant_le_variables u v S)

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
