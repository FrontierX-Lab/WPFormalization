import Papers.WP.Proof.Geometry.Node.ProjectiveNodeComponentMaps
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The two actual projective-line closed images cover Proj(XY=0).
Their intersection is the genuine coordinate vanishing locus V(X,Y). -/
noncomputable section
namespace WP.Geometry.ProjectiveNodeComponents
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents

variable (K : Type*) [CommRing K]

def componentIdeal (b : Bool) : Ideal (ProjectiveNode.CoordinateRing K) :=
  Ideal.span {ProjectiveNode.variableClass K (killedIndex b)}

theorem componentIdeal_coordinate_zero (b : Bool) :
    Ideal.Quotient.mk (componentIdeal K b)
      (ProjectiveNode.variableClass K (killedIndex b)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private theorem quotient_section_projection (b : Bool) (a : ProjectiveNode.CoordinateRing K) :
    Ideal.Quotient.mk (componentIdeal K b) (componentSection K b (componentProjection K b a)) =
      Ideal.Quotient.mk (componentIdeal K b) a := by
  have hh : (((Ideal.Quotient.mkₐ K (componentIdeal K b)).comp (componentSection K b)).comp
      (componentProjection K b)).comp (Ideal.Quotient.mkₐ K (ProjectiveNode.equationIdeal K)) =
      (Ideal.Quotient.mkₐ K (componentIdeal K b)).comp
        (Ideal.Quotient.mkₐ K (ProjectiveNode.equationIdeal K)) := by
    apply MvPolynomial.algHom_ext
    intro i
    change Ideal.Quotient.mk (componentIdeal K b)
      (componentSection K b (componentProjection K b (ProjectiveNode.variableClass K i))) = _
    rw [componentProjection_variable]
    cases b
    · fin_cases i
      · change Ideal.Quotient.mk (componentIdeal K false)
          (componentSection K false (X 0)) = _
        rw [componentSection_X]
        rfl
      · change Ideal.Quotient.mk (componentIdeal K false)
          (componentSection K false 0) = _
        rw [map_zero, map_zero]
        exact (componentIdeal_coordinate_zero K false).symm
      · change Ideal.Quotient.mk (componentIdeal K false)
          (componentSection K false (X 1)) = _
        rw [componentSection_X]
        rfl
    · fin_cases i
      · change Ideal.Quotient.mk (componentIdeal K true)
          (componentSection K true 0) = _
        rw [map_zero, map_zero]
        exact (componentIdeal_coordinate_zero K true).symm
      · change Ideal.Quotient.mk (componentIdeal K true)
          (componentSection K true (X 0)) = _
        rw [componentSection_X]
        rfl
      · change Ideal.Quotient.mk (componentIdeal K true)
          (componentSection K true (X 1)) = _
        rw [componentSection_X]
        rfl
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ProjectiveNode.equationIdeal K) a
  exact AlgHom.congr_fun hh p

theorem componentProjection_kernel (b : Bool) :
    RingHom.ker (componentProjection K b).toRingHom = componentIdeal K b := by
  apply le_antisymm
  · intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← quotient_section_projection K b a]
    change componentProjection K b a = 0 at ha
    rw [ha, map_zero, map_zero]
  · rw [componentIdeal, Ideal.span_le]
    rintro a (rfl : a = _)
    change componentProjection K b (ProjectiveNode.variableClass K (killedIndex b)) = 0
    exact componentProjection_killed K b

theorem componentMorphism_range (b : Bool) : Set.range (componentMorphism K b) =
    ProjectiveSpectrum.zeroLocus (ProjectiveNode.grading K)
      {ProjectiveNode.variableClass K (killedIndex b)} := by
  rw [componentMorphism_range_kernel, componentProjection_kernel, componentIdeal,
    ProjectiveSpectrum.zeroLocus_span]

theorem componentMorphism_cover : Set.range (componentMorphism K false) ∪
    Set.range (componentMorphism K true) = Set.univ := by
  rw [componentMorphism_range, componentMorphism_range]
  apply Set.eq_univ_of_forall
  intro p
  have hxy : ProjectiveNode.variableClass K 0 * ProjectiveNode.variableClass K 1 ∈
      p.asHomogeneousIdeal.toIdeal := by
    rw [ProjectiveNode.x_mul_y]
    exact Ideal.zero_mem _
  rcases p.isPrime.mem_or_mem hxy with hx | hy
  · right
    rintro a (rfl : a = _)
    exact hx
  · left
    rintro a (rfl : a = _)
    exact hy

set_option backward.isDefEq.respectTransparency false in
theorem componentMorphism_intersection : Set.range (componentMorphism K false) ∩
    Set.range (componentMorphism K true) =
      ProjectiveSpectrum.zeroLocus (ProjectiveNode.grading K)
        {ProjectiveNode.variableClass K 0, ProjectiveNode.variableClass K 1} := by
  rw [componentMorphism_range, componentMorphism_range, ← ProjectiveSpectrum.zeroLocus_union]
  congr 1
  ext a
  simp [killedIndex]


private theorem positive_homogeneous_mem_variables (n : ℕ) (hn : 0 < n)
    (p : ProjectiveNode.Ambient K) (hp : p.IsHomogeneous n) :
    p ∈ Ideal.span (Set.range (MvPolynomial.X : Fin 3 → ProjectiveNode.Ambient K)) := by
  classical
  rw [← Set.image_univ]
  apply MvPolynomial.mem_ideal_span_X_image.mpr
  intro m hm
  have hdegree : ∑ i, m i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hm)
  by_contra h
  push Not at h
  have hm0 : m = 0 := Finsupp.ext fun i => h i (Set.mem_univ i)
  simp only [hm0, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero] at hdegree
  omega

theorem intersection_subset_zChart :
    Set.range (componentMorphism K false) ∩ Set.range (componentMorphism K true) ⊆
      (ProjectiveNode.zChart K : Set (ProjectiveNode.conic K)) := by
  rw [componentMorphism_intersection]
  intro p hp
  change ProjectiveNode.variableClass K 2 ∉ p.asHomogeneousIdeal
  intro hz
  apply p.not_irrelevant_le
  rw [HomogeneousIdeal.irrelevant_le]
  intro n hn a ha
  obtain ⟨q, hq, rfl⟩ := ha
  have hle : Ideal.span (Set.range (MvPolynomial.X : Fin 3 → ProjectiveNode.Ambient K)) ≤
      p.asHomogeneousIdeal.toIdeal.comap (Ideal.Quotient.mk (ProjectiveNode.equationIdeal K)) := by
    rw [Ideal.span_le]
    rintro a ⟨i, rfl⟩
    change ProjectiveNode.variableClass K i ∈ p.asHomogeneousIdeal
    fin_cases i
    · exact hp (by simp)
    · exact hp (by simp)
    · exact hz
  exact hle (positive_homogeneous_mem_variables K n hn q hq)

end WP.Geometry.ProjectiveNodeComponents
