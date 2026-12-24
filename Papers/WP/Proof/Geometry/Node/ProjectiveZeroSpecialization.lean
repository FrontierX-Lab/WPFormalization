import Papers.WP.Proof.Geometry.Node.ProjectiveSmoothingGlobalFlat
import Papers.WP.Proof.Geometry.Node.ProjectiveNodeAffineChart
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! Actual coefficient specialization T↦0 of the fixed projective smoothing.
Relevance is proved from the three coordinate generators, with no ring section. -/
noncomputable section
namespace WP.Geometry.ProjectiveZeroFiber
open Polynomial MvPolynomial AlgebraicGeometry CategoryTheory
open scoped WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveNode
variable (K : Type*) [CommRing K]

abbrev FamilyRing := ProjectiveSmoothing.CoordinateRing K
abbrev SpecialRing := ProjectiveNode.CoordinateRing K

def ambientSpecialization : ProjectiveSmoothing.Ambient K →+* ProjectiveNode.Ambient K :=
  MvPolynomial.map (NodeAlgebra.atOrigin K).toRingHom

theorem ambientSpecialization_equation :
    ambientSpecialization K (ProjectiveSmoothing.equation K) = ProjectiveNode.equation K := by
  simp [ambientSpecialization, ProjectiveSmoothing.equation, ProjectiveNode.equation,
    NodeAlgebra.atOrigin]

def specialization : FamilyRing K →+* SpecialRing K :=
  Ideal.Quotient.lift (ProjectiveSmoothing.equationIdeal K)
    ((Ideal.Quotient.mk (ProjectiveNode.equationIdeal K)).comp (ambientSpecialization K)) (by
      change ProjectiveSmoothing.equationIdeal K ≤ RingHom.ker
        ((Ideal.Quotient.mk (ProjectiveNode.equationIdeal K)).comp (ambientSpecialization K))
      rw [ProjectiveSmoothing.equationIdeal, Ideal.span_le]
      intro p hp
      rcases Set.mem_singleton_iff.mp hp with rfl
      change Ideal.Quotient.mk (ProjectiveNode.equationIdeal K)
        (ambientSpecialization K (ProjectiveSmoothing.equation K)) = 0
      rw [ambientSpecialization_equation]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))

@[simp] theorem specialization_variable (i : Fin 3) :
    specialization K (ProjectiveSmoothing.variableClass K i) = ProjectiveNode.variableClass K i := by
  change Ideal.Quotient.mk (ProjectiveNode.equationIdeal K)
    (ambientSpecialization K (MvPolynomial.X i)) = _
  simp [ambientSpecialization, ProjectiveNode.variableClass]

theorem specialization_ground (p : ProjectiveSmoothing.Base K) :
    specialization K (algebraMap (ProjectiveSmoothing.Base K) (FamilyRing K) p) =
      algebraMap K (SpecialRing K) (NodeAlgebra.atOrigin K p) := by
  change Ideal.Quotient.mk (ProjectiveNode.equationIdeal K)
    (ambientSpecialization K (MvPolynomial.C p)) = _
  simp only [ambientSpecialization, MvPolynomial.map_C]
  rfl

def specializationGraded : ProjectiveSmoothing.grading K →+*ᵍ ProjectiveNode.grading K where
  __ := specialization K
  map_mem {_n} {_a} ha := by
    obtain ⟨p, hp, hpa⟩ := ha
    change Ideal.Quotient.mk (ProjectiveSmoothing.equationIdeal K) p = _ at hpa
    subst hpa
    exact ⟨ambientSpecialization K p, hp.map (NodeAlgebra.atOrigin K).toRingHom, rfl⟩

private theorem positive_mem_variables (n : ℕ) (hn : 0 < n)
    (p : ProjectiveNode.Ambient K) (hp : p.IsHomogeneous n) :
    p ∈ Ideal.span (Set.range (MvPolynomial.X : Fin 3 → ProjectiveNode.Ambient K)) := by
  classical
  rw [← Set.image_univ]
  apply MvPolynomial.mem_ideal_span_X_image.mpr
  intro m hm
  have hd : ∑ i, m i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hm)
  by_contra h
  push Not at h
  have hm0 : m = 0 := Finsupp.ext fun i => h i (Set.mem_univ i)
  simp only [hm0, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero] at hd
  omega

theorem special_irrelevant_le_variables : (HomogeneousIdeal.irrelevant
    (ProjectiveNode.grading K)).toIdeal ≤ Ideal.span (Set.range (ProjectiveNode.variableClass K)) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn a ha
  obtain ⟨p, hp, hpa⟩ := ha
  change Ideal.Quotient.mk (ProjectiveNode.equationIdeal K) p = a at hpa
  subst a
  have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk (ProjectiveNode.equationIdeal K))
    (positive_mem_variables K n hn p hp)
  change Ideal.Quotient.mk (ProjectiveNode.equationIdeal K) p ∈ Ideal.span
    (Set.range (fun i : Fin 3 => Ideal.Quotient.mk (ProjectiveNode.equationIdeal K) (MvPolynomial.X i)))
  simpa only [Ideal.map_span, ← Set.range_comp, Function.comp_def] using h

theorem specialization_relevant : HomogeneousIdeal.irrelevant (ProjectiveNode.grading K) ≤
    (HomogeneousIdeal.irrelevant (ProjectiveSmoothing.grading K)).map (specializationGraded K) := by
  apply (special_irrelevant_le_variables K).trans
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [← specialization_variable K i]
  apply Ideal.mem_map_of_mem
  exact HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide)
    (ProjectiveSmoothing.variableClass_degree_one K i)

def specialChart (i : Fin 3) : (ProjectiveNode.conic K).Opens :=
  Proj.basicOpen (ProjectiveNode.grading K) (ProjectiveNode.variableClass K i)

theorem specialCharts_cover : (⨆ i : Fin 3, specialChart K i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top (ProjectiveNode.grading K) (ProjectiveNode.variableClass K)
    (special_irrelevant_le_variables K)

end WP.Geometry.ProjectiveZeroFiber
