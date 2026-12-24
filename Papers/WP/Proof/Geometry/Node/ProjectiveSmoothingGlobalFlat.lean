import Papers.WP.Proof.Geometry.Node.ProjectiveSmoothingInfinityCharts
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The three genuine projective coordinate opens cover the unchanged
proper smoothing. Their proved affine flatness gives global Flat over K[T]. -/
noncomputable section
namespace WP.Geometry.ProjectiveSmoothing
open Polynomial MvPolynomial AlgebraicGeometry CategoryTheory
open scoped WP.Geometry.ProjectiveSmoothing
variable (K : Type*) [CommRing K]

private theorem positive_mem_variables (n : ℕ) (hn : 0 < n)
    (p : Ambient K) (hp : p.IsHomogeneous n) :
    p ∈ Ideal.span (Set.range (MvPolynomial.X : Fin 3 → Ambient K)) := by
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

theorem irrelevant_le_variables : (HomogeneousIdeal.irrelevant (grading K)).toIdeal ≤
    Ideal.span (Set.range (variableClass K)) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn a ha
  obtain ⟨p, hp, hpa⟩ := ha
  change Ideal.Quotient.mk (equationIdeal K) p = a at hpa
  subst a
  have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk (equationIdeal K))
    (positive_mem_variables K n hn p hp)
  change Ideal.Quotient.mk (equationIdeal K) p ∈ Ideal.span
    (Set.range (fun i : Fin 3 => Ideal.Quotient.mk (equationIdeal K) (MvPolynomial.X i)))
  simpa only [Ideal.map_span, ← Set.range_comp, Function.comp_def] using h

def standardChart (i : Fin 3) : (totalScheme K).Opens :=
  Proj.basicOpen (grading K) (variableClass K i)

theorem standardCharts_cover : (⨆ i : Fin 3, standardChart K i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top (grading K) (variableClass K) (irrelevant_le_variables K)

section Field
variable (L : Type*) [Field L]

theorem structureMorphism_flat : Flat (structureMorphism L) := by
  let : IsZariskiLocalAtSource (@Flat) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat) (Q := RingHom.Flat)
  apply (IsZariskiLocalAtSource.iff_of_iSup_eq_top
    (P := @Flat) (f := structureMorphism L) (fun i : Fin 3 => standardChart L i) (standardCharts_cover L)).mpr
  intro i
  fin_cases i
  · exact xChart_flat L
  · exact yChart_flat L
  · exact zChart_flat L

theorem complexStructureMorphism_flat : Flat (structureMorphism ℂ) := structureMorphism_flat ℂ

theorem complexStructureMorphism_proper : IsProper (structureMorphism ℂ) :=
  structureMorphism_proper ℂ
end Field

end WP.Geometry.ProjectiveSmoothing
