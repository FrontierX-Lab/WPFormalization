import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkedInfinityChartMap
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedRescaleUniqueness

/-! The marked coordinate is unchanged by a coefficient extension and
multiplied by the inverse unit under a projective rescaling. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open WeierstrassProjective
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
open WP.Geometry.GlobalConormal WP.Geometry.SectionConormal.Comparison
open scoped TensorProduct
local notation:max "aff " R:max => Spec (CommRingCat.of R)

variable {R S : Type} [CommRing R] [CommRing S] {A B : R} {C D : S}

theorem reads_base [Algebra R S] (A B : R) :
    Reads (projectiveCurveScalarMorphism R S A B) 1 := by
  obtain ⟨hf, he⟩ := projectiveCurveBaseChange_toSource R S A B
  unfold projectiveCurveScalarMorphism
  rw [he]
  apply reads_graded (projectiveRingScalarMap R S A B) hf
  · rw [variableClass, projectiveRingScalarMap_mk, MvPolynomial.map_X]
    rfl
  · rw [map_one, one_mul, variableClass, projectiveRingScalarMap_mk, MvPolynomial.map_X]
    rfl

theorem reads_rescaling {C D : R} (u : Rˣ)
    (hA : (u : R) ^ 4 * A = C) (hB : (u : R) ^ 6 * B = D) :
    Reads (projectiveRescaleMarkedCubicIso u hA hB).iso.hom (↑u⁻¹ : R) := by
  let f := projectiveRescaleGradedMap u A B C D hA hB
  let hf := WP.Geometry.SurjectiveGradedProj.relevant f
    (projectiveRescaleGradedMap_surjective u A B C D hA hB)
  change Reads (projectiveRescaleOfCoefficients u A B C D hA hB).hom _
  rw [projectiveRescaleOfCoefficients_hom]
  exact reads_graded f hf _ (projectiveRescaleGradedMap_Y u A B C D hA hB)
    (projectiveRescaleGradedMap_X u A B C D hA hB)

theorem Reads.precompose {E H : S} {v : projectiveCurve S C D ⟶ projectiveCurve R A B}
    {w : projectiveCurve S E H ⟶ projectiveCurve S C D} {u : S}
    (hv : Reads v 1) (hw : Reads w u) : Reads (w ≫ v) u := by
  obtain ⟨f, hf, hx⟩ := hv
  obtain ⟨g, hg, hy⟩ := hw
  refine ⟨g.comp f, ?_, ?_⟩
  · rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hf, ← Category.assoc,
      hg, Category.assoc]
  · rw [RingHom.comp_apply, hx, map_one, one_mul, hy]

theorem Reads.of_iso [Algebra R S]
    (h₂ : IsUnit (2 : S)) (h₃ : IsUnit (3 : S))
    (e : MarkedCubicIso S C D (algebraMap R S A) (algebraMap R S B)) :
    ∃ u : Sˣ, (u : S) ^ 4 * algebraMap R S A = C ∧ (u : S) ^ 6 * algebraMap R S B = D ∧
      Reads (e.iso.hom ≫ projectiveCurveScalarMorphism R S A B) (u : S) := by
  obtain ⟨u, ⟨hA, hB, rfl⟩, _⟩ := existsUnique_projectiveRescaleMarkedCubicIso_overRing e h₂ h₃
  refine ⟨u⁻¹, ?_, ?_, (reads_base A B).precompose (reads_rescaling u hA hB)⟩
  · rw [← hA, ← mul_assoc, ← mul_pow, u.inv_mul, one_pow, one_mul]
  · rw [← hB, ← mul_assoc, ← mul_pow, u.inv_mul, one_pow, one_mul]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
