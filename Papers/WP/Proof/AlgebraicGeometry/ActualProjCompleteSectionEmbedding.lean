import Papers.WP.Proof.AlgebraicGeometry.ActualProjUniformSpanningCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualProjPowerChartCoordinateSurjection
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedSectionChartSurjection
import Papers.WP.Proof.AlgebraicGeometry.ActualProjGradedMapFromCover
import Papers.WP.Proof.AlgebraicGeometry.ActualProjGradedChartCoefficientCompatibility
import Papers.WP.Proof.AlgebraicGeometry.ActualProjClosedMapFromCoveredImage
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! A complete high homogeneous section system embeds the original proper section Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A ι : Type} [CommRing R] [CommRing A] [Algebra R A]
  (G : ℕ → Submodule R A) [GradedAlgebra G]

private abbrev W (d : ℕ) := weightedHomogeneousSubmodule R (fun _ : ι => d)
local instance projCompleteSectionEmbeddingGrading (d : ℕ) :
    GradedAlgebra (W (R := R) (ι := ι) d) := weightedGradedAlgebra _ _
private abbrev chartScalars (r : A) : R →+* Away G r :=
  (fromZeroRingHom G _).comp (algebraMap R (G 0))
local instance (r : A) : Algebra R (Away G r) := (chartScalars G r).toAlgebra

private theorem poweredRatios_surjective {d D k : ℕ} {s r : A}
    (hs : s ∈ G d) (hd : 0 < d)
    (hD : (k + 1) • d = D) (hr : r ∈ G D) (he : r = s ^ (k + 1))
    (v : ι → G D) (hSpan : Submodule.span R (Set.range v) = ⊤)
    (hGen : ∀ b : ι → G ((k + 1) • d), Submodule.span R (Set.range b) = ⊤ →
      Function.Surjective (aeval (R := R) (fun j =>
        Away.mk G hs (k + 1) (b j).val (b j).property))) :
    Function.Surjective (aeval (R := R) (fun j =>
      Away.mk G hr 1 (v j).val (by simpa only [one_nsmul] using (v j).property))) := by
  subst D
  subst r
  exact actualProjPowerChartRatios_surjective hs hd k v (hGen v hSpan)

variable (d : ℕ) (v : ι → G d)
local notation "P" => W (R := R) (ι := ι) d
private abbrev hMap : P →+*ᵍ G :=
  actualWeightedPolynomialSectionMap G (fun _ => d) (fun j => (v j).val) (fun j => (v j).property)

set_option maxHeartbeats 2300000 in
-- Every affine coordinate lift uses the same full homogeneous piece of the original graded algebra.
/-- The complete original homogeneous sections give a genuine closed
immersion of the same proper section Proj into its weighted projective space,
with the actual coordinate maps on all positive charts. -/
theorem exists_actualProjCompleteSectionEmbedding [IsProper (gradedProjToCoefficients G)]
    (hd : 0 < d) (C : ActualProjUniformSpanningCharts G d)
    (hSpan : Submodule.span R (Set.range v) = ⊤) :
    ∃ f : Proj G ⟶ Proj P, IsClosedImmersion f ∧
      f ≫ gradedProjToCoefficients P = gradedProjToCoefficients G ∧
      (∀ x : Proj G, ∃ s : P d, x ∈ Proj.basicOpen G (hMap G d v s)) ∧
      ∀ {n : ℕ} {r : MvPolynomial ι R} (hr : r ∈ P n) (hn : 0 < n),
        Proj.awayι G (hMap G d v r) ((hMap G d v).map_mem hr) hn ≫ f =
          Spec.map (CommRingCat.ofHom (Away.map (hMap G d v) r)) ≫ Proj.awayι P r hr hn := by
  classical
  let j := hMap G d v
  have hA : ∀ y ∈ G d, ∃ p : MvPolynomial ι R, p ∈ P d ∧ j p = y := by
    intro y hy
    have h' : Submodule.span R (Set.range (fun i => (v i).val)) = G d := by
      have h := congrArg (Submodule.map (G d).subtype) hSpan
      have hr : (G d).subtype '' Set.range v = Set.range (fun i => (v i).val) := by
        ext x
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨v i, ⟨i, rfl⟩, rfl⟩
      rw [Submodule.map_span, hr, Submodule.map_top, Submodule.range_subtype] at h
      exact h
    exact exists_actualWeightedPolynomialLinearLift G d (fun i => (v i).val)
      (fun i => (v i).property) h' y hy
  have hPower (i : C.index) : C.generator i ^ C.power i ∈ G d := by
    have h : C.generator i ^ C.power i ∈ G (C.power i • C.chartDegree i) :=
      SetLike.pow_mem_graded _ (C.generator_mem i)
    rw [C.powerDegree i] at h
    exact h
  choose p hp hp' using fun i => hA _ (hPower i)
  have hCover (x : Proj G) : ∃ i, x ∈ Proj.basicOpen G (j (p i)) := by
    obtain ⟨i, hi⟩ := C.covers x
    refine ⟨i, ?_⟩
    rwa [hp' i, Proj.basicOpen_pow G (C.generator i) _ (C.powerPositive i)]
  obtain ⟨f, hf, hPre⟩ := exists_actualProj_gradedMapOfCover j (fun _ => d) p hp
    (fun _ => hd) hCover
  have hOver : f ≫ gradedProjToCoefficients P = gradedProjToCoefficients G :=
    actualProjGradedMap_of_chartCompatibility_over j
      (fun r => (MvPolynomial.aeval (fun i => (v i).val)).commutes r)
      (fun _ => d) p hp (fun _ => hd) hCover hf
  let : IsProper (f ≫ gradedProjToCoefficients P) := hOver.symm ▸ inferInstance
  let : IsSeparated (gradedProjToCoefficients P) := by
    unfold gradedProjToCoefficients
    infer_instance
  let : IsProper f := IsProper.of_comp f (gradedProjToCoefficients P)
  have hfClosed : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
  have hfSurj (i : C.index) : Function.Surjective (Away.map j (p i)) := by
    apply actualWeightedSectionChartMap_surjective G d v (p i) (hp i)
    obtain ⟨k, hk⟩ : ∃ k, k + 1 = C.power i :=
      ⟨C.power i - 1, by have := C.powerPositive i; omega⟩
    apply poweredRatios_surjective G (C.generator_mem i) (C.degreePositive i)
      (show (k + 1) • C.chartDegree i = d by rw [hk, C.powerDegree])
      (j.map_mem (hp i)) (by rw [hk]; exact hp' i) v hSpan
    rw [hk]
    exact C.generatingCoordinates i
  refine ⟨f, ?_, hOver, ?_, ?_⟩
  · exact actualProj_gradedMapOfCover_isClosedImmersion j hfClosed (fun _ => d) p hp
      (fun _ => hd) hCover hfSurj hf (fun i => hPre (hp i) hd)
  · intro x
    obtain ⟨i, hi⟩ := hCover x
    exact ⟨⟨p i, hp i⟩, hi⟩
  · intro n r hr hn
    exact actualProj_gradedMapOfCover_onChart j (fun _ => d) p hp (fun _ => hd) hCover hf hr hn

end WP.AlgebraicGeometry.MarkedCurves
