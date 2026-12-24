import Papers.WP.Proof.External.Classical.ActualAmbientIndependentSections

/-! Perform the affine Bertini argument with coefficients of global
ambient sections and preserve the finite nonvanishing tests on the support. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


variable (t : T ⟶ W) [IsClosedImmersion t] (q : W ⟶ Spec (CommRingCat.of K))
    (e : F.over U ≅ (unit W).over U)

omit [IsClosedImmersion t] in
theorem ambient_pencil_value (s z : F ⟶ unit W) (a : K) :
    t.app U (inverseChartRatio e (sectionPencil q s z a)) =
      t.app U (inverseChartRatio e s) + t.app U (inverseChartRatio e z) *
        affineGroundConstants (t ≫ q) (t ⁻¹ᵁ U) a := by
  rw [inverseChartRatio_pencil, map_add, map_mul, ← affineGroundConstants_pull]
  rfl

variable [CharZero K] [IsAlgClosed K] [Uncountable K]

theorem ambient_prime_avoid [IsIntegral T] [LocallyOfFiniteType q] [Nonempty (t ⁻¹ᵁ U)]
    (hu : IsAffineOpen U) (s : F ⟶ unit W) (he : s.over U = e.hom)
    (g : DualGenerated F) (p : Bool → (F ⟶ unit W))
    (hp : letI := (affineGroundConstants (t ≫ q) (t ⁻¹ᵁ U)).hom.toAlgebra
          AlgebraicIndependent K (fun i => t.app U (inverseChartRatio e (p i))))
    {S : Set T} (hs : S.Finite) :
    ∃ y : F ⟶ unit W, (∀ x ∈ S, DualSectionNonzeroAt (pullInverseSection t y) x) ∧
      (sectionImage (pullInverseSection t y) (t ⁻¹ᵁ U)).IsPrime := by
  let V := t ⁻¹ᵁ U
  let _ := (affineGroundConstants (t ≫ q) V).hom.toAlgebra
  let _ : Algebra.FiniteType K Γ(T, V) :=
    show (affineGroundConstants (t ≫ q) V).hom.FiniteType from
      RingHom.FiniteType.comp
        ((t ≫ q).finiteType_appLE (isAffineOpen_top _) (hu.preimage t) (by simp))
        (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
          (Scheme.ΓSpecIso (CommRingCat.of K)).inv).surjective)
  obtain ⟨z, hz⟩ := g.avoid (q := q) (hs.image t)
  obtain ⟨a, b, c, hd⟩ := Hyperplane.affine_bertini_pencil
    (fun i => t.app U (inverseChartRatio e (p i))) hp (t.app U (inverseChartRatio e z))
  let r := sectionPencil q (sectionPencil q (sectionPencil q 0 s a) (p false) b) (p true) c
  let D (x : W) := {d : K | ¬ DualSectionNonzeroAt (sectionPencil q r z d) x}
  have hf : (⋃ x ∈ t '' S, D x).Finite := (hs.image t).biUnion fun x hx =>
    (sectionPencil_bad_parameters q r z x (.inr (hz x hx))).finite
  obtain ⟨d, hprime, hgood⟩ := hd.exists_notMem_finite hf
  refine ⟨sectionPencil q r z d, ?_, ?_⟩
  · intro x hx
    apply pulled_nonzero
    exact not_not.mp fun hn => hgood (Set.mem_biUnion (Set.mem_image_of_mem t hx)
      (show d ∈ D (t x) from hn))
  unfold r
  rw [sectionImage_eq_ratio _ (pulledFrame W F e t), inverseChartRatio_pull,
    ambient_pencil_value, ambient_pencil_value, ambient_pencil_value, ambient_pencil_value,
    frameRatio_zero, frameRatio_one e he, map_zero, map_one, one_mul, zero_add]
  exact hprime

end GradedSections
end WP.NefFoundations
