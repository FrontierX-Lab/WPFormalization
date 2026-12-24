import Papers.WP.Proof.External.Classical.ActualIndependentInverseChart

/-! Use the affine Bertini result for the actual section pencil. Its final
parameter avoids all the finitely many bad tests simultaneously. -/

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


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

theorem frameRatio_one {s : L ⟶ unit W} (e : L.over U ≅ (unit W).over U)
    (hs : s.over U = e.hom) : inverseChartRatio e s = 1 := by
  rw [inverseChartRatio, hs, Iso.inv_hom_id]
  rfl

theorem frameRatio_zero (e : L.over U ≅ (unit W).over U) :
    inverseChartRatio e 0 = 0 := by
  rfl

variable [CharZero K] [IsAlgClosed K] [Uncountable K]

/-- Finite type comes from the actual structure morphism. The moving
direction is produced by generation of the line at the test points. -/
theorem IndependentInverseChart.avoiding [IsIntegral W] [LocallyOfFiniteType q]
    (h : IndependentInverseChart q L U) (hu : IsAffineOpen U) [Nonempty U]
    (hg : DualGenerated L) {S : Set W} (hs : S.Finite) :
    ∃ s : L ⟶ unit W, (∀ x ∈ S, DualSectionNonzeroAt s x) ∧
      (sectionImage s U).IsPrime := by
  obtain ⟨s, e, he, p, hp⟩ := h
  obtain ⟨z, hz⟩ := hg.avoid (q := q) hs
  let _ := (affineGroundConstants q U).hom.toAlgebra
  let _ : Algebra.FiniteType K Γ(W, U) :=
    show (affineGroundConstants q U).hom.FiniteType from
      RingHom.FiniteType.comp (q.finiteType_appLE (isAffineOpen_top _) hu (by simp))
        (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
          (Scheme.ΓSpecIso (CommRingCat.of K)).inv).surjective)
  obtain ⟨a, b, c, hd⟩ := Hyperplane.affine_bertini_pencil
    (fun i => inverseChartRatio e (p i)) hp (inverseChartRatio e z)
  let r := sectionPencil q (sectionPencil q (sectionPencil q 0 s a) (p false) b) (p true) c
  let D (x : W) := {d : K | ¬ DualSectionNonzeroAt (sectionPencil q r z d) x}
  have hf : (⋃ x ∈ S, D x).Finite :=
    hs.biUnion fun x hx => (sectionPencil_bad_parameters q r z x (.inr (hz x hx))).finite
  obtain ⟨d, hprime, hgood⟩ := hd.exists_notMem_finite hf
  refine ⟨sectionPencil q r z d, ?_, ?_⟩
  · intro x hx
    exact not_not.mp fun hn => hgood (Set.mem_biUnion hx (show d ∈ D x from hn))
  unfold r
  rw [sectionImage_eq_ratio _ e, inverseChartRatio_pencil, inverseChartRatio_pencil,
    inverseChartRatio_pencil, inverseChartRatio_pencil, frameRatio_zero, frameRatio_one e he,
    one_mul, zero_add]
  exact hprime

end WP.NefFoundations
