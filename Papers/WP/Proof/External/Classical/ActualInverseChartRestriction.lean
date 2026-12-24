import Papers.WP.Proof.External.Classical.ActualInverseSectionPullback

/-! A generated affine chart stays generated after restricting to a closed subscheme. -/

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

open WP.Geometry.ModuleHomSheaf.LineFrame

variable {L : W.Modules}

open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {T : Scheme.{0}} (t : T ⟶ W) {U : W.Opens}

/-- The ratio in the pulled frame is the image of the original ratio. -/
theorem inverseChartRatio_pull (e : L.over U ≅ (unit W).over U) (s : L ⟶ unit W) :
    inverseChartRatio (pulledFrame W L e t) (pullInverseSection t s) =
      t.app U (inverseChartRatio e s) := by
  have h := unitPullSection_value t (e.inv ≫ s.over U)
  rw [localPullSection_comp, localPullSection_over, Category.assoc, Category.assoc] at h
  unfold inverseChartRatio
  change unitSectionEquiv T (unit T) (t ⁻¹ᵁ U)
    (((unitPullbackIso t).inv.over (t ⁻¹ᵁ U) ≫ localPullSection t _ _ U e.inv) ≫ _) = _
  rw [Category.assoc]
  exact h

theorem affineGroundConstants_pull (q : W ⟶ Spec (CommRingCat.of K)) (U : W.Opens) :
    affineGroundConstants q U ≫ t.app U = affineGroundConstants (t ≫ q) (t ⁻¹ᵁ U) := by
  unfold affineGroundConstants
  rw [Category.assoc, t.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]

/-- A quotient of a generated affine chart has generators among the pulled sections. -/
theorem GeneratedInverseChart.restrict [IsClosedImmersion t] (h : GeneratedInverseChart q L U) :
    GeneratedInverseChart (t ≫ q) ((Scheme.Modules.pullback t).obj L) (t ⁻¹ᵁ U) := by
  obtain ⟨hu, s, e, hs, hg⟩ := h
  let f := pulledFrame W L e t
  refine ⟨hu.preimage t, pullInverseSection t s, f, pullInverseSection_frame t s e hs, ?_⟩
  let _ := (affineGroundConstants q U).hom.toAlgebra
  let _ := (affineGroundConstants (t ≫ q) (t ⁻¹ᵁ U)).hom.toAlgebra
  let R := Algebra.adjoin K (Set.range (inverseChartRatio f))
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := t.app_surjective U hu x
  have hy : y ∈ Algebra.adjoin K (Set.range (inverseChartRatio e)) := by rw [hg]; trivial
  refine Algebra.adjoin_induction (p := fun z _ => t.app U z ∈ R) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨z, rfl⟩
    exact Algebra.subset_adjoin ⟨pullInverseSection t z, inverseChartRatio_pull t e z⟩
  · intro a
    have he := ConcreteCategory.congr_hom (affineGroundConstants_pull t q U) a
    exact he.symm ▸ R.algebraMap_mem a
  · intro a b _ _ ha hb
    rw [map_add]
    exact R.add_mem ha hb
  · intro a b _ _ ha hb
    rw [map_mul]
    exact R.mul_mem ha hb

end WP.NefFoundations
