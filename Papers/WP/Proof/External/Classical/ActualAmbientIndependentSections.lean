import Papers.WP.Proof.External.Classical.ActualZeroDimensionalTowerBase

/-! Independent functions on the closed chart can be chosen to be
ratios of restrictions of ambient sections. -/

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

theorem ambient_chart_generation (hu : IsAffineOpen U)
    (hg : letI := (affineGroundConstants q U).hom.toAlgebra
          Algebra.adjoin K (Set.range (inverseChartRatio e)) = ⊤) :
    letI := (affineGroundConstants (t ≫ q) (t ⁻¹ᵁ U)).hom.toAlgebra
    Algebra.adjoin K (Set.range (fun z : F ⟶ unit W => t.app U (inverseChartRatio e z))) = ⊤ := by
  let _ := (affineGroundConstants q U).hom.toAlgebra
  let _ := (affineGroundConstants (t ≫ q) (t ⁻¹ᵁ U)).hom.toAlgebra
  let R := Algebra.adjoin K (Set.range (fun z : F ⟶ unit W => t.app U (inverseChartRatio e z)))
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := t.app_surjective U hu x
  have hy : y ∈ Algebra.adjoin K (Set.range (inverseChartRatio e)) := by rw [hg]; trivial
  refine Algebra.adjoin_induction (p := fun z _ => t.app U z ∈ R) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨z, rfl⟩
    exact Algebra.subset_adjoin ⟨z, rfl⟩
  · intro a
    have he := ConcreteCategory.congr_hom (affineGroundConstants_pull t q U) a
    exact he.symm ▸ R.algebraMap_mem a
  · intro a b _ _ ha hb
    rw [map_add]
    exact R.add_mem ha hb
  · intro a b _ _ ha hb
    rw [map_mul]
    exact R.mul_mem ha hb

theorem ambient_independent [IsIntegral T] [Nonempty (t ⁻¹ᵁ U)] (hu : IsAffineOpen U)
    (hg : letI := (affineGroundConstants q U).hom.toAlgebra
          Algebra.adjoin K (Set.range (inverseChartRatio e)) = ⊤)
    (hd : 1 < topologicalKrullDim (t ⁻¹ᵁ U)) :
    ∃ p : Bool → (F ⟶ unit W),
      letI := (affineGroundConstants (t ≫ q) (t ⁻¹ᵁ U)).hom.toAlgebra
      AlgebraicIndependent K (fun i => t.app U (inverseChartRatio e (p i))) := by
  let _ := (affineGroundConstants (t ≫ q) (t ⁻¹ᵁ U)).hom.toAlgebra
  have he : 1 < ringKrullDim Γ(T, t ⁻¹ᵁ U) := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    change 1 < topologicalKrullDim (Spec Γ(T, t ⁻¹ᵁ U))
    rw [← IsHomeomorph.topologicalKrullDim_eq _
      (hu.preimage t).isoSpec.hom.homeomorph.isHomeomorph]
    exact hd
  obtain ⟨p, hp, hi⟩ := Hyperplane.independent_generators (ambient_chart_generation t q e hu hg) he
  choose a ha using hp
  exact ⟨a, (show (fun i => t.app U (inverseChartRatio e (a i))) = p from funext ha).symm ▸ hi⟩

end GradedSections
end WP.NefFoundations
