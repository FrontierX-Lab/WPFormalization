import Papers.WP.Proof.External.Classical.ActualProductChartRatios

/-! Restriction of an affine chart into a larger family of ratios. -/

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


open Filter
open scoped Topology

variable {B : Type} [CommRing B] [Algebra ℝ B] {I : B →ₗ[ℝ] ℝ} {x y : B}
    {L M : W.Modules} {u k d n : ℕ} {a : ℝ}
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)

variable (e : L.over U ≅ (unit W).over U) (f : M.over U ≅ (unit W).over U)
variable {V : W.Opens}

theorem ratio_restrictions (q : W ⟶ Spec (CommRingCat.of K)) (h : V ≤ U)
    (g : F.over V ≅ (unit W).over V)
    (he : letI := (affineGroundConstants q U).hom.toAlgebra
          Algebra.adjoin K (Set.range (inverseChartRatio e)) = ⊤)
    (hh : ∀ s : L ⟶ unit W, ∃ t : F ⟶ unit W,
      inverseChartRatio g t = inverseChartRatio (restrictedFrame W L e h) s)
    (z : Γ(W, U)) :
    letI := (affineGroundConstants q V).hom.toAlgebra
    W.presheaf.map (homOfLE h).op z ∈ Algebra.adjoin K (Set.range (inverseChartRatio g)) := by
  let _ := (affineGroundConstants q U).hom.toAlgebra
  let _ := (affineGroundConstants q V).hom.toAlgebra
  let r : Γ(W, U) →ₐ[K] Γ(W, V) :=
    { (W.presheaf.map (homOfLE h).op).hom with
      commutes' := fun x => ConcreteCategory.congr_hom (affineGroundConstants_restrict q h) x }
  let D := Algebra.adjoin K (Set.range (inverseChartRatio g))
  have hD : Algebra.adjoin K (Set.range (inverseChartRatio e)) ≤ D.comap r := by
    apply Algebra.adjoin_le
    rintro _ ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := hh s
    rw [inverseChartRatio_shrink] at ht
    exact Algebra.subset_adjoin (R := K) (s := Set.range (inverseChartRatio g)) ⟨t, ht⟩
  rw [he] at hD
  exact hD (show z ∈ (⊤ : Subalgebra K Γ(W, U)) from trivial)


end GradedSections
end WP.NefFoundations
