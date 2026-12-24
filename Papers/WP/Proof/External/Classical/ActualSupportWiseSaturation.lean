import Papers.WP.Proof.External.Classical.ActualReciprocalChartGerms

/-! Local denominator tests may be performed on the integral support.
The subgroup need only be stable under ambient section ratios. -/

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


variable {R S : Type} [CommRing R] [CommRing S]

theorem StableAt.image {D : AddSubgroup R} {s : R} (h : StableAt D s) (f : R →+* S) :
    StableAt (D.map f.toAddMonoidHom) (f s) := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨s * z, h z hz, map_mul f s z⟩

theorem constant_ratio_section (q : W ⟶ Spec (CommRingCat.of K))
    (e : F.over U ≅ (unit W).over U) (s : F ⟶ unit W)
    (hs : s.over U = e.hom) (a : K) :
    inverseChartRatio e (sectionPencil q 0 s a) = affineGroundConstants q U a := by
  rw [inverseChartRatio_pencil, frameRatio_zero, frameRatio_one e hs, one_mul, zero_add]

theorem support_saturation (q : W ⟶ Spec (CommRingCat.of K))
    [IsIntegral T] (t : T ⟶ W) [IsProper (t ≫ q)] [Nonempty (t ⁻¹ᵁ U)]
    (e : F.over U ≅ (unit W).over U) (s : F ⟶ unit W)
    (hs : s.over U = e.hom) (D : AddSubgroup Γ(W, U))
    (h₀ : ∀ z, t.app U z = 0 → z ∈ D)
    (hm : ∀ p : F ⟶ unit W, StableAt D (inverseChartRatio e p))
    (hl : ∀ x : T, ∃ (V : W.Opens) (_ : t x ∈ V)
      (p : F ⟶ unit W) (d : F.over V ≅ (unit W).over V) (k : ℕ),
        p.over V = d.hom ∧ inverseChartRatio e p ^ k ∈ D) :
    (1 : Γ(W, U)) ∈ D := by
  let f := (t.app U).hom
  let A := D.map f.toAddMonoidHom
  have hc (a : K) : StableAt A (affineGroundConstants (t ≫ q) (t ⁻¹ᵁ U) a) := by
    rw [← affineGroundConstants_pull, ConcreteCategory.comp_apply,
      ← constant_ratio_section q e s hs]
    exact (hm _).image f
  have hA : (1 : Γ(T, t ⁻¹ᵁ U)) ∈ A := by
    apply proper_saturation A hc
    intro x
    obtain ⟨V, hx, p, d, k, hp, hk⟩ := hl x
    let _ : Nonempty (t ⁻¹ᵁ V) := ⟨⟨x, hx⟩⟩
    refine ⟨t ⁻¹ᵁ V, hx, inferInstance, f (inverseChartRatio e p),
      t.app V (inverseChartRatio d s), k, (hm p).image f,
      ⟨_, hk, map_pow f _ k⟩, ratio_germ_closed e d t hs hp⟩
  obtain ⟨z, hz, he⟩ := hA
  have h : 1 - z ∈ D := by
    apply h₀
    rw [map_sub, map_one, show t.app U z = 1 from he, sub_self]
  exact (sub_add_cancel (1 : Γ(W, U)) z) ▸ D.add_mem h hz

end GradedSections
end WP.NefFoundations
