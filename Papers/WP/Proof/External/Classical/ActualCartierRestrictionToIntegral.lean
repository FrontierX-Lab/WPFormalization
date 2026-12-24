import Papers.WP.Proof.External.Classical.ActualPrincipalCutRestriction

/-! On an integral scheme, proper support ensures regularity of local cut equations. -/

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

variable {Y Z : Scheme.{0}}

/-- On every nonempty chart a principal equation for a proper closed subset
of an integral scheme is a nonzerodivisor. -/
theorem regular_of_proper_support [IsIntegral W] (v : Z ⟶ W) [IsClosedImmersion v]
    (hv : Set.range v ≠ Set.univ) (U : W.affineOpens) (x : W) (hx : x ∈ U.val)
    (r : Γ(W, U.val)) (h : v.ker.ideal U = Ideal.span {r}) :
    r ∈ nonZeroDivisorsRight Γ(W, U.val) := by
  let _ : Nonempty U.val := ⟨⟨x, hx⟩⟩
  have hn : r ≠ 0 := by
    intro hr
    have hi := v.ker.coe_support_inter U
    rw [h, W.zeroLocus_span, W.zeroLocus_singleton, Scheme.Hom.support_ker,
      v.isClosedEmbedding.isClosed_range.closure_eq, hr, Scheme.basicOpen_zero] at hi
    have hh : (U.val : Set W) ⊆ Set.range v := by
      intro y hy
      have hy' : y ∈ Set.range v ∩ U.val :=
        hi.symm ▸ (show y ∈ (↑(⊥ : W.Opens) : Set W)ᶜ ∩ U.val from ⟨by simp, hy⟩)
      exact hy'.1
    apply hv
    have he := (U.val.isOpen.dense ⟨x, hx⟩).closure_eq
    exact Set.eq_univ_of_univ_subset (he ▸ closure_minimal hh v.isClosedEmbedding.isClosed_range)
  intro s hs
  exact (mul_eq_zero.mp hs).resolve_right hn

/-- A noncontained curve has proper schematic intersection with the other member. -/
theorem pullback_range_proper (a : Y ⟶ W) (v : Z ⟶ W)
    (h : ¬ Set.range a ⊆ Set.range v) :
    Set.range (pullback.fst a v) ≠ Set.univ := by
  intro he
  apply h
  rintro _ ⟨y, rfl⟩
  obtain ⟨z, hz⟩ : y ∈ Set.range (pullback.fst a v) := he.symm ▸ Set.mem_univ y
  exact ⟨pullback.snd a v z, by
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, hz]⟩

/-- Thus noncontainment supplies the full regular Cartier equation on the curve. -/
theorem cartier_pullback_of_noncontainment [IsIntegral Y] (a : Y ⟶ W) (v : Z ⟶ W)
    [IsClosedImmersion v] (hv : CartierEquations v) (h : ¬ Set.range a ⊆ Set.range v) :
    CartierEquations (pullback.fst a v) := by
  intro y
  obtain ⟨V, s, hy, hs⟩ := principal_comap_of_cartier hv a y
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion v a] at hs
  exact ⟨V, s, hy, hs, regular_of_proper_support _ (pullback_range_proper a v h) V y hy s hs⟩

end WP.NefFoundations
