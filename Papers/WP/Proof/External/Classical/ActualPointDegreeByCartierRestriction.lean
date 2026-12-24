import Papers.WP.Proof.External.Classical.ActualTwoLineCartierFlag

/-! Computing the terminal degree of a Cartier flag by restriction. -/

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

open WP.Geometry.SectionConormal.Comparison

variable {T U : Scheme.{0}} {J : CartierPairing A q} {L M : W.Modules} {x y : A}
    {t : T ⟶ W} [IsClosedImmersion t] [IsProper q] {a : U ⟶ T} [IsClosedImmersion a]

/-- The beta comparison identifies the last inverse line with the actual
ideal on the curve. The terminal rank is the degree of the point cycle. -/
theorem CartierPairing.last_degree (h : J.represents L x) {D : T.Modules}
    (d : (Scheme.Modules.pullback t).obj L ≅ lineDual D) {X : SurfacePointCut (t ≫ q)}
    (p : CartierPoint a D X) :
    (actualProperCycleDegree (t ≫ q) X.cycle : ℝ) = J.integral (a ≫ t) x := by
  obtain ⟨B, v, u, w, hv, hu, H, he, ev, eu, ⟨e⟩⟩ := p
  have hk : u.ker = v.ker.comap a := by
    rw [← H.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
    exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion v a
  let _ := cartierBeta_isIso_of_regular_local_equations v u a w H.w hk ev eu
  let z : (Scheme.Modules.pullback (a ≫ t)).obj L ≅ ideal u :=
    ((Scheme.Modules.pullbackComp a t).app L).symm ≪≫
      (Scheme.Modules.pullback a).mapIso (d ≪≫ e) ≪≫
      asIso (WP.Geometry.SectionConormal.Comparison.beta v u a w H.w)
  have ht : (u ≫ a ≫ t) ≫ q = X.i ≫ t ≫ q := by rw [← Category.assoc u a, he, Category.assoc]
  let _ : IsFinite ((u ≫ a ≫ t) ≫ q) := ht.symm ▸ X.finite
  have h₁ := h (a ≫ t) u eu ⟨z⟩ 1
  rw [mul_one, J.unit, ht] at h₁
  rw [X.degree_eq, Int.cast_natCast]
  exact h₁

/-- Both terminal cuts are evaluated on the same actual surface. -/
theorem CartierPairing.double_degree (hx : J.represents L x) (hy : J.represents M y)
    (ha : CartierEquations a) (e : (Scheme.Modules.pullback t).obj L ≅ ideal a)
    {D : T.Modules} (d : (Scheme.Modules.pullback t).obj M ≅ lineDual D)
    {X : SurfacePointCut (t ≫ q)} (p : CartierPoint a D X) :
    (actualProperCycleDegree (t ≫ q) X.cycle : ℝ) = J.integral t (x * y) :=
  (CartierPairing.last_degree hy d p).trans (hx t a ha ⟨e⟩ y)

end WP.NefFoundations
