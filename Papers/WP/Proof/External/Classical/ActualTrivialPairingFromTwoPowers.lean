import Papers.WP.Proof.External.Classical.ActualTrivialCartierEmpty

/-! The empty intersection and unit class normalizations follow from
two restriction identities on a single ray. -/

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

variable {J : CartierPairing A q} {x : A}

/-- On the empty scheme every ideal and every pulled line are isomorphic.
The two restriction identities force all of its integrals to vanish. -/
theorem CartierPairing.empty_zero (hx : J.represents L x)
    (hx' : J.represents M (x + x)) (t : T ⟶ W) [IsClosedImmersion t] [IsEmpty T] (z : A) :
    J.integral t z = 0 := by
  have ha := hx t (𝟙 T) (cartier_empty _) ⟨empty_module_iso _ _⟩ z
  have hb := hx' t (𝟙 T) (cartier_empty _) ⟨empty_module_iso _ _⟩ z
  rw [Category.id_comp] at ha hb
  rw [add_mul, map_add, ← ha] at hb
  exact (add_left_cancel (show J.integral t z + J.integral t z =
    J.integral t z + 0 from hb.symm.trans (add_zero _).symm))

/-- The unit class condition is automatic on every closed test scheme,
including nonreduced ones. -/
theorem CartierPairing.trivial_from_double [IsProper q]
    (hx : J.represents L x) (hx' : J.represents M (x + x)) :
    J.represents (WP.Geometry.SectionConormal.unit W) 0 := by
  intro Y Z t i _ _ _ he z
  let _ : IsEmpty Z := empty_of_unit_ideal (t ≫ q) i
    ((unitPullbackIso t).symm ≪≫ he.some)
  rw [zero_mul, map_zero]
  exact CartierPairing.empty_zero hx hx' (i ≫ t) z

end WP.NefFoundations
