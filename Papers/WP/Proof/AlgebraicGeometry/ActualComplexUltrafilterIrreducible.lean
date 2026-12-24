import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFreshParameterDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealEssential

/-! The ultrafilter curve of points in a smooth open is irreducible. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra

local notation:max "pt " R:max => Spec (CommRingCat.of R)
variable {I : Type} (l : Ultrafilter I) {W : Scheme.{0}} [IsAffine W] (p : W ⟶ pt ℂ)

open WP.Geometry.Prestable

variable {g n : ℕ}

theorem generic_irreducible (F : StableMarkedCurveFamily W g n)
    (a : I → Rational p) (U : W.Opens) [CompactSpace U.toScheme]
    (ha : ∀ i, (a i).val (IsLocalRing.closedPoint ℂ) ∈ U)
    (hs : Smooth (cartesianStableFamily F U.ι).prestable.projection) :
    IrreducibleSpace ↥(pullback F.prestable.projection (generic l p a)) := by
  let B := cartesianStableFamily F U.ι
  have hg : Smooth (𝟙 _ ≫ B.prestable.projection) := by rw [Category.id_comp]; exact hs
  have hd := RationalGluing.smooth_open_dimension B (𝟙 _)
  rw [Category.id_comp] at hd
  obtain ⟨w, hw⟩ := generic_lift l p a U ha
  rw [← hw]
  let _ : IrreducibleSpace ↥(pullback (pullback.snd F.prestable.projection U.ι) w) :=
    actualMarkedIrreducibleFibres_of_smooth (U.ι ≫ p) B (FieldOf l) w
  let e := iteratedPullbackIso F.prestable.projection U.ι w
  exact Function.Surjective.irreducibleSpace e.hom.continuous e.hom.homeomorph.surjective

theorem generic_model (hr : 2 < 2 * g + n) (F : StableMarkedCurveFamily W g n)
    (a : I → Rational p) (U : W.Opens) [CompactSpace U.toScheme]
    (ha : ∀ i, (a i).val (IsLocalRing.closedPoint ℂ) ∈ U)
    (hs : Smooth (cartesianStableFamily F U.ι).prestable.projection)
    (h : 2 ≤ g → StableReal.Extension g 0 ↥(finite l) (FieldOf l)) :
    SepTree.Attach.ModelExists ↥(finite l) (cartesianStableFamily F (generic l p a)) := by
  let _ : IrreducibleSpace ↥(cartesianStableFamily F (generic l p a)).prestable.curve :=
    generic_irreducible l p F a U ha hs
  exact OpenExpansion.of_irreducible hr _ h

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra
