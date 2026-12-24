import Papers.WP.Proof.External.Classical.ActualProperRegularSectionUnit

/-! Trivial closed ideals on proper schemes and line modules on the empty scheme. -/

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

open WP.Geometry

/-- If a closed ideal is abstractly isomorphic to the unit module, then
its inclusion is multiplication by a unit, so the closed scheme is empty. -/
theorem empty_of_unit_ideal (q : W ⟶ Spec (CommRingCat.of K)) [IsProper q] (i : T ⟶ W)
    (e : unit W ≅ ideal i) : IsEmpty T := by
  let f := e.hom ≫ SectionConormal.inclusion i
  have hu := mono_unit_global_isUnit q f
  have hz : f ≫ SectionConormal.evaluation i = 0 := by
    unfold f
    rw [Category.assoc, inclusion_evaluation, comp_zero]
  let a : Γ(W, ⊤) := Scheme.Modules.Hom.app f ⊤ (1 : Γ(W, ⊤))
  have ha : i.app ⊤ a = 0 :=
    congrArg (fun g : unit W ⟶ (Scheme.Modules.pushforward i).obj (unit T) =>
      Scheme.Modules.Hom.app g ⊤ (1 : Γ(W, ⊤))) hz
  constructor
  intro x
  have hx : x ∈ i ⁻¹ᵁ (⊤ : W.Opens) := by simp
  have he := ((hu.map (i.app ⊤).hom).map (T.evaluation _ x hx).hom).ne_zero
  exact he ((congrArg (T.evaluation _ x hx).hom ha).trans (map_zero _))

private theorem empty_module_morphisms [IsEmpty W] (a b : L ⟶ M) : a = b := by
  ext U x
  have h : Subsingleton Γ(M, U) := Module.subsingleton Γ(W, U) _
  exact h.elim _ _

/-- Any two line modules agree after restriction to the empty scheme. -/
def empty_module_iso [IsEmpty W] (L M : W.Modules) : L ≅ M where
  hom := 0
  inv := 0
  hom_inv_id := empty_module_morphisms _ _
  inv_hom_id := empty_module_morphisms _ _

end WP.NefFoundations
