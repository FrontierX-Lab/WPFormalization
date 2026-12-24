import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationGenuineMarkLift
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorPushout
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlain

/-! Descent of compatible branch maps along a finite reduced conductor cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale

namespace Surface
namespace Realizable

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X Y : Scheme.{0}}

theorem conductor_section [Finite ↥Y] [IsReduced Y] (q : Y ⟶ k₀)
    [LocallyOfFiniteType q] (f : X ⟶ Y) [IsFinite f] [Surjective f] :
    ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y := by
  obtain ⟨h⟩ := finiteReducedScheme_rationalPoints_isColimit q
  choose a ha using fun y => actualFiniteSurjective_lift_fieldPoint f
    (finiteReducedScheme_rationalPoint q y)
  let D := Cofan.mk X a
  refine ⟨h.desc D,h.hom_ext ?_⟩
  intro j
  rw [← Category.assoc,h.fac]
  exact (ha j.as).trans (Category.comp_id _).symm

theorem conductor_desc [Finite ↥X] [Finite ↥Y] [IsReduced X] [IsReduced Y]
    (q : Y ⟶ k₀) [LocallyOfFiniteType q] (f : X ⟶ Y) [IsFinite f] [Surjective f]
    {Z : Scheme.{0}} (a : X ⟶ Z)
    (ha : ∀ p r : Point X, p ≫ f ≫ q = 𝟙 _ → r ≫ f ≫ q = 𝟙 _ →
      p ≫ f = r ≫ f → p ≫ a = r ≫ a) :
    ∃! b : Y ⟶ Z, f ≫ b = a := by
  obtain ⟨s,hs⟩ := conductor_section q f
  obtain ⟨h⟩ := finiteReducedScheme_rationalPoints_isColimit (f ≫ q)
  refine ⟨s ≫ a,h.hom_ext ?_,?_⟩
  · intro j
    let p := finiteReducedScheme_rationalPoint (f ≫ q) j.as
    have hp : p ≫ f ≫ q = 𝟙 _ := finiteReducedScheme_rationalPoint_ground _ _
    have hr : (p ≫ f ≫ s) ≫ f = p ≫ f := by simp only [Category.assoc,hs,Category.comp_id]
    have he := ha (p ≫ f ≫ s) p (by rw [← Category.assoc,hr,Category.assoc,hp]) hp hr
    rw [Category.assoc,Category.assoc] at he
    exact he
  intro b hb
  rw [← hb,← Category.assoc,hs,Category.id_comp]

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
