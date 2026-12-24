import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleLineMarkedIdeal
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.RingHom.StandardSmooth

/-! The defining ideal of an actual section in a standard smooth affine
chart of relative dimension one is regular principal near the original mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra Polynomial

namespace WP.AlgebraicGeometry

set_option maxHeartbeats 950000 in
-- The actual local chart expressions retain their full scheme and module data.
/-- The original section over a genuine standard smooth relative curve admits
the regular principal model on a principal open containing the section. -/
theorem actualStandardSmoothLineMarkedIdeal_regularPrincipal_over_any_base
    {B A : Type} [CommRing B] [CommRing A] [Algebra B A]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 B A] (q : A →ₐ[B] B) :
    ∃ d : A, q d = 1 ∧ let T := Localization.Away d
      ∃ q' : T →ₐ[B] B, (∀ x, q' (algebraMap A T x) = q x) ∧
        ∃ a : T, RingHom.ker q'.toRingHom = Ideal.span {a} ∧ a ∈ nonZeroDivisorsRight T := by
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 B A
  let e := (MvPolynomial.uniqueAlgEquiv B (Fin 1)).symm
  let j := g.comp e.toAlgHom
  have hE : e.toRingHom.Etale := RingHom.Etale.of_bijective e.bijective
  have hJ : j.toRingHom.Etale :=
    RingHom.Etale.stableUnderComposition _ _ hE (show g.toRingHom.Etale from hg)
  obtain ⟨d, hd, q', hq', h, hr⟩ := actualEtaleLineMarkedIdeal_regularPrincipal_over_any_base q j hJ
  exact ⟨d, hd, q', hq', _, h, hr⟩


/-- The original Noetherian smooth chart statement. -/
theorem actualStandardSmoothLineMarkedIdeal_regularPrincipal
    {B A : Type} [CommRing B] [CommRing A] [Algebra B A] [IsNoetherianRing A]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 B A] (q : A →ₐ[B] B) :
    ∃ d : A, q d = 1 ∧ let T := Localization.Away d
      ∃ q' : T →ₐ[B] B, (∀ x, q' (algebraMap A T x) = q x) ∧
        ∃ a : T, RingHom.ker q'.toRingHom = Ideal.span {a} ∧ a ∈ nonZeroDivisorsRight T :=
  actualStandardSmoothLineMarkedIdeal_regularPrincipal_over_any_base q

end WP.AlgebraicGeometry
