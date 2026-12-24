import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointWeierstrassArbitraryAffineCover
import Mathlib.RingTheory.Localization.Away.Basic

/-! Both original stable pointed families are short cubics on the same actual principal open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

variable {R : Type} [CommRing R]

/-- The coefficient ring of the intersection of the two original principal charts. -/
abbrev actualPrincipalIntersectionRing (a b : R) := Localization.Away (a * b)

/-- The original open immersion given by a principal localization. -/
def actualPrincipalInclusion (a : R) :
    Spec (CommRingCat.of (Localization.Away a)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a)))

instance (a : R) : IsOpenImmersion (actualPrincipalInclusion a) :=
  IsOpenImmersion.of_isLocalization a

private theorem principal_comp {a b : R} (L : Localization.Away a →+* Localization.Away b)
    (h : ∀ r, L (algebraMap R (Localization.Away a) r) = algebraMap R (Localization.Away b) r) :
    Spec.map (CommRingCat.ofHom L) ≫ actualPrincipalInclusion a = actualPrincipalInclusion b := by
  unfold actualPrincipalInclusion
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext h))

variable [Algebra ℂ R]
  (F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) (x : PrimeSpectrum R)

/-- Through every original base point there is one actual principal open carrying short cubic
models for both original families, with the same punctured coefficient condition. -/
theorem exists_actualStableOnePointCommonShortAffineChart :
    ∃ (u v : R) (A B A' B' : actualPrincipalIntersectionRing u v),
      x ∈ Set.range (actualPrincipalInclusion (u * v)) ∧
      (IsUnit A ∨ IsUnit B) ∧ (IsUnit A' ∨ IsUnit B') ∧
      let i := actualPrincipalInclusion (u * v)
      let F' := cartesianStableFamily F i
      let G' := cartesianStableFamily G i
      Nonempty (MarkedFamilyIso F'.prestable.projection
          (toBase (actualPrincipalIntersectionRing u v) A B) F'.prestable.marks
          (fun _ => mark (actualPrincipalIntersectionRing u v) A B)) ∧
      Nonempty (MarkedFamilyIso G'.prestable.projection
          (toBase (actualPrincipalIntersectionRing u v) A' B') G'.prestable.marks
          (fun _ => mark (actualPrincipalIntersectionRing u v) A' B')) := by
  obtain ⟨c⟩ := exists_actualStableOnePointWeierstrassArbitraryAffineChart F x
  obtain ⟨d⟩ := exists_actualStableOnePointWeierstrassArbitraryAffineChart G x
  let u := c.index.denominator
  let v := d.index.denominator
  let L : Localization.Away u →+* actualPrincipalIntersectionRing u v :=
    IsLocalization.Away.awayToAwayRight u v
  let M : Localization.Away v →+* actualPrincipalIntersectionRing u v :=
    IsLocalization.Away.awayToAwayLeft v u
  let : Algebra c.ring (actualPrincipalIntersectionRing u v) := L.toAlgebra
  let : Algebra d.ring (actualPrincipalIntersectionRing u v) := M.toAlgebra
  let i := actualPrincipalInclusion (u * v)
  have hL := principal_comp (a := u) (b := u * v) L
    (fun r => IsLocalization.Away.awayToAwayRight_eq u v r)
  have hM := principal_comp (a := v) (b := u * v) M
    (fun r => IsLocalization.Away.awayToAwayLeft_eq v u r)
  let EF := c.restrictMarkedIso i hL
  let EG := d.restrictMarkedIso i hM
  refine ⟨u, v, L c.A, L c.B, M d.A, M d.B, ?_,
    c.punctured.imp (IsUnit.map L) (IsUnit.map L),
    d.punctured.imp (IsUnit.map M) (IsUnit.map M), ⟨EF⟩, ⟨EG⟩⟩
  change x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (actualPrincipalIntersectionRing u v)))
  rw [PrimeSpectrum.localization_away_comap_range (actualPrincipalIntersectionRing u v) (u * v),
    PrimeSpectrum.basicOpen_mul]
  exact ⟨c.index.notMem, d.index.notMem⟩

end WP.AlgebraicGeometry.MarkedCurves
