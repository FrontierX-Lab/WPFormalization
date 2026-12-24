import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Unramified.LocalRing

/-! An étale local chart over an integral stalk with principal maximal
ideal has an integral actual stalk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem localDomain_of_regular_maximalGenerator {R : Type} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (r : R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {r}) (hr : IsSMulRegular R r) : IsDomain R := by
  let : NoZeroDivisors R := ⟨fun {a b} hab => by
    by_cases hb : b = 0
    · exact Or.inr hb
    left
    have hfac (n : ℕ) : ∃ c : R, a = r ^ n * c ∧ c * b = 0 := by
      induction n with
      | zero => exact ⟨a, by simp, hab⟩
      | succ n ih =>
        obtain ⟨c, hc, hcb⟩ := ih
        have hnu : ¬ IsUnit c := fun h => hb (h.mul_left_cancel (hcb.trans (mul_zero c).symm))
        have hcm : c ∈ IsLocalRing.maximalIdeal R := hnu
        rw [hm, Ideal.mem_span_singleton] at hcm
        obtain ⟨d, hd⟩ := hcm
        have hdb : d * b = 0 := hr (by
          change r * (d * b) = r * 0
          rw [← mul_assoc, ← hd, hcb, mul_zero])
        exact ⟨d, by rw [hc, hd, pow_succ, mul_assoc], hdb⟩
    have ha : a ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n := Ideal.mem_iInf.mpr fun n => by
      rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      obtain ⟨c, hc, _⟩ := hfac n
      exact ⟨c, hc⟩
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal R).ne_top,
      Ideal.mem_bot] at ha⟩
  exact NoZeroDivisors.to_isDomain R

/-- An étale chart has integral stalk at a point over an integral stalk
with principal maximal ideal, using the actual local ring homomorphism. -/
theorem actualEtale_principalTargetStalk_isDomain {X Y : Scheme.{0}}
    (f : X ⟶ Y) [Etale f] [IsLocallyNoetherian X] (x : X)
    [IsDomain (Y.presheaf.stalk (f x))]
    [(IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).IsPrincipal] :
    IsDomain (X.presheaf.stalk x) := by
  let R := Y.presheaf.stalk (f x)
  let S := X.presheaf.stalk x
  let g := (f.stalkMap x).hom
  let : Algebra R S := g.toAlgebra
  let : IsLocalHom (algebraMap R S) := f.toLRSHom.prop x
  let : Algebra.EssFiniteType R S := LocallyOfFiniteType.stalkMap f x
  let : Algebra.FormallyUnramified R S := FormallyUnramified.stalkMap f x
  let : Module.Flat R S := Flat.stalkMap f x
  let : IsNoetherianRing S := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))
  obtain ⟨r, hr⟩ := Submodule.IsPrincipal.principal (IsLocalRing.maximalIdeal R)
  have hm : IsLocalRing.maximalIdeal S = Ideal.span {g r} := by
    rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := R), hr, Ideal.map_span,
      Set.image_singleton]
    rfl
  by_cases h : r = 0
  · apply IsField.isDomain
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hm, h, map_zero, Ideal.span_singleton_zero]
  · have hreg : IsSMulRegular S r :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr h)
    exact localDomain_of_regular_maximalGenerator (g r) hm hreg

/-- Each branch of an étale chart over the actual affine line has an
integral stalk at every point. -/
theorem actualEtale_affineLineStalk_isDomain {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of (Polynomial K))) [Etale f] (x : X) :
    IsDomain (X.presheaf.stalk x) := by
  let Y := Spec (CommRingCat.of (Polynomial K))
  let p : Y := f x
  let T := Localization.AtPrime p.asIdeal
  let e : (Y.presheaf.stalk p) ≃+* T := (Spec.stalkIso _ p).commRingCatIsoToRingEquiv
  let : IsDomain (Y.presheaf.stalk p) := e.injective.isDomain e.toRingHom
  let : (IsLocalRing.maximalIdeal T).IsPrincipal := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    infer_instance
  let : (IsLocalRing.maximalIdeal (Y.presheaf.stalk p)).IsPrincipal := by
    obtain ⟨t, ht⟩ := Submodule.IsPrincipal.principal (IsLocalRing.maximalIdeal T)
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal e.symm, ht, Ideal.map_span, Set.image_singleton]
    exact ⟨e.symm t, rfl⟩
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact actualEtale_principalTargetStalk_isDomain f x

end WP.AlgebraicGeometry.MarkedCurves
