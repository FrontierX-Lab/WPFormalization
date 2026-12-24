import Mathlib.RingTheory.Valuation.LocalSubring
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationUnit

/-! A unit on the generic point extends if all its geometric valuation tests extend. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

namespace Tests

variable {R : Type} [CommRing R] {L K : Type} [Field L] [Field K]
    [Algebra R L] [IsFractionRing R L] [IsIntegrallyClosed R]
    [Algebra L K] [Algebra R K] [IsScalarTower R L K]

theorem integral_of_valuations {A : Type} [CommRing A] [Algebra A K] (z : K)
    (h : ∀ V : ValuationSubring K, (∀ a, algebraMap A K a ∈ V) → z ∈ V) :
    IsIntegral A z := by
  change z ∈ (integralClosure A K).toSubring
  by_contra hn
  obtain ⟨V,hV,hnv⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  exact hnv (h V fun a => hV ((integralClosure A K).algebraMap_mem a))

theorem scalar_of_valuations (z : L)
    (h : ∀ V : ValuationSubring K, (∀ a, algebraMap R K a ∈ V) → algebraMap L K z ∈ V) :
    ∃ a : R, algebraMap R L a = z :=
  IsIntegrallyClosed.algebraMap_eq_of_integral
    ((isIntegral_algebraMap_iff (R := R) (A := L) (B := K)).mp (integral_of_valuations _ h))

theorem unit_of_valuations (z : Lˣ)
    (h : ∀ V : ValuationSubring K, (∀ a, algebraMap R K a ∈ V) →
      ∃ w : Vˣ, Units.map (algebraMap V K).toMonoidHom w =
        Units.map (algebraMap L K).toMonoidHom z) :
    ∃ a : Rˣ, Units.map (algebraMap R L).toMonoidHom a = z := by
  obtain ⟨a,ha⟩ := scalar_of_valuations (R := R) (K := K) z.val (by
    intro V hV
    obtain ⟨w,hw⟩ := h V hV
    have he : (w.val : K) = algebraMap L K z.val := congrArg Units.val hw
    rw [← he]
    exact w.val.property)
  obtain ⟨b,hb⟩ := scalar_of_valuations (R := R) (K := K) (z⁻¹).val (by
    intro V hV
    obtain ⟨w,hw⟩ := h V hV
    have hw' := congrArg Inv.inv hw
    rw [← map_inv,← map_inv] at hw'
    have he : ((w⁻¹).val : K) = algebraMap L K (z⁻¹).val := congrArg Units.val hw'
    rw [← he]
    exact (w⁻¹).val.property)
  have hab : a * b = 1 := by
    apply IsFractionRing.injective R L
    rw [map_mul,ha,hb,Units.mul_inv,map_one]
  exact ⟨⟨a,b,hab,(mul_comm _ _).trans hab⟩,Units.ext ha⟩

end Tests

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
