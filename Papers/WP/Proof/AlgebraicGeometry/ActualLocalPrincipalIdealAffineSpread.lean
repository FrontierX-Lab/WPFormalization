import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Noetherian.Basic

/-! A principal ideal at an actual prime spreads to one principal
localization of the original affine ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1050000 in
-- Keep the original numerator of the local generator and clear all finite relation denominators.
/-- If the maximal ideal of the actual prime localization is principal,
the original prime ideal becomes principal on one original affine
neighbourhood of that prime. -/
theorem actualPrimeIdeal_exists_principalAway
    (R : Type) [CommRing R] [IsNoetherianRing R] (p : Ideal R) [p.IsPrime]
    (h : (p.map (algebraMap R (Localization.AtPrime p))).IsPrincipal) :
    ∃ (d a : R), d ∉ p ∧ a ∈ p ∧
      p.map (algebraMap R (Localization.Away d)) =
        Ideal.span {algebraMap R (Localization.Away d) a} := by
  classical
  let S := Localization.AtPrime p
  let f := algebraMap R S
  obtain ⟨z, hz⟩ := h
  obtain ⟨a, s, hza⟩ := IsLocalization.exists_mk'_eq p.primeCompl z
  have hp : p.map f = Ideal.span {f a} := by
    rw [hz, ← hza, ← IsLocalization.mk'_spec S a s]
    exact (Ideal.span_singleton_mul_right_unit (IsLocalization.map_units S s) _).symm
  have ha : a ∈ p := by
    have hM : f a ∈ p.map f := hp.symm ▸ Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc, hca⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      p.primeCompl S p a).mp hM
    exact (‹p.IsPrime›.mem_or_mem hca).resolve_left hc
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian p
  let V := {x : R // x ∈ F}
  let _ : Fintype V := inferInstanceAs (Fintype ↥F)
  have hDenom (x : V) : ∃ d ∉ p, d * x.val ∈ Ideal.span ({a} : Set R) := by
    have hx : x.val ∈ p := hF ▸ Ideal.subset_span x.property
    have hI : f x.val ∈ (Ideal.span ({a} : Set R)).map f := by
      rw [Ideal.map_span, Set.image_singleton, ← hp]
      exact Ideal.mem_map_of_mem f hx
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl S _ _).mp hI
  choose u hu hMul using hDenom
  let d : R := ∏ x : V, u x
  have hd : d ∉ p := p.primeCompl.prod_mem fun x _ ↦ hu x
  let T := Localization.Away d
  let g := algebraMap R T
  refine ⟨d, a, hd, ha, le_antisymm ?_ ?_⟩
  · rw [← (show Ideal.span (F : Set R) = p from hF), Ideal.map_span, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    let v : V := ⟨x, hx⟩
    obtain ⟨r, hEq⟩ := Finset.dvd_prod_of_mem u (Finset.mem_univ v)
    have hm : d * x ∈ Ideal.span ({a} : Set R) := by
      change (∏ j : V, u j) * x ∈ _
      rw [hEq, mul_comm (u v) r, mul_assoc]
      exact Ideal.mul_mem_left _ _ (hMul v)
    have hMap : g d * g x ∈ Ideal.span {g a} := by
      rw [← map_mul, ← Set.image_singleton, ← Ideal.map_span]
      exact Ideal.mem_map_of_mem g hm
    have hUnit : IsUnit (g d) := IsLocalization.map_units T
      (⟨d, ⟨1, pow_one _⟩⟩ : Submonoid.powers d)
    exact (Ideal.unit_mul_mem_iff_mem _ hUnit).mp hMap
  · rw [Ideal.span_le]
    rintro _ rfl
    exact Ideal.mem_map_of_mem g ha

end WP.AlgebraicGeometry.MarkedCurves
