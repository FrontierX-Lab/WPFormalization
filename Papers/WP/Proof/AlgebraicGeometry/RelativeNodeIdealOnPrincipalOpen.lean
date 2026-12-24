import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Away.Basic

/-! Finite ideals of the actual affine neighborhood can be compared by testing their localized ideals. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

/-- Inclusion of finite actual defining ideals at a prime holds on a principal neighborhood of that prime. -/
theorem relativeNodeIdealLe_onPrincipalOpen {A : Type*} [CommRing A]
    (I J q : Ideal A) [q.IsPrime] (hFin : I.FG)
    (hLocal : I.map (algebraMap A (Localization.AtPrime q)) ≤ J.map (algebraMap A (Localization.AtPrime q))) :
    ∃ d ∉ q, I.map (algebraMap A (Localization.Away d)) ≤ J.map (algebraMap A (Localization.Away d)) := by
  classical
  obtain ⟨t, ht⟩ := hFin
  have hDen (x : ↥t) : ∃ s : q.primeCompl, (s : A) * (x : A) ∈ J := by
    have hx : (x : A) ∈ I := ht ▸ Ideal.subset_span x.property
    have hMap := hLocal (Ideal.mem_map_of_mem (algebraMap A (Localization.AtPrime q)) hx)
    obtain ⟨s, hs, hmem⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      q.primeCompl (Localization.AtPrime q) J (x : A)).mp hMap
    exact ⟨⟨s, hs⟩, hmem⟩
  choose s hs using hDen
  let d : q.primeCompl := ∏ x ∈ t.attach, s x
  let T := Localization.Away (d : A)
  refine ⟨d, d.property, ?_⟩
  rw [← ht, Ideal.map_span, Ideal.span_le, Set.image_subset_iff]
  intro x hx
  let xx : ↥t := ⟨x, hx⟩
  have hDiv : (s xx : A) ∣ (d : A) := by
    exact map_dvd (Submonoid.subtype q.primeCompl) (Finset.dvd_prod_of_mem s (Finset.mem_attach t xx))
  obtain ⟨c, hc⟩ := hDiv
  have hIn : (d : A) * x ∈ J := by
    have hEq : (d : A) * x = c * ((s xx : A) * x) := by rw [hc]; ac_rfl
    rw [hEq]
    exact J.mul_mem_left c (hs xx)
  have hUnit : IsUnit (algebraMap A T (d : A)) := IsLocalization.Away.algebraMap_isUnit (S := T) (d : A)
  apply (Ideal.unit_mul_mem_iff_mem _ hUnit).mp
  rw [← map_mul]
  exact Ideal.mem_map_of_mem _ hIn

/-- Equality of finite affine ideals at a prime descends to one true principal open when the reverse inclusion is already global. -/
theorem relativeNodeIdealEq_onPrincipalOpen {A : Type*} [CommRing A]
    (I J q : Ideal A) [q.IsPrime] (hFin : I.FG) (hJI : J ≤ I)
    (hLocal : I.map (algebraMap A (Localization.AtPrime q)) = J.map (algebraMap A (Localization.AtPrime q))) :
    ∃ d ∉ q, I.map (algebraMap A (Localization.Away d)) = J.map (algebraMap A (Localization.Away d)) := by
  obtain ⟨d, hd, hLe⟩ := relativeNodeIdealLe_onPrincipalOpen I J q hFin hLocal.le
  exact ⟨d, hd, le_antisymm hLe (Ideal.map_mono hJI)⟩

end WP.AlgebraicGeometry
