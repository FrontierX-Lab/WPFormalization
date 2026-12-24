import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPrescribedCartierPoint
import Mathlib.RingTheory.DedekindDomain.Dvr

/-! At a closed point of an original normal curve the positive orders
of two nonzero vanishing coefficients can be matched on an actual
affine neighbourhood, with their ratio a genuine unit there. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1500000 in
-- Read both orders at the actual DVR and clear the denominator of their unit ratio.
/-- Two nonzero elements vanishing at the same prime of a Dedekind
domain have positive powers that agree after multiplication by
coefficients outside the original prime. -/
theorem actualDedekindCurve_matchingVanishingPowers
    (A : Type) [CommRing A] [IsDedekindDomain A]
    (p : Ideal A) [p.IsPrime] {a b : A}
    (ha₀ : a ≠ 0) (hb₀ : b ≠ 0) (ha : a ∈ p) (hb : b ∈ p) :
    ∃ (m d : ℕ) (c u : A), 0 < m ∧ 0 < d ∧ c ∉ p ∧ u ∉ p ∧ c * a ^ m = u * b ^ d := by
  let T := Localization.AtPrime p
  let i := algebraMap A T
  have hp : p ≠ ⊥ := fun h ↦ ha₀ (Ideal.mem_bot.mp (h ▸ ha))
  let _ : IsDiscreteValuationRing T :=
    ((isDedekindDomain_iff_isDiscreteValuationRing_atPrime (A := A)).mp inferInstance).2
      p hp inferInstance
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible T
  have hInj : Function.Injective i := IsLocalization.injective T p.primeCompl_le_nonZeroDivisors
  have hA₀ : i a ≠ 0 := (map_ne_zero_iff i hInj).mpr ha₀
  have hB₀ : i b ≠ 0 := (map_ne_zero_iff i hInj).mpr hb₀
  obtain ⟨d, uA, hA⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hA₀ hπ
  obtain ⟨m, uB, hB⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hB₀ hπ
  have hd : 0 < d := by
    by_contra h
    have hd' : d = 0 := Nat.eq_zero_of_not_pos h
    have hUnit : IsUnit (i a) := by simpa only [hd', pow_zero, mul_one, hA] using uA.isUnit
    exact (show a ∉ p from (IsLocalization.AtPrime.isUnit_to_map_iff T p a).mp hUnit) ha
  have hm : 0 < m := by
    by_contra h
    have hm' : m = 0 := Nat.eq_zero_of_not_pos h
    have hUnit : IsUnit (i b) := by simpa only [hm', pow_zero, mul_one, hB] using uB.isUnit
    exact (show b ∉ p from (IsLocalization.AtPrime.isUnit_to_map_iff T p b).mp hUnit) hb
  let v : Tˣ := uA ^ m * (uB ^ d)⁻¹
  have hUV : (v : T) * ↑(uB ^ d) = ↑(uA ^ m) := by
    rw [← Units.val_mul]
    simp only [v, mul_assoc, inv_mul_cancel, mul_one]
  have hRatio : i a ^ m = (v : T) * i b ^ d := by
    rw [hA, hB, mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm d m, ← mul_assoc]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hUV]
  obtain ⟨u, c, huv⟩ := IsLocalization.exists_mk'_eq p.primeCompl (v : T)
  have hu : u ∉ p :=
    (IsLocalization.AtPrime.isUnit_mk'_iff T p u c).mp (huv.symm ▸ v.isUnit)
  refine ⟨m, d, c, u, hm, hd, c.property, hu, hInj ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, hRatio, ← huv]
  rw [mul_comm (i c), mul_assoc, mul_comm (i b ^ d), ← mul_assoc]
  rw [IsLocalization.mk'_spec]

set_option maxHeartbeats 1800000 in
-- Match the orders in the true local affine ring, then use the original basic open restriction.
/-- At its actual point, an affine chart of a normal integral curve
admits a smaller original affine neighbourhood on which the two
vanishing coefficients have positive powers differing by a unit. -/
theorem actualNormalCurve_matchingVanishingPowers_on_affineOpen
    {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (hDim : topologicalKrullDim X ≤ 1) (U : X.affineOpens)
    [IsIntegrallyClosed Γ(X, U.val)] (x : Spec Γ(X, U.val))
    {a b : Γ(X, U.val)} (ha₀ : a ≠ 0) (hb₀ : b ≠ 0) (ha : a ∈ x.asIdeal) (hb : b ∈ x.asIdeal) :
    ∃ (V : X.affineOpens) (hVU : V.val ≤ U.val) (m d : ℕ) (c : Γ(X, V.val)ˣ),
      U.property.fromSpec x ∈ V.val ∧ 0 < m ∧ 0 < d ∧
        (X.presheaf.map (homOfLE hVU).op a) ^ m =
          (c : Γ(X, V.val)) * (X.presheaf.map (homOfLE hVU).op b) ^ d := by
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let A := Γ(X, U.val)
  let _ : Nonempty U.val := ⟨U.property.isoSpec.inv x⟩
  let _ : IsDomain A := inferInstanceAs (IsDomain Γ(X, U.val))
  let _ : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian U
  let _ : Ring.KrullDimLE 1 A := by
    rw [Ring.krullDimLE_iff, Nat.cast_one, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A]
    change topologicalKrullDim (Spec A) ≤ 1
    rw [← IsHomeomorph.topologicalKrullDim_eq _ U.property.isoSpec.hom.homeomorph.isHomeomorph]
    exact (topologicalKrullDim_subspace_le X U.val).trans hDim
  let _ : Ring.DimensionLEOne A := ⟨fun {_} h₁ h₂ ↦ h₂.isMaximal_of_ne_bot h₁⟩
  let _ : IsDedekindDomain A := (isDedekindDomain_iff A (FractionRing A)).mpr
    ⟨inferInstance, inferInstance, inferInstance,
      fun {_} ↦ (isIntegrallyClosed_iff _).mp inferInstance⟩
  obtain ⟨m, d, c, u, hm, hd, hc, hu, hEq⟩ :=
    actualDedekindCurve_matchingVanishingPowers A x.asIdeal ha₀ hb₀ ha hb
  let t := c * u
  have ht : t ∉ x.asIdeal := fun ht ↦ (x.isPrime.mem_or_mem ht).elim hc hu
  let V : X.affineOpens := ⟨X.basicOpen t, U.property.basicOpen t⟩
  let hVU : V.val ≤ U.val := X.basicOpen_le t
  let B := Γ(X, V.val)
  let f := X.presheaf.map (homOfLE hVU).op
  let _ : Algebra A B := f.hom.toAlgebra
  let _ : IsLocalization.Away t B := U.property.isLocalization_basicOpen t
  have hPair : IsUnit (f c * f u) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit t
  have hUnits := (Commute.isUnit_mul_iff (Commute.all (f c) (f u))).mp hPair
  let vC := hUnits.1.unit
  let vU := hUnits.2.unit
  have hC : (vC : B) = f c := IsUnit.unit_spec _
  have hU : (vU : B) = f u := IsUnit.unit_spec _
  refine ⟨V, hVU, m, d, vU * vC⁻¹, ?_, hm, hd, ?_⟩
  · change x ∈ U.property.fromSpec ⁻¹ᵁ X.basicOpen t
    rw [U.property.fromSpec_preimage_basicOpen]
    exact ht
  · change f a ^ m = (↑(vU * vC⁻¹) : B) * f b ^ d
    have h := congrArg f hEq
    change f (c * a ^ m) = f (u * b ^ d) at h
    rw [map_mul, map_mul, map_pow, map_pow, ← hC, ← hU] at h
    calc
      _ = (↑vC⁻¹ : B) * ((vC : B) * f a ^ m) := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = _ := by rw [h, ← mul_assoc, ← Units.val_mul, mul_comm (vC⁻¹ : Bˣ) vU]

end WP.AlgebraicGeometry.MarkedCurves
