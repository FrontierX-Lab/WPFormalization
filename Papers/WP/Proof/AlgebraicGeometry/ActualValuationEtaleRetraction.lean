import Papers.WP.Proof.AlgebraicGeometry.ActualGaussValuationChartCore
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineEtaleUniqueSection
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Valuation.ValuationRing

/-! Retractions through specified closed-fibre points over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace WP.AlgebraicGeometry.MarkedCurves.HenselianValuation

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    (K : Type) [Field K] [Algebra V K] [IsFractionRing V K] [IsAlgClosed K]
    {A : Type} [CommRing A] [Algebra V A]

set_option maxHeartbeats 900000 in
-- Embed the residue field at a generization in the given algebraically closed fraction field.
omit [ValuationRing V] in
private theorem generic_point [Algebra.QuasiFinite V A] (Q : Ideal A) [Q.IsPrime]
    [Q.LiesOver (⊥ : Ideal V)] :
    ∃ f : A →ₐ[V] K, RingHom.ker f.toRingHom = Q := by
  let p := (⊥ : Ideal V)
  let _ := Localization.AtPrime.algebraOfLiesOver p Q
  let e : p.ResidueField →+* K := IsFractionRing.lift (IsFractionRing.injective V K)
  let : Algebra p.ResidueField K := e.toAlgebra
  let _ : Module.Finite p.ResidueField Q.ResidueField := inferInstance
  let j : Q.ResidueField →ₐ[p.ResidueField] K := IsAlgClosed.lift
  let u := j.toRingHom.comp (algebraMap A Q.ResidueField)
  have hu (v : V) : u (algebraMap V A v) = algebraMap V K v := by
    change j (algebraMap A Q.ResidueField (algebraMap V A v)) = _
    rw [← IsScalarTower.algebraMap_apply V A, IsScalarTower.algebraMap_apply V p.ResidueField,
      j.commutes]
    exact IsFractionRing.lift_algebraMap (IsFractionRing.injective V K) v
  refine ⟨⟨u, hu⟩, ?_⟩
  ext x
  change j (algebraMap A Q.ResidueField x) = 0 ↔ x ∈ Q
  rw [map_eq_zero_iff j j.injective, Ideal.algebraMap_residueField_eq_zero]

omit [IsAlgClosed K] in
private theorem inside (P : Ideal A) [P.IsPrime] [P.LiesOver (maximalIdeal V)]
    (f : A →ₐ[V] K) (h : RingHom.ker f.toRingHom ≤ P) (x : A) :
    f x ∈ (algebraMap V K).range := by
  by_cases hz : f x = 0
  · exact ⟨0,(map_zero _).trans hz.symm⟩
  rcases (ValuationRing.iff_isInteger_or_isInteger V K).mp inferInstance (f x)
      with hx | ⟨v, hv⟩
  · exact hx
  have hm : algebraMap V K v * f x = 1 := by rw [hv, inv_mul_cancel₀ hz]
  have h₁ : algebraMap V A v * x - 1 ∈ P := by
    apply h
    change f (algebraMap V A v * x - 1) = 0
    rw [map_sub, map_mul, f.commutes, hm, map_one, sub_self]
  have hu : IsUnit v := by
    by_contra hnv
    have hv' : v ∈ maximalIdeal V := hnv
    rw [P.over_def (maximalIdeal V), Ideal.mem_under] at hv'
    have h₂ := P.sub_mem (P.mul_mem_right x hv') h₁
    rw [sub_sub_cancel] at h₂
    exact (Ideal.IsPrime.ne_top (I := P) inferInstance) ((P.eq_top_iff_one).mpr h₂)
  obtain ⟨w,hw⟩ := hu.exists_right_inv
  refine ⟨w, (hu.map (algebraMap V K)).mul_left_cancel ?_⟩
  rw [← map_mul, hw, map_one, hm]

set_option maxHeartbeats 850000 in
-- Combine going-down with the valuation condition, retaining the specified point.
include K in
/-- A flat quasi-finite algebra over a valuation ring with algebraically closed
fraction field admits a retraction through any given point of its closed fibre. -/
theorem retraction [Algebra.HasGoingDown V A] [Algebra.QuasiFinite V A]
    (P : Ideal A) [P.IsPrime] [P.LiesOver (maximalIdeal V)] :
    ∃ u : A →ₐ[V] V, (maximalIdeal V).comap u.toRingHom = P := by
  obtain ⟨Q,hQP,hQ,hq⟩ := P.exists_ideal_le_liesOver_of_le
    (p := (⊥ : Ideal V)) (q := maximalIdeal V) bot_le
  obtain ⟨f,hf⟩ := generic_point (V := V) K Q
  have hk : RingHom.ker f.toRingHom ≤ P := hf.symm ▸ hQP
  let ι := algebraMap V K
  let e : V ≃+* ι.range :=
    RingEquiv.ofBijective ι.rangeRestrict
      ⟨fun _ _ h => IsFractionRing.injective V K (congrArg Subtype.val h),
        ι.rangeRestrict_surjective⟩
  let r := e.symm.toRingHom.comp (f.toRingHom.codRestrict ι.range (inside K P f hk))
  have he (a : A) : algebraMap V K (r a) = f a :=
    congrArg Subtype.val (e.apply_symm_apply ⟨f a, inside K P f hk a⟩)
  have hc (v : V) : r (algebraMap V A v) = v :=
    IsFractionRing.injective V K ((he _).trans (f.commutes v))
  refine ⟨⟨r, hc⟩, ?_⟩
  ext x
  change r x ∈ maximalIdeal V ↔ x ∈ P
  have h : x - algebraMap V A (r x) ∈ P := by
    apply hk
    change f (x - algebraMap V A (r x)) = 0
    rw [map_sub, f.commutes, he, sub_self]
  rw [P.over_def (maximalIdeal V), Ideal.mem_under, ← P.add_mem_iff_right h, sub_add_cancel]

end WP.AlgebraicGeometry.MarkedCurves.HenselianValuation
