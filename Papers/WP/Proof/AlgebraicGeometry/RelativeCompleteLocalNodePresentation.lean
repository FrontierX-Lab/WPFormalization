import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Papers.WP.Proof.AlgebraicGeometry.FlatQuotientKernelReduction
import Papers.WP.Proof.AlgebraicGeometry.RelativeBinaryPowerSeriesCoordinates
import Papers.WP.Proof.AlgebraicGeometry.RelativeCompleteLocalCoordinates
import Papers.WP.Proof.AlgebraicGeometry.RelativeCompleteLocalNodeRelation
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodalPowerSeriesClosedFibre

/-! The hypersurface presentation of a flat complete local algebra at a split ordinary node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsLocalRing MvPowerSeries

namespace WP.AlgebraicGeometry

variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
  [IsNoetherianRing B] [IsAdicComplete (maximalIdeal A) A] [IsAdicComplete (maximalIdeal B) B]
  [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]

local notation "P" => MvPowerSeries (Fin 2) A
local notation "J" => Ideal.map (algebraMap A B) (maximalIdeal A)
local notation "K" => Ideal.span ({X 0 * X 1} : Set P) ⊔ Ideal.map (algebraMap A P) (maximalIdeal A)

/-- The actual relative formal hypersurface over a flat complete local algebra lifts the prescribed binary coordinates on its closed fibre. -/
theorem completeLocalNodalPresentation_of_coordinate_lifts
    (u v : B) (hu : u ∈ maximalIdeal B) (hv : v ∈ maximalIdeal B)
    (hres : Function.Surjective ((residue B).comp (algebraMap A B)))
    (hmax : maximalIdeal B ≤ J ⊔ Ideal.span {u, v}) (hproduct : u * v ∈ J)
    (g : P →ₐ[A] B ⧸ J)
    (hgX : g (X 0) = Ideal.Quotient.mk J u ∧ g (X 1) = Ideal.Quotient.mk J v)
    (hgker : RingHom.ker g.toRingHom = K) :
    ∃ h ∈ maximalIdeal A, ∃ e : (P ⧸ Ideal.span {X 0 * X 1 - C h}) ≃ₐ[A] B,
      (Ideal.Quotient.mkₐ A J).comp (e.toAlgHom.comp (Ideal.Quotient.mkₐ A _)) = g := by
  have hJ : J ≤ maximalIdeal B := map_maximalIdeal_le _
  let q : B →ₐ[A] B ⧸ J := Ideal.Quotient.mkₐ A J
  let : Nontrivial (B ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hJ)
  let : IsLocalRing (B ⧸ J) := .of_surjective' q.toRingHom Ideal.Quotient.mk_surjective
  let : IsLocalHom q.toRingHom := .of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨u', v', h, hh, hu', hv', hrelation⟩ :=
    completeLocalNodalRelation (algebraMap A B) u v hres hmax hproduct
  have hu₀ : u' ∈ maximalIdeal B := by simpa using (maximalIdeal B).add_mem (hJ hu') hu
  have hv₀ : v' ∈ maximalIdeal B := by simpa using (maximalIdeal B).add_mem (hJ hv') hv
  let w : Fin 2 → B := ![u', v']
  have hw (i : Fin 2) : w i ∈ maximalIdeal B := by fin_cases i <;> assumption
  have hwrange : Set.range w = {u', v'} := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [w]
    · intro ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hgen : maximalIdeal B ≤ J ⊔ Ideal.span (Set.range w) := by
    rw [hwrange, relativeNodalCoordinateIdeal_eq_of_congruent J hu' hv']
    exact hmax
  obtain ⟨F, hF, hFX⟩ := completeLocalPowerSeriesCoordinates w hw hres hgen
  have hmod : q.comp F = g := by
    apply AlgHom.coe_ringHom_injective
    apply binaryPowerSeries_hom_ext_of_adic (maximalIdeal (B ⧸ J))
    · intro a
      exact ((q.comp F).commutes a).trans (g.commutes a).symm
    · intro i
      fin_cases i
      · show q (F (X 0)) = g (X 0)
        rw [hFX, hgX.1]
        exact Ideal.Quotient.eq.mpr hu'
      · show q (F (X 1)) = g (X 1)
        rw [hFX, hgX.2]
        exact Ideal.Quotient.eq.mpr hv'
    · intro i
      show q (F (X i)) ∈ _
      rw [hFX]
      exact map_maximalIdeal_le q.toRingHom (Ideal.mem_map_of_mem _ (hw i))
  let r : P := X 0 * X 1 - C h
  let I : Ideal P := Ideal.span {r}
  have hFr : F r = 0 := by
    change F (X 0 * X 1 - algebraMap A P h) = 0
    rw [map_sub, map_mul, hFX, hFX, F.commutes]
    exact sub_eq_zero.mpr hrelation
  have hI : I ≤ RingHom.ker F.toRingHom := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hFr)
  have hClosed : RingHom.ker F.toRingHom ≤ I ⊔ (maximalIdeal A).map (algebraMap A P) := by
    calc
      RingHom.ker F.toRingHom ≤ RingHom.ker g.toRingHom := by
        rw [← hmod]
        intro b hb
        change q (F b) = 0
        rw [show F b = 0 from hb, map_zero]
      _ ≤ _ := by
        rw [hgker]
        refine sup_le (Ideal.span_le.mpr ?_) le_sup_right
        intro x hx
        have hr : r ∈ I := Ideal.subset_span (Set.mem_singleton _)
        have hc : C h ∈ (maximalIdeal A).map (algebraMap A P) := Ideal.mem_map_of_mem _ hh
        rcases Set.mem_singleton_iff.mp hx with rfl
        have hsum := (I ⊔ (maximalIdeal A).map (algebraMap A P)).add_mem
          (Ideal.mem_sup_left hr) (Ideal.mem_sup_right hc)
        change (X 0 * X 1 - C h : P) + C h ∈ _ at hsum
        rw [sub_add_cancel] at hsum
        exact hsum
  have hJacobson : (maximalIdeal A).map (algebraMap A P) ≤ (⊥ : Ideal P).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change ¬ IsUnit (C a : P)
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_C]
    exact ha
  have hker := flatQuotientKernel_eq_of_reduction F hF (maximalIdeal A) I hI hJacobson hClosed
  let e := (Ideal.quotientEquivAlgOfEq A hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hF)
  refine ⟨h, hh, e, ?_⟩
  rw [← hmod]
  ext b
  rfl

end WP.AlgebraicGeometry
