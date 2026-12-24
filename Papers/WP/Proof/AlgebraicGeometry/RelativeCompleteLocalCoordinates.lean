import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.MvPowerSeries.Evaluation
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! Actual formal coordinates of a complete local algebra from generators of its closed fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsLocalRing WithIdeal

namespace WP.AlgebraicGeometry

variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

/-- Closed-fibre generators and surjectivity on residue fields make the complete local coefficient map onto the quotient. -/
theorem completeLocalQuotientSurjective [IsNoetherianRing B] [IsAdicComplete (maximalIdeal A) A]
    (f : A →+* B) [IsLocalHom f] (J : Ideal B) (hJ : J ≤ maximalIdeal B)
    (hres : Function.Surjective ((residue B).comp f))
    (hmax : maximalIdeal B ≤ (maximalIdeal A).map f ⊔ J) :
    Function.Surjective ((Ideal.Quotient.mk J).comp f) := by
  let q := Ideal.Quotient.mk J
  let g := q.comp f
  let : Nontrivial (B ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hJ)
  let : IsLocalRing (B ⧸ J) := .of_surjective' q Ideal.Quotient.mk_surjective
  let : IsLocalHom q := .of_surjective q Ideal.Quotient.mk_surjective
  let : IsLocalHom g := RingHom.isLocalHom_comp q f
  have hMap : (maximalIdeal A).map g = maximalIdeal (B ⧸ J) := by
    apply le_antisymm (map_maximalIdeal_le g)
    rw [← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective]
    calc
      _ ≤ ((maximalIdeal A).map f ⊔ J).map q := Ideal.map_mono hmax
      _ = _ := by simp [g, Ideal.map_sup, Ideal.map_map, q]
  let : IsHausdorff ((maximalIdeal A).map g) (B ⧸ J) := by rw [hMap]; infer_instance
  apply surjective_of_mk_map_comp_surjective (I := maximalIdeal A) g
  intro z
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, ha⟩ := hres (residue B b)
  refine ⟨a, Ideal.Quotient.eq.mpr ?_⟩
  rw [hMap]
  change q (f a) - q b ∈ maximalIdeal (B ⧸ J)
  rw [← map_sub]
  apply map_maximalIdeal_le q
  apply Ideal.mem_map_of_mem q
  exact (residue_eq_zero_iff _).mp (by simpa only [map_sub, RingHom.comp_apply] using sub_eq_zero.mpr ha)

variable [IsNoetherianRing B] [IsAdicComplete (maximalIdeal A) A]
  [IsAdicComplete (maximalIdeal B) B] [Algebra A B] [IsLocalHom (algebraMap A B)]

/-- A finite list of generators of the closed fibre gives a surjective homomorphism from the actual formal power-series ring. -/
theorem completeLocalPowerSeriesCoordinates {n : ℕ} (x : Fin n → B) (hx : ∀ i, x i ∈ maximalIdeal B)
    (hres : Function.Surjective ((residue B).comp (algebraMap A B)))
    (hmax : maximalIdeal B ≤ (maximalIdeal A).map (algebraMap A B) ⊔ Ideal.span (Set.range x)) :
    ∃ F : MvPowerSeries (Fin n) A →ₐ[A] B, Function.Surjective F ∧ ∀ i, F (MvPowerSeries.X i) = x i := by
  let K := Ideal.span (Set.range x)
  have hK : K ≤ maximalIdeal B := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hx i)
  have ha := completeLocalQuotientSurjective (algebraMap A B) K hK hres hmax
  let : WithIdeal A := ⟨⊥⟩
  let : DiscreteTopology A := is_bot_adic_iff.mp rfl
  let : WithIdeal B := ⟨maximalIdeal B⟩
  obtain ⟨hComplete, hSeparated⟩ := (IsAdic.isAdicComplete_iff (I := maximalIdeal B) rfl).mp
    (inferInstance : IsAdicComplete (maximalIdeal B) B)
  let := hComplete
  let := hSeparated
  let hxEval : MvPowerSeries.HasEval x :=
    ⟨fun i => WithIdeal.isTopologicallyNilpotent_of_mem (hx i), by simp [Filter.cofinite_eq_bot]⟩
  let F : MvPowerSeries (Fin n) A →ₐ[A] B := {
    __ := MvPowerSeries.eval₂Hom (φ := algebraMap A B) continuous_of_discreteTopology hxEval
    commutes' c := by
      change MvPowerSeries.eval₂Hom (φ := algebraMap A B) continuous_of_discreteTopology hxEval (MvPowerSeries.C c) = _
      rw [MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_C]
  }
  have hX (i : Fin n) : F (MvPowerSeries.X i) = x i := by
    change MvPowerSeries.eval₂Hom (φ := algebraMap A B) continuous_of_discreteTopology hxEval (MvPowerSeries.X i) = _
    rw [MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_X]
  let J : Ideal (MvPowerSeries (Fin n) A) := Ideal.span (Set.range MvPowerSeries.X)
  have hImage : J.map F.toRingHom = K := by
    rw [Ideal.map_span, ← Set.range_comp]
    exact congrArg Ideal.span (congrArg Set.range (funext hX))
  let : IsHausdorff (J.map F.toRingHom) B := by
    rw [hImage]
    exact IsHausdorff.of_isLocalRing K B (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hK)
  refine ⟨F, surjective_of_mk_map_comp_surjective (I := J) F.toRingHom ?_, hX⟩
  intro z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, hb⟩ := ha (Ideal.Quotient.mk K b)
  refine ⟨MvPowerSeries.C a, Ideal.Quotient.eq.mpr ?_⟩
  rw [hImage]
  change F (algebraMap A _ a) - b ∈ K
  rw [F.commutes]
  exact Ideal.Quotient.eq.mp hb

end WP.AlgebraicGeometry
