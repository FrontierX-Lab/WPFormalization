import Papers.WP.Proof.AlgebraicGeometry.ActualMonoSquareZeroSurjective

/-! A nonzero finitely generated square-zero ideal is detected by a
one-dimensional small extension, even without Noetherian hypotheses. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.SmallExtension

variable {A B : Type} [CommRing A] [CommRing B]

private theorem isolate (J : Ideal A) (hJ : J.FG) (hne : J ≠ ⊥) :
    ∃ (x : A) (K : Ideal A), x ∉ K ∧ J = Ideal.span {x} ⊔ K := by
  classical
  obtain ⟨s, rfl⟩ := hJ
  change Ideal.span (s : Set A) ≠ ⊥ at hne
  induction s using Finset.induction_on with
  | empty => exact False.elim (hne (by rw [Finset.coe_empty, Ideal.span_empty]))
  | @insert a s _ ih =>
    rw [Finset.coe_insert, Ideal.span_insert] at hne ⊢
    by_cases h : a ∈ Ideal.span (s : Set A)
    · rw [sup_eq_right.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h)] at hne ⊢
      exact ih hne
    exact ⟨a, _, h, rfl⟩

private theorem exclude [IsLocalRing A] (K : Ideal A) (x : A) (hx : x ∉ K) :
    x ∉ K ⊔ IsLocalRing.maximalIdeal A * Ideal.span {x} := by
  intro h
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp h
  obtain ⟨m, hm, rfl⟩ := Ideal.mem_mul_span_singleton.mp hz
  have hn : ¬ IsUnit m := hm
  have hu : IsUnit (1 - m) :=
    (IsLocalRing.isUnit_or_isUnit_of_isUnit_add
      (show IsUnit ((1 - m) + m) by rw [sub_add_cancel]; exact isUnit_one)).resolve_right hn
  have hy' : (1 - m) * x ∈ K := by
    rw [sub_mul, one_mul, ← eq_sub_iff_add_eq.mpr he]
    exact hy
  have hd := K.mul_mem_left (↑hu.unit⁻¹ : A) hy'
  apply hx
  have hmul : (↑hu.unit⁻¹ : A) * (1 - m) = 1 := hu.unit.inv_mul
  rwa [← mul_assoc, hmul, one_mul] at hd

/-- A local quotient isolating a single nonzero socle element. -/
theorem isolate_local [IsLocalRing A] (J : Ideal A) (hJ : J.FG)
    (hne : J ≠ ⊥) (hsq : J ^ 2 = ⊥) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (u : A →+* R) (x : R),
      x ≠ 0 ∧ x * x = 0 ∧ (∀ m ∈ IsLocalRing.maximalIdeal R, m * x = 0) ∧
        J.map u = Ideal.span {x} := by
  obtain ⟨x, K, hx, he⟩ := isolate J hJ hne
  let L := K ⊔ IsLocalRing.maximalIdeal A * Ideal.span {x}
  let R := A ⧸ L
  let u := Ideal.Quotient.mk L
  have hu : u x ≠ 0 := fun h => exclude K x hx (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have : Nontrivial R := ⟨u x, 0, hu⟩
  have hR : IsLocalRing R := IsLocalRing.of_surjective' u Ideal.Quotient.mk_surjective
  refine ⟨R, inferInstance, hR, u, u x, hu, ?_, ?_, ?_⟩
  · have hj : x ∈ J := by
      rw [he]
      exact Submodule.mem_sup_left (Ideal.mem_span_singleton_self x)
    have h : x * x = 0 := Ideal.mem_bot.mp (by
      rw [← hsq, pow_two]
      exact Ideal.mul_mem_mul hj hj)
    rw [← map_mul, h, map_zero]
  · intro m hm
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective m
    have ha : a ∈ IsLocalRing.maximalIdeal A :=
      fun h => (show ¬ IsUnit (u a) from hm) (h.map u)
    change u a * u x = 0
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Submodule.mem_sup_right (Ideal.mul_mem_mul ha (Ideal.mem_span_singleton_self x)))
  have hk : K.map u = ⊥ := le_bot_iff.mp (by
    rw [← Ideal.map_quotient_self L]
    exact Ideal.map_mono (show K ≤ L from le_sup_left))
  rw [he, Ideal.map_sup, hk, sup_bot_eq, Ideal.map_span, Set.image_singleton]

/-- Every nonzero finitely generated square-zero ideal admits an image of length one. -/
theorem isolate_any (J : Ideal A) (hJ : J.FG) (hne : J ≠ ⊥) (hsq : J ^ 2 = ⊥) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (u : A →+* R) (x : R),
      x ≠ 0 ∧ x * x = 0 ∧ (∀ m ∈ IsLocalRing.maximalIdeal R, m * x = 0) ∧
        J.map u = Ideal.span {x} := by
  obtain ⟨a, ha, han⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  by_contra hn
  apply han
  apply eq_zero_of_localization
  intro M hM
  let f := algebraMap A (Localization.AtPrime M)
  by_contra h
  have hne' : J.map f ≠ ⊥ := by
    intro hz
    exact h (Ideal.mem_bot.mp (hz ▸ Ideal.mem_map_of_mem f ha))
  have hsq' : J.map f ^ 2 = ⊥ := by rw [← Ideal.map_pow, hsq, Ideal.map_bot]
  obtain ⟨R, iR, iL, u, x, hx, hx', hm, he⟩ :=
    isolate_local (J.map f) (Ideal.FG.map hJ f) hne' hsq'
  rw [Ideal.map_map] at he
  exact hn ⟨R, iR, iL, u.comp f, x, hx, hx', hm, he⟩

end WP.AlgebraicGeometry.SmallExtension
