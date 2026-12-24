import Papers.WP.Proof.AlgebraicGeometry.ActualLocalArtinEtaleCondition

/-! An induction principle on local Artin rings with a specified residue field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry

private theorem socleGenerator (B : Type) [CommRing B] [IsLocalRing B] [IsArtinianRing B]
    (hm : IsLocalRing.maximalIdeal B ≠ ⊥) :
    ∃ x : B, x ≠ 0 ∧ x ∈ IsLocalRing.maximalIdeal B ∧
      ∀ b ∈ IsLocalRing.maximalIdeal B, b * x = 0 := by
  let m := IsLocalRing.maximalIdeal B
  have h : IsNilpotent m := (isArtinianRing_iff_isNilpotent_maximalIdeal B).mp inferInstance
  have hp : 0 < nilpotencyClass m := pos_nilpotencyClass_iff.mpr h
  have hn : nilpotencyClass m ≠ 1 := fun e => hm (eq_zero_of_nilpotencyClass_eq_one e)
  let d := nilpotencyClass m - 1
  have hd : d ≠ 0 := by unfold d; omega
  have hi : m ^ d ≠ ⊥ := pow_pred_nilpotencyClass h
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  refine ⟨x, hx', Ideal.pow_le_self hd hx, ?_⟩
  intro b hb
  have he : m * m ^ d = ⊥ := by
    rw [← pow_succ', show d + 1 = nilpotencyClass m from Nat.sub_add_cancel hp]
    exact pow_nilpotencyClass h
  exact Ideal.mem_bot.mp (he ▸ Ideal.mul_mem_mul hb hx)

private theorem strictKernel {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (I : Ideal B) (hI : I ≠ ⊥) :
    RingHom.ker f < RingHom.ker ((Ideal.Quotient.mk I).comp f) := by
  refine lt_of_le_not_ge ?_ ?_
  · intro x hx
    change Ideal.Quotient.mk I (f x) = 0
    rw [show f x = 0 from hx, map_zero]
  · intro h
    obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨b, rfl⟩ := hf x
    exact hx' (h (show b ∈ RingHom.ker ((Ideal.Quotient.mk I).comp f) from
      Ideal.Quotient.eq_zero_iff_mem.mpr hx))

/-- To establish a property for all local Artin rings with the specified residue
field, it suffices to treat isomorphisms and extensions by one socle generator. -/
theorem actualLocalArtinSocleInduction {K : Type} [Field K]
    (P : ∀ (A : Type) [CommRing A], (A →+* K) → Prop)
    (base : ∀ (A : Type) [CommRing A] (ρ : A →+* K), Function.Bijective ρ → P A ρ)
    (step : ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsArtinianRing A]
      (ρ : A →+* K) (e : A), e ≠ 0 → e ∈ IsLocalRing.maximalIdeal A →
      (∀ x ∈ IsLocalRing.maximalIdeal A, x * e = 0) →
      ∀ u : (A ⧸ Ideal.span {e}) →+* K,
        u.comp (Ideal.Quotient.mk (Ideal.span {e})) = ρ → P _ u → P A ρ)
    {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (ρ₀ : A →+* K) (hρ₀ : Function.Surjective ρ₀) : P A ρ₀ := by
  by_contra fail
  let bad : Set (Ideal A) := {J | ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B)
      (_ : IsArtinianRing B) (f : A →+* B), Function.Surjective f ∧ RingHom.ker f = J ∧
      ∃ ρ : B →+* K, Function.Surjective ρ ∧ ¬ P B ρ}
  have hb : bad.Nonempty :=
    ⟨_, A, inferInstance, inferInstance, inferInstance, RingHom.id A,
      Function.surjective_id, rfl, ρ₀, hρ₀, fail⟩
  obtain ⟨J, ⟨B, _, _, _, f, hf, rfl, ρ, hr, hn⟩, hmax⟩ := wellFounded_gt.has_min bad hb
  have he := IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hr)
  have hm : IsLocalRing.maximalIdeal B ≠ ⊥ := by
    intro h
    exact hn (base B ρ ⟨(RingHom.injective_iff_ker_eq_bot ρ).mpr (he.trans h), hr⟩)
  obtain ⟨x, hx, hxm, hk⟩ := socleGenerator B hm
  let I := Ideal.span ({x} : Set B)
  let p := Ideal.Quotient.mk I
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hx
  have hi : I ≤ IsLocalRing.maximalIdeal B :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)
  let _ : Nontrivial (B ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (hi.trans_lt (IsLocalRing.maximalIdeal.isMaximal B).lt_top).ne
  let _ : IsLocalRing (B ⧸ I) := IsLocalRing.of_surjective' p Ideal.Quotient.mk_surjective
  have hρ : I ≤ RingHom.ker ρ := hi.trans_eq he.symm
  let u := Ideal.Quotient.lift I ρ (fun _ hy => hρ hy)
  have hu : u.comp p = ρ := Ideal.Quotient.lift_comp_mk _ _ _
  have hu' : Function.Surjective u := by
    intro z
    obtain ⟨b, rfl⟩ := hr z
    exact ⟨p b, DFunLike.congr_fun hu b⟩
  apply hn
  apply step B ρ x hx hxm hk u hu
  by_contra h
  apply hmax _ _ (strictKernel f hf I hI)
  exact ⟨B ⧸ I, inferInstance, inferInstance, inferInstance, p.comp f,
    Ideal.Quotient.mk_surjective.comp hf, rfl, u, hu', h⟩

end WP.AlgebraicGeometry
