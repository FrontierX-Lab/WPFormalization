import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceCorrection

/-! The local Artin test at one prescribed complex point.
This pointwise variant of the Artin lifting argument in ActualLocalArtinEtaleRingLift
only needs the small extensions with the specified reduced map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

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

variable {R S : Type} [CommRing R] [CommRing S] (a : R →+* S) (c : ℂ →+* R)

/-- For a fixed rational point only, the residue map of each Artin test is prescribed. -/
def PointTest (w : S →+* ℂ) : Prop :=
  ∀ {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (s : R →+* A) (ρ : A →+* ℂ), ρ.comp (s.comp c) = RingHom.id ℂ →
    ∀ x : A, x ≠ 0 → x ∈ IsLocalRing.maximalIdeal A →
      (∀ b ∈ IsLocalRing.maximalIdeal A, b * x = 0) →
      ∀ z : S →+* (A ⧸ Ideal.span {x}),
        z.comp a = (Ideal.Quotient.mk (Ideal.span {x})).comp s →
        ∀ u : (A ⧸ Ideal.span {x}) →+* ℂ, u.comp (Ideal.Quotient.mk _) = ρ → u.comp z = w →
        ∃! t : S →+* A, t.comp a = s ∧ (Ideal.Quotient.mk (Ideal.span {x})).comp t = z

private theorem residue_lift {B : Type} [CommRing B] [IsLocalRing B]
    (s : R →+* B) (ρ : B →+* ℂ) (he : ρ.comp (s.comp c) = RingHom.id ℂ)
    (w : S →+* ℂ) (hw : w.comp a = ρ.comp s) (hm : IsLocalRing.maximalIdeal B = ⊥) :
    ∃! t : S →+* B, t.comp a = s ∧ ρ.comp t = w := by
  have hs : Function.Surjective ρ := fun x => ⟨s (c x), DFunLike.congr_fun he x⟩
  have hi := (RingHom.injective_iff_ker_eq_bot ρ).mpr
    ((IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hs)).trans hm)
  let t := (s.comp c).comp w
  have ht : ρ.comp t = w := by
    unfold t
    rw [← RingHom.comp_assoc, he, RingHom.id_comp]
  refine ⟨t, ⟨?_, ht⟩, ?_⟩
  · apply RingHom.ext
    intro r
    apply hi
    exact DFunLike.congr_fun (show ρ.comp (t.comp a) = ρ.comp s by
      rw [← RingHom.comp_assoc, ht, hw]) r
  · intro u hu
    exact RingHom.ext fun y => hi (DFunLike.congr_fun (hu.2.trans ht.symm) y)

/-- Unique lifting from the closed point of any local Artin complex algebra with
complex residue field follows from lifting across one-dimensional socle ideals. -/
theorem lift_from_residue (w : S →+* ℂ) (h : PointTest a c w)
    {A : Type} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] (s₀ : R →+* A) (ρ₀ : A →+* ℂ)
    (he₀ : ρ₀.comp (s₀.comp c) = RingHom.id ℂ)
    (hw₀ : w.comp a = ρ₀.comp s₀) :
    ∃! t : S →+* A, t.comp a = s₀ ∧ ρ₀.comp t = w := by
  by_contra fail
  let bad : Set (Ideal A) := {J | ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B)
      (_ : IsArtinianRing B) (f : A →+* B), Function.Surjective f ∧ RingHom.ker f = J ∧
      ∃ (s : R →+* B) (ρ : B →+* ℂ), ρ.comp (s.comp c) = RingHom.id ℂ ∧
        w.comp a = ρ.comp s ∧ ¬ ∃! t : S →+* B, t.comp a = s ∧ ρ.comp t = w}
  have hb : bad.Nonempty :=
    ⟨_, A, inferInstance, inferInstance, inferInstance, RingHom.id A,
      Function.surjective_id, rfl, s₀, ρ₀, he₀, hw₀, fail⟩
  obtain ⟨J, ⟨B, _, _, _, f, hf, rfl, s, ρ, he, hw, hn⟩, hmax⟩ := wellFounded_gt.has_min bad hb
  have hm : IsLocalRing.maximalIdeal B ≠ ⊥ :=
    fun e => hn (residue_lift a c s ρ he w hw e)
  obtain ⟨x, hx, hxm, hk⟩ := socleGenerator B hm
  let I := Ideal.span ({x} : Set B)
  let p := Ideal.Quotient.mk I
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hx
  have hi : I ≤ IsLocalRing.maximalIdeal B :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)
  let _ : Nontrivial (B ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (hi.trans_lt (IsLocalRing.maximalIdeal.isMaximal B).lt_top).ne
  let _ : IsLocalRing (B ⧸ I) := IsLocalRing.of_surjective' p Ideal.Quotient.mk_surjective
  have hr : Function.Surjective ρ := fun z => ⟨s (c z), DFunLike.congr_fun he z⟩
  have hρ : I ≤ RingHom.ker ρ :=
    hi.trans_eq (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hr)).symm
  let u := Ideal.Quotient.lift I ρ (fun _ hy => hρ hy)
  have hu : u.comp p = ρ := Ideal.Quotient.lift_comp_mk _ _ _
  have H : ∃! z : S →+* (B ⧸ I), z.comp a = p.comp s ∧ u.comp z = w := by
    by_contra he'
    apply hmax _ _ (strictKernel f hf I hI)
    refine ⟨B ⧸ I, inferInstance, inferInstance, inferInstance, p.comp f,
      Ideal.Quotient.mk_surjective.comp hf, rfl, p.comp s, u, ?_, ?_, he'⟩
    · rw [RingHom.comp_assoc, ← RingHom.comp_assoc _ p u, hu, he]
    · rw [← RingHom.comp_assoc, hu, hw]
  obtain ⟨z, hz, hz'⟩ := H
  obtain ⟨t, ht, ht'⟩ := h s ρ he x hx hxm hk z hz.1 u hu hz.2
  apply hn
  refine ⟨t, ⟨ht.1, ?_⟩, ?_⟩
  · rw [← hu, RingHom.comp_assoc, show p.comp t = z from ht.2, hz.2]
  · intro y hy
    refine ht' y ⟨hy.1, hz' (p.comp y) ⟨?_, ?_⟩⟩
    · rw [RingHom.comp_assoc, hy.1]
    · rw [← RingHom.comp_assoc, hu, hy.2]

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
