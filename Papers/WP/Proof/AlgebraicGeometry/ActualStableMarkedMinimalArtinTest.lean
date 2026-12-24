import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedArtinDetection
import Papers.WP.Proof.AlgebraicGeometry.StableFamilyBaseChangeCoherence

/-! A geometrically trivial marked arrow can be tested on one-dimensional small
extensions, retaining the original arrow and any equations it already satisfies. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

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

variable {S : Scheme.{0}} {g n : ℕ} {F G : StableMarkedCurveFamily S g n}

private abbrev reindex {T : Scheme.{0}} (y : T ⟶ S) :=
  cartesianStableFamilyFunctor (g := g) (n := n) y

private theorem twice (a b : F ⟶ G) {T U : Scheme.{0}} (y : T ⟶ S) (i : U ⟶ T)
    (h : (reindex (i ≫ y)).map a = (reindex (i ≫ y)).map b) :
    (reindex i).map ((reindex y).map a) = (reindex i).map ((reindex y).map b) := by
  let e := cartesianStableFamilyComposition (g := g) (n := n) y i
  apply (cancel_mono (e.hom.app G)).mp
  exact (e.hom.naturality a).trans
    ((congrArg (e.hom.app F ≫ ·) h).trans (e.hom.naturality b).symm)

private abbrev test {B : Type} [CommRing B] (I : Ideal B) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

variable [IsLocallyNoetherian S]

/-- Given two distinct marked arrows that coincide geometrically, there is a pullback
where the same arrows differ but agree on every proper nonempty closed subscheme.
A principal socle ideal in this base in particular gives a small extension. -/
theorem actualStableMarked_exists_minimalArtinTest (a b : F ⟶ G)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
      (cartesianStableFamilyFunctor y).map a = (cartesianStableFamilyFunctor y).map b)
    (hne : a ≠ b) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : IsArtinianRing B)
      (y : Spec (CommRingCat.of B) ⟶ S) (x : B),
      x ≠ 0 ∧ x ∈ IsLocalRing.maximalIdeal B ∧
      (∀ r ∈ IsLocalRing.maximalIdeal B, r * x = 0) ∧
      (reindex y).map a ≠ (reindex y).map b ∧
      ∀ I : Ideal B, I ≠ ⊥ → I ≤ IsLocalRing.maximalIdeal B →
        (reindex (test I)).map ((reindex y).map a) =
          (reindex (test I)).map ((reindex y).map b) := by
  have h0 : ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsArtinianRing A)
      (u : Spec (CommRingCat.of A) ⟶ S), (reindex u).map a ≠ (reindex u).map b := by
    by_contra H
    exact hne (actualStableMarked_eq_of_artinTests a b fun A _ _ _ u => by
      by_contra hu
      exact H ⟨A, inferInstance, inferInstance, inferInstance, u, hu⟩)
  obtain ⟨A, _, _, _, u, hu⟩ := h0
  let bad : Set (Ideal A) := {J | ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B)
      (_ : IsArtinianRing B) (f : A →+* B), Function.Surjective f ∧ RingHom.ker f = J ∧
      (reindex (Spec.map (CommRingCat.ofHom f) ≫ u)).map a ≠
      (reindex (Spec.map (CommRingCat.ofHom f) ≫ u)).map b}
  have hb : bad.Nonempty := by
    refine ⟨_, A, inferInstance, inferInstance, inferInstance, RingHom.id A,
      Function.surjective_id, rfl, ?_⟩
    rw [show Spec.map (CommRingCat.ofHom (RingHom.id A)) = 𝟙 _ from Spec.map_id _,
      Category.id_comp]
    exact hu
  obtain ⟨J, ⟨B, _, _, _, f, hf, rfl, hn⟩, hmax⟩ := wellFounded_gt.has_min bad hb
  let y := Spec.map (CommRingCat.ofHom f) ≫ u
  have hm : IsLocalRing.maximalIdeal B ≠ ⊥ := by
    intro he
    let _ : IsDomain B := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr he).isDomain
    apply hn
    apply actualStableMarked_eq_of_geometricFibres
    intro K _ _ k
    exact twice a b y k (h K (k ≫ y))
  obtain ⟨x, hx, hxm, hk⟩ := socleGenerator B hm
  refine ⟨B, inferInstance, inferInstance, inferInstance, y, x, hx, hxm, hk, hn, ?_⟩
  intro I hI hi
  apply twice
  by_contra he
  let _ : Nontrivial (B ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (hi.trans_lt (IsLocalRing.maximalIdeal.isMaximal B).lt_top).ne
  let _ : IsLocalRing (B ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  apply hmax _ _ (strictKernel f hf I hI)
  refine ⟨B ⧸ I, inferInstance, inferInstance, inferInstance, (Ideal.Quotient.mk I).comp f,
    Ideal.Quotient.mk_surjective.comp hf, rfl, ?_⟩
  have hh : Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp f)) ≫ u =
      test I ≫ y := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  rw [hh]
  exact he

/-- For a geometrically trivial marked automorphism one may use its own pullback
on a principal small extension. All equations imposed on this arrow are retained. -/
theorem actualStableMarked_exists_principalArtinTest (a : F ⟶ F)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
      (cartesianStableFamilyFunctor y).map a = 𝟙 _)
    (hne : a ≠ 𝟙 F) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : IsArtinianRing B)
      (y : Spec (CommRingCat.of B) ⟶ S) (x : B),
      x ≠ 0 ∧ x ∈ IsLocalRing.maximalIdeal B ∧
      (∀ r ∈ IsLocalRing.maximalIdeal B, r * x = 0) ∧
      (reindex y).map a ≠ 𝟙 _ ∧
      (reindex (test (Ideal.span {x}))).map ((reindex y).map a) = 𝟙 _ := by
  obtain ⟨B, _, _, _, y, x, hx, hxm, hk, hn, hr⟩ :=
    actualStableMarked_exists_minimalArtinTest a (𝟙 F)
      (fun K _ _ u => (h K u).trans ((cartesianStableFamilyFunctor u).map_id F).symm) hne
  have hi : Ideal.span {x} ≠ ⊥ := fun he =>
    hx (Ideal.mem_bot.mp (he ▸ Ideal.subset_span (Set.mem_singleton x)))
  have he := hr (Ideal.span {x}) hi (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm))
  rw [CategoryTheory.Functor.map_id] at hn
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at he
  exact ⟨B, inferInstance, inferInstance, inferInstance, y, x, hx, hxm, hk, hn, he⟩

end WP.AlgebraicGeometry.MarkedCurves
