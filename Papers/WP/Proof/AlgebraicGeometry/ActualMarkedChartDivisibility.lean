import Papers.WP.Proof.AlgebraicGeometry.ActualAffineResidueOpenIso
import Mathlib.RingTheory.Finiteness.Nakayama

/-! A comparison of affine charts is an isomorphism if it is one away from
a Cartier parameter and the original marking lifts the whole zero scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

variable {A B K : Type} [CommRing A] [CommRing B] [CommRing K] [IsNoetherianRing A]
    (f : A →+* B) (t : A)

/-- Descend divisibility one power at a time. The kernel is a finitely
generated ideal divisible by the parameter and killed locally by its powers. -/
theorem actualMarkedChart_bijective (h : Function.Bijective (Localization.awayMap f t))
    (hr : IsLeftRegular (f t)) (hd : ∀ a, f t ∣ f a → t ∣ a) :
    Function.Bijective f := by
  constructor
  · let I := RingHom.ker f
    have hI : I ≤ Ideal.span {t} • I := by
      intro a ha
      change f a = 0 at ha
      obtain ⟨b,rfl⟩ := hd a (ha.symm ▸ dvd_zero _)
      rw [map_mul] at ha
      have hb : b ∈ I := hr (ha.trans (mul_zero _).symm)
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) hb
    obtain ⟨v,hv,he⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (Ideal.span {t}) I (IsNoetherian.noetherian _) hI
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hv
    apply (injective_iff_map_eq_zero f).mpr
    intro a ha
    have hv' : v * a = 0 := he a ha
    obtain ⟨n,hn⟩ := Localization.awayMap_injective_iff.mp h.1 a ha
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      apply ih
      rw [pow_succ,mul_assoc] at hn
      have hw' : t*w*a = -a := by rw [← hw,sub_mul,hv',one_mul,zero_sub]
      calc
        _ = -(t^n * (t*w*a)) := by rw [hw',mul_neg,neg_neg]
        _ = -(w * (t^n * (t*a))) := by ring
        _ = 0 := by rw [hn,mul_zero,neg_zero]
  · intro b
    obtain ⟨a,n,hb⟩ := Localization.awayMap_surjective_iff.mp h.2 b
    induction n generalizing a with
    | zero => exact ⟨a,by simpa using hb⟩
    | succ n ih =>
      rw [pow_succ',mul_assoc] at hb
      obtain ⟨a',rfl⟩ := hd a ⟨_,hb⟩
      rw [map_mul] at hb
      exact ih _ (hr hb)

private abbrev ι := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t)))

/-- The scheme form of descent by the parameter. The zero scheme on the
source need not be identified in advance. -/
theorem actualMarkedChart_isIso (j : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of B))
    (ε : A →+* K) (he : j ≫ Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom ε))
    (hk : ∀ a, ε a = 0 ↔ t ∣ a) (hr : IsLeftRegular (f t))
    (h : IsIso (pullback.snd (Spec.map (CommRingCat.ofHom f)) (ι t))) :
    IsIso (Spec.map (CommRingCat.ofHom f)) := by
  let g := Localization.awayMap f t
  let H := (isPullback_actualSpecAwayMap f t).flip
  let _ : IsIso (Spec.map (CommRingCat.ofHom g)) := by
    rw [show Spec.map (CommRingCat.ofHom g) = H.isoPullback.hom ≫
      pullback.snd (Spec.map (CommRingCat.ofHom f)) (ι t) from H.isoPullback_hom_snd.symm]
    infer_instance
  let _ : IsIso (Scheme.Spec.map (CommRingCat.ofHom g).op) :=
    inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom g)))
  let _ : IsIso (CommRingCat.ofHom g).op := isIso_of_reflects_iso (CommRingCat.ofHom g).op
    Scheme.Spec
  let _ : IsIso (CommRingCat.ofHom g) := isIso_of_op (CommRingCat.ofHom g)
  have hg : Function.Bijective g := ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom g)
  let v := Spec.preimage j
  have hv : v.hom.comp f = ε := by
    have e : CommRingCat.ofHom f ≫ v = CommRingCat.ofHom ε := by
      apply Spec.map_injective
      rw [Spec.map_comp,show Spec.map v = j from Spec.map_preimage _,he]
    exact congrArg CommRingCat.Hom.hom e
  have hd (a : A) (ha : f t ∣ f a) : t ∣ a := by
    apply (hk a).mp
    rw [← hv,RingHom.comp_apply]
    obtain ⟨b,hb⟩ := ha
    rw [hb,map_mul,show v.hom (f t) = 0 from
      (DFunLike.congr_fun hv t).trans ((hk t).mpr (dvd_refl _)),zero_mul]
  let _ : IsIso (CommRingCat.ofHom f) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (actualMarkedChart_bijective f t hg hr hd)
  infer_instance

end WP.AlgebraicGeometry
