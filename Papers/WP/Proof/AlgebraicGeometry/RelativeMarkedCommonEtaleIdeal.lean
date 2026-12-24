import Papers.WP.Proof.AlgebraicGeometry.RelativeEtaleMarkedSectionIdeal

/-! Comparing actual section ideals on the same common étale affine neighbourhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

open Algebra

namespace WP.AlgebraicGeometry

variable {B R A S : Type} [CommRing B] [CommRing R] [CommRing A] [CommRing S]
  [Algebra B R] [Algebra B A] [Algebra B S] [IsNoetherianRing S]

/-- Both pulls of the actual marked ideals agree after restricting the common affine
étale chart to principal opens containing the whole lifted section. -/
theorem relativeMarkedCommonEtaleIdeal
    (p : R →ₐ[B] B) (o : A →ₐ[B] B) (q : S →ₐ[B] B)
    (j : R →ₐ[B] S) (k : A →ₐ[B] S)
    (hj : j.toRingHom.FormallyEtale) (hk : k.toRingHom.FormallyEtale)
    (hp : q.comp j = p) (ho : q.comp k = o) :
    ∃ d : S, q d = 1 ∧ let S' := Localization.Away d
      ∃ (q' : S' →ₐ[B] B) (c : S'), q' c = 1 ∧
        (∀ x, q' (algebraMap S S' x) = q x) ∧ let T := Localization.Away c
        ∃ q'' : T →ₐ[B] B, (∀ x, q'' (algebraMap S' T x) = q' x) ∧
          let u := (algebraMap S' T).comp (algebraMap S S')
          RingHom.ker q''.toRingHom = (RingHom.ker p.toRingHom).map (u.comp j.toRingHom) ∧
          RingHom.ker q''.toRingHom = (RingHom.ker o.toRingHom).map (u.comp k.toRingHom) := by
  obtain ⟨d, hd, q', hq', h₁⟩ := relativeEtaleMarkedSectionIdeal_onPrincipalOpen p q j hj hp
  let S' := Localization.Away d
  let a := IsScalarTower.toAlgHom B S S'
  let k' := a.comp k
  have hk' : k'.toRingHom.FormallyEtale :=
    hk.comp ((RingHom.formallyEtale_algebraMap (R := S) (S := S')).mpr
      (FormallyEtale.of_isLocalization (Submonoid.powers d)))
  have ho' : q'.comp k' = o := by
    ext x
    change q' (algebraMap S S' (k x)) = o x
    rw [hq']
    exact AlgHom.congr_fun ho x
  obtain ⟨c, hc, q'', hq'', h₂⟩ := relativeEtaleMarkedSectionIdeal_onPrincipalOpen o q' k' hk' ho'
  let T := Localization.Away c
  have hc' (t : Submonoid.powers c) : IsUnit (q' t) := by
    rcases t with ⟨_, n, rfl⟩
    rw [map_pow, hc, one_pow]
    exact isUnit_one
  obtain ⟨r, hr, h₃⟩ := relativeNodeSectionLocalization_exists (F := T) q' (Submonoid.powers c) hc'
  have he : q'' = r := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers c)
    ext x
    exact (hq'' x).trans (hr x).symm
  refine ⟨d, hd, q', c, hc, hq', q'', hq'', ?_, h₂⟩
  rw [he, h₃, h₁, Ideal.map_map]
  rfl

end WP.AlgebraicGeometry
