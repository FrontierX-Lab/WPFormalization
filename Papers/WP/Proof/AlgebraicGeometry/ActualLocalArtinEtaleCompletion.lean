import Papers.WP.Proof.AlgebraicGeometry.ActualLocalArtinEtaleRingLift
import Papers.WP.Proof.AlgebraicGeometry.ActualAdicCompletionOfQuotientBijections
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalLocalCompletionEtale

/-! Recovery of the completion isomorphism from one-dimensional Artin lifting tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.LocalArtinEtale

variable {R S : Type} [CommRing R] [CommRing S]

private theorem artin [IsNoetherianRing R] (e : R →+* ℂ) (he : Function.Surjective e)
    (n : ℕ) (hn : (RingHom.ker e) ^ n = ⊥) : IsLocalRing R ∧ IsArtinianRing R := by
  have h := RingHom.ker_isMaximal_of_surjective e he
  have hl : IsLocalRing R := by
    apply IsLocalRing.of_unique_max_ideal
    refine ⟨_, h, ?_⟩
    intro I hI
    apply Eq.symm
    exact h.eq_of_le hI.ne_top (Ideal.IsPrime.le_of_pow_le (n := n) (hn.trans_le bot_le))
  refine ⟨hl, (isArtinianRing_iff_isNilpotent_maximalIdeal R).mpr ⟨n, ?_⟩⟩
  rw [← IsLocalRing.eq_maximalIdeal h]
  exact hn

private abbrev residue (e : R →+* ℂ) {n : ℕ} (hn : n ≠ 0) :=
  Ideal.Quotient.lift (RingHom.ker e ^ n) e (Ideal.pow_le_self hn)

private theorem ker_residue (e : R →+* ℂ) {n : ℕ} (hn : n ≠ 0) :
    RingHom.ker (residue e hn) ^ n = ⊥ := by
  rw [residue, Ideal.ker_quotient_lift, ← Ideal.map_pow,
    Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

private theorem quotient_artin [IsNoetherianRing R] (e : R →+* ℂ) (he : Function.Surjective e)
    {n : ℕ} (hn : n ≠ 0) :
    IsLocalRing (R ⧸ RingHom.ker e ^ n) ∧ IsArtinianRing (R ⧸ RingHom.ker e ^ n) := by
  apply artin (residue e hn) _ n (ker_residue e hn)
  intro x
  obtain ⟨y, rfl⟩ := he x
  exact ⟨Ideal.Quotient.mk _ y, Ideal.Quotient.lift_mk _ _ _⟩

variable (a : R →+* S) (c : ℂ →+* R)

private theorem reflect_power (w : S →+* ℂ) (n : ℕ) :
    RingHom.ker (w.comp a) ^ n ≤ (RingHom.ker w ^ n).comap a := by
  apply Ideal.map_le_iff_le_comap.mp
  rw [Ideal.map_pow]
  apply Ideal.pow_right_mono
  rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]

theorem quotient_bijective [IsNoetherianRing R] [IsNoetherianRing S]
    (h : RingTest a c) (w : S →+* ℂ)
    (hw : w.comp (a.comp c) = RingHom.id ℂ) (n : ℕ) :
    Function.Bijective (Ideal.quotientMap (RingHom.ker w ^ n) a (reflect_power a w n)) := by
  let v := w.comp a
  let I := RingHom.ker v ^ n
  let J := RingHom.ker w ^ n
  let p := Ideal.Quotient.mk I
  let q := Ideal.Quotient.mk J
  let f := Ideal.quotientMap J a (reflect_power a w n)
  by_cases hn : n = 0
  · let _ : Subsingleton (R ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr (by simp [I, hn])
    let _ : Subsingleton (S ⧸ J) := Ideal.Quotient.subsingleton_iff.mpr (by simp [J, hn])
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  have hv : Function.Surjective v := fun t => ⟨c t, DFunLike.congr_fun hw t⟩
  have hs : Function.Surjective w := fun t => ⟨a (c t), DFunLike.congr_fun hw t⟩
  obtain ⟨hl, ht⟩ := quotient_artin v hv hn
  obtain ⟨hl', ht'⟩ := quotient_artin w hs hn
  let r := residue v hn
  let s := residue w hn
  have hr : r.comp p = v := Ideal.Quotient.lift_comp_mk _ _ _
  have hs' : s.comp q = w := Ideal.Quotient.lift_comp_mk _ _ _
  have hf : f.comp p = q.comp a := Ideal.quotientMap_comp_mk _
  have hsr : s.comp f = r := by
    apply Ideal.Quotient.ringHom_ext
    change (s.comp f).comp p = r.comp p
    rw [RingHom.comp_assoc, hf, ← RingHom.comp_assoc, hs', hr]
  obtain ⟨b, ⟨hb, hb'⟩, _⟩ := lift_from_residue a c h p r
    (by rw [← RingHom.comp_assoc, hr]; exact hw) w hr.symm
  have hbq : J ≤ RingHom.ker b := by
    rw [← Ideal.map_eq_bot_iff_le_ker, show J = RingHom.ker w ^ n from rfl, Ideal.map_pow]
    refine le_bot_iff.mp ((Ideal.pow_right_mono ?_ n).trans (ker_residue v hn).le)
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hb']
  let g := Ideal.Quotient.lift J b hbq
  have hg : g.comp q = b := Ideal.Quotient.lift_comp_mk _ _ _
  have hfb : f.comp b = q := by
    have H := lift_from_residue a c h (q.comp a) s
      (by rw [RingHom.comp_assoc, ← RingHom.comp_assoc, hs', hw]) w
      (by rw [← RingHom.comp_assoc, hs'])
    exact H.unique ⟨by rw [RingHom.comp_assoc, hb, hf],
      by rw [← RingHom.comp_assoc, hsr, hb']⟩ ⟨rfl, hs'⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨g, ?_, ?_⟩
  · intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun (show g.comp (f.comp p) = p by
      rw [hf, ← RingHom.comp_assoc, hg, hb]) z
  · intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact DFunLike.congr_fun (show f.comp (g.comp q) = q by rw [hg, hfb]) z

/-- Each rational point has an étale principal neighborhood. -/
theorem exists_etaleAway [IsNoetherianRing R] [Algebra ℂ R] [Algebra ℂ S]
    [Algebra.FiniteType ℂ S] (f : R →ₐ[ℂ] S) (w : S →ₐ[ℂ] ℂ)
    (h : RingTest f.toRingHom (algebraMap ℂ R)) :
    ∃ s : S, w s ≠ 0 ∧ ((algebraMap S (Localization.Away s)).comp f.toRingHom).Etale := by
  let _ : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℂ S
  apply actualRationalCompletion_exists_etaleAway f w
  apply actualAdicCompletionMap_bijective_of_quotientBijections
  have hw : w.toRingHom.comp (f.toRingHom.comp (algebraMap ℂ R)) = RingHom.id ℂ := by
    apply RingHom.ext
    intro z
    change w (f (algebraMap ℂ R z)) = z
    rw [f.commutes, w.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  exact quotient_bijective _ _ h _ hw

end WP.AlgebraicGeometry.LocalArtinEtale
