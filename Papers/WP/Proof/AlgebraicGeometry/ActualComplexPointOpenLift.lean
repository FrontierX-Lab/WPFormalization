import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedCutoffRefinement

/-! Continuous variation of the lift of complex points to an affine
open neighborhood. On a principal neighborhood the new regular values
are quotients with nonvanishing denominator. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology
open TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {I : Type} {S T W B : Scheme.{0}}

section

variable {S : Type} [CommRing S] {w : S →+* ℂ}

private theorem localized_limit {T : Type} [CommRing T] [Algebra S T] {g : S}
    [IsLocalization.Away g T] (hw : w g ≠ 0) {Y : Type} {l : Filter Y}
    {c : Y → S →+* ℂ} (hc : ∀ s, Tendsto (fun y => c y s) l (𝓝 (w s))) :
    ∃ d : Y → T →+* ℂ,
      (∀ᶠ y in l, (d y).comp (algebraMap S _) = c y) ∧
      ∀ t, Tendsto (fun y => d y t) l
        (𝓝 (IsLocalization.Away.lift g (S := T)
          (isUnit_iff_ne_zero.mpr hw) t)) := by
  classical
  let W : T →+* ℂ := IsLocalization.Away.lift g (isUnit_iff_ne_zero.mpr hw)
  let d : Y → T →+* ℂ := fun y =>
    if h : IsUnit (c y g) then IsLocalization.Away.lift g h else W
  have hd : ∀ᶠ y in l, (d y).comp (algebraMap S T) = c y := by
    filter_upwards [(hc g).eventually_ne hw] with y hy
    have hu := isUnit_iff_ne_zero.mpr hy
    unfold d
    rw [dite_eq_left hu]
    exact RingHom.ext fun s => IsLocalization.Away.lift_eq (S := T) (g := c y) g hu s
  refine ⟨d, hd, ?_⟩
  intro t
  obtain ⟨n, s, he⟩ := IsLocalization.Away.surj g t
  have hv {f : S →+* ℂ} {b : T →+* ℂ} (hb : b.comp (algebraMap S T) = f)
      (hn : f g ≠ 0) : f s / f g ^ n = b t := by
    apply (div_eq_iff (pow_ne_zero n hn)).mpr
    rw [← hb]
    have e := congrArg b he
    rw [map_mul, map_pow] at e
    exact e.symm
  have hW : W.comp (algebraMap S T) = w :=
    RingHom.ext fun s => IsLocalization.Away.lift_eq (S := T) g (isUnit_iff_ne_zero.mpr hw) s
  change Tendsto (fun y => d y t) l (𝓝 (W t))
  have h := (hc s).div ((hc g).pow n) (pow_ne_zero n hw)
  rw [hv hW hw] at h
  refine h.congr' ?_
  filter_upwards [hd, (hc g).eventually_ne hw] with y hy hy'
  exact hv (f := c y) (b := d y) hy hy'

end

private theorem principal_comp [IsAffine S] (r : Γ(S, ⊤))
    (φ : Γ(S, S.basicOpen r) →+* ℂ) :
    complexPointEval (Spec.map (CommRingCat.ofHom φ) ≫
      ((isAffineOpen_top S).basicOpen r).fromSpec) = φ.comp (algebraMap _ _) := by
  let t := Spec.map (CommRingCat.ofHom φ) ≫ ((isAffineOpen_top S).basicOpen r).fromSpec
  have h := (point_toSpec t).symm
  unfold t at h
  rw [Category.assoc, IsAffineOpen.fromSpec_toSpecΓ, ← Spec.map_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem PointLimit.open_lift [IsAffine S] {l : Filter I} {u : I → Point S}
    {s : Point S} (h : PointLimit u l s) (j : B ⟶ S) [IsOpenImmersion j]
    {v : Point B} (hv : v ≫ j = s) :
    ∃ a : I → Point B, PointLimit a l v ∧ ∀ᶠ i in l, a i ≫ j = u i := by
  have hm : s (IsLocalRing.closedPoint ℂ) ∈ j.opensRange := by
    rw [← hv]
    exact ⟨_, rfl⟩
  obtain ⟨r, hr, hx⟩ := (isAffineOpen_top S).exists_basicOpen_le
    (V := j.opensRange) ⟨_, hm⟩ (by simp)
  let A := Γ(S, S.basicOpen r)
  let U := (isAffineOpen_top S).basicOpen r
  obtain ⟨z, hz⟩ := lift_affine_open (s := s) U hx
  have hn : complexPointEval s r ≠ 0 := by
    have he := principal_comp r (Spec.preimage z).hom
    change complexPointEval (Spec.map (Spec.preimage z) ≫ U.fromSpec) = _ at he
    rw [Spec.map_preimage, hz] at he
    rw [he]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := A) r).map
      (Spec.preimage z).hom).ne_zero
  obtain ⟨d, hd, ht⟩ := localized_limit (T := A) (c := fun i => complexPointEval (u i)) hn h
  let Z : A →+* ℂ := IsLocalization.Away.lift r (isUnit_iff_ne_zero.mpr hn)
  let v' : Point (Spec A) := Spec.map (CommRingCat.ofHom Z)
  let a : I → Point (Spec A) := fun i => Spec.map (CommRingCat.ofHom (d i))
  have ha : PointLimit a l v' := by
    intro t
    simp only [a, v', complexPointEval, Scheme.ΓSpecIso_naturality]
    exact ht ((Scheme.ΓSpecIso A).hom.hom t)
  have hsub : Set.range U.fromSpec ⊆ Set.range j := by
    rw [U.range_fromSpec]
    exact hr
  let m := IsOpenImmersion.lift j U.fromSpec hsub
  have he : m ≫ j = U.fromSpec := IsOpenImmersion.lift_fac _ _ _
  have hv' : v' ≫ m = v := by
    apply (cancel_mono j).mp
    rw [Category.assoc, he, hv]
    apply eval_injective
    rw [principal_comp r Z]
    exact RingHom.ext fun t => IsLocalization.Away.lift_eq (S := A) r
      (isUnit_iff_ne_zero.mpr hn) t
  refine ⟨fun i => a i ≫ m, hv' ▸ ha.comp m, ?_⟩
  filter_upwards [hd] with i hi
  rw [Category.assoc, he]
  exact eval_injective ((principal_comp r (d i)).trans hi)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
