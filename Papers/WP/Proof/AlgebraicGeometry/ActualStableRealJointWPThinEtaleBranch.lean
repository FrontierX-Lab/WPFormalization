import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinEtaleStandard

/-! Descent of a continuous local branch from the standard localization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

variable {R S : Type} [CommRing R] [CommRing S]

theorem away_tendsto {w : S →+* ℂ} {T : Type*} [CommRing T] [Algebra S T] {g : S}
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



theorem etale_section [Algebra R S] [Algebra.Etale R S] (w : S →+* ℂ) :
    SectionAt (fun t : S →+* ℂ => t.comp (algebraMap R S)) w := by
  let : (RingHom.ker w).IsPrime := RingHom.ker_isPrime w
  obtain ⟨g,hg,hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) (RingHom.ker w)
  have hn : w g ≠ 0 := hg
  let T := Localization.Away g
  let W : T →+* ℂ := IsLocalization.Away.lift g (isUnit_iff_ne_zero.mpr hn)
  have hw : W.comp (algebraMap S T) = w :=
    RingHom.ext fun s => IsLocalization.Away.lift_eq (S := T) g (isUnit_iff_ne_zero.mpr hn) s
  have h₀ : W.comp (algebraMap R T) = w.comp (algebraMap R S) := by
    rw [IsScalarTower.algebraMap_eq R S T,← RingHom.comp_assoc,hw]
  have h := standard_section hstd.nonempty_standardEtalePresentation.some W
  unfold SectionAt at h
  dsimp only at h
  rw [h₀] at h
  obtain ⟨v,hv,hc,he⟩ := h
  refine ⟨fun t => (v t).comp (algebraMap S T),by dsimp only; rw [hv,hw],?_,?_⟩
  · filter_upwards [hc] with t ht
    refine ⟨?_,(precomp (algebraMap S T)).continuousAt.comp ht.2⟩
    rw [RingHom.comp_assoc,← IsScalarTower.algebraMap_eq,ht.1]
  · obtain ⟨d,hd,ht⟩ := away_tendsto (T := T) (l := 𝓝 w) (c := id) hn
      (fun s => (continuous_eval s).continuousAt)
    have ht' : Tendsto d (𝓝 w) (𝓝 W) := tendsto_eval.mpr ht
    filter_upwards [hd,ht'.eventually he] with y hy hy'
    rw [IsScalarTower.algebraMap_eq R S T,← RingHom.comp_assoc,hy] at hy'
    exact (congrArg (fun b : T →+* ℂ => b.comp (algebraMap S T)) hy').trans hy

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
