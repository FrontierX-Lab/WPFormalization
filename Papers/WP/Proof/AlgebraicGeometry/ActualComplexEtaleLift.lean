import Papers.WP.Proof.AlgebraicGeometry.ActualComplexStandardEtaleLift
import Mathlib.RingTheory.Unramified.LocalStructure

/-! Analytic lifting with prescribed complex value for any étale algebra.
Shrinking at the chosen point preserves convergence of comparison maps. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {R : Type*} [CommRing R] {a : E → R →+* ℂ} {x : E}
variable {S : Type*} [CommRing S] {w : S →+* ℂ}

private theorem away_tendsto {T : Type*} [CommRing T] [Algebra S T] {g : S}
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

theorem etale_lift [Algebra R S] [Algebra.Etale R S] [CompleteSpace E]
    (ha : RegularNear a x) (hw : w.comp (algebraMap R S) = a x) :
    ∃ b : E → S →+* ℂ, LocalLift (algebraMap R S) a x w b := by
  let : (RingHom.ker w).IsPrime := RingHom.ker_isPrime w
  obtain ⟨g, hg, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) (RingHom.ker w)
  have hn : w g ≠ 0 := hg
  let T := Localization.Away g
  let W : T →+* ℂ := IsLocalization.Away.lift g (isUnit_iff_ne_zero.mpr hn)
  have hW : W.comp (algebraMap S T) = w :=
    RingHom.ext fun s => IsLocalization.Away.lift_eq (S := T) g (isUnit_iff_ne_zero.mpr hn) s
  have hWR : W.comp (algebraMap R T) = a x := by
    rw [IsScalarTower.algebraMap_eq R S T, ← RingHom.comp_assoc, hW, hw]
  obtain ⟨b, hb⟩ := standard_lift hstd.nonempty_standardEtalePresentation.some ha hWR
  refine ⟨fun z => (b z).comp (algebraMap S T), ?_, ?_, ?_, ?_⟩
  · rw [hb.at_center, hW]
  · filter_upwards [hb.over] with z hz
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hz]
  · exact hb.analytic.mono fun _ hz s => hz (algebraMap S T s)
  · intro Y l f c hf hc h
    obtain ⟨d, hd, ht⟩ := away_tendsto (T := T) hn hc
    have hd' : ∀ᶠ y in l, (d y).comp (algebraMap R T) = a (f y) := by
      filter_upwards [hd, h] with y hy hy'
      rw [IsScalarTower.algebraMap_eq R S T, ← RingHom.comp_assoc, hy, hy']
    filter_upwards [hd, hb.unique hf ht hd'] with y hy hy'
    rw [← hy, hy']

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
