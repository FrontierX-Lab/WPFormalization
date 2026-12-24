import Papers.WP.Proof.External.Classical.ActualIntegralPrimeOpen

/-! Testing schematic density in affine coordinate rings using regular denominators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}

/-- It suffices to restrict to one principal open with a regular equation. -/
theorem restrict_injective_on_regular_basic (V : T.Opens) (U : T.affineOpens)
    (r : Γ(T, U.val)) (hr : r ∈ nonZeroDivisors Γ(T, U.val)) (hv : T.basicOpen r ≤ V) :
    Function.Injective (V.ι.app U.val) := by
  let D := T.basicOpen r
  let h : D ≤ U.val := T.basicOpen_le r
  let _ := (openCoefficientRestriction h).toAlgebra
  let _ : IsLocalization.Away r Γ(T, D) := U.property.isLocalization_basicOpen r
  have hi : Function.Injective (openCoefficientRestriction h) :=
    IsLocalization.injective Γ(T, D) (Submonoid.powers_le.mpr hr)
  let B := V.ι ''ᵁ (V.ι ⁻¹ᵁ U.val)
  have he : B = V ⊓ U.val := by
    rw [show B = _ from V.ι.image_preimage_eq_opensRange_inf U.val, V.opensRange_ι]
  have hb : D ≤ B := by rw [he]; exact le_inf hv h
  let k := (homOfLE hb).op
  intro x y hxy
  apply hi
  have hres := congrArg (fun z => T.presheaf.map k z) hxy
  let g := (homOfLE (show B ≤ U.val by rw [he]; exact inf_le_right)).op
  rw [V.ι_app] at hres
  change (T.presheaf.map g ≫ T.presheaf.map k) x =
    (T.presheaf.map g ≫ T.presheaf.map k) y at hres
  rw [← CategoryTheory.Functor.map_comp, show g ≫ k = (homOfLE h).op from
    Subsingleton.elim _ _] at hres
  exact hres

/-- Schematic density is checked on the given affine cover of the target. -/
theorem schematic_density_of_regular_cover (V : T.Opens) [QuasiCompact V.ι]
    {ι : Type} (B : ι → T.affineOpens) (hb : (⨆ j, (B j).val) = ⊤)
    (hd : ∀ j, ∃ r : Γ(T, (B j).val),
      r ∈ nonZeroDivisors Γ(T, (B j).val) ∧ T.basicOpen r ≤ V) :
    IsSchemeTheoreticallyDominant V.ι := by
  constructor
  apply bot_unique
  apply Scheme.IdealSheafData.le_of_iSup_eq_top B hb
  intro j
  obtain ⟨r, hr, hu⟩ := hd j
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot]
  intro x hx
  change V.ι.app (B j).val x = 0 at hx
  exact restrict_injective_on_regular_basic V (B j) r hr hu (hx.trans (map_zero _).symm)

end WP.NefFoundations
