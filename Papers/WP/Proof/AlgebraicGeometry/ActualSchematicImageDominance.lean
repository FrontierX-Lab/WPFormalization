import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! The schematic image comparison is dominant on structure sheaves, and
a pair of maps into a separated relative scheme agrees if it agrees on
such a schematic comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The canonical arrow to a scheme-theoretic image is schematically
dominant for a quasi-compact morphism. -/
theorem actualImage_toImage_schemeTheoreticallyDominant {X Y : Scheme.{0}} (f : X ⟶ Y)
    [QuasiCompact f] : IsSchemeTheoreticallyDominant f.toImage := by
  refine ⟨?_⟩
  let V (U : Y.affineOpens) : f.image.affineOpens :=
    ⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage f.imageι⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top V
  · exact f.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y)
  · intro U
    rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (f.toImage_app_injective U)

/-- Equality of morphisms over a separated target can be checked after
precomposition by a schematically dominant morphism. -/
theorem actual_eq_of_schemeTheoreticallyDominant_over_isSeparated
    {X Y P S : Scheme.{0}} (d : X ⟶ Y) [IsSchemeTheoreticallyDominant d]
    (p : P ⟶ S) [IsSeparated p] (a b : Y ⟶ P) (hab : a ≫ p = b ≫ p)
    (h : d ≫ a = d ≫ b) : a = b := by
  let f := pullback.lift a b hab
  let Δ := pullback.diagonal p
  let j := pullback.fst f Δ
  have hD : d ≫ f = (d ≫ a) ≫ Δ := by
    apply pullback.hom_ext
    · simp [f, Δ]
    · simp [f, Δ, h]
  let k := pullback.lift d (d ≫ a) hD
  have hk : k ≫ j = d := pullback.lift_fst _ _ _
  have hK : j.ker = ⊥ := le_bot_iff.mp <| by
    rw [← d.ker_eq_bot, ← hk]
    exact Scheme.Hom.le_ker_comp _ _
  have _ : IsIso j := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hK
  have H : j ≫ f = pullback.snd f Δ ≫ Δ := pullback.condition
  apply (cancel_epi j).mp
  have h₁ := congrArg (· ≫ pullback.fst p p) H
  have h₂ := congrArg (· ≫ pullback.snd p p) H
  simp only [Category.assoc, f, pullback.lift_fst, pullback.lift_snd,
    Δ, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id] at h₁ h₂
  exact h₁.trans h₂.symm

end WP.AlgebraicGeometry.MarkedCurves
