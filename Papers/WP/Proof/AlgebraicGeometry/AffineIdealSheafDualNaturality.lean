import Papers.WP.Proof.AlgebraicGeometry.AffineIdealSheafDualRestriction

/-! Identity and composition for the actual affine ideal and functional restrictions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

universe u
variable {X : Scheme.{u}} [IsLocallyNoetherian X] (I : X.IdealSheafData)

private abbrev A (U : X.affineOpens) := Γ(X, U)
private abbrev D (U : X.affineOpens) := Module.Dual (A U) (I.ideal U)

omit [IsLocallyNoetherian X] in
theorem affineIdealSheafRestriction_refl (U : X.affineOpens) [Fact (U ≤ U)] (z : I.ideal U) :
    affineIdealSheafRestriction (U := U) (V := U) I z = z := by
  apply Subtype.ext
  change openCoefficientRestriction (show U.val ≤ U.val from le_rfl) z.val = z.val
  rw [openCoefficientRestriction_refl, RingHom.id_apply]

omit [IsLocallyNoetherian X] in
theorem affineIdealSheafRestriction_trans (U V W : X.affineOpens)
    [hVU : Fact (V ≤ U)] [hWV : Fact (W ≤ V)] [Fact (W ≤ U)] (z : I.ideal U) :
    affineIdealSheafRestriction (U := U) (V := W) I z =
      affineIdealSheafRestriction (U := V) (V := W) I
        (affineIdealSheafRestriction (U := U) (V := V) I z) := by
  apply Subtype.ext
  let h₁ : V.val ≤ U.val := hVU.out
  let h₂ : W.val ≤ V.val := hWV.out
  change openCoefficientRestriction (h₂.trans h₁) z.val =
    openCoefficientRestriction h₂ (openCoefficientRestriction h₁ z.val)
  rw [openCoefficientRestriction_trans, RingHom.comp_apply]

/-- Restriction to the same affine open fixes each original dual functional. -/
theorem affineIdealSheafDualRestriction_refl (U : X.affineOpens) [Fact (U ≤ U)] (F : D I U) :
    affineIdealSheafDualRestriction (U := U) (V := U) I F = F := by
  apply affineIdealSheafDual_eq_on_original (U := U) (V := U) I
  intro z
  rw [affineIdealSheafDualRestriction_pairing, affineIdealSheafRestriction_refl]
  change openCoefficientRestriction (show U.val ≤ U.val from le_rfl) (F z) = F z
  rw [openCoefficientRestriction_refl, RingHom.id_apply]

/-- Actual affine dual restriction respects every triple of nested original affine opens. -/
theorem affineIdealSheafDualRestriction_trans (U V W : X.affineOpens)
    [hVU : Fact (V ≤ U)] [hWV : Fact (W ≤ V)] [Fact (W ≤ U)] (F : D I U) :
    affineIdealSheafDualRestriction (U := U) (V := W) I F =
      affineIdealSheafDualRestriction (U := V) (V := W) I
        (affineIdealSheafDualRestriction (U := U) (V := V) I F) := by
  apply affineIdealSheafDual_eq_on_original (U := U) (V := W) I
  intro z
  let h₁ : V.val ≤ U.val := hVU.out
  let h₂ : W.val ≤ V.val := hWV.out
  calc
    _ = openCoefficientRestriction (h₂.trans h₁) (F z) :=
      affineIdealSheafDualRestriction_pairing (U := U) (V := W) I F z
    _ = openCoefficientRestriction h₂ (openCoefficientRestriction h₁ (F z)) := by
      rw [openCoefficientRestriction_trans, RingHom.comp_apply]
    _ = _ := by
      rw [affineIdealSheafRestriction_trans I U V W z, affineIdealSheafDualRestriction_pairing,
        affineIdealSheafDualRestriction_pairing]

end WP.AlgebraicGeometry.MarkedCurves
