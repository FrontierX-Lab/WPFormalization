import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneResidueNormalizedTransition
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedLogarithmicFactor

/-! Reading the actual restriction of a line in a scalar frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace Coefficients

variable {X : Scheme.{0}} {M : X.Modules} {ι : Type}
    (O : ι → X.Opens) (F : Frames M O) {i j : ι} {U V W : X.Opens}
    (hO : iSup O = ⊤) {R : Type} [CommRing R]
    (s : Spec (CommRingCat.of R) ⟶ X)
    (b : (Scheme.Modules.pullback s).obj M ≅
      SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf)

local notation "res" => openCoefficientRestriction

local notation "Y" => Spec (CommRingCat.of R)

theorem evaluate_residue (hi : ⊤ ≤ s ⁻¹ᵁ O i)
    (z : Γ((Scheme.Modules.pullback s).obj M,⊤)) :
    evaluate O F hO s (Iso.refl _) hi z =
      (markScale O F hO s b hi : R) *
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom (b.hom.app ⊤ z) := by
  let a : Γ(Y,⊤) ≃ₗ[Γ(Y,⊤)] Γ(Y,⊤) := along O F hO s b hi
  let γ := (Scheme.ΓSpecIso (CommRingCat.of R)).hom
  let r : Γ(Y,⊤) := b.hom.app ⊤ z
  have h : evaluate O F hO s (Iso.refl _) hi (b.inv.app ⊤ r) = γ (a r) := rfl
  have he : b.inv.app ⊤ r = z := by
    change (b.hom ≫ b.inv).app ⊤ z = z
    rw [Iso.hom_inv_id]
    rfl
  rw [he] at h
  refine h.trans ?_
  change γ (a r) = γ (a 1) * γ r
  rw [← map_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
