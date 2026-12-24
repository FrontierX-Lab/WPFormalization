import Papers.WP.Proof.Geometry.ActualLocalizedKernelBetaCoefficients

/-! The actual inverse-image comparison on a section reads the same
global coefficient as its genuine adjoint map. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.SectionConormal

namespace WP.Geometry.GlobalConormal

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
variable {L : Y.Modules} {M : X.Modules}

/-- The actual value of a pulled section after a genuine module
comparison is the adjoint image of the original section's value. -/
theorem actualPulledSectionValue (s : unit Y ⟶ L)
    (c : (Scheme.Modules.pullback f).obj L ⟶ M) :
    ((unitPullbackIso f).inv ≫ (Scheme.Modules.pullback f).map s ≫ c).app ⊤
        (1 : Γ(X, ⊤)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv L M c).app ⊤
        (s.app ⊤ (1 : Γ(Y, ⊤))) := by
  let d := (unitPullbackIso f).inv ≫ (Scheme.Modules.pullback f).map s ≫ c
  let A := Scheme.Modules.pullbackPushforwardAdjunction f
  have hd : (unitPullbackIso f).hom ≫ d = (Scheme.Modules.pullback f).map s ≫ c := by
    change (unitPullbackIso f).hom ≫ (unitPullbackIso f).inv ≫
      (Scheme.Modules.pullback f).map s ≫ c = _
    rw [Iso.hom_inv_id_assoc]
  have h := congrArg (A.homEquiv (unit Y) M) hd
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left] at h
  have hUnit : A.homEquiv (unit Y) (unit X) (unitPullbackIso f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    Equiv.apply_symm_apply _ _
  have hCoeff : SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward f).map d = s ≫ A.homEquiv L M c :=
    (congrArg (fun z => z ≫ (Scheme.Modules.pushforward f).map d) hUnit.symm).trans h
  have hv := congrArg (fun a : unit Y ⟶ (Scheme.Modules.pushforward f).obj M =>
    a.app ⊤ (1 : Γ(Y, ⊤))) hCoeff
  change d.app (f ⁻¹ᵁ ⊤) (f.app ⊤ (1 : Γ(Y, ⊤))) =
    (A.homEquiv L M c).app ⊤ (s.app ⊤ (1 : Γ(Y, ⊤))) at hv
  rw [map_one] at hv
  exact hv

end WP.Geometry.GlobalConormal
