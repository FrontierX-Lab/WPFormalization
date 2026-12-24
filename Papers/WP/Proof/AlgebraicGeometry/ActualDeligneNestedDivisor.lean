import Papers.WP.Proof.AlgebraicGeometry.ActualSectionIdealComplement

/-! The canonical map on actual ideal modules of two nested closed subschemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.SectionConormal
open AlgebraicGeometry.Scheme.IdealSheafData
open TopologicalSpace

namespace Divisor

variable {B D X Y : Scheme.{0}}
    {σ : B ⟶ X} {τ : D ⟶ X} [IsClosedImmersion σ] [IsClosedImmersion τ]
    (h : σ.ker ≤ τ.ker)

private theorem vanishes (σ : B ⟶ X) (f : D ⟶ B) :
    inclusion σ ≫ evaluation (f ≫ σ) = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  ext a
  let r : Γ(X, U) := (inclusion σ).app U a
  have hz : σ.app U r = 0 :=
    congrArg (fun v : ideal σ ⟶ (Scheme.Modules.pushforward σ).obj (unit B) => v.app U a)
      (inclusion_evaluation σ)
  change (f ≫ σ).app U r = 0
  rw [Scheme.Hom.comp_app]
  change f.app (σ ⁻¹ᵁ U) (σ.app U r) = 0
  rw [hz, map_zero]

include h in
omit [IsClosedImmersion τ] in
theorem nested_vanishing : inclusion σ ≫ evaluation τ = 0 := by
  have ht : IsClosedImmersion.lift σ τ h ≫ σ = τ :=
    IsClosedImmersion.lift_fac _ _ _
  exact ht ▸ vanishes σ (IsClosedImmersion.lift σ τ h)

omit [IsClosedImmersion τ] in
def mapIdeal (h : σ.ker ≤ τ.ker) : ideal σ ⟶ ideal τ :=
  kernel.lift (evaluation τ) (inclusion σ) (nested_vanishing h)

omit [IsClosedImmersion τ] in
@[reassoc] theorem mapIdeal_inclusion : mapIdeal h ≫ inclusion τ = inclusion σ :=
  kernel.lift_ι _ _ _

end Divisor

end WP.AlgebraicGeometry.MarkedCurves.Deligne
