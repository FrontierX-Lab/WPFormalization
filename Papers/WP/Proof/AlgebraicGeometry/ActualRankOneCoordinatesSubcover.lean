import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFramePowers
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionGluing

/-! Projection to a covering subfamily is the corresponding projection
on the coordinates of the original module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι κ : Type} (O : ι → X.Opens) (r : κ → ι)

private abbrev subOpens (i : κ) := O (r i)
variable {M : X.Modules}
  (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev coeff (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j

/-- Reading the original frames then retaining a covering subfamily gives
the original coordinates of the same module in that subfamily. -/
theorem actualRankOneCoordinatesIso_subcover (cover : iSup O = ⊤)
    (cover' : iSup (subOpens O r) = ⊤) :
    actualRankOneCoordinatesIso O F cover ≪≫
      actualZariskiGluedLine_subcoverIso O (coeff O F)
        (actualOpenFrameTransition_diagonal O F)
        (fun i j k => actualOpenFrameTransition_cocycle O F i j k inf_le_left
          (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)) r cover' =
    actualRankOneCoordinatesIso (subOpens O r) (fun i => F (r i)) cover' := by
  apply Iso.ext
  apply Scheme.Modules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro s
  rfl

end WP.AlgebraicGeometry
