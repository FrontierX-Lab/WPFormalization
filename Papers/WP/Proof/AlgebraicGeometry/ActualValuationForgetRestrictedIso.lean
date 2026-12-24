import Papers.WP.Proof.AlgebraicGeometry.ActualValuationForgetSide

/-! Generic isomorphisms restrict to both residual sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open SepTree.Cutting

local notation:max "pt " R:max => Spec (CommRingCat.of R)


variable {S X Z W A T : Scheme.{0}} {p : X ⟶ S} {r : Z ⟶ S} {s : W ⟶ S}
    {q : A ⟶ S} {i : X ⟶ Z} {c : Z ⟶ W} {v : X ⟶ A} {l : A ⟶ W}

theorem restricted_iso [IsClosedImmersion i] [IsClosedImmersion l] [Surjective v]
    (y : T ⟶ S) [IsReduced (pullback q y)]
    (hi : i ≫ r = p) (hc : c ≫ s = r) (hl : l ≫ s = q)
    (hv : v ≫ q = p) (he : v ≫ l = i ≫ c) (hu : IsIso (fibreMap y c hc)) :
    IsIso (fibreMap y v hv) := by
  have eq : fibreMap y v hv ≫ fibreMap y l hl = fibreMap y i hi ≫ fibreMap y c hc := by
    apply pullback.hom_ext
    · simp only [Category.assoc,fibreMap_fst,fibreMap_fst_assoc,he]
    simp only [Category.assoc,fibreMap_snd]
  let _ : IsClosedImmersion (fibreMap y i hi) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (fibreMap_pullback y i hi).flip inferInstance
  let _ : IsClosedImmersion (fibreMap y l hl) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (fibreMap_pullback y l hl).flip inferInstance
  let _ : IsClosedImmersion (fibreMap y v hv ≫ fibreMap y l hl) := by
    rw [eq]
    infer_instance
  let _ := IsClosedImmersion.of_comp (fibreMap y v hv) (fibreMap y l hl)
  let _ : Surjective (fibreMap y v hv) :=
    MorphismProperty.of_isPullback (P := @Surjective)
      (fibreMap_pullback y v hv).flip inferInstance
  exact isIso_of_isClosedImmersion_of_surjective _

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
