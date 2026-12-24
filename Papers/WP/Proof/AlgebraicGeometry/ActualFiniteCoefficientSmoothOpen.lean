import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteCoefficientSmoothRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedOverlapOpen

/-! Actual affine smooth open charts of the original curve are visible
on proper finite coefficient models after a common enlargement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

variable {w : Finset R} {Y : Scheme.{0}} (p : Y ⟶ stageSpec K R w)

private abbrev chartDiagram :=
  actualBaseChangedAffineTransitionDiagram (stages K R w) (toStage K R w) p

private abbrev chartCone :=
  actualBaseChangedAffineTransitionCone (stages K R w) (toStage K R w) p
    (stageCone K R w) (baseMap K R w) (stageCone_base K R w)

/-- An affine smooth open of the original scalar extension of a proper
finite-coefficient model descends as the exact pullback of an affine open
that is already smooth over its finite base. -/
theorem exists_actualSmoothAffineOpenFiniteCoefficientRefinement
    [LocallyOfFinitePresentation p] [IsProper p]
    (U : (pullback (baseMap K R w) p).Opens) (hU : IsAffineOpen U)
    (hSmooth : Smooth (U.ι ≫ pullback.fst (baseMap K R w) p)) :
    ∃ (i : Over (op w)) (V : ((chartDiagram K R p).obj i).Opens),
      IsAffineOpen V ∧ ((chartCone K R p).π.app i) ⁻¹ᵁ V = U ∧
        Smooth (V.ι ≫ pullback.fst ((toStage K R w).app i) p) := by
  let D := stages K R w
  let t := toStage K R w
  let c := stageCone K R w
  let q := baseMap K R w
  let hq := stageCone_base K R w
  let E := chartDiagram K R p
  let L := chartCone K R p
  have hL : IsLimit L :=
    actualBaseChangedAffineTransitionCone_isLimit D t p c q hq (stageCone_isLimit K R w)
  have _ {i j : Over (op w)} (u : i ⟶ j) : IsAffineHom (E.map u) :=
    inferInstanceAs (IsAffineHom ((actualBaseChangedAffineTransitionDiagram D t p).map u))
  have _ (i : Over (op w)) : QuasiSeparatedSpace (E.obj i) := by
    let f := pullback.fst (t.app i) p
    let _ : IsProper f := MorphismProperty.pullback_fst _ _ (inferInstance : IsProper p)
    exact quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨i, V, hV, hVU⟩ := exists_isAffineOpen_preimage_eq E L hL U hU
  let pV := V.ι ≫ pullback.fst (t.app i) p
  let W := (L.π.app i) ⁻¹ᵁ V
  let _ : IsAffine V.toScheme := hV
  let _ : LocallyOfFinitePresentation pV := by
    let _ : LocallyOfFinitePresentation (pullback.fst (t.app i) p) :=
      MorphismProperty.pullback_fst _ _ (inferInstance : LocallyOfFinitePresentation p)
    change LocallyOfFinitePresentation (V.ι ≫ pullback.fst (t.app i) p)
    infer_instance
  have hW : Smooth (W.ι ≫ pullback.fst q p) := by
    change Smooth (((L.π.app i) ⁻¹ᵁ V).ι ≫ pullback.fst q p)
    rw [hVU]
    exact hSmooth
  let square := actualBaseChangedOverlapOpen_limit_isPullback D t p c q hq i V
  let hIso := square.isoPullback
  have hSmoothV : Smooth (pullback.fst (baseMap K R i.left.unop) pV) := by
    change Smooth (pullback.fst (c.π.app i) pV)
    apply (MorphismProperty.cancel_left_of_respectsIso @Smooth hIso.hom _).mp
    rw [square.isoPullback_hom_fst]
    exact hW
  obtain ⟨z, v, hs⟩ := @exists_actualSmoothFiniteCoefficientRefinement K R _ _ _
    i.left.unop V.toScheme pV hV inferInstance hSmoothV
  let j : Over (op w) := Over.mk (v ≫ i.hom)
  let u : j ⟶ i := Over.homMk v rfl
  let V' := E.map u ⁻¹ᵁ V
  have hA : IsAffineOpen V' := hV.preimage (E.map u)
  have hPull : L.π.app j ⁻¹ᵁ V' = U := by
    rw [← Scheme.Hom.comp_preimage, L.w u, hVU]
  let P := actualBaseChangedOverlapOpen_refinement_isPullback D t p u V
  let _ : Smooth (pullback.fst (D.map u) pV) := hs
  have hSm : Smooth (V'.ι ≫ pullback.fst (t.app j) p) := by
    rw [← P.isoPullback_hom_fst]
    infer_instance
  exact ⟨j, V', hA, hPull, hSm⟩

end WP.AlgebraicGeometry.MarkedCurves
