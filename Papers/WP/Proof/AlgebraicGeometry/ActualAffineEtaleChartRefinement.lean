import Papers.WP.Proof.AlgebraicGeometry.ActualNoetherianFiniteStageEtaleRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedAffineTransitionLimit

/-! An actual étale map between the scalar extensions of two chosen
affine diagrams is already étale at a genuine refinement of both. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {Y Z S T : Scheme.{0}} (p : Y ⟶ S) (g : Z ⟶ Y)

/-- The affine chart map on the actual Cartesian scalar extensions,
over the same changed base. -/
def actualCartesianChartMap (s : T ⟶ S) : pullback s (g ≫ p) ⟶ pullback s p :=
  pullback.lift (pullback.fst s (g ≫ p)) (pullback.snd s (g ≫ p) ≫ g)
    (by rw [Category.assoc, pullback.condition])

@[reassoc]
theorem actualCartesianChartMap_fst (s : T ⟶ S) :
    actualCartesianChartMap p g s ≫ pullback.fst s p = pullback.fst s (g ≫ p) :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem actualCartesianChartMap_snd (s : T ⟶ S) :
    actualCartesianChartMap p g s ≫ pullback.snd s p = pullback.snd s (g ≫ p) ≫ g :=
  pullback.lift_snd _ _ _

/-- The actual chart map is a pullback of the original morphism. -/
theorem actualCartesianChartMap_isPullback (s : T ⟶ S) :
    IsPullback (actualCartesianChartMap p g s) (pullback.snd s (g ≫ p))
      (pullback.snd s p) g := by
  have h : IsPullback (actualCartesianChartMap p g s ≫ pullback.fst s p)
      (pullback.snd s (g ≫ p)) s (g ≫ p) := by
    rw [actualCartesianChartMap_fst]
    exact IsPullback.of_hasPullback s (g ≫ p)
  exact h.of_right (actualCartesianChartMap_snd p g s) (IsPullback.of_hasPullback s p)

variable {I : Type} [Category.{0} I]
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)

private abbrev F := actualBaseChangedAffineTransitionDiagram D t p
private abbrev G := actualBaseChangedAffineTransitionDiagram D t (g ≫ p)
private abbrev a (i : I) := actualCartesianChartMap p g (t.app i)

private theorem actualCartesianChartMap_comp_transition {i j : I} (u : j ⟶ i) :
    a p g D t j ≫ (F p D t).map u = (G p g D t).map u ≫ a p g D t i := by
  apply pullback.hom_ext
  · simp only [Category.assoc, actualCartesianChartMap_fst]
    rw [show (F p D t).map u ≫ pullback.fst (t.app i) p =
      pullback.fst (t.app j) p ≫ D.map u from pullback.lift_fst _ _ _,
      ← Category.assoc, actualCartesianChartMap_fst,
      show (G p g D t).map u ≫ pullback.fst (t.app i) (g ≫ p) =
        pullback.fst (t.app j) (g ≫ p) ≫ D.map u from pullback.lift_fst _ _ _]
  · simp only [Category.assoc, actualCartesianChartMap_snd]
    rw [show (F p D t).map u ≫ pullback.snd (t.app i) p =
      pullback.snd (t.app j) p from pullback.lift_snd _ _ _, actualCartesianChartMap_snd,
      ← Category.assoc, show (G p g D t).map u ≫ pullback.snd (t.app i) (g ≫ p) =
        pullback.snd (t.app j) (g ≫ p) from pullback.lift_snd _ _ _]

/-- Refining both affine models gives the actual Cartesian chart
comparison over the transition on the target affine models. -/
theorem actualCartesianChartMap_transition_isPullback {i j : I} (u : j ⟶ i) :
    IsPullback (a p g D t j) ((G p g D t).map u) ((F p D t).map u) (a p g D t i) := by
  have H := (actualBaseChangedAffineTransitionDiagram_map_isPullback D t (g ≫ p) u).flip
  rw [← actualCartesianChartMap_fst p g (t.app j),
    ← actualCartesianChartMap_fst p g (t.app i)] at H
  exact H.of_right (actualCartesianChartMap_comp_transition p g D t u)
    (actualBaseChangedAffineTransitionDiagram_map_isPullback D t p u).flip

variable (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

private abbrev A := actualBaseChangedAffineTransitionCone D t p c q hq
private abbrev B := actualBaseChangedAffineTransitionCone D t (g ≫ p) c q hq

private theorem actualCartesianChartMap_comp_cone (i : I) :
    actualCartesianChartMap p g q ≫ (A p D t c q hq).π.app i =
      (B p g D t c q hq).π.app i ≫ a p g D t i := by
  apply pullback.hom_ext
  · simp only [Category.assoc, actualCartesianChartMap_fst]
    rw [show (A p D t c q hq).π.app i ≫ pullback.fst (t.app i) p =
      pullback.fst q p ≫ c.π.app i from pullback.lift_fst _ _ _,
      ← Category.assoc, actualCartesianChartMap_fst,
      show (B p g D t c q hq).π.app i ≫ pullback.fst (t.app i) (g ≫ p) =
        pullback.fst q (g ≫ p) ≫ c.π.app i from pullback.lift_fst _ _ _]
  · simp only [Category.assoc, actualCartesianChartMap_snd]
    rw [show (A p D t c q hq).π.app i ≫ pullback.snd (t.app i) p =
      pullback.snd q p from pullback.lift_snd _ _ _, actualCartesianChartMap_snd,
      ← Category.assoc, show (B p g D t c q hq).π.app i ≫ pullback.snd (t.app i) (g ≫ p) =
        pullback.snd q (g ≫ p) from pullback.lift_snd _ _ _]

/-- The original actual affine chart map is the Cartesian extension
of every chosen stage map. -/
theorem actualCartesianChartMap_cone_isPullback (i : I) :
    IsPullback (actualCartesianChartMap p g q)
      ((B p g D t c q hq).π.app i) ((A p D t c q hq).π.app i) (a p g D t i) := by
  have H := (actualBaseChangedAffineTransitionCone_π_isPullback D t (g ≫ p) c q hq i).flip
  rw [← actualCartesianChartMap_fst p g q, ← actualCartesianChartMap_fst p g (t.app i)] at H
  exact H.of_right (actualCartesianChartMap_comp_cone p g D t c q hq i)
    (actualBaseChangedAffineTransitionCone_π_isPullback D t p c q hq i).flip

include hq

set_option maxHeartbeats 1400000 in
-- The comparison theorem is applied to the chosen inverse system of target affine chart domains.
/-- An étale chart map between the original scalar extensions of two
affine models descends as the same chart map on some genuine
Noetherian affine coefficient stage. -/
theorem exists_actualCartesianAffineEtaleChartRefinement [IsCofiltered I]
    [IsAffine S] [IsAffine Y] [IsAffine Z] [LocallyOfFinitePresentation p]
    [LocallyOfFinitePresentation g]
    [∀ i, IsAffine (D.obj i)] [∀ i, IsLocallyNoetherian (D.obj i)]
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)] (hc : IsLimit c)
    [Etale (actualCartesianChartMap p g q)] :
    ∃ j : I, Etale (actualCartesianChartMap p g (t.app j)) := by
  let G₀ := F p D t
  let c₀ := A p D t c q hq
  let hc₀ := actualBaseChangedAffineTransitionCone_isLimit D t p c q hq hc
  let i : I := Classical.choice (IsCofiltered.nonempty (C := I))
  let _ : IsAffineHom p := inferInstance
  let _ : IsAffineHom (g ≫ p) := inferInstance
  have _ (j : I) : IsAffine (G₀.obj j) := by
    let A := pullback.fst (t.app j) p
    let _ : IsAffineHom A := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom p)
    exact isAffine_of_isAffineHom A
  have _ (j : I) : IsLocallyNoetherian (G₀.obj j) := by
    let A := pullback.fst (t.app j) p
    let _ : LocallyOfFinitePresentation A := MorphismProperty.pullback_fst _ _
      (inferInstance : LocallyOfFinitePresentation p)
    exact LocallyOfFiniteType.isLocallyNoetherian A
  have _ {i j : I} (u : i ⟶ j) : IsAffineHom (G₀.map u) := inferInstanceAs
    (IsAffineHom ((F p D t).map u))
  let A₀ := a p g D t i
  let _ : LocallyOfFinitePresentation A₀ := MorphismProperty.of_isPullback
    (actualCartesianChartMap_isPullback p g (t.app i)).flip inferInstance
  let _ : IsAffine (pullback (t.app i) (g ≫ p)) := by
    let r := pullback.fst (t.app i) (g ≫ p)
    let _ : IsAffineHom r := MorphismProperty.pullback_fst _ _
      (inferInstance : IsAffineHom (g ≫ p))
    exact isAffine_of_isAffineHom r
  let L := actualCartesianChartMap_cone_isPullback p g D t c q hq i
  let _ : Etale (pullback.fst (c₀.π.app i) A₀) := by
    apply (MorphismProperty.cancel_left_of_respectsIso @Etale L.isoPullback.hom _).mp
    rw [L.isoPullback_hom_fst]
    infer_instance
  obtain ⟨j, u, hEt⟩ := exists_actualAffineNoetherianFiniteStageEtaleRefinement G₀ c₀ hc₀ A₀
  let M := actualCartesianChartMap_transition_isPullback p g D t u
  refine ⟨j, ?_⟩
  change Etale (a p g D t j)
  rw [← M.isoPullback_hom_fst]
  exact (MorphismProperty.cancel_left_of_respectsIso @Etale M.isoPullback.hom _).mpr hEt

end WP.AlgebraicGeometry.MarkedCurves
