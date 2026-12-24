import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAffineTransitionDescent
import Mathlib.CategoryTheory.Filtered.Connected

/-! An actual finite-stage chart and its pullbacks form the affine-transition
diagram used to descend overlap maps from the original coefficient ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] {S A : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S) (p : A ⟶ S)

/-- Pull back the same actual finite-stage chart over every object of the
coefficient diagram, preserving both original projections. -/
def actualBaseChangedAffineTransitionDiagram : I ⥤ Scheme.{0} where
  obj i := pullback (t.app i) p
  map {i j} u := pullback.lift (pullback.fst (t.app i) p ≫ D.map u) (pullback.snd _ _)
    (by
      have h : D.map u ≫ t.app j = t.app i := by
        simpa only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] using
          t.naturality u
      rw [Category.assoc, h, pullback.condition])
  map_id i := by
    apply pullback.hom_ext <;> simp
  map_comp u v := by
    apply pullback.hom_ext <;> simp [Functor.map_comp]

/-- The base-changed diagram retains its original base-stage projection. -/
def actualBaseChangedAffineTransitionDiagram_fst :
    actualBaseChangedAffineTransitionDiagram D t p ⟶ D where
  app i := pullback.fst (t.app i) p
  naturality _ _ _ := pullback.lift_fst _ _ _

/-- The base-changed diagram lies over the original finite-stage chart. -/
def actualBaseChangedAffineTransitionDiagram_snd :
    actualBaseChangedAffineTransitionDiagram D t p ⟶ (Functor.const I).obj A where
  app i := pullback.snd (t.app i) p
  naturality _ _ _ := by simp [actualBaseChangedAffineTransitionDiagram]

theorem actualBaseChangedAffineTransitionDiagram_map_isPullback {i j : I} (u : i ⟶ j) :
    IsPullback ((actualBaseChangedAffineTransitionDiagram D t p).map u)
      (pullback.fst (t.app i) p) (pullback.fst (t.app j) p) (D.map u) := by
  apply IsPullback.of_right (h₁₂ := pullback.snd (t.app j) p)
    (h₂₂ := t.app j) (v₁₃ := p) _ _ (IsPullback.of_hasPullback (t.app j) p).flip
  · rw [show (actualBaseChangedAffineTransitionDiagram D t p).map u ≫
        pullback.snd (t.app j) p = pullback.snd (t.app i) p from pullback.lift_snd _ _ _]
    have h : D.map u ≫ t.app j = t.app i := by
      simpa only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] using
        t.naturality u
    rw [h]
    exact (IsPullback.of_hasPullback (t.app i) p).flip
  · exact pullback.lift_fst _ _ _

instance {i j : I} (u : i ⟶ j) [IsAffineHom (D.map u)] :
    IsAffineHom ((actualBaseChangedAffineTransitionDiagram D t p).map u) :=
  MorphismProperty.of_isPullback
    (actualBaseChangedAffineTransitionDiagram_map_isPullback D t p u).flip inferInstance

variable (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

/-- The original changed chart carries the actual Cartesian projections to
all of the finite-stage models. -/
def actualBaseChangedAffineTransitionCone :
    Cone (actualBaseChangedAffineTransitionDiagram D t p) where
  pt := pullback q p
  π := {
    app := fun i => pullback.lift (pullback.fst q p ≫ c.π.app i) (pullback.snd q p)
      (by rw [Category.assoc, hq i, pullback.condition])
    naturality := by
      intro i j u
      simp only [Functor.const_obj_map]
      apply pullback.hom_ext
      · simp [actualBaseChangedAffineTransitionDiagram, c.w]
      · simp [actualBaseChangedAffineTransitionDiagram] }

/-- The augmentation square of the actual changed chart is Cartesian at
each of its finite-stage projections. -/
theorem actualBaseChangedAffineTransitionCone_π_isPullback (i : I) :
    IsPullback ((actualBaseChangedAffineTransitionCone D t p c q hq).π.app i)
      (pullback.fst q p) (pullback.fst (t.app i) p) (c.π.app i) := by
  let F := actualBaseChangedAffineTransitionCone D t p c q hq
  change IsPullback (F.π.app i) (pullback.fst q p) (pullback.fst (t.app i) p) (c.π.app i)
  apply IsPullback.of_right (h₁₂ := pullback.snd (t.app i) p)
    (h₂₂ := t.app i) (v₁₃ := p) _ _ (IsPullback.of_hasPullback (t.app i) p).flip
  · rw [show F.π.app i ≫ pullback.snd (t.app i) p = pullback.snd q p from pullback.lift_snd _ _ _,
      hq i]
    exact (IsPullback.of_hasPullback q p).flip
  · exact pullback.lift_fst _ _ _

/-- The original chart is the limit of its finite-stage scalar extensions. -/
def actualBaseChangedAffineTransitionCone_isLimit [IsCofiltered I] (hc : IsLimit c) :
    IsLimit (actualBaseChangedAffineTransitionCone D t p c q hq) := by
  let : IsConnected I := IsCofiltered.isConnected _
  let F := actualBaseChangedAffineTransitionCone D t p c q hq
  let α := actualBaseChangedAffineTransitionDiagram_fst D t p
  let w : (Cone.postcompose α).obj F ⟶ c := {
    hom := pullback.fst q p
    w := fun i => by
      change pullback.fst q p ≫ c.π.app i = F.π.app i ≫ pullback.fst (t.app i) p
      exact (pullback.lift_fst _ _ _).symm }
  exact isLimitOfIsPullbackOfIsConnected α F c w
    (actualBaseChangedAffineTransitionCone_π_isPullback D t p c q hq) hc

end WP.AlgebraicGeometry.MarkedCurves
