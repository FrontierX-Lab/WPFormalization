import Papers.WP.Proof.AlgebraicGeometry.ActualReducedEtaleCharts
import Papers.WP.Proof.Geometry.GeometricNodalCurveFamilies
import Papers.WP.Proof.Geometry.Node.NodeBranchCartesian

/-! In an actual étale chart of the original affine node, the two
Cartesian branches intersect in the étale pullback of the original origin. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.NodeIntersection WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {U : Scheme.{0}} (u : U ⟶ NodeModel K)

private abbrev o := originMorphism K ≫ affineLeft K
private abbrev p₁ := pullback.fst u (affineLeft K)
private abbrev p₂ := pullback.fst u (affineRight K)
private abbrev s₁ := pullback.snd u (affineLeft K)
private abbrev s₂ := pullback.snd u (affineRight K)

private def toBranchLeft : pullback u o ⟶ pullback u (affineLeft K) :=
  pullback.lift (pullback.fst u o) (pullback.snd u o ≫ originMorphism K) (by
    rw [Category.assoc, pullback.condition])

private def toBranchRight : pullback u o ⟶ pullback u (affineRight K) :=
  pullback.lift (pullback.fst u o) (pullback.snd u o ≫ originMorphism K) (by
    rw [Category.assoc, pullback.condition]
    exact congrArg (pullback.snd u o ≫ ·) (affine_isPullback K).w)

@[reassoc (attr := simp)] private theorem toBranchLeft_fst :
    toBranchLeft u ≫ p₁ u = pullback.fst u o := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] private theorem toBranchRight_fst :
    toBranchRight u ≫ p₂ u = pullback.fst u o := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] private theorem toBranchLeft_snd :
    toBranchLeft u ≫ s₁ u = pullback.snd u o ≫ originMorphism K := pullback.lift_snd _ _ _

@[reassoc (attr := simp)] private theorem toBranchRight_snd :
    toBranchRight u ≫ s₂ u = pullback.snd u o ≫ originMorphism K := pullback.lift_snd _ _ _

private theorem baseChangedBranchIntersection_isPullback :
    IsPullback (toBranchLeft u) (toBranchRight u) (p₁ u) (p₂ u) := by
  let h₀ := affine_isPullback K
  have branchCondition (Q : PullbackCone (p₁ u) (p₂ u)) :
      (Q.fst ≫ s₁ u) ≫ affineLeft K = (Q.snd ≫ s₂ u) ≫ affineRight K := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, Q.condition,
      Category.assoc, pullback.condition, ← Category.assoc]
  let t (Q : PullbackCone (p₁ u) (p₂ u)) :=
    h₀.lift (Q.fst ≫ s₁ u) (Q.snd ≫ s₂ u) (branchCondition Q)
  have t₁ (Q : PullbackCone (p₁ u) (p₂ u)) : t Q ≫ originMorphism K = Q.fst ≫ s₁ u :=
    h₀.lift_fst _ _ _
  have t₂ (Q : PullbackCone (p₁ u) (p₂ u)) : t Q ≫ originMorphism K = Q.snd ≫ s₂ u :=
    h₀.lift_snd _ _ _
  let d (Q : PullbackCone (p₁ u) (p₂ u)) : Q.pt ⟶ pullback u o :=
    pullback.lift (Q.fst ≫ p₁ u) (t Q) (by
      rw [← Category.assoc, t₁, Category.assoc, Category.assoc, pullback.condition])
  have d₁ (Q : PullbackCone (p₁ u) (p₂ u)) : d Q ≫ pullback.fst u o = Q.fst ≫ p₁ u :=
    pullback.lift_fst _ _ _
  have d₂ (Q : PullbackCone (p₁ u) (p₂ u)) : d Q ≫ pullback.snd u o = t Q :=
    pullback.lift_snd _ _ _
  refine IsPullback.of_isLimit' ⟨(toBranchLeft_fst u).trans (toBranchRight_fst u).symm⟩
    (PullbackCone.IsLimit.mk _ d ?_ ?_ ?_)
  · intro Q
    apply pullback.hom_ext
    · rw [Category.assoc, toBranchLeft_fst, d₁]
    · rw [Category.assoc, toBranchLeft_snd, ← Category.assoc, d₂, t₁]
  · intro Q
    apply pullback.hom_ext
    · rw [Category.assoc, toBranchRight_fst, d₁, Q.condition]
    · rw [Category.assoc, toBranchRight_snd, ← Category.assoc, d₂, t₂]
  · intro Q m h₁ h₂
    apply pullback.hom_ext
    · rw [d₁, ← h₁, Category.assoc, toBranchLeft_fst]
    · rw [d₂]
      apply h₀.hom_ext
      · calc
          (m ≫ pullback.snd u o) ≫ originMorphism K = (m ≫ toBranchLeft u) ≫ s₁ u := by
            simp only [Category.assoc, toBranchLeft_snd]
          _ = Q.fst ≫ s₁ u := congrArg (· ≫ s₁ u) h₁
          _ = t Q ≫ originMorphism K := (t₁ Q).symm
      · calc
          (m ≫ pullback.snd u o) ≫ originMorphism K = (m ≫ toBranchRight u) ≫ s₂ u := by
            simp only [Category.assoc, toBranchRight_snd]
          _ = Q.snd ≫ s₂ u := congrArg (· ≫ s₂ u) h₂
          _ = t Q ≫ originMorphism K := (t₂ Q).symm

/-- The actual common intersection of both induced branches is the
original Cartesian base change of the node origin. -/
def baseChangedNodeBranchIntersectionIso :
    pullback (pullback.fst u (affineLeft K)) (pullback.fst u (affineRight K)) ≅
      pullback u (originMorphism K ≫ affineLeft K) :=
  (baseChangedBranchIntersection_isPullback u).isoPullback.symm

/-- On the given actual étale node chart, the schematic branch
intersection is reduced. -/
theorem actualEtaleNodeBranchIntersection_isReduced [Etale u] :
    IsReduced (pullback (pullback.fst u (affineLeft K)) (pullback.fst u (affineRight K))) := by
  have : IsReduced (pullback u o) := WP.AlgebraicGeometry.actualEtaleOverField_isReduced
    (pullback.snd u o)
  exact isReduced_of_isOpenImmersion (baseChangedNodeBranchIntersectionIso u).hom

/-- Identification of the chart pullback of the original closed
intersection with the two Cartesian node branches implies reduction
on its original stalks. -/
theorem actualNodalIntersection_isReduced_of_chartComparison {X D : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) (i : D ⟶ X)
    (h : ∀ x : D, ∃ c : NodeNeighbourhood q (i x),
      let L := pullback.fst c.toNode (affineLeft K)
      let R := pullback.fst c.toNode (affineRight K)
      ∃ f : pullback L R ⟶ D,
        IsPullback f (pullback.fst L R ≫ L) i c.toCurve ∧
          ∃ v : ↥(pullback L R), f v = x) : IsReduced D := by
  apply +allowSynthFailures @AlgebraicGeometry.isReduced_of_isReduced_stalk D
  intro x
  obtain ⟨c, f, hSquare, v, hv⟩ := h x
  let : Etale c.toCurve := c.curveEtale
  let : Etale c.toNode := c.nodeEtale
  let : Etale f := MorphismProperty.of_isPullback (P := @Etale) hSquare.flip inferInstance
  let : IsReduced (pullback (pullback.fst c.toNode (affineLeft K))
      (pullback.fst c.toNode (affineRight K))) :=
    actualEtaleNodeBranchIntersection_isReduced c.toNode
  exact hv ▸ WP.AlgebraicGeometry.actualReducedStalk_of_flatChart f v

end WP.AlgebraicGeometry.MarkedCurves
