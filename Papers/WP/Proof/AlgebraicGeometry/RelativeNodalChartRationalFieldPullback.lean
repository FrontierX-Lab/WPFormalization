import Papers.WP.Proof.AlgebraicGeometry.ActualNodeGroundFieldBaseChange
import Papers.WP.Proof.AlgebraicGeometry.RelativeRationalPointResidue

/-! The actual node-chart point becomes rational over its own residue field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)} {x : X}

/-- The ground extension of the actual point of the old node chart. -/
def nodeChartResidueGround (c : NodeNeighbourhood q x) : K →+* c.U.residueField c.point :=
  (Spec.preimage (c.U.fromSpecResidueField c.point ≫ c.toCurve ≫ q)).hom

/-- A field-valued representative of the original chart point gives a rational node chart on the actual field pullback. -/
theorem nodeNeighbourhood_fieldPullback_rational (c : NodeNeighbourhood q x) {L : Type} [Field L]
    (φ : K →+* L) (r₀ : Spec (CommRingCat.of L) ⟶ c.U)
    (hpoint : r₀ (closedPoint L) = c.point) (hground : r₀ ≫ c.toCurve ≫ q = Spec.map (CommRingCat.ofHom φ)) :
    let a := Spec.map (CommRingCat.ofHom φ)
    let Y := pullback q a
    let g := pullback.fst q a
    let p := pullback.snd q a
    ∃ y : Y, g y = x ∧ ∃ d : NodeNeighbourhood p y, ∃ r : Spec (CommRingCat.of L) ⟶ d.U,
      r (closedPoint L) = d.point ∧ r ≫ (d.toCurve ≫ p) = 𝟙 (Spec (CommRingCat.of L)) := by
  intro a Y g p
  have h₀ : (r₀ ≫ c.toCurve) ≫ q = (𝟙 (Spec (CommRingCat.of L))) ≫ a := by
    rw [Category.assoc, Category.id_comp]
    exact hground
  let rY : Spec (CommRingCat.of L) ⟶ Y := pullback.lift (r₀ ≫ c.toCurve) (𝟙 _) h₀
  let y := rY (closedPoint L)
  have hy : g y = x := by
    rw [← Scheme.Hom.comp_apply]
    change (pullback.lift (r₀ ≫ c.toCurve) (𝟙 _) h₀ ≫ pullback.fst q a) (closedPoint L) = x
    rw [pullback.lift_fst, Scheme.Hom.comp_apply, hpoint, c.curve_point]
  let U := pullback c.toCurve g
  let s := pullback.fst c.toCurve g
  let t := pullback.snd c.toCurve g
  have hU : IsPullback s t c.toCurve g := IsPullback.of_hasPullback c.toCurve g
  have hY : IsPullback g p q a := IsPullback.of_hasPullback q a
  have hOld : IsPullback s (t ≫ p) (c.toCurve ≫ q) a := hU.paste_vert hY
  let b := MarkedCurves.nodeModelFieldProjection K L φ
  have hN : IsPullback b (nodeGround L) (nodeGround K) a :=
    MarkedCurves.nodeModelFieldProjection_isPullback K L φ
  have hEq : (s ≫ c.toNode) ≫ nodeGround K = (t ≫ p) ≫ a := by
    rw [Category.assoc, ← c.ground_square]
    exact hOld.w
  let u := hN.lift (s ≫ c.toNode) (t ≫ p) hEq
  have hu₁ : u ≫ b = s ≫ c.toNode := hN.lift_fst _ _ _
  have hu₂ : u ≫ nodeGround L = t ≫ p := hN.lift_snd _ _ _
  have hUN : IsPullback s (u ≫ nodeGround L) (c.toNode ≫ nodeGround K) a := by
    rw [hu₂, ← c.ground_square]
    exact hOld
  have hu : IsPullback s u c.toNode b := hUN.of_bot hu₁.symm hN
  have hrY : r₀ ≫ c.toCurve = rY ≫ g := (pullback.lift_fst _ _ _).symm
  let rU : Spec (CommRingCat.of L) ⟶ U := pullback.lift r₀ rY hrY
  let w := rU (closedPoint L)
  have hws : s w = c.point := by
    rw [← Scheme.Hom.comp_apply]
    change (pullback.lift r₀ rY hrY ≫ pullback.fst c.toCurve g) (closedPoint L) = c.point
    rw [pullback.lift_fst, hpoint]
  have hwt : t w = y := by
    rw [← Scheme.Hom.comp_apply]
    change (pullback.lift r₀ rY hrY ≫ pullback.snd c.toCurve g) (closedPoint L) = y
    rw [pullback.lift_snd]
  have hwu : u w = nodeOrigin L := by
    apply (MarkedCurves.nodeModelFieldProjection_eq_origin_iff K L φ (u w)).mp
    have he := congrArg (fun m : U ⟶ NodeModel K => m w) hu₁
    change b (u w) = c.toNode (s w) at he
    rw [he, hws, c.origin_point]
  let d : NodeNeighbourhood p y := {
    U := U
    toCurve := t
    toNode := u
    curveEtale := MorphismProperty.of_isPullback hU c.curveEtale
    nodeEtale := MorphismProperty.of_isPullback hu c.nodeEtale
    point := w
    curve_point := hwt
    origin_point := hwu
    ground_square := hu₂.symm }
  refine ⟨y, hy, d, rU, rfl, ?_⟩
  change rU ≫ (t ≫ p) = _
  rw [← Category.assoc, show rU ≫ t = rY from pullback.lift_snd _ _ _]
  exact pullback.lift_snd _ _ _

/-- The actual fibre and actual node chart pull to the residue field of the chart point with a rational lift over the original curve point. -/
theorem nodeNeighbourhood_residueFieldPullback_rational (c : NodeNeighbourhood q x) :
    let L := c.U.residueField c.point
    let a := Spec.map (CommRingCat.ofHom (nodeChartResidueGround c))
    let Y := pullback q a
    let g := pullback.fst q a
    let p := pullback.snd q a
    ∃ y : Y, g y = x ∧ ∃ d : NodeNeighbourhood p y, ∃ r : Spec L ⟶ d.U,
      r (closedPoint L) = d.point ∧ r ≫ (d.toCurve ≫ p) = 𝟙 (Spec L) :=
  nodeNeighbourhood_fieldPullback_rational c (nodeChartResidueGround c) (c.U.fromSpecResidueField c.point)
    (Scheme.fromSpecResidueField_apply c.point (closedPoint _)) (Spec.map_preimage _).symm

end WP.AlgebraicGeometry
