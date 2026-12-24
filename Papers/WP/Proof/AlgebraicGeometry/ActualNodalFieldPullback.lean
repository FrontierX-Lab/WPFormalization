import Papers.WP.Proof.AlgebraicGeometry.ActualNodeGroundFieldBaseChange

/-! The actual node chart over the same physical point after field extension. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.Geometry.Prestable

variable {K L : Type} [Field K] [Field L] {X Y : Scheme.{0}}
variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable {a : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)}
variable (H : IsPullback g p q a)

include H in
/-- A smooth point of relative dimension one remains such on the actual pulled-back fibre. -/
theorem smoothAt_of_fieldPullback (x : Y) (h : SmoothAt q (g x)) : SmoothAt p x := by
  obtain ⟨U,j,hj,u,hu,hs⟩ := h
  let P := pullback j g
  let s := pullback.fst j g
  let t := pullback.snd j g
  have hUT : IsPullback s t j g := IsPullback.of_hasPullback j g
  obtain ⟨v,_,hv⟩ := Scheme.exists_preimage_of_isPullback hUT u x hu
  have ht : IsOpenImmersion t := MorphismProperty.of_isPullback hUT hj
  have hField := hUT.paste_vert H
  have hSmooth : SmoothOfRelativeDimension 1 (t ≫ p) :=
    MorphismProperty.of_isPullback hField hs
  exact ⟨P,t,ht,v,hv,hSmooth⟩

end WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open WP.Geometry.Prestable

variable {K L : Type} [Field K] [Field L] {X Y : Scheme.{0}}
variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable (f : K →+* L) (H : IsPullback g p q (Spec.map (CommRingCat.ofHom f)))

include H in
/-- The common étale node chart pulls back with its original curve point and node origin. -/
theorem actualNodeNeighbourhood_of_fieldPullback (x : Y) (c : NodeNeighbourhood q (g x)) :
    Nonempty (NodeNeighbourhood p x) := by
  let a := Spec.map (CommRingCat.ofHom f)
  let b := nodeModelFieldProjection K L f
  let U := pullback c.toCurve g
  let s := pullback.fst c.toCurve g
  let t := pullback.snd c.toCurve g
  have hU : IsPullback s t c.toCurve g := IsPullback.of_hasPullback c.toCurve g
  have hOld : IsPullback s (t ≫ p) (c.toCurve ≫ q) a := hU.paste_vert H
  have hN : IsPullback b (nodeGround L) (nodeGround K) a :=
    nodeModelFieldProjection_isPullback K L f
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
  obtain ⟨v,hvs,hvt⟩ := Scheme.exists_preimage_of_isPullback hU c.point x c.curve_point
  have hvn : u v = nodeOrigin L := by
    apply (nodeModelFieldProjection_eq_origin_iff K L f (u v)).mp
    have he := congrArg (fun w : U ⟶ NodeModel K => w v) hu₁
    change b (u v) = c.toNode (s v) at he
    rw [he, show s v = c.point from hvs, c.origin_point]
  refine ⟨{
    U := U
    toCurve := t
    toNode := u
    curveEtale := MorphismProperty.of_isPullback hU c.curveEtale
    nodeEtale := MorphismProperty.of_isPullback hu c.nodeEtale
    point := v
    curve_point := hvt
    origin_point := hvn
    ground_square := hu₂.symm }⟩

include H in
/-- The original smooth-or-node condition survives the actual change of field. -/
theorem actualAtWorstNodal_of_fieldPullback (h : AtWorstNodal q) : AtWorstNodal p := by
  intro x
  rcases h (g x) with hs | hn
  · exact Or.inl (smoothAt_of_fieldPullback H x hs)
  · obtain ⟨c⟩ := hn
    exact Or.inr (actualNodeNeighbourhood_of_fieldPullback f H x c)

end WP.AlgebraicGeometry.MarkedCurves
