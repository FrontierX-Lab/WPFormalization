import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Finite
import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Source

/-! Same original source, distinct actual primitive classes, unchanged full
physical periods and literal original parameter pairs. -/
noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.FinitePrimitive
open Set WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.External.HyperbolicPacking

variable (S : QuotientSurface.{u}) (C : PrimitiveGeometry.{u,v} S)

def sourceIntersectionParameters (γ δ : C.Primitive) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ico 0 (C.length γ) ∧ p.2 ∈ Ico 0 (C.length δ) ∧
    S.project ((C.representative γ).axis p.1) = S.project ((C.representative δ).axis p.2)}

/-- Every pair of DISTINCT original primitives has finitely many original
full-period intersection parameter pairs, including nonsimple primitives. -/
theorem sourceIntersectionParameters_finite (hc : S.domain = univ)
    (l : SL2Lift (sourceDeck S)) (γ δ : C.Primitive) (hne : γ ≠ δ) :
    (sourceIntersectionParameters S C γ δ).Finite := by
  let : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l
  let : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
  let a := CoherentLift.axisToSL S l (C.representative δ)
  let b := CoherentLift.axisToSL S l (C.representative γ)
  have hn : Classes.classOf l.group a ≠ Classes.classOf l.group b := by
    intro he
    apply hne
    apply (CoherentLift.primitiveEquiv S hc C l).injective
    exact he.symm
  apply (intersectionParameters_finite l.group a b hn).subset
  rintro p ⟨hs, ht, he⟩
  refine ⟨hs, ht, ?_⟩
  apply (CoherentLift.sourceIsometry S hc l).injective
  simpa only [CoherentLift.sourceIsometry_projection, a, b, CoherentLift.axisToSL] using he

end WP.V5.Stage1.FinitePrimitive
