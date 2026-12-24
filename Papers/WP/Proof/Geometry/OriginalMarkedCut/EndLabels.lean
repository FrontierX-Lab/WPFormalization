import Papers.WP.Proof.Geometry.OriginalMarkedCut.Pieces

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.V5.Stage1.OriginalMarkedCut
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable {k n : ℕ} (κ : Fin k→Classes.Primitive l.group) (hi : Function.Injective κ)
  (hs : ∀i,Set.InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (β : Fin n≃ParabolicCuspClass l.group)
local notation "HF" => CoherentLift.source_lift_finite_area B.surface hc l
local notation "E" => CoherentLift.sourceIsometry B.surface hc l

local notation "D" => cutData B hc l κ hi hs hd β
local notation "P" a:max => pieceAt B hc l κ hi hs hd β a

def cuspEquiv (a : Fin (D).components) : Fin (P a).model.cusps≃
    {j : Fin n // (D).cuspVertex j=a} :=
  FiniteCut.MarkedCut.cuspEquiv l.group κ hi hs hd HF β a

def halfSideEquiv (a : Fin (D).components) : Fin (P a).model.boundaries≃
    {e : Fin k×Fin 2 // (D).edgeVertex e=a} :=
  FiniteCut.MarkedCut.halfSideEquiv l.group κ hi hs hd HF β a

theorem boundary_eq (a : Fin (D).components) (j : Fin (P a).model.boundaries) :
    (P a).primitiveProjection ((P a).boundary.curve j)=
      sourceCurve B hc l κ (halfSideEquiv B hc l κ hi hs hd β a j).val.1 := by
  change (CoherentLift.primitiveEquiv B.surface hc B.curves l).symm
    ((FiniteCut.MarkedCut.pieceAt l.group κ hi hs hd HF β a).primitiveProjection
      ((FiniteCut.MarkedCut.pieceAt l.group κ hi hs hd HF β a).boundary.curve j))=_
  rw [FiniteCut.MarkedCut.boundary_eq]
  rfl

theorem slot_period (a : Fin (D).components) (j : Fin (P a).model.boundaries) :
    (P a).model.curves.length ((P a).boundary.curve j)=
      B.curves.length (sourceCurve B hc l κ (halfSideEquiv B hc l κ hi hs hd β a j).val.1) := by
  rw [←(P a).length_preserved,boundary_eq]

/-- All original cusp labels, from their genuine ambient parabolic classes. -/
theorem cusp_label_class (a : Fin (D).components) (j : Fin (P a).model.cusps) :
    β (cuspEquiv B hc l κ hi hs hd β a j).val=
      FiniteCut.finiteCutCuspClassMap l.group (FiniteCut.MarkedCut.orderedCut l.group κ)
        (FiniteCut.GlobalFactory.lift l.group _
          ((FiniteCut.MarkedCut.componentEquiv l.group κ hi hs hd HF β).symm a))
        (FiniteCut.GlobalFactory.lift_mem l.group _ _)
        (FiniteCut.GlobalFactory.intrinsicCuspIndex l.group _
          (FiniteCut.MarkedCut.orderedCut_simple l.group κ hs)
          (FiniteCut.MarkedCut.orderedCut_disjoint l.group κ hd) HF
          ((FiniteCut.MarkedCut.componentEquiv l.group κ hi hs hd HF β).symm a) j) :=
  FiniteCut.MarkedCut.cuspEquiv_forward l.group κ hi hs hd HF β a j

def allHalfSides : (Σa : Fin (D).components,Fin (P a).model.boundaries)≃Fin k×Fin 2 :=
  FiniteCut.MarkedCut.allHalfSideLabelsEquiv l.group κ hi hs hd HF β

def allCuspLabels : (Σa : Fin (D).components,Fin (P a).model.cusps)≃Fin n :=
  FiniteCut.MarkedCut.allCuspLabelsEquiv l.group κ hi hs hd HF β

theorem total_actual_labels : (∑a : Fin (D).components,(P a).model.cusps)=n ∧
    (∑a : Fin (D).components,(P a).model.boundaries)=2*k :=
  ⟨FiniteCut.MarkedCut.sum_model_cusps l.group κ hi hs hd HF β,
    FiniteCut.MarkedCut.sum_model_boundaries l.group κ hi hs hd HF β⟩

end WP.V5.Stage1.OriginalMarkedCut
