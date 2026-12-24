import Papers.WP.Proof.Geometry.OriginalMarkedCut.Complement

/-! Entire genuine marked data and SAME original-source pieces. No old weak
T.cut object is equated to these actual labels without a real dictionary. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups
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

def cutData := FiniteCut.MarkedCut.cutData l.group κ hi hs hd HF β

def pieceAt (a : Fin (cutData B hc l κ hi hs hd β).components) : IntrinsicPiece B :=
  IntrinsicULift.sourcePiece B hc l (FiniteCut.MarkedCut.pieceAt l.group κ hi hs hd HF β a)

def sourceComponentIndex : ConnectedComponents (sourceComplement B hc l κ) ≃
    Fin (cutData B hc l κ hi hs hd β).components :=
  (componentEquiv B hc l κ).symm.trans (FiniteCut.MarkedCut.componentEquiv l.group κ hi hs hd HF β)

@[simp] theorem sourceComponentIndex_mk (p : FiniteCut.GlobalFactory.complement l.group
    (FiniteCut.MarkedCut.orderedCut l.group κ)) :
    sourceComponentIndex B hc l κ hi hs hd β
      (ConnectedComponents.mk (complementHomeomorph B hc l κ p))=
    FiniteCut.MarkedCut.componentEquiv l.group κ hi hs hd HF β (ConnectedComponents.mk p) := by
  change (FiniteCut.MarkedCut.componentEquiv l.group κ hi hs hd HF β)
    ((componentEquiv B hc l κ).symm
      (ConnectedComponents.mk (complementHomeomorph B hc l κ p)))=_
  rw [←componentEquiv_mk,Equiv.symm_apply_apply]

theorem pieceAt_image (a : Fin (cutData B hc l κ hi hs hd β).components) :
    (pieceAt B hc l κ hi hs hd β a).point ''
      intrinsicInterior (pieceAt B hc l κ hi hs hd β a).model=
    {p | ∃hp:p∈sourceComplement B hc l κ,
      sourceComponentIndex B hc l κ hi hs hd β (ConnectedComponents.mk ⟨p,hp⟩)=a} := by
  rw [pieceAt,IntrinsicULift.sourcePiece_image,FiniteCut.MarkedCut.pieceAt_image]
  ext p
  obtain ⟨x,rfl⟩ := (E).surjective p
  constructor
  · rintro ⟨y,⟨hy,hidx⟩,he⟩
    have hyx := (E).injective he
    subst y
    refine ⟨(complement_membership B hc l κ x).mpr hy,?_⟩
    exact (sourceComponentIndex_mk B hc l κ hi hs hd β ⟨x,hy⟩).trans hidx
  · rintro ⟨hp,hidx⟩
    have hx := (complement_membership B hc l κ x).mp hp
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    exact (sourceComponentIndex_mk B hc l κ hi hs hd β ⟨x,hx⟩).symm.trans hidx

theorem pieceAt_genus (a : Fin (cutData B hc l κ hi hs hd β).components) :
    (pieceAt B hc l κ hi hs hd β a).model.genus=(cutData B hc l κ hi hs hd β).genus a := rfl

end WP.V5.Stage1.OriginalMarkedCut
