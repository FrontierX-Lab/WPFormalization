import Papers.WP.Proof.Local.CarrierRootedCut.Injection
import Papers.WP.Proof.Local.SlotPatternQuotient.Fibres
import Papers.WP.Proof.Local.CutSlot.MirzakhaniCut
import Papers.WP.Proof.Critical.ActualRecording.SideMultiplicity

/-! Finite label torsors of the ACTUAL chosen carrier root. Formal loop
sides stay distinct; neither full automorphisms nor ordered-edge labels vanish. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.CarrierRootedCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation WP.V5.CarrierCut WP.V5.Local.CutSlot
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.SlotQuotient
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (l:SL2Lift (sourceDeck B.surface))
local instance labLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance labLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group) (SP:SupportingPieceClassics B hc)

def carrierDescriptor (Y:CarrierImage B hc SP) :=
  boundaryDescriptor B hc l beta (normalizedPiece B hc l SP Y) (normalizedBoundary B hc l SP Y)

def carrierRootPiece (Y:CarrierImage B hc SP) :=
  boundaryPiece B hc l beta (normalizedPiece B hc l SP Y) (normalizedBoundary B hc l SP Y)
    (selectedRoot B hc l beta SP Y)

/-- The ENTIRE actual side directory, not a choice of one germ per edge. -/
def carrierSlotLabelling (Y:CarrierImage B hc SP) :
    Fin (carrierRootPiece B hc l beta SP Y).model.boundaries≃
      CarrierSide (carrierDescriptor B hc l beta SP Y) (selectedRoot B hc l beta SP Y) :=
  halfSideEquiv B hc l _ _ _ _ beta (selectedRoot B hc l beta SP Y)

theorem carrier_root_star (Y:CarrierImage B hc SP) :
    ∀e:Fin (boundaryCatalogue B (normalizedPiece B hc l SP Y)).card,∃b:Fin 2,
      (carrierDescriptor B hc l beta SP Y).edgeVertex (e,b)=selectedRoot B hc l beta SP Y :=
  boundary_root_star B hc l beta _ (normalizedRegion B hc l SP Y) (normalizedBoundary B hc l SP Y) _
    (selectedRoot_image B hc l beta SP Y)

/-- Exact k! physical slot labellings, including BOTH loop germs. -/
theorem carrier_slot_labellings_card (Y:CarrierImage B hc SP) :
    Fintype.card (Fin (carrierRootPiece B hc l beta SP Y).model.boundaries≃
      CarrierSide (carrierDescriptor B hc l beta SP Y) (selectedRoot B hc l beta SP Y))=
      Nat.factorial (carrierRootPiece B hc l beta SP Y).model.boundaries :=
  physical_labellings_card _ _ (carrierSlotLabelling B hc l beta SP Y)

/-- The leading 1/k! is the actual slot torsor normalization. This theorem
alone does not discard any separate cut/orbifold automorphism coefficient. -/
theorem carrier_slot_average (Y:CarrierImage B hc SP) (v:ℝ) :
    ((Nat.factorial (carrierRootPiece B hc l beta SP Y).model.boundaries:ℝ)⁻¹)*
      (∑_lab:Fin (carrierRootPiece B hc l beta SP Y).model.boundaries≃
        CarrierSide (carrierDescriptor B hc l beta SP Y) (selectedRoot B hc l beta SP Y),v)=v := by
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,carrier_slot_labellings_card]
  rw [inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero _)]

/-- Every source pattern and compatible physical labelling is retained.
The exterior condition is explicit; the zero-edge case is not erased. -/
theorem carrier_all_pattern_average (Y:CarrierImage B hc SP)
    (he:HasExterior (carrierDescriptor B hc l beta SP Y) (selectedRoot B hc l beta SP Y)) (v:ℝ) :
    ((Nat.factorial (carrierRootPiece B hc l beta SP Y).model.boundaries:ℝ)⁻¹)*
      (∑p:SlotPattern (carrierRootPiece B hc l beta SP Y).model.boundaries,
        ∑_lab:PatternFibre (carrierDescriptor B hc l beta SP Y) (selectedRoot B hc l beta SP Y) he p,v)=v :=
  normalized_sum_all_patterns _ _ he (carrierSlotLabelling B hc l beta SP Y) v

/-- Ordered actual EDGE labellings form their own m! torsor. They are not
the k physical boundary slots when loops are present. -/
theorem actual_edge_labellings_card (F:Finset B.curves.Primitive) :
    Fintype.card (Fin F.card≃F)=Nat.factorial F.card := by
  let e:(Fin F.card≃F)≃Equiv.Perm (Fin F.card):=
    Equiv.equivCongr (Equiv.refl _) F.equivFin
  rw [Fintype.card_congr e,Fintype.card_perm,Fintype.card_fin]

/-- Individual physical side fibres have exactly the true loop/external
multiplicity. No deduplicated edge is counted as one formal side by fiat. -/
theorem carrier_side_fibre_card (Y:CarrierImage B hc SP)
    (e:Fin (boundaryCatalogue B (normalizedPiece B hc l SP Y)).card) :
    (Finset.univ.filter (fun j:Fin (carrierRootPiece B hc l beta SP Y).model.boundaries=>
      (carrierRootPiece B hc l beta SP Y).primitiveProjection
        ((carrierRootPiece B hc l beta SP Y).boundary.curve j)=
      sourceCurve B hc l (nativeEdges B hc l (boundaryCatalogue B (normalizedPiece B hc l SP Y))) e)).card=
      if e∈selfEdges (carrierDescriptor B hc l beta SP Y) (selectedRoot B hc l beta SP Y) then 2 else 1 := by
  let Q:=normalizedPiece B hc l SP Y
  let QB:=normalizedBoundary B hc l SP Y
  let F:=boundaryCatalogue B Q
  let kappa:=nativeEdges B hc l F
  let hi:=nativeEdges_injective B hc l F
  let hs:=nativeEdges_simple B hc l F (boundaryCatalogue_simple B Q)
  let hd:=nativeEdges_disjoint B hc l F (fun a ha b hb hab=>boundaryCatalogue_disjoint B Q QB a b ha hb hab)
  let c:=selectedRoot B hc l beta SP Y
  let lab:=carrierSlotLabelling B hc l beta SP Y
  have hf:Finset.univ.filter (fun j:Fin (carrierRootPiece B hc l beta SP Y).model.boundaries=>
      (carrierRootPiece B hc l beta SP Y).primitiveProjection ((carrierRootPiece B hc l beta SP Y).boundary.curve j)=
      sourceCurve B hc l kappa e)=pairFiber (carrierDescriptor B hc l beta SP Y) c lab e := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_pairFiber,edgeOf]
    constructor
    · intro he
      apply nativeEdges_injective B hc l F
      apply (primitiveEquiv B.surface hc B.curves l).symm.injective
      exact (boundary_eq B hc l kappa hi hs hd beta c j).symm.trans he
    · intro he
      exact (boundary_eq B hc l kappa hi hs hd beta c j).trans
        (congrArg (sourceCurve B hc l kappa) he)
  rw [hf]
  exact WP.V5.Stage1.ActualRecording.edge_fiber_card _ _ lab (carrier_root_star B hc l beta SP Y) e
end WP.V5.CarrierRootedCut
