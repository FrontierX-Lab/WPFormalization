import Papers.WP.Proof.Local.DisjointCarriers.SewnMarkedBoundaryReadout
import Papers.WP.Proof.Local.DisjointCarriers.PlacedPrescribedBoundaryAxis
import Papers.WP.Proof.Local.DisjointCarriers.MarkedFactorySignedWall

/-! A single geometric flip uses the physical boundary's actual signed
lift to identify the prescribed marked cuff in the same cut stabilizer. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.GenuineChildCut WP.V5.Local.BasedCarrier
open WP.V5.CutComponentFamily
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.Spectral.ConjugateExponentProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial

universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hcA : CompleteAmbient A) {SB : SourceBundle A hcA}
  (W₀ : ClassicalWPSource SB)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

local instance boundaryReadoutDiscrete (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (chosenSourceLift (A.model g n X).surface).group :=
  source_lift_discrete (A.model g n X).surface _
local instance boundaryReadoutFree (X : G.Moduli g n (fun _ => 0)) :
    IsCancelSMul (chosenSourceLift (A.model g n X).surface).group ℍ :=
  source_lift_free (A.model g n X).surface _

variable (hg : Stable g n) (p : ActualPoint A hcA β D W)
  (a : MulticurveCutData.Isomorphism (actualDescriptor A hcA β D W p) D)
  (c : Fin (actualDescriptor A hcA β D W p).components)

local notation "B" => A.model g n p.1
local notation "hComplete" => hcA g n p.1
local notation "hReg" => SB.regularity g n hg p.1
local notation "l" => chosenSourceLift (A.model g n p.1).surface
local notation "κ" => nativeTuple B hComplete l p.2.val
local notation "hInjective" => nativeTuple_injective B hComplete l p.2.val
local notation "hSimple" => nativeTuple_simple B hComplete l p.2.val
local notation "hDisjoint" => nativeTuple_disjoint B hComplete l p.2.val
local notation "N" => actualPiece A hcA β D W p c
local notation "Γ" => componentGroup B hComplete hReg l κ hInjective hSimple hDisjoint (β p.1) c
local notation "x" => (actualLengths A hcA β D W p).val
local notation "v" => a.vertexEquiv c
local notation "K" => MarkedCut.orderedCut (l).group κ
local notation "z" => componentPoint B hComplete l κ hInjective hSimple hDisjoint (β p.1) c
local notation "componentIndex" => MarkedCut.componentEquiv (l).group κ hInjective hSimple hDisjoint
  (source_lift_finite_area (B).surface hComplete l) (β p.1)
local notation "sideIndex" => fun (k : Fin r × Fin 2) => if a.flip k.1 then k.2.rev else k.2

/-- The actual boundary index is the named prescribed cuff slot after
the cut isomorphism's single signed flip for that edge. -/
theorem targetBoundaryIndex_prescribedCuffSlot
    (k : {e : Fin r × Fin 2 // (actualDescriptor A hcA β D W p).edgeVertex e = c})
    (h : D.edgeVertex (k.val.1,(sideIndex) k.val) = v) :
    targetBoundaryIndex A hcA β D W p a c (Sum.inr k) =
      Fin.cast (congrArg D.boundaryCount h) (prescribedCuffSlot D k.val.1 ((sideIndex) k.val)) := by
  have hCast (e : Fin r) (j : Fin 2) (b : Fin D.components) (he : D.edgeVertex (e,j) = b) :
      Fin.cast (congrArg D.boundaryCount he) (prescribedCuffSlot D e j) =
        Fintype.equivFin (D.Boundary b) (Sum.inr ⟨(e,j),he⟩) := by
    subst b
    rfl
  exact (hCast k.val.1 ((sideIndex) k.val) v h).symm

/-- The `hBoundary` readout at the canonical factory basepoint. The
wall, its actual signed label, and the primitive generator use one
prescribed cuff and the same child placement. -/
theorem actual_reindexed_piece_boundary_of_signed_lift
    (ρ : ∀ i, PieceRepresentation W₀ D st x i)
    (Q : PSL2) (hQ : (Deck (BorderedWP.markedImage (ρ v))).map (MulAut.conj Q).toMonoidHom = Deck Γ)
    (j : Fin (N).model.boundaries) (d : (l).group) :
    let k := actualHalfSide A hcA β D W p c j
    let s := (sideIndex) k.val
    axisLift (l).group (κ k.val.1) d ⊆ frontier (pieceDomain (l).group K z) →
    k.val = (k.val.1,finTwoEquiv.symm (cutLiftSide (l).group z (κ k.val.1) d)) →
    axisLift (l).group (κ k.val.1) d = (Homeomorph.smul Q) '' axisSet (prescribedCuffDeck W₀ D st (actualLengths A hcA β D W p) ρ k.val.1 s) →
    let i := targetBoundaryIndex A hcA β D W p a c (Sum.inr k)
    let e : Deck (BorderedWP.markedImage (ρ v)) :=
      ⟨(ρ v).val.hom ((pieceReference W₀ D st v).generator i),⟨_,rfl⟩⟩
    pslConjugateOrInverse (conjugateDeckEquiv (BorderedWP.markedImage (ρ v)) Γ Q hQ e)
      ((componentBoundaries B hComplete hReg l κ hInjective hSimple hDisjoint (β p.1) c).axis j).deck := by
  intro k s hL hLabel hAxis i e
  let F := actual_prescribed_graph_frames W₀ D st (actualLengths A hcA β D W p) ρ (fun _ => 0)
  rw [F.axis_exact k.val.1 s] at hAxis
  have hVertex : D.edgeVertex (k.val.1,s) = v :=
    (a.edge_eq k.val.1 k.val.2).symm.trans (congrArg a.vertexEquiv k.property)
  have hSlot : i = Fin.cast (congrArg D.boundaryCount hVertex) (prescribedCuffSlot D k.val.1 s) :=
    targetBoundaryIndex_prescribedCuffSlot A hcA D W β p a c k hVertex
  have hAt (u : Fin D.components) (h : D.edgeVertex (k.val.1,s) = u)
      (hQ' : (Deck (BorderedWP.markedImage (ρ u))).map (MulAut.conj Q).toMonoidHom = Deck Γ) :
      let i' := Fin.cast (congrArg D.boundaryCount h) (prescribedCuffSlot D k.val.1 s)
      let e' : Deck (BorderedWP.markedImage (ρ u)) :=
        ⟨(ρ u).val.hom ((pieceReference W₀ D st u).generator i'),⟨_,rfl⟩⟩
      ∃ b : PSLAxis Γ, b.deck = conjugateDeckEquiv (BorderedWP.markedImage (ρ u)) Γ Q hQ' e' ∧
        range b.axis = (Homeomorph.smul Q) '' range (conjugateAxis (F.frame k.val.1 s)) := by
    subst u
    exact prescribed_cuff_primitive_axis_in_placed_group F k.val.1 s Γ Q hQ'
  obtain ⟨b,hDeck,hRange⟩ := hAt v hVertex hQ
  have hDeck' : b.deck = conjugateDeckEquiv (BorderedWP.markedImage (ρ v)) Γ Q hQ e := by
    rw [hDeck]
    congr 1
    apply Subtype.ext
    change (ρ v).val.hom ((pieceReference W₀ D st v).generator
      (Fin.cast (congrArg D.boundaryCount hVertex) (prescribedCuffSlot D k.val.1 s))) =
      (ρ v).val.hom ((pieceReference W₀ D st v).generator i)
    rw [hSlot]
  have hClass := original_component_boundary_deck_of_signed_lift B hComplete hReg l κ hInjective
    hSimple hDisjoint (β p.1) c j k.val.1 d hL hLabel b (hRange.trans hAxis.symm)
  rwa [hDeck'] at hClass

/-- The same readout from the actual wall at any point of the named
physical component, using the canonical factory deck motion. -/
theorem actual_reindexed_piece_boundary_of_transported_lift
    (ρ : ∀ i, PieceRepresentation W₀ D st x i)
    (Q : PSL2) (hQ : (Deck (BorderedWP.markedImage (ρ v))).map (MulAut.conj Q).toMonoidHom = Deck Γ)
    (w : ℍ) (hw : w ∈ FiniteCut.cutOpen (l).group K)
    (hV : MarkedCut.factoryVertex (l).group K w hw = (componentIndex).symm c)
    (j : Fin (N).model.boundaries) (d : (l).group) :
    let k := actualHalfSide A hcA β D W p c j
    let s := (sideIndex) k.val
    let t := MarkedCut.factoryTransporter (l).group K w hw
    axisLift (l).group (κ k.val.1) d ⊆ frontier (pieceDomain (l).group K w) →
    k.val = (k.val.1,finTwoEquiv.symm (cutLiftSide (l).group w (κ k.val.1) d)) →
    ((fun y : ℍ => t • y) '' axisLift (l).group (κ k.val.1) d) =
      (Homeomorph.smul Q) '' axisSet (prescribedCuffDeck W₀ D st (actualLengths A hcA β D W p) ρ k.val.1 s) →
    let i := targetBoundaryIndex A hcA β D W p a c (Sum.inr k)
    let e : Deck (BorderedWP.markedImage (ρ v)) :=
      ⟨(ρ v).val.hom ((pieceReference W₀ D st v).generator i),⟨_,rfl⟩⟩
    pslConjugateOrInverse (conjugateDeckEquiv (BorderedWP.markedImage (ρ v)) Γ Q hQ e)
      ((componentBoundaries B hComplete hReg l κ hInjective hSimple hDisjoint (β p.1) c).axis j).deck := by
  intro k s t hL hLabel hAxis i e
  obtain ⟨hImage,hFr,hSign⟩ := factory_signed_wall_transport (l).group K w hw
    (κ k.val.1) (MarkedCut.orderedCutEquiv (l).group κ hInjective k.val.1).property d hL
  have hZ : GlobalFactory.lift (l).group K (MarkedCut.factoryVertex (l).group K w hw) = z :=
    congrArg (GlobalFactory.lift (l).group K) hV
  rw [hZ] at hFr hSign
  have hLabel' : k.val = (k.val.1,finTwoEquiv.symm (cutLiftSide (l).group z (κ k.val.1) (t*d))) := by
    rw [hSign]
    exact hLabel
  exact actual_reindexed_piece_boundary_of_signed_lift A hcA W₀ D W β st hg p a c
    ρ Q hQ j (t*d) hFr hLabel' (hImage.trans hAxis)

end WP.V5.Stage1.DisjointCarriers
