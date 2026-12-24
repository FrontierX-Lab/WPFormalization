import Papers.WP.Proof.Local.GenuineCutModuli.ActualPlacedChildBoundaryLabels
import Papers.WP.Proof.Local.GenuineCutModuli.ActualPhysicalBoundaryWord
import Papers.WP.Proof.Local.DisjointCarriers.SewnPieceCuspReadout

/-! A common original marked chamber readout identifies all actual
intrinsic pieces and their individual physical and parabolic labels. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2750000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking
open WP.V5.Local.CutTree WP.V5.Local.CosetUnfolding WP.V5.Local.CoreSL
open WP.V5.CutComponentFamily WP.V5.CutCoreDictionary WP.V5.ReindexedCut WP.V5.ActualCutFibre
open WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc}
  (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

local instance placedChildDiscrete (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (chosenSourceLift (A.model g n X).surface).group :=
  source_lift_discrete (A.model g n X).surface _
local instance placedChildFree (X : G.Moduli g n (fun _ => 0)) :
    IsCancelSMul (chosenSourceLift (A.model g n X).surface).group ℍ :=
  source_lift_free (A.model g n X).surface _

variable (hg : Stable g n) (p : ActualPoint A hc β D W)
local notation "B" => A.model g n p.1
local notation "hComp" => hc g n p.1
local notation "hReg" => SB.regularity g n hg p.1
local notation "l" => chosenSourceLift (A.model g n p.1).surface
local notation "κ" => nativeTuple (B) hComp l p.2.val
local notation "hi" => nativeTuple_injective (B) hComp l p.2.val
local notation "hs" => nativeTuple_simple (B) hComp l p.2.val
local notation "hd" => nativeTuple_disjoint (B) hComp l p.2.val
local notation "E" => actualDescriptor A hc β D W p
local notation "N[" c "]" => actualPiece A hc β D W p c
local notation "Γ[" c "]" => componentGroup (B) hComp hReg l κ hi hs hd (β p.1) c
local notation "legs[" c "]" => componentBoundaries (B) hComp hReg l κ hi hs hd (β p.1) c
local notation "side[" c "]" => WP.V5.Stage1.OriginalMarkedCut.halfSideEquiv (B) hComp l κ hi hs hd (β p.1) c
local notation "R" => sourceGroup (B).surface hReg
local notation "F" => orderedCut (l).group κ
local notation "hf" => source_lift_finite_area (B).surface hComp l
local notation "hS" => orderedCut_simple (l).group κ hs
local notation "hD" => orderedCut_disjoint (l).group κ hd
local notation "z[" c "]" => componentPoint (B) hComp l κ hi hs hd (β p.1) c
local notation "hz[" c "]" => GlobalFactory.lift_mem (l).group F ((componentEquiv (l).group κ hi hs hd hf (β p.1)).symm c)
local notation "hSub[" c "]" => subgroupPSL_le R (cutStabilizer R l F (z[c]))
local notation "x" => actualLengths A hc β D W p
local notation "word" i => (nativeReferencePSLAxis R l (κ i)).deck
local notation "cuspWord" i => (l).equivalence (cuspClassPrimitive (l).group (β p.1 i)).val

/-- The original actual tuple is identified as a single physically labelled
family once each marked child is placed in its actual chamber. The source
word labels allow both occurrences of a nonseparating seam to be read. -/
theorem actual_child_identification_of_placed_marked_readout
    (I : D.Isomorphism (E)) (Y : PieceTuple (G := G) D (x).val)
    (ρ : ∀ c : Fin D.components, PieceRepresentation W₀ D st (x).val c)
    (q : Fin D.components → PSL2)
    (hQ : ∀ c, (BorderedWP.markedImage (ρ c)).val.group.map (MulAut.conj (q c)).toMonoidHom =
      (Γ[I.vertexEquiv c]).val.group)
    (hY : ∀ c, (Slices.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative
      (BorderedWP.toModuli (ρ c)) = Y c)
    (hNamedBoundary : ∀ c (s : {s : Fin r × Fin 2 // D.edgeVertex s = c}),
      pslConjugateOrInverse (word s.val.1)
        (Subgroup.inclusion (hSub[I.vertexEquiv c])
          (placedMarkedDeckEquiv (ρ c) (Γ[I.vertexEquiv c]) (q c) (hQ c)
            ((pieceReference W₀ D st c).generator ((Fintype.equivFin (D.Boundary c)) (Sum.inr s))))))
    (hNamedCusp : ∀ c (j : {j : Fin n // D.cuspVertex j = c}),
      pslConjugateOrInverse
        (Subgroup.inclusion (hSub[I.vertexEquiv c])
          (placedMarkedDeckEquiv (ρ c) (Γ[I.vertexEquiv c]) (q c) (hQ c)
            ((pieceReference W₀ D st c).generator ((Fintype.equivFin (D.Boundary c)) (Sum.inl j)))))
        (cuspWord j.val)) :
    ∃ a : (E).Isomorphism D, ∀ c,
      ReindexedPieceIdentification A hc β D W W₀ Slices st p a c (Y (a.vertexEquiv c)) := by
  classical
  let m (c : Fin (E).components) := componentLift B hReg l F (z[c])
  let (c : Fin (E).components) : DiscreteTopology (m c).group :=
    inferInstanceAs (DiscreteTopology (pieceGroup (l).group F (z[c])))
  let (c : Fin (E).components) : IsCancelSMul (m c).group ℍ :=
    inferInstanceAs (IsCancelSMul (pieceGroup (l).group F (z[c])) ℍ)
  have hGeo (c : Fin (E).components) : ConvexDomain.LocallyGeodesicBoundary (CoreCover.coreDomain (Deck (Γ[c]))) := by
    have hCore : pieceDomain (l).group F (z[c]) = CoreCover.coreDomain (Deck (Γ[c])) :=
      native_core_eq (B) hComp hReg l F hS hD (z[c]) (hz[c])
    exact hCore ▸ pieceDomain_locallyGeodesicBoundary (l).group F hS hD (z[c]) (hz[c])
  have hDistinct : Injective (fun i : Fin r => referenceWordClass (word i)) := by
    intro i j e
    apply hi
    have hE := (referenceWordClass_eq_iff _ _).mp e
    let M := (deckEquiv (l).group).symm.trans (l).equivalence
    let ai := Classes.representative (l).group (κ i)
    let aj := Classes.representative (l).group (κ j)
    have hWordI : M ai.deck = word i := rfl
    have hWordJ : M aj.deck = word j := rfl
    have hClass : Classes.classOf (l).group ai = Classes.classOf (l).group aj := by
      apply (Classes.class_eq_iff (l).group _ _).mpr
      obtain ⟨u,hu | hu⟩ := hE
      · refine ⟨M.symm u,Or.inl ?_⟩
        apply M.injective
        rwa [map_mul,map_mul,map_inv,M.apply_symm_apply,hWordI,hWordJ]
      · refine ⟨M.symm u,Or.inr ?_⟩
        apply M.injective
        rwa [map_mul,map_mul,map_inv,map_inv,M.apply_symm_apply,hWordI,hWordJ]
    simpa only [ai,aj,Classes.class_representative] using hClass
  have hTarget c j := actual_component_boundary_ambient_word (B) hComp hReg l κ hi hs hd (β p.1) c j
  obtain ⟨I',hI',hRead⟩ := exists_actual_placed_child_boundary_readout W₀ D (E) I st (x)
    R (fun c => Γ[c]) (fun c => (N[c]).model.boundaries) (fun c => legs[c]) m hGeo q
    (fun c => hSub[c]) (fun c => side[c]) ρ hQ (fun i => word i) hDistinct hNamedBoundary hTarget
  let a := I'.symm
  have hTo (c : Fin (E).components) : I.vertexEquiv (a.vertexEquiv c) = c := by
    rw [← hI']
    exact I'.vertexEquiv.apply_symm_apply c
  have hAssignedBoundary (v : Fin D.components)
      (s : {e : Fin r × Fin 2 // D.edgeVertex e = v})
      (c : Fin (E).components) (hc : I.vertexEquiv v = c)
      (j : Fin (N[c]).model.boundaries)
      (hLabel : (side[c] j).val = I'.halfEdgeEquiv s.val) :
      let hQC := (hQ v).trans (congrArg (fun c₀ => (Γ[c₀]).val.group) hc)
      pslConjugateOrInverse (placedMarkedDeckEquiv (ρ v) (Γ[c]) (q v) hQC
        ((pieceReference W₀ D st v).generator ((Fintype.equivFin (D.Boundary v)) (Sum.inr s))))
          ((legs[c]).axis j).deck := by
    subst c
    obtain ⟨j₀,hj₀,hDeck⟩ := hRead v s
    have hj : j₀ = j := (side[I.vertexEquiv v]).injective (Subtype.ext (hj₀.trans hLabel.symm))
    exact hj ▸ hDeck
  have hAssignedCusp (v : Fin D.components)
      (i : {i : Fin n // D.cuspVertex i = v})
      (c : Fin (E).components) (hc : I.vertexEquiv v = c) :
      let hQC := (hQ v).trans (congrArg (fun c₀ => (Γ[c₀]).val.group) hc)
      pslConjugateOrInverse
        (Subgroup.inclusion (hSub[c])
          (placedMarkedDeckEquiv (ρ v) (Γ[c]) (q v) hQC
            ((pieceReference W₀ D st v).generator ((Fintype.equivFin (D.Boundary v)) (Sum.inl i)))))
        (cuspWord i.val) := by
    subst c
    exact hNamedCusp v i
  refine ⟨a,fun c => ?_⟩
  let v := a.vertexEquiv c
  let hQC := (hQ v).trans (congrArg (fun c₀ => (Γ[c₀]).val.group) (hTo c))
  let Z := BorderedWP.markedImage (ρ v)
  let m₀ := WP.V5.Stage1.CoherentLift.surfaceLift Z
  apply actual_reindexed_piece_identification_of_placed_holonomy A hc W₀ Slices D W β st hg p a c
    (Y v) (ρ v) m₀ (q v) hQC (hY v)
  · intro j
    let e := actualHalfSide A hc β D W p c j
    let s : {s : Fin r × Fin 2 // D.edgeVertex s = v} :=
      ⟨a.halfEdgeEquiv e.val,(a.halfEdgeEquiv_incidence e.val).trans (congrArg a.vertexEquiv e.property)⟩
    have hLabel : (side[c] j).val = I'.halfEdgeEquiv s.val :=
      (I'.halfEdgeEquiv.apply_symm_apply e.val).symm
    exact hAssignedBoundary v s c (hTo c) j hLabel
  · intro j
    apply actual_reindexed_piece_cusp_of_transported_labels A hc W₀ D W β st hg p a c (ρ v) (q v) hQC j
    let e := cuspEquiv (B) hComp l κ hi hs hd (β p.1) c j
    let i : {i : Fin n // D.cuspVertex i = v} :=
      ⟨e.val,(a.cusp_eq e.val).symm.trans (congrArg a.vertexEquiv e.property)⟩
    exact hAssignedCusp v i c (hTo c)

end WP.V5.GenuineChildCut
