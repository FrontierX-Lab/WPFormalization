import Papers.WP.Proof.Local.GenuineCutModuli.OriginalFixedWindowChamberPlacement
import Papers.WP.Proof.Local.GenuineCutModuli.ActualPlacedChildIdentification
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceChamberMarkedWords
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceMarkedChildReadoutReindex
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberJointRepresentationReadout
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedCutReadout
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientOrderedWindowAction
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalWindowWordLength
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientNativeDescriptor
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWindowChildSliceTransport
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWindowChildPlacementTransport

/-! The Borel marked restriction to all reference chambers represents the
original physical child moduli of the literal window on the same metric point. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking WP.V5.Local.CuspLabels
open WP.V5.Local.CutTree WP.V5.Local.CosetUnfolding WP.V5.Local.BasedCarrier WP.V5.Local.MarkedReference
open WP.V5.Local.WordMinimum WP.V5.ReindexedCut WP.V5.CutComponentFamily
open WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (hg : Stable g n)

local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P₀" => (S).referencePeripheral
local notation "L[" X "]" => chosenSourceLift (A.model g n X).surface
local instance markedWindowDiscrete (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (L[X]).group :=
  source_lift_discrete (A.model g n X).surface (L[X])
local instance markedWindowFree (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (L[X]).group ℍ :=
  source_lift_free (A.model g n X).surface (L[X])

variable (l : SL2Lift (Deck (W₀.typeData g n hg).reference.val))
  [referenceDiscrete : DiscreteTopology l.group] [referenceFree : IsCancelSMul l.group ℍ]
  (a : Fin r → PSLAxis (W₀.typeData g n hg).reference.val)
  (ha : IsSimpleCut (W₀.typeData g n hg).reference.val a)

local notation "κ₀" => prescribedNativeTuple R l a
local notation "hi₀" => (prescribedNativeTuple_simple_disjoint R l a ha).1
local notation "hs₀" => (prescribedNativeTuple_simple_disjoint R l a ha).2.1
local notation "hd₀" => (prescribedNativeTuple_simple_disjoint R l a ha).2.2
local notation "F₀" => orderedCut l.group (κ₀)
local notation "hf₀" => actual_reference_native_finite_area (S).reference l
local notation "β₀" => peripheralCuspClassEquiv R l P₀
local notation "D₀" => cutData l.group (κ₀) hi₀ hs₀ hd₀ hf₀ β₀
local notation "v₀[" c "]" => (componentEquiv l.group (κ₀) hi₀ hs₀ hd₀ hf₀ β₀).symm c
local notation "z₀[" c "]" => GlobalFactory.lift l.group (F₀) (v₀[c])
local notation "hZ₀[" c "]" => GlobalFactory.lift_mem l.group (F₀) (v₀[c])
local notation "C₀[" c "]" => cutSurface R l (F₀) (z₀[c])
local notation "ell₀[" c "]" => orderedNativeMixedLift (S).reference l (κ₀) hi₀ hs₀ hd₀ hf₀ β₀ c
local notation "sub₀[" c "]" => original_finite_cut_deck_inclusion (S).reference l (F₀) (z₀[c]) (C₀[c]) (ell₀[c]) rfl
local notation "e₀[" c "]" => originalPieceCuspWallOrder (D₀) c
local notation "j₀[" c "]" => (Fintype.equivFin {j : Fin n // (D₀).cuspVertex j = c}).symm
local notation "Q₀[" c "]" => orderedNativeMixedCusps (S).reference l (κ₀) hi₀ hs₀ hd₀ hf₀ β₀ c (j₀[c])
local notation "label[" c "]" => original_chamber_ambient_cusp_label (S).reference l (F₀) (z₀[c])
  (C₀[c]) (ell₀[c]) rfl (hZ₀[c]) P₀ (Q₀[c])

local notation "Actual[" D "," β "," W "]" => ActualPoint A hc β (D) W
local notation "Rpiece[" D "," st "," c "]" => (W₀.typeData ((D).genus c) ((D).boundaryCount c) (st c)).reference
local notation "Ppiece[" D "," st "," c "]" => pieceReference W₀ (D) st c
local notation "λ₀" => (Slices.typeSource g n hg).family.zero
local notation "Γ[" p "]" => SB.group g n hg p.1
local notation "B[" p "]" => A.model g n p.1
local notation "ν[" p "]" => nativeTuple (B[p]) (hc g n p.1) (L[p.1]) p.2.val
local notation "Lw[" D "," β "," W "," p "]" => actualLengths A hc β (D) W p
local notation "Dact[" D "," β "," W "," p "]" => actualDescriptor A hc β (D) W p

/-- The actual physical tuple is represented by the full output of a
single marked restriction, after transport of its physical lengths. -/
def ActualMarkedWindowPieceAgreement
    (β : ∀ X : G.Moduli g n (fun _ => (0 : ℝ)), Fin n ≃ ParabolicCuspClass
      (@SL2Lift.group (sourceDeck (A.model g n X).surface)
        (chosenSourceLift (A.model g n X).surface)))
    (D : MulticurveCutData n r)
    (st : ∀ c : Fin D.components, Stable (D.genus c) (D.boundaryCount c))
    (W : ℝ) (p : ActualPoint A hc β D W)
    (Y : CutModuli (W0 := W₀) (D := D) Slices st) : Prop :=
  let x : PositiveLengths r := actualLengths A hc β D W p
  ∃ hx : Y.1 = x, ∃ I : (actualDescriptor A hc β D W p).Isomorphism D,
    let pieces : PieceTuple (G := G) D x.val :=
      Eq.rec (motive := fun z _ => PieceTuple (G := G) D z.val) Y.2 hx
    ∀ c, ReindexedPieceIdentification A hc β D W W₀ Slices st p I c
      (pieces (I.vertexEquiv c))

/-- A marked transport of all original primitive axes to their literal
native copies in an actual ordered window. -/
structure OriginalMarkedWindowTransport
    (β : ∀ X : G.Moduli g n (fun _ => (0 : ℝ)), Fin n ≃ ParabolicCuspClass
      (@SL2Lift.group (sourceDeck (A.model g n X).surface)
        (chosenSourceLift (A.model g n X).surface)))
    (D : MulticurveCutData n r) (W : ℝ) (p : ActualPoint A hc β D W)
    (a : Fin r → PSLAxis R) where
  axes : Fin r → PSLAxis (Γ[p])
  simple : IsSimpleCut (Γ[p]) axes
  native : ν[p] = prescribedNativeTuple (Γ[p]) (L[p.1]) axes
  conjugator : PSL2
  deckEquiv : Deck R ≃* Deck (Γ[p])
  planeMap : ℍ ≃ₜ ℍ
  isotopic : IsotopicToIdentity planeMap
  equivariant : ∀ (d : Deck R) (z : ℍ), planeMap ((d : PSL2) • z) = (deckEquiv d : PSL2) • planeMap z
  word : ∀ i, (axes i).deck = deckEquiv (a i).deck
  peripheral : ∀ j, ∃ d : Deck (Γ[p]), deckEquiv ((P₀).generator j) =
    d * ((S).sourceCusps p.1).peripheral.generator j * d⁻¹
  marked : @FN.MarkedRepresentation (S).reference n (P₀)
  holonomy : ∀ d : Deck R, (deckEquiv d : PSL2) = conjugator * marked.val.hom d * conjugator⁻¹

/-- A prescribed marked map gives the original physical child moduli in
any actual window obtained from that reference marking. -/
def OriginalMarkedWindowChildMap
    (β : ∀ X : G.Moduli g n (fun _ => (0 : ℝ)), Fin n ≃ ParabolicCuspClass
      (@SL2Lift.group (sourceDeck (A.model g n X).surface)
        (chosenSourceLift (A.model g n X).surface)))
    (D : MulticurveCutData n r)
    (st : ∀ c : Fin D.components, Stable (D.genus c) (D.boundaryCount c))
    (referenceAxes : Fin r → PSLAxis R)
    (U : MarkedClass P₀ → MarkedParameters W₀ D st) : Prop :=
  ∀ (W : ℝ) (p : ActualPoint A hc β D W)
    (T : OriginalMarkedWindowTransport A hc W₀ hg β D W p referenceAxes),
    ActualMarkedWindowPieceAgreement A hc W₀ Slices β D st W p
      (markedParametersToCutModuli W₀ Slices D st (U (FN.toMarkedClass T.marked)))

/-- A single Borel marked child map describes every original window
formed by transporting this fixed reference tuple. -/
def OriginalMarkedWindowChildReadout
    (β : ∀ X : G.Moduli g n (fun _ => (0 : ℝ)), Fin n ≃ ParabolicCuspClass
      (@SL2Lift.group (sourceDeck (A.model g n X).surface)
        (chosenSourceLift (A.model g n X).surface)))
    (D : MulticurveCutData n r)
    (st : ∀ c : Fin D.components, Stable (D.genus c) (D.boundaryCount c))
    (referenceAxes : Fin r → PSLAxis R) : Prop :=
  ∃ U : MarkedClass P₀ → MarkedParameters W₀ D st, Measurable U ∧
    OriginalMarkedWindowChildMap A hc W₀ Slices hg β D st referenceAxes U

private theorem boundaryIndexEquiv_name {D E : MulticurveCutData n r}
    (I : D.Isomorphism E) (c : Fin D.components) (j : D.Boundary c) :
    I.boundaryIndexEquiv c ((Fintype.equivFin (D.Boundary c)) j) =
      (Fintype.equivFin (E.Boundary (I.vertexEquiv c))) (I.boundaryEquiv c j) :=
  congrArg (fun b => (Fintype.equivFin (E.Boundary (I.vertexEquiv c))) (I.boundaryEquiv c b))
    ((Fintype.equivFin (D.Boundary c)).symm_apply_apply j)

section MarkedReadoutProof

set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency true

private def originalMarkedReadoutReferenceDescriptor {i j : ℕ}
    (Q : CofiniteSurfaceGroup) (P : PeripheralSystem Q.val i)
    (ell : SL2Lift (Deck Q.val)) [DiscreteTopology ell.group] [IsCancelSMul ell.group ℍ]
    (axes : Fin j → PSLAxis Q.val) (hAxes : IsSimpleCut Q.val axes) : MulticurveCutData i j :=
  let h := prescribedNativeTuple_simple_disjoint Q.val ell axes hAxes
  FiniteCut.MarkedCut.cutData ell.group (prescribedNativeTuple Q.val ell axes)
    h.1 h.2.1 h.2.2 (actual_reference_native_finite_area Q ell)
    (peripheralCuspClassEquiv Q.val ell P)

variable (β : ∀ X : G.Moduli g n (fun _ => (0 : ℝ)), Fin n ≃ ParabolicCuspClass
      (@SL2Lift.group (sourceDeck (A.model g n X).surface)
        (chosenSourceLift (A.model g n X).surface)))
variable (D : MulticurveCutData n r)
variable (Iref : @MulticurveCutData.Isomorphism n r
  (@originalMarkedReadoutReferenceDescriptor n r
    (W₀.typeData g n hg).reference (W₀.typeData g n hg).referencePeripheral
    l referenceDiscrete referenceFree a ha)
  D)
variable (st : ∀ c : Fin D.components, Stable (D.genus c) (D.boundaryCount c))
variable (hLabels : SourceLabelsAgree A hc (g := g) (n := n) (fun X => β X) W₀ hg)

include l ha Iref in
/-- The pointed reference coordinates used to implement a given marked
map. The same chamber markings can be used to identify its FN measure. -/
def OriginalMarkedWindowReferenceCoordinates
    (U : MarkedClass P₀ → MarkedParameters W₀ D st) : Prop := by
  change (D₀).Isomorphism D at Iref
  let putZero := markedSlice P₀ (zeroFace n) ∘ λ₀.marked.symm
  let x := markedReferenceLengths λ₀ l (nativeReferencePSLAxis R l ∘ κ₀)
  let refVertex (c : Fin D.components) := Iref.symm.vertexEquiv c
  let refIndex (c : Fin D.components) := (Iref.symm.boundaryIndexEquiv c).symm
  let refOrder (c : Fin D.components) := (e₀[refVertex c]).trans (refIndex c)
  exact (∀ p, (U p).1 = x p) ∧ ∀ c : Fin D.components,
    ∃ (M : CoreMarking (Rpiece[D,st,c]) (C₀[refVertex c])
        (reindexPeripheral (Ppiece[D,st,c]) (refOrder c)) (Q₀[refVertex c])
        (orderedNativeMixedBoundary (S).reference l κ₀ hi₀ hs₀ hd₀ hf₀ β₀ (refVertex c)
          (Fintype.equivFin {j : Fin r × Fin 2 // (D₀).edgeVertex j = refVertex c}).symm))
      (hLabel : ∀ j, pslConjugateOrInverse ((P₀).generator ((label[refVertex c]) j))
        (markedChamberDeckEmbedding M (sub₀[refVertex c])
          ((reindexPeripheral (Ppiece[D,st,c]) (refOrder c)).generator (Fin.castAdd _ j))))
      (hN : (interior (CoreCover.coreDomain (Deck (C₀[refVertex c])))).Nonempty),
      ∀ p,
        let u := originalChamberJointCoordinates Slices (st c) (refOrder c) M (sub₀[refVertex c])
          hN (label[refVertex c]) hLabel (putZero p)
        u.1.val = D.boundaryLengths (x p).val c ∧
          ((Slices.typeSource _ _ (st c)).family.coordinates _
            (cutLengthFace D (U p).1 c).nonnegative).chart ((U p).2 c) = u.2

include l ha Iref hLabels in
/-- Any marked map obtained from these exact reference chamber
coordinates has the original pointwise physical window identification. -/
theorem original_marked_window_child_map_of_reference_coordinates
    (U : MarkedClass P₀ → MarkedParameters W₀ D st)
    (hReference : OriginalMarkedWindowReferenceCoordinates A hc W₀ Slices hg l a ha D Iref st U) :
    OriginalMarkedWindowChildMap A hc W₀ Slices hg β D st a U := by
  change (D₀).Isomorphism D at Iref
  let refVertex (c : Fin D.components) := Iref.symm.vertexEquiv c
  let refIndex (c : Fin D.components) := (Iref.symm.boundaryIndexEquiv c).symm
  let refOrder (c : Fin D.components) := (e₀[refVertex c]).trans (refIndex c)
  obtain ⟨hLength,hReadout⟩ := hReference
  choose M hLabel hNonempty hRead using hReadout
  intro W p transported
  obtain ⟨b,hb,hNative,T,f,F,hF,hAct,hWords,hPeripheral,ρ,hHol⟩ := transported
  let q := FN.toMarkedClass ρ
  let ρ₀ : BorderedWP.MarkedRepresentation P₀ (fun _ => 0) :=
    ⟨ρ.val,(λ₀.admissible_iff ρ.val).mpr ρ.property⟩
  have hZero : λ₀.marked (BorderedWP.toMarkedClass ρ₀) = q := λ₀.marked_rep ρ₀
  let x := Lw[D,β,W,p]
  let lp := L[p.1]
  let A₀ := B[p]
  let hComplete := hc g n p.1
  let hReg := SB.regularity g n hg p.1
  let κ := ν[p]
  let hi := nativeTuple_injective A₀ hComplete lp p.2.val
  let hs := nativeTuple_simple A₀ hComplete lp p.2.val
  let hd := nativeTuple_disjoint A₀ hComplete lp p.2.val
  let Γ₁ (c : Fin (Dact[D,β,W,p]).components) := componentGroup A₀ hComplete hReg lp κ hi hs hd (β p.1) c
  let sub₁ (c : Fin (Dact[D,β,W,p]).components) := subgroupPSL_le (Γ[p])
    (cutStabilizer (Γ[p]) lp (orderedCut lp.group κ) (componentPoint A₀ hComplete lp κ hi hs hd (β p.1) c))
  have hPhys (i : Fin r) : x.val i = physicalLength (ρ.val.hom (a i).deck) := by
    as_aux_lemma =>
      have hRead := original_ambient_window_reference_words_of_axes A hc W₀ hg p.1 f b p.2.val hNative
      have hLength := original_ambient_window_word_length A hc W₀ hg p.1 ρ f T hHol p.2.val i
      rw [hRead] at hLength
      change originalMarkedWordLength ρ (referenceWordClass (f.symm (b i).deck)) = _ at hLength
      rw [hWords i,f.symm_apply_apply] at hLength
      exact hLength.symm
  have hx : (U q).1 = x := by
    rw [hLength q]
    apply Subtype.ext
    funext i
    change markedReferencePhysicalLength λ₀ (nativeReferencePSLAxis R l ((κ₀) i)).deck q = x.val i
    rw [← hZero,markedReferencePhysicalLength_zero_rep, hPhys]
    exact congrArg (originalMarkedWordLength ρ)
      (original_referenceWordClass_native_axis R l (a i))
  let τ : TotalRepresentation P₀ univ := ⟨(zeroFace n,ρ₀.val),ρ₀.property⟩
  have hPut : markedSlice P₀ (zeroFace n) (λ₀.marked.symm q) = Quot.mk _ τ := by
    rw [← hZero,λ₀.marked.symm_apply_apply]
    rfl
  let Uc (c : Fin (D).components) := originalChamberJointCoordinates Slices (st c) (refOrder c)
    (M c) (sub₀[refVertex c]) (hNonempty c) (label[refVertex c]) (hLabel c) (Quot.mk _ τ)
  let σ₀ (c : Fin (D).components) := restrictMarkedHolonomy
    (markedChamberDeckEmbedding (M c) (sub₀[refVertex c])) ρ.val
  have hRep (c : Fin (D).components) :
      ∃ ρc : PieceRepresentation W₀ (D) st x.val c, ρc.val = σ₀ c ∧
        BorderedWP.toMarkedClass ρc = (hx ▸ (U q).2) c := by
    as_aux_lemma =>
      obtain ⟨hL,hChart⟩ := hRead c q
      have hPut' : ((markedSlice P₀ (zeroFace n)) ∘ (λ₀).marked.symm) q = Quot.mk _ τ := hPut
      rw [hPut'] at hL hChart
      have lEq : (Uc c).1.val = (D).boundaryLengths x.val c := (hL.trans
        (congrArg (fun s : PositiveLengths r => (D).boundaryLengths s.val c) ((hLength q).symm.trans hx)))
      have hActual : (Uc c).1.val ∘ (refOrder c) = actualMarkedChamberLengths (M c) (sub₀[refVertex c])
          (⟨τ.val.2,τ.property⟩ : BorderedWP.MarkedRepresentation P₀ τ.val.1.val) (label[refVertex c]) := by
        funext i
        have h := originalChamberJointCoordinates_lengths Slices (st c) (refOrder c)
          (M c) (sub₀[refVertex c]) (hNonempty c) (label[refVertex c]) (hLabel c) τ ((refOrder c) i)
        rwa [(refOrder c).symm_apply_apply] at h
      obtain ⟨ρc,hρc,hCC⟩ := original_chamber_joint_representation_readout Slices (st c) (refOrder c)
        (M c) (sub₀[refVertex c]) (hNonempty c) (label[refVertex c]) (hLabel c) τ (Uc c).1 hActual
      obtain ⟨φ,hφ,hRep⟩ :=
        original_marked_child_rep_of_slice_coordinate Slices D st (U q) x hx c (Uc c).1 lEq ρc
          (hCC.trans hChart.symm)
      exact ⟨φ,hφ.trans hρc,hRep⟩
  choose ρc hρc hMarked using hRep
  let Y := markedParametersToCutModuli W₀ Slices (D) st (U q)
  let Yx : PieceTuple (G := G) D x.val :=
    Eq.rec (motive := fun z _ => PieceTuple (G := G) D z.val) Y.2 hx
  have hY := original_unmarked_child_tuple_of_slice_coordinates Slices D st (U q) x hx ρc hMarked
  let κ₁ := prescribedNativeTuple (Γ[p]) lp b
  let hB := prescribedNativeTuple_simple_disjoint (Γ[p]) lp b hb
  let hf₁ := source_lift_finite_area A₀.surface hComplete lp
  let K := orderedCut lp.group κ₁
  let J₁ := componentEquiv lp.group κ₁ hB.1 hB.2.1 hB.2.2 hf₁ (β p.1)
  obtain ⟨liftMap,hLiftMap,Iraw,_,hMatch⟩ := exists_original_ambient_native_marking_comparison A hc W₀ hg p.1
    β hLabels l a ha b hb f hWords F hF hAct hPeripheral
  obtain ⟨hD,hLifts⟩ := original_window_native_chamber_lifts_of_tuple_eq A hc p.1
    (β p.1) p.2.val κ₁ hNative hB.1 hB.2.1 hB.2.2
  let Ibase : (D₀).Isomorphism (Dact[D,β,W,p]) :=
    Eq.rec (motive := fun C _ => (D₀).Isomorphism C) Iraw hD.symm
  let I : D.Isomorphism (Dact[D,β,W,p]) := Iref.symm.trans Ibase
  have hIndex (D₁ D₂ : MulticurveCutData n r) (h : D₁ = D₂)
      (J : (D₀).Isomorphism D₂) (c : Fin (D₀).components) :
      let J' : (D₀).Isomorphism D₁ := Eq.rec (motive := fun C _ => (D₀).Isomorphism C) J h.symm
      (finCongr (congrArg MulticurveCutData.components h)) (J'.vertexEquiv c) = J.vertexEquiv c := by
    subst D₂
    rfl
  have hHolBack (d : Deck R) : ρ.val.hom d = T⁻¹ * (f d : PSL2) * (T⁻¹)⁻¹ := by
    rw [hHol]
    group
  have hPlace (c : Fin (D).components) :
      let C := Γ₁ (I.vertexEquiv c)
      ∃ (q : PSL2) (d : Deck (Γ[p]))
        (hQ : (BorderedWP.markedImage (ρc c)).val.group.map (MulAut.conj q).toMonoidHom = Deck C),
        ∀ u, Subgroup.inclusion (sub₁ (I.vertexEquiv c)) (placedMarkedDeckEquiv (ρc c) C q hQ u) =
          d * f (markedChamberDeckEmbedding (M c) (sub₀[refVertex c]) u) * d⁻¹ := by
    as_aux_lemma =>
      let v := v₀[refVertex c]
      let w := originalTransportedNativeVertexEquiv R (Γ[p]) a b ha hb f liftMap hLiftMap l lp v
      have hMatch' : J₁.symm (Iraw.vertexEquiv (refVertex c)) = w := by
        have h := hMatch v
        change J₁.symm (Iraw.vertexEquiv ((componentEquiv l.group (κ₀) hi₀ hs₀ hd₀ hf₀ β₀) v)) = _ at h
        rw [(componentEquiv l.group (κ₀) hi₀ hs₀ hd₀ hf₀ β₀).apply_symm_apply (refVertex c)] at h
        exact h
      have hLift' := hLifts (I.vertexEquiv c)
      change componentPoint A₀ hComplete lp κ hi hs hd (β p.1) (I.vertexEquiv c) =
        GlobalFactory.lift lp.group K
          (J₁.symm (finCongr (congrArg MulticurveCutData.components hD) (I.vertexEquiv c))) at hLift'
      have hIdx :
          (finCongr (congrArg MulticurveCutData.components hD)) (I.vertexEquiv c) =
            Iraw.vertexEquiv (refVertex c) :=
        hIndex _ _ hD Iraw (refVertex c)
      rw [hIdx, hMatch'] at hLift'
      let C := Γ₁ (I.vertexEquiv c)
      let C' := cutSurface (Γ[p]) lp K (GlobalFactory.lift lp.group K w)
      have hGroup : C = C' := congrArg₂ (cutSurface (Γ[p]) lp)
        (congrArg (orderedCut lp.group) hNative) hLift'
      obtain ⟨q,J,d,hJ,hWords,hRange⟩ := exists_original_placed_chamber_holonomy_with_ambient_words (S).reference (Γ[p])
        a b ha hb f liftMap hLiftMap l lp F hAct v ρ.val T⁻¹ hHolBack (M c).equivalence
      refine ⟨q,d,?_⟩
      exact original_marked_child_placement_of_group_eq (ρc c) (σ₀ c) (hρc c) hGroup
        (sub₁ (I.vertexEquiv c)) q J
        (fun u => d * f (markedChamberDeckEmbedding (M c) (sub₀[refVertex c]) u) * d⁻¹)
        hRange hJ hWords
  choose Q d hQ hWord using hPlace
  have hfWord (c : Fin (D).components) {e : Deck R} {u : Deck (Rpiece[D,st,c]).val}
      (h : pslConjugateOrInverse e (markedChamberDeckEmbedding (M c) (sub₀[refVertex c]) u)) :
      pslConjugateOrInverse (f e) (Subgroup.inclusion (sub₁ (I.vertexEquiv c))
        (placedMarkedDeckEquiv (ρc c) (Γ₁ (I.vertexEquiv c)) (Q c) (hQ c) u)) := by
    rw [hWord c u]
    exact pslConjugate_trans (pslConjugateOrInverse_map f h) ⟨d c,Or.inl rfl⟩
  unfold ActualMarkedWindowPieceAgreement
  refine ⟨hx,?_⟩
  apply actual_child_identification_of_placed_marked_readout A hc W₀ Slices (D) W β st hg p I
    Yx ρc Q hQ hY
  · intro c s
    let t : {s : Fin r × Fin 2 // (D₀).edgeVertex s = refVertex c} :=
      ⟨(s.val.1,if Iref.symm.flip s.val.1 then s.val.2.rev else s.val.2),
        (Iref.symm.edge_eq s.val.1 s.val.2).symm.trans (congrArg Iref.symm.vertexEquiv s.property)⟩
    have ht : Iref.symm.boundaryIndexEquiv c ((Fintype.equivFin (D.Boundary c)) (Sum.inr s)) =
        (Fintype.equivFin ((D₀).Boundary (refVertex c))) (Sum.inr t) := by
      exact boundaryIndexEquiv_name Iref.symm c _
    have hIdx : refIndex c ((Fintype.equivFin ((D₀).Boundary (refVertex c))) (Sum.inr t)) =
        (Fintype.equivFin (D.Boundary c)) (Sum.inr s) :=
      (Iref.symm.boundaryIndexEquiv c).symm_apply_eq.mpr ht.symm
    have h₀ := original_reference_marked_chamber_boundary_word_reindex (S).reference l (κ₀) hi₀ hs₀ hd₀ hf₀
      P₀ (refVertex c) (refIndex c) (Ppiece[D,st,c]) (M c) t
    rw [hIdx] at h₀
    have h₁ := (referenceWordClass_eq_iff _ _).mp (original_referenceWordClass_native_axis R l (a s.val.1)).symm
    have hTarget : pslConjugateOrInverse
        (nativeReferencePSLAxis (Γ[p]) lp (κ s.val.1)).deck (f (a s.val.1).deck) := by
      have h := original_referenceWordClass_native_axis (Γ[p]) lp (b s.val.1)
      change referenceWordClass (nativeReferencePSLAxis (Γ[p]) lp (κ₁ s.val.1)).deck =
        referenceWordClass (b s.val.1).deck at h
      have hTuple : κ s.val.1 = κ₁ s.val.1 := congrFun hNative s.val.1
      exact (referenceWordClass_eq_iff _ _).mp
        ((congrArg (fun t => referenceWordClass (nativeReferencePSLAxis (Γ[p]) lp t).deck) hTuple).trans
          (h.trans (congrArg referenceWordClass (hWords s.val.1))))
    exact pslConjugate_trans hTarget (hfWord c (pslConjugate_trans h₁ h₀))
  · intro c s
    let t : {j : Fin n // (D₀).cuspVertex j = refVertex c} :=
      ⟨s.val,(Iref.symm.cusp_eq s.val).symm.trans (congrArg Iref.symm.vertexEquiv s.property)⟩
    have ht : Iref.symm.boundaryIndexEquiv c ((Fintype.equivFin (D.Boundary c)) (Sum.inl s)) =
        (Fintype.equivFin ((D₀).Boundary (refVertex c))) (Sum.inl t) := by
      exact boundaryIndexEquiv_name Iref.symm c _
    have hIdx : refIndex c ((Fintype.equivFin ((D₀).Boundary (refVertex c))) (Sum.inl t)) =
        (Fintype.equivFin (D.Boundary c)) (Sum.inl s) :=
      (Iref.symm.boundaryIndexEquiv c).symm_apply_eq.mpr ht.symm
    have h₀ := original_reference_marked_chamber_cusp_word_reindex (S).reference l (κ₀) hi₀ hs₀ hd₀ hf₀
      P₀ (refVertex c) (refIndex c) (Ppiece[D,st,c]) (M c) t
    rw [hIdx] at h₀
    obtain ⟨e,he⟩ := hPeripheral s.val
    have hQ₀ : pslConjugateOrInverse (((S).sourceCusps p.1).peripheral.generator s.val) (f ((P₀).generator s.val)) :=
      ⟨e,Or.inl he⟩
    have hCusp : pslConjugateOrInverse (((S).sourceCusps p.1).peripheral.generator s.val)
        (lp.equivalence (cuspClassPrimitive lp.group (β p.1 s.val)).val) := by
      obtain ⟨d,hCuspWord | hCuspWord⟩ := hLabels p.1 s.val
      · exact ⟨d,Or.inl (Subtype.ext hCuspWord)⟩
      · exact ⟨d,Or.inr (Subtype.ext hCuspWord)⟩
    exact pslConjugate_trans (pslConjugate_symm (hfWord c h₀))
      (pslConjugate_trans (pslConjugate_symm hQ₀) hCusp)

include l ha Iref hLabels in
/-- The original marked restrictions provide a simultaneous Borel readout
of every physical child in the specified original descriptor. -/
theorem exists_original_marked_window_child_readout :
    OriginalMarkedWindowChildReadout A hc W₀ Slices hg β D st a := by
  change (D₀).Isomorphism D at Iref
  obtain ⟨U,hU,hLength,hReadout⟩ := exists_original_reference_marked_child_readout_reindex
    Slices (S).reference l κ₀ hi₀ hs₀ hd₀ hf₀ P₀ D Iref st λ₀
  exact ⟨U,hU,original_marked_window_child_map_of_reference_coordinates A hc W₀ Slices hg l a ha β D Iref st
    hLabels U ⟨hLength,hReadout⟩⟩

#print axioms exists_original_marked_window_child_readout

end MarkedReadoutProof

end WP.V5.GenuineChildCut
