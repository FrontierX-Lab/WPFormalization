import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualChamberReadoutRelabelCovariance
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFourEndedPointTwistReadout
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalAmbientChangedCuffChart

/-! Assemble the actual global marked chart from the exact restricted
four-ended reads and the original commuting physical twists. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Local.Statements WP.V5.ReindexedCut WP.V5.Stage1.CoherentLift

private def scaleLocalWaistPhase (c : ℝ) (hc : c ≠ 0) :
    LocalWaistCoordinates ≃ᵐ LocalWaistCoordinates where
  toFun p := (p.1,c*p.2)
  invFun p := (p.1,p.2/c)
  left_inv p := Prod.ext rfl (mul_div_cancel_left₀ _ hc)
  right_inv p := by
    change (p.1,c*(p.2/c)) = p
    exact Prod.ext rfl (by rw [mul_comm,div_mul_cancel₀ _ hc])
  measurable_toFun := measurable_fst.prodMk (measurable_const.mul measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.div_const _)

private theorem signedLocalWaistSpeed (s : ℤ) (h : s = 1 ∨ s = -1) (b : Bool) :
    (if b then -(s : ℝ) else (s : ℝ)) = 1 ∨ (if b then -(s : ℝ) else (s : ℝ)) = -1 := by
  rcases h with rfl | rfl <;> cases b <;> norm_num

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}

variable (J : ClassicalBorderedSlices W) (hs : Stable 0 4)
  {R : CofiniteSurfaceGroup} {Γ : SurfaceGroup} {a k n g : ℕ}
  {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
  {P₀ : PeripheralSystem R.val n} {Z : Set (Fin n)}
  {D E : ReferencePants R P₀ g} (L : LengthFace n Z)

local notation "P" => (W.typeData 0 4 hs).referencePeripheral
local notation "R₁" => (W.typeData 0 4 hs).reference
local notation "D₁" => (W.typeData 0 4 hs).pants
local notation "X" => BorderedWP.MarkedClass P₀ L.val
local notation "cl" => BorderedWP.toMarkedClass

include J in
/-- The original ambient physical chart after a four-ended cuff change
comes from the two literal based markings of the same genuine chamber. -/
theorem original_ambient_physical_chart_of_four_ended_chamber
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : MeasurablePhysicalFNCoordinates D L.val) (i : Fin (pantsDimension g n))
    (hTrace : ∀ j : {j // j ≠ i}, curveTrace (D.axis j.val) = curveTrace (E.axis j.val))
    (e : Fin (a+k) ≃ Fin 4) (M : CoreMarking R₁ Γ (reindexPeripheral P e) Q B)
    (hSub : Deck Γ ≤ Deck R.val) (hNon : (interior (coreDomain (Deck Γ))).Nonempty)
    {σ : Equiv.Perm (Fin 4)} (r : PeripheralRelabelling P σ)
    (label : Fin a → Fin n) (cuff : Fin k → {j // j ≠ i})
    (hLabel : ∀ j, pslConjugateOrInverse (P₀.generator (label j))
      (markedChamberDeckEmbedding (R := R) M hSub ((reindexPeripheral P e).generator (Fin.castAdd k j))))
    (hCuff : ∀ j, pslConjugateOrInverse (D.axis (cuff j).val).deck (Subgroup.inclusion hSub (B.axis j).deck))
    (U : Set ℍ) (hU : IsPreconnected U) (hUNon : U.Nonempty)
    (hAway : ∀ j : {j // j ≠ i}, U ⊆ cutComplement (D.axis j.val))
    (hInv : ∀ d : Deck (R₁).val, ∀ z ∈ U, ((markedChamberDeckEmbedding M hSub d : Deck R.val) : PSL2) • z ∈ U)
    (j : Fin (pantsDimension 0 4))
    (s₀ s₁ : ℤ) (hs₀ : s₀ = 1 ∨ s₀ = -1) (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (b₀ b₁ : Bool)
    (hD₀ : markedChamberDeckEmbedding M hSub ((D₁).axis j).deck = (D.axis i).deck^s₀)
    (hLeft₀ : ∀ d ∈ FN.componentStabilizer ((D₁).axis j) ((D₁).sides j).left,
      markedChamberDeckEmbedding M hSub d ∈ FN.componentStabilizer (D.axis i)
        (if b₀ then (D.sides i).right else (D.sides i).left))
    (hRight₀ : ∀ d ∈ FN.componentStabilizer ((D₁).axis j) ((D₁).sides j).right,
      markedChamberDeckEmbedding M hSub d ∈ FN.componentStabilizer (D.axis i)
        (if b₀ then (D.sides i).left else (D.sides i).right))
    (hD₁ : markedChamberDeckEmbedding (original_chamber_marking_precompose_cuff_relabel e M r) hSub
       ((D₁).axis j).deck = (E.axis i).deck^s₁)
    (hLeft₁ : ∀ d ∈ FN.componentStabilizer ((D₁).axis j) ((D₁).sides j).left,
      markedChamberDeckEmbedding (original_chamber_marking_precompose_cuff_relabel e M r) hSub d ∈
        FN.componentStabilizer (E.axis i) (if b₁ then (E.sides i).right else (E.sides i).left))
    (hRight₁ : ∀ d ∈ FN.componentStabilizer ((D₁).axis j) ((D₁).sides j).right,
      markedChamberDeckEmbedding (original_chamber_marking_precompose_cuff_relabel e M r) hSub d ∈
        FN.componentStabilizer (E.axis i) (if b₁ then (E.sides i).left else (E.sides i).right))
    (f : Fin (pantsDimension g n) → X → ℝ → X)
    (hExist : ∀ (rho : BorderedWP.MarkedRepresentation P₀ L.val) j t,
      ∃ tau : BorderedWP.MarkedRepresentation P₀ L.val, BorderedWP.PhysicalTwistRelation E j rho tau t)
    (hRead : ∀ (rho tau : BorderedWP.MarkedRepresentation P₀ L.val) j t,
      BorderedWP.PhysicalTwistRelation E j rho tau t → f j (cl rho) t = cl tau)
    (hAction : Measurable fun x : X × ℝ => f i x.1 x.2)
    (hZero : ∀ x, f i x 0 = x) (hAdd : ∀ x s t, f i (f i x s) t = f i x (s+t))
    (hComm : ∀ (j : {j // j ≠ i}) x t u, f i (f j.val x t) u = f j.val (f i x u) t) :
    Nonempty (MeasurablePhysicalFNCoordinates E L.val) := by
  classical
  let e' := e.trans σ.symm
  let M' := original_chamber_marking_precompose_cuff_relabel e M r
  let hLabel' (j : Fin a) := pslConjugate_trans (hLabel j)
    (original_chamber_precomposed_peripheral_words e M hSub r (Fin.castAdd k j))
  let q := actualFourEndedChamberPointRead J hs e M hSub hNon label hLabel L
  let q' := actualFourEndedChamberPointRead J hs e' M' hSub hNon label hLabel' L
  let C := C₀.chart.trans (relativePositiveFNCoordinates i)
  let outer := original_chamber_outer_lengths_from_spectators i L label cuff e
  let ε₀ : ℝ := if b₀ then -(s₀ : ℝ) else (s₀ : ℝ)
  let ε₁ : ℝ := if b₁ then -(s₁ : ℝ) else (s₁ : ℝ)
  have hε₀ : ε₀ ≠ 0 := by rcases signedLocalWaistSpeed s₀ hs₀ b₀ with h | h <;> change ε₀ = _ at h <;> rw [h] <;> norm_num
  have hε₁ : ε₁ ≠ 0 := by rcases signedLocalWaistSpeed s₁ hs₁ b₁ with h | h <;> change ε₁ = _ at h <;> rw [h] <;> norm_num
  have hε₁Sq : ε₁*ε₁ = 1 := by rcases signedLocalWaistSpeed s₁ hs₁ b₁ with h | h <;> change ε₁ = _ at h <;> rw [h] <;> norm_num
  let S := scaleLocalWaistPhase ε₁ hε₁
  let F := originalFourEndedRelativeJointChart J hs (Z := e.symm ⁻¹' chamberLengthFaceZeros (k := k) Z label) r
  let changeWaist := F.trans ((MeasurableEquiv.refl _).prodCongr S)
  let oldRead : X → LocalWaistCoordinates := fun x => (q x).2
  have hOldMeas : Measurable oldRead :=
    (measurable_actualFourEndedChamberPointRead J hs e M hSub hNon label hLabel L).snd
  have hBase (rho : BorderedWP.MarkedRepresentation P₀ L.val) :
      (outer (C (cl rho)).1.1.1).val = actualMarkedChamberLengths M hSub rho label ∘ e.symm :=
    original_chamber_outer_lengths_read_marked_restriction i L label cuff e M hSub D rho _
      (fun j => C₀.actualLength rho j.val) hCuff
  let localRep (rho : BorderedWP.MarkedRepresentation P₀ L.val) :=
    actualFourEndedChamberRepresentative hs e M hSub (hNonempty := hNon) label (hLabel := hLabel) L
      rho (outer (C (cl rho)).1.1.1) (hBase rho)
  have hExact (rho : BorderedWP.MarkedRepresentation P₀ L.val) :
      q (cl rho) = (outer (C (cl rho)).1.1.1,
        fourEndedWaistCoordinates (((J.typeSource 0 4 hs).family.coordinates _ _).chart
          (BorderedWP.toMarkedClass (localRep rho)))) :=
    actualFourEndedChamberPointRead_exact_marked_holonomy J hs e M hSub hNon label hLabel L
      rho _ (hBase rho) (localRep rho) rfl
  have hExact' (rho : BorderedWP.MarkedRepresentation P₀ L.val) :
      (q' (cl rho)).2 = (F (q (cl rho))).2 :=
    congrArg Prod.snd (actualFourEndedChamberPointRead_precompose_local_marking J hs e M hSub hNon r
      label hLabel L rho _ (hBase rho) (localRep rho) rfl)
  have hBase' (rho : BorderedWP.MarkedRepresentation P₀ L.val) :
      (relabelLengthFace σ (outer (C (cl rho)).1.1.1)).val =
        actualMarkedChamberLengths M' hSub rho label ∘ e'.symm := by
    change (outer (C (cl rho)).1.1.1).val ∘ σ = _
    rw [hBase,original_chamber_precomposed_outer_lengths e M hSub r rho label]
    rfl
  let localRep' (rho : BorderedWP.MarkedRepresentation P₀ L.val) :=
    actualFourEndedChamberRepresentative hs e' M' hSub (hNonempty := hNon) label (hLabel := hLabel') L
      rho (relabelLengthFace σ (outer (C (cl rho)).1.1.1)) (hBase' rho)
  have hEval (p : PositiveFNDomain 0 4) : (fourEndedWaistCoordinates p).1.val = p.val.1 j := by
    exact congrArg (fun q : PositiveFNDomain 0 4 => q.val.1 j) (fourEndedWaistCoordinates.symm_apply_apply p)
  have hReadLength (rho : BorderedWP.MarkedRepresentation P₀ L.val) :
      (oldRead (cl rho)).1.val = physicalLength (rho.val.hom (D.axis i).deck) := by
    change (q (cl rho)).2.1.val = _
    rw [hExact]
    rw [hEval,BorderedWP.ClassicalFNCoordinates.actualLength]
    change physicalLength (rho.val.hom (markedChamberDeckEmbedding M hSub ((D₁).axis j).deck)) = _
    rw [hD₀]
    rcases hs₀ with h | h
    · rw [h,zpow_one]
    · rw [h,zpow_neg_one,map_inv,physicalLength_inv]
  have hReadLength' (rho : BorderedWP.MarkedRepresentation P₀ L.val) :
      (q' (cl rho)).2.1.val = physicalLength (rho.val.hom (E.axis i).deck) := by
    have h := actualFourEndedChamberPointRead_exact_marked_holonomy J hs e' M' hSub hNon label hLabel' L
      rho _ (hBase' rho) (localRep' rho) rfl
    change q' (cl rho) = _ at h
    rw [h,hEval,BorderedWP.ClassicalFNCoordinates.actualLength]
    change physicalLength (rho.val.hom (markedChamberDeckEmbedding M' hSub ((D₁).axis j).deck)) = _
    rw [hD₁]
    rcases hs₁ with h | h
    · rw [h,zpow_one]
    · rw [h,zpow_neg_one,map_inv,physicalLength_inv]
  have hInvariantOld (rho tau : BorderedWP.MarkedRepresentation P₀ L.val) (k₀ : Fin (pantsDimension g n)) (t : ℝ)
      (hTw : BorderedWP.PhysicalTwistRelation D k₀ rho tau t) :
      (C (cl tau)).1.1.1 = (C (cl rho)).1.1.1 := by
    change (relativePositiveFNCoordinates i (C₀.chart (cl tau))).1.1.1 = _
    rw [C₀.actualTwist rho tau k₀ t hTw]
    rfl
  have hInvariantNew (rho tau : BorderedWP.MarkedRepresentation P₀ L.val) (t : ℝ)
      (hTw : BorderedWP.PhysicalTwistRelation E i rho tau t) :
      (C (cl tau)).1.1.1 = (C (cl rho)).1.1.1 := by
    apply Subtype.ext
    funext j₀
    change (C₀.chart (cl tau)).val.1 j₀.val = (C₀.chart (cl rho)).val.1 j₀.val
    rw [(original_same_trace_measurable_chart_reads_physical_cuff l C₀ j₀.val j₀.val (hTrace j₀)).1,
      (original_same_trace_measurable_chart_reads_physical_cuff l C₀ j₀.val j₀.val (hTrace j₀)).1]
    exact original_physical_twist_preserves_reference_cuff_length E i j₀.val rho tau t hTw
  have hNewRead (x : X) :
      (changeWaist (outer (C x).1.1.1,oldRead x)).2 = S (q' x).2 := by
    obtain ⟨rho,hRho⟩ := Quot.exists_rep x
    change cl rho = x at hRho
    subst x
    change S (F (outer (C (cl rho)).1.1.1,(q (cl rho)).2)).2 = _
    have h : (q (cl rho)).1 = outer (C (cl rho)).1.1.1 := congrArg Prod.fst (hExact rho)
    rw [←h,Prod.mk.eta,←hExact' rho]
  refine original_ambient_changed_cuff_chart_of_local_readout i l C₀ hTrace outer
    (measurable_original_chamber_outer_lengths_from_spectators i L label cuff e)
    changeWaist (originalFourEndedRelativeJointChart_preserves_base J hs r)
    oldRead hOldMeas ε₀ hε₀ f hExist hRead hAction hZero hAdd hComm ?_ ?_ ?_ ?_ ?_
  · intro x
    obtain ⟨rho,hRho⟩ := Quot.exists_rep x
    change cl rho = x at hRho
    subst x
    apply Subtype.ext
    change (oldRead (cl rho)).1.val = (C (cl rho)).1.1.2.val
    rw [hReadLength]
    exact (C₀.actualLength rho i).symm
  · intro base len phase common t
    obtain ⟨rho,hR⟩ := Quot.exists_rep (C.symm (((base,len),phase),common))
    change cl rho = _ at hR
    obtain ⟨tau,hTau⟩ := C₀.physicalTwists rho i t
    have hTw : C (cl tau) = (((base,len),phase+t),common) := by
      change relativePositiveFNCoordinates i (C₀.chart (cl tau)) = _
      rw [C₀.actualTwist rho tau i t hTau,relativePositiveFNCoordinates_twist]
      change (((C (cl rho)).1.1,(C (cl rho)).1.2+t),(C (cl rho)).2) = _
      rw [hR,C.apply_symm_apply]
    have hBaseTau := hBase tau
    rw [hInvariantOld rho tau i t hTau] at hBaseTau
    have h := actualFourEndedChamberPointRead_active_waist J hs e M hSub hNon label hLabel L
      D i j s₀ hs₀ b₀ hD₀ hLeft₀ hRight₀ rho tau t hTau _ (hBase rho) hBaseTau
    have hv := congrArg (fun p => p.2.2) h
    change (oldRead (cl tau)).2 = (oldRead (cl rho)).2 + _ at hv
    have hTau' : cl tau = C.symm (((base,len),phase+t),common) := by
      rw [←hTw,C.symm_apply_apply]
    rw [hTau',hR] at hv
    simpa only [ε₀,apply_ite (fun x : ℝ => x*t),neg_mul] using hv
  · intro base len phase common j₀ d
    obtain ⟨rho,hR⟩ := Quot.exists_rep (C.symm (((base,len),phase),common))
    change cl rho = _ at hR
    let t := d-common j₀
    obtain ⟨tau,hTau⟩ := C₀.physicalTwists rho j₀.val t
    have hTw : C (cl tau) = (((base,len),phase),Function.update common j₀ d) := by
      change relativePositiveFNCoordinates i (C₀.chart (cl tau)) = _
      rw [C₀.actualTwist rho tau j₀.val t hTau,relativePositiveFNCoordinates_spectator]
      change ((C (cl rho)).1,Function.update (C (cl rho)).2 j₀ ((C (cl rho)).2 j₀+t)) = _
      rw [hR,C.apply_symm_apply]
      congr 2
      dsimp [t]
      ring
    have hBaseTau := hBase tau
    rw [hInvariantOld rho tau j₀.val t hTau] at hBaseTau
    have h := actualFourEndedChamberPointRead_spectator J hs e M hSub hNon label hLabel L
      D j₀.val U hU hUNon (hAway j₀) hInv rho tau t hTau _ (hBase rho) hBaseTau
    have hv := congrArg (fun p => p.2.2) h
    change (oldRead (cl tau)).2 = (oldRead (cl rho)).2 at hv
    have hTau' : cl tau = C.symm (((base,len),phase),Function.update common j₀ d) := by
      rw [←hTw,C.symm_apply_apply]
    rwa [hTau',hR] at hv
  · intro rho
    change (changeWaist (outer (C (cl rho)).1.1.1,oldRead (cl rho))).2.1.val = _
    rw [hNewRead]
    exact hReadLength' rho
  · intro x t
    obtain ⟨rho,hRho⟩ := Quot.exists_rep x
    change cl rho = x at hRho
    subst x
    obtain ⟨tau,hTau⟩ := hExist rho i t
    let newRead (x : X) := (changeWaist (outer (C x).1.1.1,oldRead x)).2
    change newRead (f i (cl rho) t) = ((newRead (cl rho)).1,(newRead (cl rho)).2+t)
    rw [hRead rho tau i t hTau]
    unfold newRead
    rw [hNewRead,hNewRead]
    have hBaseTau := hBase' tau
    rw [hInvariantNew rho tau t hTau] at hBaseTau
    have h := actualFourEndedChamberPointRead_active_waist J hs e' M' hSub hNon label hLabel' L
      E i j s₁ hs₁ b₁ hD₁ hLeft₁ hRight₁ rho tau t hTau _ (hBase' rho) hBaseTau
    change q' (cl tau) = _ at h
    rw [h]
    change ((q' (cl rho)).2.1,ε₁*((q' (cl rho)).2.2 +
      (if b₁ then -((s₁ : ℝ)*t) else (s₁ : ℝ)*t))) =
        ((q' (cl rho)).2.1,ε₁*(q' (cl rho)).2.2+t)
    refine Prod.ext rfl ?_
    have he : (if b₁ then -((s₁ : ℝ)*t) else (s₁ : ℝ)*t) = ε₁*t := by cases b₁ <;> simp [ε₁]
    rw [he,mul_add,←mul_assoc,hε₁Sq,one_mul]

#print axioms original_ambient_physical_chart_of_four_ended_chamber

end WP.V5.BoundaryRelabelProposal
