import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeGeometricFourEndedSwap
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RebasedNativeCuffReference
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeStockChamberLabels
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeMeasuredElementaryCuffChange
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeSharedChangedCuffMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MeasuredPhysicalCuffRebasing
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowReferenceWords

/-! The original geometric four-ended swap preserves the full actual
marked WP measure at every supported labelled boundary length. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3500000

open Set Function _root_.Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.MarkedReference WP.V5.Local.CoreMarking
open WP.V5.Local.CuspLabels WP.V5.Local.BasedCarrier WP.V5.Local.CoreSL WP.V5.ActualCutFibre
open WP.V5.ReindexedCut WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

private theorem original_isSimpleCut_snoc_of_actual_region
    (Γ : SurfaceGroup) {k : ℕ} (K : Fin k → PSLAxis Γ)
    (v : CutTree.Vertex Γ K) (hK : CutTree.IsSimpleCut Γ K) (p : PSLAxis Γ)
    (hp : InjOn (projection Γ ∘ p.axis) (Ico 0 p.period))
    (hInside : range p.axis ⊆ CutTree.componentRegion Γ K v) :
    CutTree.IsSimpleCut Γ (Fin.snoc K p) := by
  have hApart (i : Fin k) : Disjoint (pslAxisTrace Γ p) (pslAxisTrace Γ (K i)) := by
    apply disjoint_left.mpr
    rintro q ⟨z,hz,rfl⟩ hq
    exact (hInside hz).1 (mem_iUnion.mpr ⟨i,hq⟩)
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last,Function.comp_def] using hp
    · simpa only [Fin.snoc_castSucc] using hK.1 j
  · intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · exact fun h => (h rfl).elim
      · simpa only [Fin.snoc_last,Fin.snoc_castSucc] using fun _ => hApart b
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · simpa only [Fin.snoc_last,Fin.snoc_castSucc] using fun _ => (hApart a).symm
      · intro h
        simpa only [Fin.snoc_castSucc] using hK.2 a b (fun hab => h (congrArg Fin.castSucc hab))

private theorem original_component_region_avoids_each_spectator
    (Γ : SurfaceGroup) {k : ℕ} (K : Fin k → PSLAxis Γ) (v : CutTree.Vertex Γ K)
    (p : PSLAxis Γ) (i : Fin k) (hTrace : curveTrace p = pslAxisTrace Γ (K i)) :
    CutTree.componentRegion Γ K v ⊆ cutComplement p := by
  intro z hz hWall
  obtain ⟨b,x,hx,rfl⟩ := mem_iUnion.mp hWall
  have h : projection Γ ((b : PSL2) • x) ∈ curveTrace p := by
    change projection Γ (b • x) ∈ curveTrace p
    rw [projection_smul]
    exact mem_image_of_mem _ hx
  rw [hTrace] at h
  exact hz.1 (mem_iUnion.mpr ⟨i,h⟩)

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB)
  {g n k : ℕ} (st : Stable g n)

local notation "R" => (W.typeData g n st).reference
local notation "P" => (W.typeData g n st).referencePeripheral
local notation "r" => pantsDimension g n

/-- A native geometric elementary swap constructs an original replacement
reference and transports the full actual marked measure to its original chart. -/
theorem original_measured_reference_of_native_geometric_swap
    (J : ClassicalBorderedSlices W)
    (l : SL2Lift (Deck (W.typeData g n st).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g) (ι : Fin k ↪ Fin r)
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e) :
    let C := actualReferencePantsCut R l P D
    let hf := actual_reference_native_finite_area R l
    let β := peripheralCuspClassEquiv (R).val l P
    let d := cutData l.group C.classes C.injective C.simple C.disjoint hf β
    ∀ (_hNe : d.edgeVertex (e,0) ≠ d.edgeVertex (e,1))
      (_hPants : ∀ b : Fin d.components, d.genus b = 0 ∧ d.boundaryCount b = 3)
      (p q : Slot n r)
      (S : NativeGeometricFourEndedSwap l.group C.classes C.injective C.simple C.disjoint hf β ι e p q),
      ∃ E : ReferencePants R P g,
        (actualReferencePantsCut R l P E).classes = S.classes ∧
        ∀ (L : Fin n → ℝ) (C₀ : MeasurablePhysicalFNCoordinates D L),
          ∃ C₁ : MeasurablePhysicalFNCoordinates E L, C₀.measure = C₁.measure := by
  intro C hf β d hNe hPants p q S
  classical
  let Δ := l.group
  let κ := C.classes
  let κc := κ ∘ ι
  let hiC := C.injective.comp ι.injective
  let hsC (i : Fin k) := C.simple (ι i)
  let hdC (i j : Fin k) (h : i ≠ j) := C.disjoint (ι i) (ι j) (ι.injective.ne h)
  let F := orderedCut Δ κ
  let Fcoarse := orderedCut Δ κc
  let Dcoarse := cutData Δ κc hiC hsC hdC hf β
  let c := nativeOrderedParentLabel Δ κ C.injective C.simple C.disjoint hf β ι (d.edgeVertex (e,0))
  let v := (componentEquiv Δ κc hiC hsC hdC hf β).symm c
  let z := GlobalFactory.lift Δ Fcoarse v
  let π := liftHomeomorph (R).val l
  have hz := GlobalFactory.lift_mem Δ Fcoarse v
  obtain ⟨K,t,hK,hKtuple,hDom,hΓ⟩ :=
    native_cofinite_cut_surface_realizes_psl_component R l (κc) (hsC) (hdC) z hz
  have hComponent : cutComponent Δ Fcoarse z = CutTree.componentRegion (R).val K t := by
    rw [←pieceDomain_interior_eq_component Δ Fcoarse z hz,hDom,
      CutTree.interior_closure_componentRegion]
  have hImg : π '' componentImage Δ Fcoarse v =
      projection (R).val '' CutTree.componentRegion (R).val K t := by
    change π '' (OrbitSurface.projection Δ '' cutComponent Δ Fcoarse z) = _
    rw [image_image,hComponent]
    rfl
  obtain ⟨δ,hInsideA,hInsideB⟩ := original_native_both_waists_lift_inside_coarse_chamber R l K t
    (κ e) (S.classes e) S.words.γ
    (hImg ▸ image_mono S.oldInside) (hImg ▸ image_mono S.newInside)
    ((C).simple e) (S.simple e) S.words.commonLift
  have hKeep (j : Fin r) (hj : j ≠ e) : S.classes j = κ j := by
    obtain ⟨i,rfl⟩ := not_not.mp (fun h => hj ((hOmit j).mp h))
    exact congrFun S.keep i
  obtain ⟨D₀,E,hAxisA,hAxisB,hSpectator,hRebase,_,hNativeNew⟩ :=
    original_reference_pants_of_rebased_native_waists l D e S.classes hKeep S.simple S.disjoint
      S.complementComparison δ S.words.γ
  have hDInside : range (D₀.axis e).axis ⊆ CutTree.componentRegion (R).val K t :=
    hAxisA.symm ▸ hInsideA
  have hEInside : range (E.axis e).axis ⊆ CutTree.componentRegion (R).val K t :=
    hAxisB.symm ▸ hInsideB
  have hD : CutTree.IsSimpleCut (R).val (Fin.snoc K (D₀.axis e)) :=
    original_isSimpleCut_snoc_of_actual_region (R).val K t hK _ (D₀.simple e) hDInside
  have hE : CutTree.IsSimpleCut (R).val (Fin.snoc K (E.axis e)) :=
    original_isSimpleCut_snoc_of_actual_region (R).val K t hK _ (E.simple e) hEInside
  have hSpectatorTrace (j : {j // j ≠ e}) : curveTrace (D₀.axis j.val) = curveTrace (E.axis j.val) :=
    congrArg curveTrace ((hSpectator j.val j.property).1.trans (hSpectator j.val j.property).2.symm)
  have hAway (j : {j // j ≠ e}) :
      CutTree.componentRegion (R).val K t ⊆ cutComplement (D₀.axis j.val) := by
    obtain ⟨i,hi⟩ := not_not.mp (fun h => j.property ((hOmit j.val).mp h))
    apply original_component_region_avoids_each_spectator (R).val K t _ i
    have hKTrace := prescribedNativeTuple_trace (R).val l K i
    rw [congrFun hKtuple i] at hKTrace
    rw [←hKTrace,(hSpectator j.val j.property).1,←hi]
    change curveTrace (D.axis (ι i)) = π '' Classes.trace Δ (C.classes (ι i))
    rw [(C).class_eq,Classes.trace_classOf,image_image]
    rfl
  obtain ⟨hGenus,hBoundary,_,_⟩ := native_ordered_single_cuff_four_ended_pants Δ κ
    (C).injective (C).simple (C).disjoint hf β ι e hOmit hNe hPants
  let h04 : Stable 0 4 := by decide
  let S₄ := W.typeData 0 4 h04
  obtain ⟨m,hm⟩ := WP.V5.Stage1.CoherentLift.Classical.exists_real_lifting_hom
    (Deck S₄.reference.val) S₄.reference.val.property.2
  let l₁ := liftFromHom (Deck S₄.reference.val) m hm
  let : IsCancelSMul (Deck S₄.reference.val) ℍ :=
    native_free_of_torsionFree (Deck S₄.reference.val) S₄.reference.val.property.2
  let : DiscreteTopology l₁.group := lift_discrete (Deck S₄.reference.val) l₁
  let : IsCancelSMul l₁.group ℍ := lift_free (Deck S₄.reference.val) l₁
  let a := Fintype.card {j : Fin n // (Dcoarse).cuspVertex j = c}
  let b := Fintype.card {j : Fin k × Fin 2 // (Dcoarse).edgeVertex j = c}
  let ec := (Fintype.equivFin {j : Fin n // (Dcoarse).cuspVertex j = c}).symm
  let fc := (Fintype.equivFin {j : Fin k × Fin 2 // (Dcoarse).edgeVertex j = c}).symm
  let E₄ : Fin (a+b) ≃ Fin 4 := (originalPieceCuspWallOrder Dcoarse c).trans (finCongr hBoundary)
  let Γc := cutSurface (R).val l Fcoarse z
  let mC := orderedNativeMixedLift R l (κc) (hiC) (hsC) (hdC) hf β c
  let hSub := original_finite_cut_deck_inclusion R l Fcoarse z Γc mC rfl
  let B := orderedNativeMixedBoundary R l (κc) (hiC) (hsC) (hdC) hf β c fc
  obtain ⟨M,hLabel,hLocalWord⟩ :=
    original_stock_marking_of_ordered_native_four_ended_chamber W st l (κc) (hiC) (hsC) (hdC) hf
      c hGenus hBoundary h04
  let label : Fin a → Fin n := fun j => (ec j).val
  let cuff : Fin b → {j : Fin r // j ≠ e} :=
    fun j => ⟨ι (fc j).val.1,fun h => ((hOmit (ι (fc j).val.1)).mpr h) (mem_range_self _)⟩
  have hCuff (j : Fin b) : pslConjugateOrInverse (D₀.axis (cuff j).val).deck
      (Subgroup.inclusion hSub (B.axis j).deck) := by
    let i := ι (fc j).val.1
    have hi : i ≠ e := (cuff j).property
    have hWord := original_referenceWordClass_native_axis (R).val l (D.axis i)
    have hEq : pslConjugateOrInverse (D.axis i).deck (CutTree.nativeReferencePSLAxis (R).val l (κ i)).deck :=
      (referenceWordClass_eq_iff _ _).mp (by
        change referenceWordClass (D.axis i).deck =
          referenceWordClass (CutTree.nativeReferencePSLAxis (R).val l (C.classes i)).deck
        rw [C.class_eq]
        exact hWord.symm)
    rw [(hSpectator i hi).1]
    exact pslConjugate_trans hEq (hLocalWord j)
  let Bwords := S.words
  let πnative := OrbitSurface.projection Δ
  have hWallA : axisLift Δ (κ e) δ = axisWall (D₀.axis e) := by
    rw [hAxisA]
    exact (nativeShiftedPhysicalWaist_range R l (κ e) δ).symm
  have hWallB : axisLift Δ (S.classes e) (δ*Bwords.γ) = axisWall (E.axis e) := by
    rw [hAxisB]
    exact (nativeShiftedPhysicalWaist_range R l (S.classes e) (δ*Bwords.γ)).symm
  have hTraceA : Classes.trace Δ (κ e) = πnative '' range (D₀.axis e).axis :=
    (projection_axisLift Δ (κ e) δ).symm.trans (congrArg (fun u : Set ℍ => πnative '' u) hWallA)
  have hTraceB : Classes.trace Δ (S.classes e) = πnative '' range (E.axis e).axis :=
    (projection_axisLift Δ (S.classes e) (δ*Bwords.γ)).symm.trans
      (congrArg (fun u : Set ℍ => πnative '' u) hWallB)
  let F' := orderedCut Δ S.classes
  obtain ⟨hAB,hBC,hABsides,hBCsides,hAy,hAz,hBx,hBy⟩ :=
    original_translated_native_shared_period_words l (D₀.axis e) (E.axis e) (D₀.sides e) (E.sides e)
      F F' (κ e) (S.classes e) ((orderedCutEquiv Δ κ (C).injective e).property)
      ((orderedCutEquiv Δ S.classes S.injective e).property) hTraceA hTraceB
      (orderedCut_simple Δ κ (C).simple) (orderedCut_simple Δ S.classes S.simple)
      (orderedCut_disjoint Δ κ (C).disjoint) (orderedCut_disjoint Δ S.classes S.disjoint)
      Bwords.X Bwords.Y Bwords.Z Bwords.γ δ hWallA hWallB Bwords.oldPeriod Bwords.newPeriod
      ⟨Bwords.U,Bwords.V,Bwords.oldU,Bwords.oldV,Bwords.oldFrontierU,Bwords.oldFrontierV,
        Bwords.oldOpposite,Bwords.oldY,Bwords.oldZ⟩
      ⟨Bwords.U',Bwords.V',Bwords.newU,Bwords.newV,Bwords.newFrontierU,Bwords.newFrontierV,
        Bwords.newOpposite,Bwords.newX,Bwords.newY⟩
      Bwords.oldYReduced Bwords.oldZReduced Bwords.newXReduced Bwords.newYReduced
  refine ⟨E,hNativeNew,fun L C₀ => ?_⟩
  let q₀ : PositiveFNDomain g n := ⟨(fun _ => 1,fun _ => 0),fun _ => by norm_num⟩
  obtain ⟨rho,_⟩ := Quot.exists_rep (C₀.chart.symm q₀)
  have hL : ∀ j, 0 ≤ L j := rho.property.nonnegative
  let Z := {j : Fin n | L j = 0}
  let Lf : LengthFace n Z := ⟨L,fun j => ⟨id,fun h => lt_of_le_of_ne (hL j) (Ne.symm h)⟩⟩
  let C₀' := original_bordered_measurable_physical_chart_of_same_traces W J st C₀ l hRebase
  obtain ⟨C₁⟩ := native_measured_elementary_cuff_change W J st K t l h04 l₁ Lf C₀' e
    hSpectatorTrace hK hD hE hDInside hEInside hAway E₄ hΓ hSub M label cuff hLabel hCuff
  refine ⟨C₁,?_⟩
  change C₀'.measure = C₁.measure
  exact original_measurable_ambient_changed_cuff_measure e l C₀' C₁ hSpectatorTrace _ _ _
    hAB hBC hABsides hBCsides hAy hAz hBx hBy

#print axioms original_measured_reference_of_native_geometric_swap

end WP.V5.BoundaryRelabelProposal
