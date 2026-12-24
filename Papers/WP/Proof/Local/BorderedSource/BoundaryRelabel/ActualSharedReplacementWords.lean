import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReplacementPhysicalWords
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReverseReplacementWords
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ReverseReplacementReducedWords

/-! One quartet of actual lifted arcs reads both shared period words
in the original cut and its actual replacement refinement. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Pointwise Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.External.PantsCluster WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain FreeLoops
open FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.IntersectionCandidate

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {n r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ) (ι : Fin k ↪ Fin r)

local notation "F" => orderedCut Δ κ
local notation "K" => orderedCut Δ (κ ∘ ι)
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "η" => componentEquiv Δ (κ ∘ ι) (hi.comp ι.injective) (fun i => hs (ι i))
  (fun i j h => hd (ι i) (ι j) (ι.injective.ne h)) hf β
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι
local notation "vAt" j:max => (D).edgeVertex j
local notation "W" e:max => componentImage Δ K ((η).symm (parent (vAt (e,0))))
local notation "π" => OrbitSurface.projection Δ

/-- One actual marked four-ended planar comparison reads the old and new
partitions while the same native arc quartet reads both physical periods. -/
theorem actual_ordered_replacement_shared_words_with_common_lift
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (A : (W e) ≃ₜ fourEndedUnitPlane)
    (hSeam : ∀ p : W e, p.val ∈ Classes.trace Δ (κ e) ↔ ‖(A p).val‖ = 1) :
    ∃ (κ' : Fin r → Classes.Primitive Δ) (hI : Injective κ')
      (hS : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ' i)).axis)
        (Ico 0 (Classes.length Δ (κ' i))))
      (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ' i)) (Classes.trace Δ (κ' j))),
      κ' ∘ ι = κ ∘ ι ∧ κ' e ≠ κ e ∧
      (cutData Δ κ' hI hS hD hf β).edgeVertex (e,0) ≠
        (cutData Δ κ' hI hS hD hf β).edgeVertex (e,1) ∧
      (∃ M : MarkedFourPunctureCuffPair
        (Subtype.val ⁻¹' Classes.trace Δ (κ e) : Set (W e))
        (Subtype.val ⁻¹' Classes.trace Δ (κ' e) : Set (W e)),
        M.plane = A.trans unitFourPuncturePlaneHomeomorph) ∧
      ∃ (X Y Z γ : Δ) (U V U' V' : ℍ),
        let F' := orderedCut Δ κ'
        let o := Classes.representative Δ (κ e)
        let a := Classes.representative Δ (κ' e)
        X*Y = ((deckEquiv Δ).symm o.deck)⁻¹ ∧
        Y*Z = γ*((deckEquiv Δ).symm a.deck)⁻¹*γ⁻¹ ∧
        U ∈ cutOpen Δ F ∧ V ∈ cutOpen Δ F ∧
        axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F U) ∧
        axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F V) ∧
        cutComponent Δ F U ≠ cutComponent Δ F V ∧
        Y ∈ pieceStabilizer Δ F U ∧ Z ∈ pieceStabilizer Δ F V ∧
        Y ∉ Subgroup.zpowers ((deckEquiv Δ).symm o.deck) ∧
        Z ∉ Subgroup.zpowers ((deckEquiv Δ).symm o.deck) ∧
        U' ∈ cutOpen Δ F' ∧ V' ∈ cutOpen Δ F' ∧
        axisLift Δ (κ' e) 1 ⊆ frontier (pieceDomain Δ F' U') ∧
        axisLift Δ (κ' e) 1 ⊆ frontier (pieceDomain Δ F' V') ∧
        cutComponent Δ F' U' ≠ cutComponent Δ F' V' ∧
        γ⁻¹*X*γ ∈ pieceStabilizer Δ F' U' ∧ γ⁻¹*Y*γ ∈ pieceStabilizer Δ F' V' ∧
        γ⁻¹*X*γ ∉ Subgroup.zpowers ((deckEquiv Δ).symm a.deck) ∧
        γ⁻¹*Y*γ ∉ Subgroup.zpowers ((deckEquiv Δ).symm a.deck) ∧
        (axisLift Δ (κ e) 1 ∩ axisLift Δ (κ' e) γ).Nonempty := by
  obtain ⟨a₀,_,hInside,hClass,⟨p,q,hPQ,hIsect,hCross,_⟩,hMarked,κ',hI,hS,hD,hAt,hKeep,hNe'⟩ :=
    actual_ordered_cuff_replacement_crossings_of_seam_chart Δ κ hi hs hd hf β ι e hOmit A hSeam
  let o := Classes.representative Δ (κ e)
  let a := Classes.representative Δ (κ' e)
  have hTraceO : (primitiveLoop Δ o).trace = Classes.trace Δ (κ e) :=
    primitive_loop_trace_image Δ o
  have hTrace : (primitiveLoop Δ a).trace = (primitiveLoop Δ a₀).trace := by
    rw [primitive_loop_trace_image,primitive_loop_trace_image]
    change Classes.trace Δ (κ' e) = _
    rw [hAt,Classes.trace_classOf]
  have hTraceA : Classes.trace Δ (κ' e) = (primitiveLoop Δ a).trace :=
    (primitive_loop_trace_image Δ a).symm
  have ha : (primitiveLoop Δ a).Simple :=
    primitive_loop_simple_of_period_injective Δ a (hS e)
  have ho : (primitiveLoop Δ o).Simple :=
    primitive_loop_simple_of_period_injective Δ o (hs e)
  have hClass' : Classes.classOf Δ a ≠ κ e := by
    rw [Classes.class_representative,hAt]
    exact hClass
  have hIsect' : (primitiveLoop Δ a).trace ∩ Classes.trace Δ (κ e) = {p,q} :=
    hTrace.symm ▸ hIsect
  obtain ⟨s₀,s₁,t₀,t₁,b,d,U,V,hs01,hsP,hp₀,hq₀,hStart,hEnd,hYZ,hU,hV,hUF,hVF,hUV,hY,hZ,hYnc,hZnc⟩ :=
    actual_ordered_replacement_phases_in_original_chambers Δ κ hi hs hd hf β ι
      e hOmit hNe a ha (hTrace.symm ▸ hInside) hClass' p q hPQ hIsect'
  let K' := orderedCut Δ (κ' ∘ ι)
  let D' := cutData Δ κ' hI hS hD hf β
  let η' := componentEquiv Δ (κ' ∘ ι) (hI.comp ι.injective) (fun i => hS (ι i))
    (fun i j h => hD (ι i) (ι j) (ι.injective.ne h)) hf β
  let parent' := nativeOrderedParentLabel Δ κ' hI hS hD hf β ι
  let W' := componentImage Δ K' (η'.symm (parent' (D'.edgeVertex (e,0))))
  let z := lift Δ K ((η).symm (parent (vAt (e,0))))
  have hK : orderedCut Δ (κ' ∘ ι) = orderedCut Δ (κ ∘ ι) :=
    congrArg (orderedCut Δ) hKeep
  have hz : z ∈ cutOpen Δ K := lift_mem Δ K _
  have hWTrace : Classes.trace Δ (κ' e) ⊆ W e := by
    rw [hTraceA,hTrace]
    exact hInside
  have hz' : z ∈ cutOpen Δ (orderedCut Δ (κ' ∘ ι)) := by
    rw [hK]
    exact hz
  have hTraceIn : Classes.trace Δ (κ' e) ⊆ ambientComponentImage Δ (orderedCut Δ (κ' ∘ ι)) z := by
    rw [hK]
    exact hWTrace
  have hEq : W e = W' := by
    calc
      W e = ambientComponentImage Δ (orderedCut Δ (κ' ∘ ι)) z := by rw [hK]; rfl
      _ = W' := ordered_cuff_coarse_chamber_eq_of_trace_sub Δ κ' hI hS hD hf β ι
        e hOmit z hz' hTraceIn
  have hoInside : (primitiveLoop Δ o).trace ⊆ W' := by
    rw [← hEq,hTraceO,native_ordered_single_cuff_chamber_decomposition Δ κ hi hs hd hf β ι e hOmit]
    exact subset_union_right
  have hBoth : (primitiveLoop Δ o).trace ∩ Classes.trace Δ (κ' e) =
      {π (o.axis s₀),π (o.axis s₁)} := by
    rw [hTraceO,hTraceA,inter_comm,hIsect',hp₀,hq₀]
  have hBack : CrossAt (Classes.trace Δ (κ' e)) (primitiveLoop Δ o).trace (π (o.axis s₀)) := by
    rw [hTraceA,hTrace,hTraceO,hp₀]
    exact hCross
  let γ := d⁻¹*b
  let go := (deckEquiv Δ).symm o.deck
  let gn := b*(deckEquiv Δ).symm a.deck*b⁻¹
  let X := d
  let Y := d⁻¹*go⁻¹
  let Z := go*(gn⁻¹*d)
  let U' := ((γ⁻¹ : Δ) : SL(2, ℝ)) • o.axis ((s₁+s₀)/2)
  let V' := ((γ⁻¹ : Δ) : SL(2, ℝ)) • o.axis ((s₁+(s₀+o.period))/2)
  have hRev := actual_reversed_replacement_factors_in_original_chambers Δ κ' hI hS hD hf β ι
    e hOmit hNe' o ho hoInside s₀ s₁ t₀ t₁ hs01 hsP b d hStart hEnd hBoth hBack
  obtain ⟨hU',hV',hUF',hVF',hUV',hX',hY'⟩ := hRev
  have hXY : X*Y = go⁻¹ := by dsimp [X,Y]; group
  have hClassReverse : Classes.classOf Δ a ≠ Classes.classOf Δ o :=
    fun he => hClass' (he.trans (Classes.class_representative Δ (κ e)))
  have hReduced := actual_reversed_replacement_factors_not_cuff_powers Δ o a
    hClassReverse s₀ s₁ t₀ t₁ hs01 hsP b d hStart hEnd
  have hMarked' : ∃ M : MarkedFourPunctureCuffPair
      (Subtype.val ⁻¹' Classes.trace Δ (κ e) : Set (W e))
      (Subtype.val ⁻¹' Classes.trace Δ (κ' e) : Set (W e)),
      M.plane = A.trans unitFourPuncturePlaneHomeomorph := by
    rw [hTraceA,hTrace]
    exact hMarked
  have hMeetLift : (axisLift Δ (κ e) 1 ∩ axisLift Δ (κ' e) γ).Nonempty := by
    refine ⟨o.axis s₁,?_,?_⟩
    · refine ⟨o.axis s₁,mem_range_self _,?_⟩
      change (((1 : Δ) : SL(2,ℝ)) • o.axis s₁) = _
      rw [Subgroup.coe_one,one_smul]
    · refine ⟨a.axis t₁,mem_range_self _,?_⟩
      change (((d⁻¹*b : Δ) : SL(2,ℝ)) • a.axis t₁) = _
      rw [Subgroup.coe_mul,mul_smul,hEnd,Subgroup.coe_inv,inv_smul_smul]
  exact ⟨κ',hI,hS,hD,hKeep,hAt.symm ▸ hClass,hNe',hMarked',X,Y,Z,γ,U,V,U',V',
    hXY,hYZ,hU,hV,hUF,hVF,hUV,hY,hZ,hYnc,hZnc,hU',hV',hUF',hVF',hUV',hX',hY',hReduced.1,hReduced.2,hMeetLift⟩

/-- One actual marked four-ended planar comparison reads the old and new
partitions while the same native arc quartet reads both physical periods. -/
theorem actual_ordered_replacement_shared_words_of_seam_chart
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (A : (W e) ≃ₜ fourEndedUnitPlane)
    (hSeam : ∀ p : W e, p.val ∈ Classes.trace Δ (κ e) ↔ ‖(A p).val‖ = 1) :
    ∃ (κ' : Fin r → Classes.Primitive Δ) (hI : Injective κ')
      (hS : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ' i)).axis)
        (Ico 0 (Classes.length Δ (κ' i))))
      (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ' i)) (Classes.trace Δ (κ' j))),
      κ' ∘ ι = κ ∘ ι ∧ κ' e ≠ κ e ∧
      (cutData Δ κ' hI hS hD hf β).edgeVertex (e,0) ≠
        (cutData Δ κ' hI hS hD hf β).edgeVertex (e,1) ∧
      (∃ M : MarkedFourPunctureCuffPair
        (Subtype.val ⁻¹' Classes.trace Δ (κ e) : Set (W e))
        (Subtype.val ⁻¹' Classes.trace Δ (κ' e) : Set (W e)),
        M.plane = A.trans unitFourPuncturePlaneHomeomorph) ∧
      ∃ (X Y Z γ : Δ) (U V U' V' : ℍ),
        let F' := orderedCut Δ κ'
        let o := Classes.representative Δ (κ e)
        let a := Classes.representative Δ (κ' e)
        X*Y = ((deckEquiv Δ).symm o.deck)⁻¹ ∧
        Y*Z = γ*((deckEquiv Δ).symm a.deck)⁻¹*γ⁻¹ ∧
        U ∈ cutOpen Δ F ∧ V ∈ cutOpen Δ F ∧
        axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F U) ∧
        axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F V) ∧
        cutComponent Δ F U ≠ cutComponent Δ F V ∧
        Y ∈ pieceStabilizer Δ F U ∧ Z ∈ pieceStabilizer Δ F V ∧
        Y ∉ Subgroup.zpowers ((deckEquiv Δ).symm o.deck) ∧
        Z ∉ Subgroup.zpowers ((deckEquiv Δ).symm o.deck) ∧
        U' ∈ cutOpen Δ F' ∧ V' ∈ cutOpen Δ F' ∧
        axisLift Δ (κ' e) 1 ⊆ frontier (pieceDomain Δ F' U') ∧
        axisLift Δ (κ' e) 1 ⊆ frontier (pieceDomain Δ F' V') ∧
        cutComponent Δ F' U' ≠ cutComponent Δ F' V' ∧
        γ⁻¹*X*γ ∈ pieceStabilizer Δ F' U' ∧ γ⁻¹*Y*γ ∈ pieceStabilizer Δ F' V' ∧
        γ⁻¹*X*γ ∉ Subgroup.zpowers ((deckEquiv Δ).symm a.deck) ∧
        γ⁻¹*Y*γ ∉ Subgroup.zpowers ((deckEquiv Δ).symm a.deck) := by
  obtain ⟨κ',hI,hS,hD,hKeep,hChange,hNe',hMarked,X,Y,Z,γ,U,V,U',V',
      hXY,hYZ,hU,hV,hUF,hVF,hUV,hY,hZ,hYnc,hZnc,hU',hV',hUF',hVF',hUV',hX',hY',hXnc',hYnc',_⟩ :=
    actual_ordered_replacement_shared_words_with_common_lift Δ κ hi hs hd hf β ι e hOmit hNe A hSeam
  exact ⟨κ',hI,hS,hD,hKeep,hChange,hNe',hMarked,X,Y,Z,γ,U,V,U',V',
    hXY,hYZ,hU,hV,hUF,hVF,hUV,hY,hZ,hYnc,hZnc,hU',hV',hUF',hVF',hUV',hX',hY',hXnc',hYnc'⟩

/-- One actual marked four-ended planar comparison reads the old and new
partitions while the same native arc quartet reads both physical periods. -/
theorem actual_ordered_replacement_shared_words_with_marked_partitions
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3) :
    ∃ (κ' : Fin r → Classes.Primitive Δ) (hI : Injective κ')
      (hS : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ' i)).axis)
        (Ico 0 (Classes.length Δ (κ' i))))
      (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ' i)) (Classes.trace Δ (κ' j))),
      κ' ∘ ι = κ ∘ ι ∧ κ' e ≠ κ e ∧
      (cutData Δ κ' hI hS hD hf β).edgeVertex (e,0) ≠
        (cutData Δ κ' hI hS hD hf β).edgeVertex (e,1) ∧
      Nonempty (MarkedFourPunctureCuffPair
        (Subtype.val ⁻¹' Classes.trace Δ (κ e) : Set (W e))
        (Subtype.val ⁻¹' Classes.trace Δ (κ' e) : Set (W e))) ∧
      ∃ (X Y Z γ : Δ) (U V U' V' : ℍ),
        let F' := orderedCut Δ κ'
        let o := Classes.representative Δ (κ e)
        let a := Classes.representative Δ (κ' e)
        X*Y = ((deckEquiv Δ).symm o.deck)⁻¹ ∧
        Y*Z = γ*((deckEquiv Δ).symm a.deck)⁻¹*γ⁻¹ ∧
        U ∈ cutOpen Δ F ∧ V ∈ cutOpen Δ F ∧
        axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F U) ∧
        axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F V) ∧
        cutComponent Δ F U ≠ cutComponent Δ F V ∧
        Y ∈ pieceStabilizer Δ F U ∧ Z ∈ pieceStabilizer Δ F V ∧
        Y ∉ Subgroup.zpowers ((deckEquiv Δ).symm o.deck) ∧
        Z ∉ Subgroup.zpowers ((deckEquiv Δ).symm o.deck) ∧
        U' ∈ cutOpen Δ F' ∧ V' ∈ cutOpen Δ F' ∧
        axisLift Δ (κ' e) 1 ⊆ frontier (pieceDomain Δ F' U') ∧
        axisLift Δ (κ' e) 1 ⊆ frontier (pieceDomain Δ F' V') ∧
        cutComponent Δ F' U' ≠ cutComponent Δ F' V' ∧
        γ⁻¹*X*γ ∈ pieceStabilizer Δ F' U' ∧ γ⁻¹*Y*γ ∈ pieceStabilizer Δ F' V' ∧
        γ⁻¹*X*γ ∉ Subgroup.zpowers ((deckEquiv Δ).symm a.deck) ∧
        γ⁻¹*Y*γ ∉ Subgroup.zpowers ((deckEquiv Δ).symm a.deck) := by
  obtain ⟨A,_,_,_,_,hSeam,_,_,_,_,_,_,_,_⟩ :=
    actual_ordered_cuff_normalized_seam_chart_with_end_readout Δ κ hi hs hd hf β ι e hOmit hNe hPants
  obtain ⟨κ',hI,hS,hD,hKeep,hChange,hNe',⟨M,_⟩,hWords⟩ :=
    actual_ordered_replacement_shared_words_of_seam_chart Δ κ hi hs hd hf β ι e hOmit hNe A hSeam
  exact ⟨κ',hI,hS,hD,hKeep,hChange,hNe',⟨M⟩,hWords⟩

/-- The same native quadruple reads both actual signed period words,
and both crossing factors are noncyclic relative to their own cuff. -/
theorem actual_ordered_replacement_reduced_shared_words_on_both_cuts
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3) :
    ∃ (κ' : Fin r → Classes.Primitive Δ) (hI : Injective κ')
      (hS : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ' i)).axis)
        (Ico 0 (Classes.length Δ (κ' i))))
      (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ' i)) (Classes.trace Δ (κ' j))),
      κ' ∘ ι = κ ∘ ι ∧ κ' e ≠ κ e ∧
      (cutData Δ κ' hI hS hD hf β).edgeVertex (e,0) ≠
        (cutData Δ κ' hI hS hD hf β).edgeVertex (e,1) ∧
      ∃ (X Y Z γ : Δ) (U V U' V' : ℍ),
        let F' := orderedCut Δ κ'
        let o := Classes.representative Δ (κ e)
        let a := Classes.representative Δ (κ' e)
        X*Y = ((deckEquiv Δ).symm o.deck)⁻¹ ∧
        Y*Z = γ*((deckEquiv Δ).symm a.deck)⁻¹*γ⁻¹ ∧
        U ∈ cutOpen Δ F ∧ V ∈ cutOpen Δ F ∧
        axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F U) ∧
        axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F V) ∧
        cutComponent Δ F U ≠ cutComponent Δ F V ∧
        Y ∈ pieceStabilizer Δ F U ∧ Z ∈ pieceStabilizer Δ F V ∧
        Y ∉ Subgroup.zpowers ((deckEquiv Δ).symm o.deck) ∧
        Z ∉ Subgroup.zpowers ((deckEquiv Δ).symm o.deck) ∧
        U' ∈ cutOpen Δ F' ∧ V' ∈ cutOpen Δ F' ∧
        axisLift Δ (κ' e) 1 ⊆ frontier (pieceDomain Δ F' U') ∧
        axisLift Δ (κ' e) 1 ⊆ frontier (pieceDomain Δ F' V') ∧
        cutComponent Δ F' U' ≠ cutComponent Δ F' V' ∧
        γ⁻¹*X*γ ∈ pieceStabilizer Δ F' U' ∧ γ⁻¹*Y*γ ∈ pieceStabilizer Δ F' V' ∧
        γ⁻¹*X*γ ∉ Subgroup.zpowers ((deckEquiv Δ).symm a.deck) ∧
        γ⁻¹*Y*γ ∉ Subgroup.zpowers ((deckEquiv Δ).symm a.deck) := by
  obtain ⟨κ',hI,hS,hD,hKeep,hNe',hCutNe,_,hWords⟩ :=
    actual_ordered_replacement_shared_words_with_marked_partitions Δ κ hi hs hd hf β ι e hOmit hNe hPants
  exact ⟨κ',hI,hS,hD,hKeep,hNe',hCutNe,hWords⟩

/-- The original shared arc quartet reads both exact period products
and their proper incident native stabilizers. -/
theorem actual_ordered_replacement_shared_words_on_both_cuts
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3) :
    ∃ (κ' : Fin r → Classes.Primitive Δ) (hI : Injective κ')
      (hS : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ' i)).axis)
        (Ico 0 (Classes.length Δ (κ' i))))
      (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ' i)) (Classes.trace Δ (κ' j))),
      κ' ∘ ι = κ ∘ ι ∧ κ' e ≠ κ e ∧
      (cutData Δ κ' hI hS hD hf β).edgeVertex (e,0) ≠
        (cutData Δ κ' hI hS hD hf β).edgeVertex (e,1) ∧
      ∃ (X Y Z γ : Δ) (U V U' V' : ℍ),
        let F' := orderedCut Δ κ'
        let o := Classes.representative Δ (κ e)
        let a := Classes.representative Δ (κ' e)
        X*Y = ((deckEquiv Δ).symm o.deck)⁻¹ ∧
        Y*Z = γ*((deckEquiv Δ).symm a.deck)⁻¹*γ⁻¹ ∧
        U ∈ cutOpen Δ F ∧ V ∈ cutOpen Δ F ∧
        axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F U) ∧
        axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F V) ∧
        cutComponent Δ F U ≠ cutComponent Δ F V ∧
        Y ∈ pieceStabilizer Δ F U ∧ Z ∈ pieceStabilizer Δ F V ∧
        Y ∉ Subgroup.zpowers ((deckEquiv Δ).symm o.deck) ∧
        Z ∉ Subgroup.zpowers ((deckEquiv Δ).symm o.deck) ∧
        U' ∈ cutOpen Δ F' ∧ V' ∈ cutOpen Δ F' ∧
        axisLift Δ (κ' e) 1 ⊆ frontier (pieceDomain Δ F' U') ∧
        axisLift Δ (κ' e) 1 ⊆ frontier (pieceDomain Δ F' V') ∧
        cutComponent Δ F' U' ≠ cutComponent Δ F' V' ∧
        γ⁻¹*X*γ ∈ pieceStabilizer Δ F' U' ∧ γ⁻¹*Y*γ ∈ pieceStabilizer Δ F' V' := by
  obtain ⟨κ',hI,hS,hD,hKeep,hNe',hCutNe,X,Y,Z,γ,U,V,U',V',
    hXY,hYZ,hU,hV,hUF,hVF,hUV,hY,hZ,hYnc,hZnc,hU',hV',hUF',hVF',hUV',hX',hY',_,_⟩ :=
    actual_ordered_replacement_reduced_shared_words_on_both_cuts Δ κ hi hs hd hf β ι e hOmit hNe hPants
  exact ⟨κ',hI,hS,hD,hKeep,hNe',hCutNe,X,Y,Z,γ,U,V,U',V',
    hXY,hYZ,hU,hV,hUF,hVF,hUV,hY,hZ,hYnc,hZnc,hU',hV',hUF',hVF',hUV',hX',hY'⟩

#print axioms actual_ordered_replacement_shared_words_with_common_lift
#print axioms actual_ordered_replacement_shared_words_of_seam_chart
#print axioms actual_ordered_replacement_shared_words_with_marked_partitions
#print axioms actual_ordered_replacement_reduced_shared_words_on_both_cuts
#print axioms actual_ordered_replacement_shared_words_on_both_cuts

end WP.V5.BoundaryRelabelProposal
