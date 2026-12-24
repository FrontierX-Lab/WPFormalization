import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRetainedCuffAmbient
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRetainedPantsEndCoordinates
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RetainedPantsSeamGluing
import Papers.WP.Proof.Geometry.ActualOrderedCoarseGenus

/-! The actual four-ended chamber obtained by opening a cuff joining
two distinct pants is glued from its precise two original shores. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.External.PantsCluster
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels FiniteCut.CuspPush
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCusps.PushIn WP.Topology.CanonicalOrientableBoundary WP.Topology.RetainedPantsChart

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {n r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ) (ι : Fin k ↪ Fin r)

local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "α" => componentEquiv Δ κ hi hs hd hf β
local notation "K" => orderedCut Δ (κ ∘ ι)
local notation "η" => componentEquiv Δ (κ ∘ ι) (hi.comp ι.injective) (fun i => hs (ι i))
  (fun i j h => hd (ι i) (ι j) (ι.injective.ne h)) hf β
local notation "Slabel" => markedSideEquiv Δ κ hi hs hd
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι
local notation "V" j:max => sideVertex Δ κ hi hs hd j
local notation "zAt" j:max => lift Δ F (V j)
local notation "hzAt" j:max => lift_mem Δ F (V j)
local notation "child" j:max => (Slabel).symm j
local notation "cutCuff" j:max => (child j).2
local notation "vAt" j:max => (D).edgeVertex j
local notation "cuffLoop" e:max => Classes.trace Δ (κ e)
local notation "W" e:max => componentImage Δ K ((η).symm (parent (vAt (e,0))))
local notation "Ω" j:max => ambientComponentImage Δ F (zAt j)
local notation "shore" j:max => (Subtype.val ⁻¹' closure (Ω j) : Set (W (j).1))

private theorem finTwo_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The same signed catalogue determining the graph also gives the
primitive class of every actual physical side. -/
private theorem actual_ordered_boundaryCuffClass_eq
    (c : Components Δ F)
    (q : ConnectedComponents (ConvexDomain.boundary (pieceGroup Δ F (lift Δ F c))
      (pieceDomain Δ F (lift Δ F c)))) :
    actualBoundaryCuffClass Δ F (lift Δ F c) (lift_mem Δ F c) hS hD q =
      κ ((Slabel ⟨c,q⟩).1) := by
  let w := boundaryComponentLift Δ F hS hD (lift Δ F c) (lift_mem Δ F c) q
  have hw := boundaryComponentLift_spec Δ F hS hD (lift Δ F c) (lift_mem Δ F c) q
  have hSig := catalog_signature Δ F hS hD (lift Δ F c) (lift_mem Δ F c) w
  rw [hw] at hSig
  exact ((markedSideEquiv_forward Δ κ hi hs hd c q).trans
    (congrArg (fun p : ↥F × Bool => p.1.val) hSig.symm)).symm

/-- A nonloop cuff has one physical incidence in each of its two
different fine vertices. This includes cuts with parallel edges. -/
private theorem actual_ordered_boundaryCuff_unique
    (e : Fin r) (b : Fin 2) (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (q : ConnectedComponents (ConvexDomain.boundary (pieceGroup Δ F (zAt (e,b)))
      (pieceDomain Δ F (zAt (e,b)))))
    (h : (Slabel ⟨V (e,b),q⟩).1 = e) : q = cutCuff (e,b) := by
  let j := Slabel ⟨V (e,b),q⟩
  have hj₁ : j.1 = e := h
  have hV : V j = V (e,b) := by
    change ((Slabel).symm j).1 = _
    rw [show (Slabel).symm j = ⟨V (e,b),q⟩ from (Slabel).symm_apply_apply _]
  have hj₂ : j.2 = b := by
    by_contra hn
    have hAll : j = (e,j.2) := Prod.ext hj₁ rfl
    rw [hAll] at hV
    have hw : (vAt (e,j.2)) = vAt (e,b) := congrArg α hV
    rcases finTwo_zero_or_one b with hb | hb
    · rcases finTwo_zero_or_one j.2 with hb' | hb'
      · exact hn (hb'.trans hb.symm)
      · exact hNe (by simpa only [hb,hb'] using hw.symm)
    · rcases finTwo_zero_or_one j.2 with hb' | hb'
      · exact hNe (by simpa only [hb,hb'] using hw)
      · exact hn (hb'.trans hb.symm)
  have ePair : j = (e,b) := Prod.ext hj₁ hj₂
  have hEq : (⟨V (e,b),q⟩ : (Σ v : Components Δ F, ConnectedComponents
      (ConvexDomain.boundary (pieceGroup Δ F (lift Δ F v)) (pieceDomain Δ F (lift Δ F v))))) =
      ⟨V (e,b),cutCuff (e,b)⟩ := by
    change _ = (Slabel).symm (e,b)
    calc
      _ = (Slabel).symm j := ((Slabel).symm_apply_apply _).symm
      _ = _ := congrArg (Slabel).symm ePair
  exact (Sigma.mk.inj_iff.mp hEq).2.eq

/-- The two deleted disk points read the original marked compact-core circles
of this particular physical shore. -/
def orderedPantsShoreEndReadout (e : Fin r) (b : Fin 2)
    (E : (shore (e,b)) ≃ₜ TwicePuncturedDisk) : Prop :=
    ∃ (L : Fin 3 ≃ markedIndex Δ F (zAt (e,b))) (j : Fin 3)
      (J : actualRetainedPantsSet Δ F (zAt (e,b)) (cutCuff (e,b)) ≃ₜ (shore (e,b)))
      (f : C(finiteCutCompactCore Δ F (zAt (e,b)) (hzAt (e,b)), ℂ))
      (P : Space (pieceGroup Δ F (zAt (e,b))) (pieceDomain Δ F (zAt (e,b))) ≃ₜ
        ↥((neckSet Δ F (zAt (e,b)) (hzAt (e,b)) hf hS hD)ᶜ)),
      L j = Sum.inl (cutCuff (e,b)) ∧
      (∀ p, (J p).val.val = closedPieceAmbientMap Δ F (zAt (e,b)) p.val) ∧
      (∀ p, (E (J p)).val = f (P p.val).val) ∧
      (∀ p, f p = (1/2 : ℂ) ↔ p ∈ range (fun u =>
        markedCircleMap Δ F hS hD (zAt (e,b)) (hzAt (e,b)) hf ⟨L (nextBoundary j),u⟩)) ∧
      (∀ p, f p = -(1/2 : ℂ) ↔ p ∈ range (fun u =>
        markedCircleMap Δ F hS hD (zAt (e,b)) (hzAt (e,b)) hf ⟨L (lastBoundary j),u⟩))

/-- The two deleted disk points read the original marked compact-core circles
of this particular physical shore. -/
def orderedPantsShoreEndReadoutWithCuspRays (e : Fin r) (b : Fin 2)
    (E : (shore (e,b)) ≃ₜ TwicePuncturedDisk) : Prop :=
    ∃ (L : Fin 3 ≃ markedIndex Δ F (zAt (e,b))) (j : Fin 3)
      (J : actualRetainedPantsSet Δ F (zAt (e,b)) (cutCuff (e,b)) ≃ₜ (shore (e,b)))
      (f : C(finiteCutCompactCore Δ F (zAt (e,b)) (hzAt (e,b)), ℂ))
      (P : Space (pieceGroup Δ F (zAt (e,b))) (pieceDomain Δ F (zAt (e,b))) ≃ₜ
        ↥((neckSet Δ F (zAt (e,b)) (hzAt (e,b)) hf hS hD)ᶜ)),
      L j = Sum.inl (cutCuff (e,b)) ∧
      (∀ p, (J p).val.val = closedPieceAmbientMap Δ F (zAt (e,b)) p.val) ∧
      (∀ p, (E (J p)).val = f (P p.val).val) ∧
      (∀ p, f p = (1/2 : ℂ) ↔ p ∈ range (fun u =>
        markedCircleMap Δ F hS hD (zAt (e,b)) (hzAt (e,b)) hf ⟨L (nextBoundary j),u⟩)) ∧
      (∀ p, f p = -(1/2 : ℂ) ↔ p ∈ range (fun u =>
        markedCircleMap Δ F hS hD (zAt (e,b)) (hzAt (e,b)) hf ⟨L (lastBoundary j),u⟩)) ∧
      (∀ p ∈ boundary (pieceGroup Δ F (zAt (e,b))) (pieceDomain Δ F (zAt (e,b))), (P p).val.val = p) ∧
      ∀ c, ∀ r : AddCircle (cuspClassShift (pieceGroup Δ F (zAt (e,b))) c) ×
          Ici (cuspCutHeight (cuspClassShift (pieceGroup Δ F (zAt (e,b))) c)
            (outerDepth Δ F (zAt (e,b)) (hzAt (e,b)))),
        (P (outerTailPoint Δ F (zAt (e,b)) (hzAt (e,b)) c r)).val.val.val =
          actualCylinderInclusion (pieceGroup Δ F (zAt (e,b)))
            (cuspClassPrimitive (pieceGroup Δ F (zAt (e,b))) c).val
            (cuspClassFrame (pieceGroup Δ F (zAt (e,b))) c)
            (cuspClassShift (pieceGroup Δ F (zAt (e,b))) c)
            (cuspClassFrame_form (pieceGroup Δ F (zAt (e,b))) c)
            (r.1, heightCompress
              (cuspCutHeight (cuspClassShift (pieceGroup Δ F (zAt (e,b))) c)
                (outerDepth Δ F (zAt (e,b)) (hzAt (e,b))))
              (cuspCutHeight (cuspClassShift (pieceGroup Δ F (zAt (e,b))) c)
                (finiteCutCoreDepth Δ F (zAt (e,b)) (hzAt (e,b)))) r.2.val)

/-- The two closed shores of a genuine original nonloop pants cuff
have their native twice-punctured-disk charts, with the entire common
primitive trace read exactly as the boundary circle on each shore. -/
theorem actual_ordered_pants_shore_chart_with_end_limits
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3)
    (b : Fin 2) :
    ∃ E : (shore (e,b)) ≃ₜ TwicePuncturedDisk,
      (∀ p, p.val.val ∈ cuffLoop e ↔ ‖(E p).val‖ = 1) ∧
      orderedPantsShoreEndReadoutWithCuspRays Δ κ hi hs hd hf β ι e b E := by
  classical
  let j := (e,b)
  let c := V j
  let v := cutCuff j
  let z₀ := zAt j
  let hz₀ := hzAt j
  let w := parent (vAt (e,0))
  let W₀ := W e
  have hEq : W₀ = Ω (e,0) ∪ Ω (e,1) ∪ cuffLoop e := by
    have h := native_ordered_single_cuff_chamber_decomposition Δ κ hi hs hd hf β ι e hOmit
    change componentImage Δ K ((η).symm w) =
      componentImage Δ F ((α).symm (α (V (e,0)))) ∪
        componentImage Δ F ((α).symm (α (V (e,1)))) ∪ cuffLoop e at h
    change componentImage Δ K ((η).symm w) = _
    simpa only [Equiv.symm_apply_apply,componentImage] using h
  have hc : actualBoundaryCuffClass Δ F z₀ hz₀ hS hD v = κ e := by
    rw [actual_ordered_boundaryCuffClass_eq Δ κ hi hs hd c]
    change κ ((Slabel ((Slabel).symm j)).1) = _
    rw [(Slabel).apply_symm_apply]
  have hI : Ω j ⊆ W₀ := by
    rw [hEq]
    fin_cases b
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
  have hC : Classes.trace Δ (actualBoundaryCuffClass Δ F z₀ hz₀ hS hD v) ⊆ W₀ := by
    rw [hc,hEq]
    exact subset_union_right
  have hO (u) (hu : u ≠ v) :
      Disjoint (Classes.trace Δ (actualBoundaryCuffClass Δ F z₀ hz₀ hS hD u)) W₀ := by
    let m := (Slabel ⟨c,u⟩).1
    have hm : m ≠ e := fun he =>
      hu (actual_ordered_boundaryCuff_unique Δ κ hi hs hd hf β e b hNe u he)
    have hmKeep : m ∈ range ι := by
      by_contra hh
      exact hm ((hOmit m).mp hh)
    obtain ⟨s,hs₀⟩ := hmKeep
    apply Set.disjoint_left.mpr
    intro p hp hpW
    have hpOpen : p ∈ complement Δ K := ambient_image_subset Δ K (lift Δ K ((η).symm w)) hpW
    apply hpOpen
    refine ⟨κ (ι s),Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩,?_⟩
    have hClass : actualBoundaryCuffClass Δ F z₀ hz₀ hS hD u = κ m :=
      actual_ordered_boundaryCuffClass_eq Δ κ hi hs hd c u
    have hp' : p ∈ cuffLoop m := hClass ▸ hp
    rw [hs₀]
    exact hp'
  let a := (α) c
  let B₀ := borderedGeometry Δ F z₀ hz₀ hf hS hD
  have hG : B₀.genus = 0 := by
    have hg := (hPants a).1
    change (bordered Δ F hf hS hD ((α).symm ((α) c))).genus = 0 at hg
    rw [(α).symm_apply_apply] at hg
    exact hg
  have hB : B₀.cusps + B₀.boundaries = 3 := by
    have hb := boundaryCount_eq_model Δ κ hi hs hd hf β a
    change (D).boundaryCount a = (bordered Δ F hf hS hD ((α).symm ((α) c))).cusps +
      (bordered Δ F hf hS hD ((α).symm ((α) c))).boundaries at hb
    rw [(α).symm_apply_apply] at hb
    exact hb.symm.trans (hPants a).2
  obtain ⟨J,hJ⟩ := actual_retained_piece_ambient_homeomorph Δ F z₀ hz₀ hf hS hD v W₀ hI hC hO
  obtain ⟨L,j,A,f,P,hLj,hFixed,hReadA,hA,hPlus,hMinus,hTail⟩ :=
    actual_retained_cut_pants_end_coordinates_with_cusp_rays Δ F z₀ hz₀ hf hS hD hG hB v
  refine ⟨J.symm.trans A,fun p => ?_,L,j,J,f,P,hLj,hJ,fun p => ?_,hPlus,hMinus,hFixed,hTail⟩
  · let q := J.symm p
    have hRead : p.val.val = closedPieceAmbientMap Δ F z₀ q.val := by
      simpa only [q,J.apply_symm_apply] using hJ q
    change p.val.val ∈ cuffLoop e ↔ ‖(A q).val‖ = 1
    rw [hRead,← hc,← actual_retained_piece_boundary_iff_cuff Δ F z₀ hz₀ hf hS hD v q]
    exact hA q
  · change (A (J.symm (J p))).val = f (P p.val).val
    rw [J.symm_apply_apply]
    exact hReadA p

/-- The two closed shores of a genuine original nonloop pants cuff
have their native twice-punctured-disk charts, with the entire common
primitive trace read exactly as the boundary circle on each shore. -/
theorem actual_ordered_pants_shore_chart_with_end_coordinates
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3)
    (b : Fin 2) :
    ∃ E : (shore (e,b)) ≃ₜ TwicePuncturedDisk,
      (∀ p, p.val.val ∈ cuffLoop e ↔ ‖(E p).val‖ = 1) ∧
      orderedPantsShoreEndReadout Δ κ hi hs hd hf β ι e b E := by
  obtain ⟨E,hE,L,j,J,f,P,hJ,hJP,hF,hPlus,hMinus,_,_⟩ :=
    actual_ordered_pants_shore_chart_with_end_limits Δ κ hi hs hd hf β ι e hOmit hNe hPants b
  exact ⟨E,hE,L,j,J,f,P,hJ,hJP,hF,hPlus,hMinus⟩


theorem actual_ordered_pants_shore_chart
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3)
    (b : Fin 2) :
    ∃ E : (shore (e,b)) ≃ₜ TwicePuncturedDisk,
      ∀ p, p.val.val ∈ cuffLoop e ↔ ‖(E p).val‖ = 1 := by
  obtain ⟨E,hE,_⟩ := actual_ordered_pants_shore_chart_with_end_coordinates Δ κ hi hs hd hf β ι
    e hOmit hNe hPants b
  exact ⟨E,hE⟩

/-- The normalized four-ended chart reads both retained shores and
all four of their original marked compact-core ends. -/
theorem actual_ordered_cuff_normalized_seam_chart_from_shores
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (E₀ : (shore (e,0)) ≃ₜ TwicePuncturedDisk)
    (E₁ : (shore (e,1)) ≃ₜ TwicePuncturedDisk)
    (hE₀ : ∀ p, p.val.val ∈ cuffLoop e ↔ ‖(E₀ p).val‖ = 1)
    (hE₁ : ∀ p, p.val.val ∈ cuffLoop e ↔ ‖(E₁ p).val‖ = 1) :
    ∃ (E : (W e) ≃ₜ fourEndedUnitPlane) (J₀ J₁ : ℂ ≃ₜ ℂ),
      (∀ p : W e, p.val ∈ cuffLoop e ↔ ‖(E p).val‖ = 1) ∧
      J₀ (1/2) = 2/3 ∧ J₀ (-(1/2)) = -2/3 ∧
      J₁ (1/2) = 0 ∧ J₁ (-(1/2)) = 1/2 ∧
      (∀ p : (shore (e,0)), (E p.val).val = J₀ (E₀ p).val) ∧
      ∀ p : (shore (e,1)), (E p.val).val = (‖J₁ (E₁ p).val‖⁻¹)^2 • J₁ (E₁ p).val := by
  let U := shore (e,0)
  let V₀ := shore (e,1)
  have hWhole : W e = Ω (e,0) ∪ Ω (e,1) ∪ cuffLoop e := by
    have h := native_ordered_single_cuff_chamber_decomposition Δ κ hi hs hd hf β ι e hOmit
    change componentImage Δ K ((η).symm (parent (vAt (e,0)))) =
      componentImage Δ F ((α).symm (α (V (e,0)))) ∪
        componentImage Δ F ((α).symm (α (V (e,1)))) ∪ cuffLoop e at h
    simpa only [Equiv.symm_apply_apply,componentImage] using h
  have hContains (b : Fin 2) : cuffLoop e ⊆ closure (Ω (e,b)) := by
    intro p hp
    exact frontier_subset_closure (trace_subset_frontier_side_vertex Δ κ hi hs hd (e,b) hp)
  have hApart : Disjoint (Ω (e,0)) (Ω (e,1)) :=
    componentImages_disjoint Δ F (fun h => hNe (congrArg α h))
  have hU : IsClosed U := isClosed_closure.preimage continuous_subtype_val
  have hV : IsClosed V₀ := isClosed_closure.preimage continuous_subtype_val
  have hCover : U ∪ V₀ = univ := by
    apply eq_univ_of_forall
    intro p
    have hp : p.val ∈ Ω (e,0) ∪ Ω (e,1) ∪ cuffLoop e := hWhole ▸ p.property
    rcases hp with (h | h) | h
    · exact Or.inl (subset_closure h)
    · exact Or.inr (subset_closure h)
    · exact Or.inl (hContains 0 h)
  have hSeam (p : W e) : p ∈ U ∩ V₀ ↔ p.val ∈ cuffLoop e := by
    constructor
    · rintro ⟨hpU,hpV⟩
      have hp : p.val ∈ Ω (e,0) ∪ Ω (e,1) ∪ cuffLoop e := hWhole ▸ p.property
      rcases hp with (h | h) | h
      · obtain ⟨x,hx,hV'⟩ := mem_closure_iff_nhds.mp hpV (Ω (e,0))
          ((componentImage_open Δ F (V (e,0))).mem_nhds h)
        exact (Set.disjoint_left.mp hApart hx hV').elim
      · obtain ⟨x,hx,hU'⟩ := mem_closure_iff_nhds.mp hpU (Ω (e,1))
          ((componentImage_open Δ F (V (e,1))).mem_nhds h)
        exact (Set.disjoint_left.mp hApart hU' hx).elim
      · exact h
    · exact fun h => ⟨hContains 0 h,hContains 1 h⟩
  have hE₀' (p : U) : p.val ∈ V₀ ↔ ‖(E₀ p).val‖ = 1 :=
    (show p.val ∈ V₀ ↔ p.val ∈ U ∩ V₀ from
      ⟨fun h => ⟨p.property,h⟩,And.right⟩).trans ((hSeam p.val).trans (hE₀ p))
  have hE₁' (p : V₀) : p.val ∈ U ↔ ‖(E₁ p).val‖ = 1 :=
    (show p.val ∈ U ↔ p.val ∈ U ∩ V₀ from
      ⟨fun h => ⟨h,p.property⟩,And.left⟩).trans ((hSeam p.val).trans (hE₁ p))
  obtain ⟨E,J₀,J₁,hE,hI0,hI1,hO0,hO1,hRead₀,hRead₁⟩ :=
    retained_pants_seam_gluing_with_marked_readout U V₀ hU hV hCover E₀ E₁ hE₀' hE₁'
  exact ⟨E,J₀,J₁,fun p => (hSeam p).symm.trans (hE p),hI0,hI1,hO0,hO1,hRead₀,hRead₁⟩

/-- The normalized four-ended chart reads both retained shores and
all four of their original marked compact-core ends. -/
theorem actual_ordered_cuff_normalized_seam_chart_with_end_readout
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3) :
    ∃ (E : (W e) ≃ₜ fourEndedUnitPlane) (E₀ : (shore (e,0)) ≃ₜ TwicePuncturedDisk)
      (E₁ : (shore (e,1)) ≃ₜ TwicePuncturedDisk) (J₀ J₁ : ℂ ≃ₜ ℂ),
      (∀ p : W e, p.val ∈ cuffLoop e ↔ ‖(E p).val‖ = 1) ∧
      orderedPantsShoreEndReadout Δ κ hi hs hd hf β ι e 0 E₀ ∧
      orderedPantsShoreEndReadout Δ κ hi hs hd hf β ι e 1 E₁ ∧
      J₀ (1/2) = 2/3 ∧ J₀ (-(1/2)) = -2/3 ∧
      J₁ (1/2) = 0 ∧ J₁ (-(1/2)) = 1/2 ∧
      (∀ p : (shore (e,0)), (E p.val).val = J₀ (E₀ p).val) ∧
      ∀ p : (shore (e,1)), (E p.val).val = (‖J₁ (E₁ p).val‖⁻¹)^2 • J₁ (E₁ p).val := by
  obtain ⟨E₀,hE₀,hM₀⟩ := actual_ordered_pants_shore_chart_with_end_coordinates Δ κ hi hs hd hf β ι
    e hOmit hNe hPants 0
  obtain ⟨E₁,hE₁,hM₁⟩ := actual_ordered_pants_shore_chart_with_end_coordinates Δ κ hi hs hd hf β ι
    e hOmit hNe hPants 1
  obtain ⟨E,J₀,J₁,hE,hI0,hI1,hO0,hO1,hRead₀,hRead₁⟩ :=
    actual_ordered_cuff_normalized_seam_chart_from_shores Δ κ hi hs hd hf β ι e hOmit hNe E₀ E₁ hE₀ hE₁
  exact ⟨E,E₀,E₁,J₀,J₁,hE,hM₀,hM₁,hI0,hI1,hO0,hO1,hRead₀,hRead₁⟩

/-- The actual opened chamber is the four-ended plane with the given
whole primitive cuff exactly its unit circle. -/
theorem actual_ordered_cuff_normalized_seam_chart
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3) :
    ∃ E : (W e) ≃ₜ fourEndedUnitPlane,
      ∀ p : (W e), p.val ∈ cuffLoop e ↔ ‖(E p).val‖ = 1 := by
  obtain ⟨E,_,_,_,_,hE,_,_,_,_,_,_,_,_⟩ :=
    actual_ordered_cuff_normalized_seam_chart_with_end_readout Δ κ hi hs hd hf β ι e hOmit hNe hPants
  exact ⟨E,hE⟩

open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive (mapLoop)
open WP.V5.Local.ConformalWitness.IntersectionCandidate WP.V5.Local.ConformalWitness.ActualCrossing

/-- The actual original cuff between two different pants admits a
simple replacement loop wholly within the actual opened chamber, with
exactly two genuine transverse intersections with that original cuff. -/
theorem actual_ordered_cuff_two_crossing_competitor
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3) :
    ∃ g : ClosedLoop (OrbitSurface Δ), g.Simple ∧ g.trace ⊆ (W e) ∧
      ∃ p q, p ≠ q ∧ cuffLoop e ∩ g.trace = {p,q} ∧
        CrossAt (cuffLoop e) g.trace p ∧ CrossAt (cuffLoop e) g.trace q := by
  obtain ⟨E,hE⟩ := actual_ordered_cuff_normalized_seam_chart Δ κ hi hs hd hf β ι e hOmit hNe hPants
  let H₀ := E.trans unitFourPuncturePlaneHomeomorph
  let H : fourPuncturePlane → OrbitSurface Δ := Subtype.val ∘ H₀.symm
  have hOpen : IsOpen (W e) := componentImage_open Δ K _
  have hHO : IsOpenEmbedding H := hOpen.isOpenEmbedding_subtypeVal.comp H₀.symm.isOpenEmbedding
  let hH : C(fourPuncturePlane,OrbitSurface Δ) := ⟨H,hHO.continuous⟩
  obtain ⟨f,g,_,hg,p,q,hneq,hMeet,hp,hq,hLeft,_⟩ := four_puncture_simple_loops_two_crossings
  have hCuff : cuffLoop e ⊆ (W e) := by
    rw [native_ordered_single_cuff_chamber_decomposition Δ κ hi hs hd hf β ι e hOmit]
    exact subset_union_right
  have hOld : H '' f.trace = cuffLoop e := by
    rw [hLeft]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      apply (hE (H₀.symm y)).mpr
      apply (unitFourPuncturePlaneHomeomorph_seam _).mpr
      change (H₀ (H₀.symm y)).val ∈ leftFourPunctureCircle
      rwa [H₀.apply_symm_apply]
    · intro hx
      let y : (W e) := ⟨x,hCuff hx⟩
      refine ⟨H₀ y,?_,?_⟩
      · exact (unitFourPuncturePlaneHomeomorph_seam (E y)).mp ((hE y).mp hx)
      · change (H₀.symm (H₀ y)).val = _
        rw [H₀.symm_apply_apply]
  have hNew : (mapLoop hH g).trace = H '' g.trace := by
    simp only [ClosedLoop.trace,mapLoop,ContinuousMap.coe_comp,← range_comp]
    rfl
  have hInside : (mapLoop hH g).trace ⊆ (W e) := by
    rw [hNew]
    intro x hx
    obtain ⟨y,_,rfl⟩ := hx
    exact (H₀.symm y).property
  refine ⟨mapLoop hH g,fun _ hs₀ _ hs₁ he => hg hs₀ hs₁ (hHO.injective he),hInside,
    H p,H q,hHO.injective.ne hneq,?_,?_,?_⟩ <;> rw [← hOld,hNew]
  · rw [← image_inter hHO.injective,hMeet,image_pair]
  · exact crossAt_openEmbedding H hHO f.trace g.trace p hp
  · exact crossAt_openEmbedding H hHO f.trace g.trace q hq

#print axioms actual_ordered_pants_shore_chart_with_end_limits
#print axioms actual_ordered_pants_shore_chart_with_end_coordinates
#print axioms actual_ordered_pants_shore_chart
#print axioms actual_ordered_cuff_normalized_seam_chart_from_shores
#print axioms actual_ordered_cuff_normalized_seam_chart_with_end_readout
#print axioms actual_ordered_cuff_normalized_seam_chart
#print axioms actual_ordered_cuff_two_crossing_competitor

end WP.V5.BoundaryRelabelProposal
