import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspFamiliesTerminal
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAxialAfterCuspPlacement

/-! Combine the original cusp and original axial placement blocks.
Their local compression supports are pairwise disjoint in the actual surface. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ
local notation "X" => Space Γ C

omit [DiscreteTopology Δ] in
private theorem isCompact_original_primitive_trace (a : Classes.Primitive Γ) :
    IsCompact (Classes.trace Γ a) := by
  let raw := Classes.representative Γ a
  let γ := (deckEquiv Γ).symm raw.deck
  have hRaw : raw.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply raw.deck).symm
  let hγ := representedAxis_hyperbolic Γ raw γ hRaw
  have hAxis : π '' range (hyperbolicAxis γ hγ) = Classes.trace Γ a :=
    congrArg (fun A : Set ℍ => π '' A) (representedAxis_range_eq Γ raw γ hγ hRaw).symm
  let ell := translationLength (γ : SL(2, ℝ))
  let q (t : ℝ) := π (hyperbolicAxis γ hγ t)
  have hPer : Periodic q ell := by
    intro t
    change π (hyperbolicAxis γ hγ (t + ell)) = π (hyperbolicAxis γ hγ t)
    rw [← hyperbolicAxis_translates γ hγ]
    exact OrbitSurface.projection_smul Γ γ _
  rw [← hAxis, ← range_comp]
  change IsCompact (range q)
  rw [← hPer.image_Icc (translationLength_pos γ hγ) 0]
  exact isCompact_Icc.image ((OrbitSurface.continuous_projection Γ).comp
    (isometry_hyperbolicAxis γ hγ).continuous)

set_option maxHeartbeats 3000000 in
-- Establish the common initial covering lift and compare all dependent support indices.
include hs hd hz in
/-- Reuse the actual original axial and cusp data in one compact initial
motion. The subsequent supports are separated across all original classes. -/
theorem exists_actual_original_axial_cusp_terminal_blocks
    {na ma mc : ℕ} (nAx : Fin ma → ℕ) (hnAx : ∀ j, 0 < nAx j) (nCusp : Fin mc → ℕ)
    (idx : Fin na ≃ (Σ j : Fin ma, Fin (nAx j)))
    (fAx : Fin na → ClosedLoop X) (a : Fin ma → Classes.Primitive Γ) (ha : Injective a)
    (hAxSimple : ∀ i, (fAx i).Simple)
    (hAxSmooth : ∀ i, smoothClosedLoop Γ C (fAx i))
    (hAxInside : ∀ i, (fAx i).trace ⊆ relativeInterior Γ C)
    (hAxDis : Pairwise (fun i j => Disjoint (fAx i).trace (fAx j).trace))
    (hRep : ∀ j i, (primitiveLoop Γ (Classes.representative Γ (a j))).UnorientedFreelyHomotopic
      (closedPieceLoopInOrbit (fAx (idx.symm ⟨j,i⟩))))
    (fCusp : (j : Fin mc) → Fin (nCusp j) → ClosedLoop X)
    (c : Fin mc → ParabolicCuspClass Γ) (hc : Injective c)
    (q : (j : Fin mc) → Fin (nCusp j) → ℝ → ℍ)
    (reverse : (j : Fin mc) → Fin (nCusp j) → Bool)
    (hSmooth : ∀ j i, ContDiff ℝ ∞ (fun t => (q j i t : ℂ)))
    (hReg : ∀ j i t, deriv (fun t => (q j i t : ℂ)) t ≠ 0)
    (hSimple : ∀ j i, InjOn (π ∘ q j i) (Ico (0 : ℝ) 1))
    (hDeck : ∀ j i t, q j i (t + 1) = positiveCuspDeck Γ (c j) • q j i t)
    (hProj : ∀ j i (t : unitInterval),
      π (q j i (if reverse j i then -t.val else t.val)) = ((fCusp j i).map t).val)
    (hInside : ∀ j i t, π (q j i t) ∈ interior (imageDomain Γ C))
    (hDis : Pairwise (fun u v : (Σ j : Fin mc, Fin (nCusp j)) =>
      Disjoint (range (π ∘ q u.1 u.2)) (range (π ∘ q v.1 v.2))))
    (hAxCusp : ∀ j i l, Disjoint (range (π ∘ q j i)) (closedPieceLoopInOrbit (fAx l)).trace) :
    ∃ (M : CompactCutIsotopy Γ C)
      (Ax : ∀ j, AxialClassTerminalBlock (fun i => fAx (idx.symm ⟨j,i⟩)) (a j))
      (Cusp : ∀ j, CuspClassTerminalBlock (fCusp j)),
      (∀ j, (Ax j).initialMotion = M) ∧ (∀ j, (Cusp j).initialMotion = M) ∧
      (∀ k, Pairwise (fun j l => Disjoint ((Ax j).region k) ((Ax l).region k))) ∧
      (∀ k, Pairwise (fun j l => Disjoint ((Cusp j).region k) ((Cusp l).region k))) ∧
      ∀ k j l, Disjoint ((Ax j).region k) ((Cusp l).region k) := by
  let K := ⋃ j, Classes.trace Γ (a j)
  have hK : IsCompact K := isCompact_iUnion (fun j => isCompact_original_primitive_trace Δ F z (a j))
  let e₀ := finiteCutCuspDepth Δ F z hz / 2
  have he₀ : 0 < e₀ := half_pos (finiteCutCuspDepth_pos Δ F z hz)
  have hSmall : e₀ < 1 / 4 := by
    dsimp [e₀]
    linarith [finiteCutCuspDepth_lt_quarter Δ F z hz]
  obtain ⟨e,he,heMax,hAvoid⟩ :=
    exists_actual_closed_cusp_tails_disjoint_compact Γ c e₀ he₀ hSmall K hK
  obtain ⟨A,B,hCommon,hSupport,hCuspDis,hNew⟩ :=
    exists_actual_original_cusp_class_terminal_blocks_of_aligned Δ F z hz nCusp c hc fCusp
      e he heMax q reverse hSmooth hReg hSimple hDeck hProj hInside hDis
  let carrier := ⋃ j, closure (cuspClassRegionAt Γ e (c j))
  have hCarrier : IsClosed carrier := isClosed_iUnion_of_finite (fun _ => isClosed_closure)
  have hTailIn (j : Fin mc) : closure (cuspClassRegionAt Γ e (c j)) ⊆ carrier :=
    subset_iUnion (fun j : Fin mc => closure (cuspClassRegionAt Γ e (c j))) j
  let ι := Σ j : Fin mc, Fin (nCusp j)
  let γ (i : ι) := positiveCuspDeck Γ (c i.1)
  have hγ (i : ι) := positiveCuspDeck_primitive Γ (c i.1)
  let p (i : ι) (t : ℝ) := A.coverLift (1,q i.1 i.2 t)
  have hCont (i : ι) : Continuous (p i) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    exact (A.smooth_endpoint_coverLift _ (hSmooth i.1 i.2)).continuous
  have hPDeck (i : ι) (t : ℝ) : p i (t + 1) = γ i • p i t := by
    change A.coverLift (1,q i.1 i.2 (t + 1)) = _
    rw [hDeck, A.coverLift_smul]
  let g (i : ι) := closedLoop_of_periodic_lift (p i) (hCont i) (γ i) (hPDeck i)
  let L (i : ι) : C(unitInterval, ℍ) := ⟨fun t => p i t.val,
    (hCont i).comp continuous_subtype_val⟩
  have hEnd (i : ι) : L i 1 = (γ i : SL(2, ℝ)) • L i 0 := by
    change p i 1 = γ i • p i 0
    simpa only [zero_add] using hPDeck i 0
  have hNonNull (i : ι) : basedClass (g i) ≠ 1 :=
    WP.V5.Local.ConformalWitness.AnnulusTail.nonidentity_endpoint_basedClass_ne_one
      Γ (g i) (L i) rfl (γ i) (hEnd i) (hγ i).1
  have hTrace (i : ι) : range (π ∘ p i) = (g i).trace :=
    original_lift_projected_trace_eq (g i) (p i) (fun _ => rfl) (γ i) (hPDeck i)
  have hProjected (i : ι) : range (π ∘ p i) = A.map 1 '' range (π ∘ q i.1 i.2) := by
    rw [← range_comp]
    exact congrArg range (funext fun t => A.coverLift_projected 1 (q i.1 i.2 t))
  have hIn (i : ι) : (g i).trace ⊆ carrier := by
    rw [← hTrace]
    exact (hNew i.1 i.2).trans (hTailIn i.1)
  have hOld (i : ι) (j : Fin na) : Disjoint (g i).trace
      (A.map 1 '' (closedPieceLoopInOrbit (fAx j)).trace) := by
    rw [← hTrace, hProjected]
    exact disjoint_image_of_injective (A.map 1).injective (hAxCusp i.1 i.2 j)
  have hAxAvoid (j : Fin ma) : Disjoint (Classes.trace Γ (a j)) carrier := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨l, hl⟩ := mem_iUnion.mp hx'
    exact disjoint_left.mp (hAvoid l) hl (mem_iUnion.mpr ⟨j,hx⟩)
  obtain ⟨D,Ax,hAx,hAxRegion,hAxClear,hFix⟩ :=
    exists_actual_original_axial_class_terminal_blocks_preserving_companions Δ F hs hd z hz
      nAx hnAx idx fAx hAxSimple hAxSmooth hAxInside hAxDis a ha hRep A
      g hNonNull γ L (fun _ => rfl) hEnd
      (fun i => (hγ i).2.1) (fun i => (hγ i).1) carrier hCarrier hIn hAxAvoid hOld
  let Cusp (j : Fin mc) : CuspClassTerminalBlock (fCusp j) := {
    B j with
    initialMotion := A.followedBy D
    initial_endpoint := by
      intro i t
      rw [CompactCutIsotopy.coverLift_followedBy, ← hCommon j, (B j).initial_endpoint]
      apply hFix ⟨j,i⟩
      rw [← hTrace]
      refine ⟨if reverse j i then -t.val else t.val, ?_⟩
      change π (A.coverLift (1,q j i (if reverse j i then -t.val else t.val))) =
        π ((B j).frame i • ((B j).trace i).curvePoint ((B j).terminal 0 i) t.val)
      rw [← (B j).initial_endpoint, hCommon j, A.coverLift_projected, A.coverLift_projected,
        hProj, (B j).initial_projection]
    }
  refine ⟨A.followedBy D,Ax,Cusp,hAx,fun _ => rfl,hAxRegion,fun k j l hjl => hCuspDis hjl k,?_⟩
  intro k j l
  exact (hAxClear j k).mono_right ((hSupport l k).trans (hTailIn l))

end WP.Spectral.RelativeGeodesic
