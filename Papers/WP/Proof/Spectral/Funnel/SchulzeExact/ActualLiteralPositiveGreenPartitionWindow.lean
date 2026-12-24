import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualUniformPositiveWaistBand
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompactBandParabolicSeparation
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualStandardPositiveGreenPartition
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualDeepCuspGreenCutoff
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualAttachedStandardWaistSaturation
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPositiveMarkedEndReadout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompleteStableEndCutoff
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPositiveCoreTopology
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualExtendedWaistEnd
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualWaistRadialPlateaus
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalOrdinaryGreenNesting
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalPositiveMarkedGreenNesting
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualShortMarkedOuterCutoffs
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualStandardMarkedOuterCutoffs

/-! The complete three original positive ends have one exact physical
localization on a compact neighborhood of every positive waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric MeasureTheory Function Filter
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Stage1 WP.V5.Stage1.PantsGeneratingPair WP.V5.Stage1.CompactCoreBoundary
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Spectral.PrimitiveBlocks
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification CyclicCoordinates
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open scoped UpperHalfPlane MatrixGroups NNReal ContDiff Topology BigOperators

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

/-- One original positive slice of the fixed physical partition. -/
structure ActualLiteralPositiveGreenPartition (s : ℝ≥0) (hs : 0 < s.val) (A B e m : ℝ) where
  core : OrbitSurface (sourceGroup s) → ℝ
  ends : Fin 3 → OrbitSurface (sourceGroup s) → ℝ
  waistRegion : Set ℍ
  continuousCore : Continuous core
  compactCore : HasCompactSupport core
  continuousEnds : ∀ j, Continuous (ends j)
  smoothEnds : ∀ j, ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift (sourceGroup s)
    (fun q => (ends j q : ℂ))) UpperHalfPlane.upperHalfPlaneSet
  squarePartition : ∀ q, core q ^ 2 + ∑ j, ends j q ^ 2 = 1
  openEnd : ∀ j, IsOpen (actualPositiveGreenEndRegion s waistRegion j)
  supportEnd : ∀ j, tsupport (ends j) ⊆
    OrbitSurface.projection (sourceGroup s) '' actualPositiveGreenEndRegion s waistRegion j
  saturation : ∀ j (g : Subgroup.zpowers (actualPositiveGreenEndGenerator s j)) x,
    g • x ∈ actualPositiveGreenEndRegion s waistRegion j ↔
      x ∈ actualPositiveGreenEndRegion s waistRegion j
  fibres : ∀ (j : Fin 3), ∀ x ∈ actualPositiveGreenEndRegion s waistRegion j,
    ∀ y ∈ actualPositiveGreenEndRegion s waistRegion j,
      OrbitSurface.projection (sourceGroup s) x = OrbitSurface.projection (sourceGroup s) y →
      ∃ g : Subgroup.zpowers (actualPositiveGreenEndGenerator s j), g • x = y
  ordinaryPlateaus : ∀ (i : Fin 2) (q : OrbitSurface (sourceGroup s)),
    q ∈ cuspClassRegionAt (sourceGroup s) e
      (Quotient.mk (parabolicCuspSetoid (sourceGroup s)) (originalOrdinaryCuspPrimitive s i)) →
    ends i.castSucc q = 1
  ordinaryReadout : ∀ (i : Fin 2) (y : ℍ),
    actualGreenEndCutoffLift (actualPositiveGreenEndRegion s waistRegion i.castSucc)
      (ends i.castSucc) (originalOrdinaryCuspFrame s i • y) =
    physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e) y.im
  markedReadout : ∀ a t : ℝ,
    actualGreenEndCutoffLift waistRegion (ends (Fin.last 2))
      (literalPositivePinchingPoint s.val hs a t) = physicalEndExteriorCutoff (-A) (-B) (-a)
  markedExterior : ∀ x ∉ coreDomain (sourceParabolicAtWaist s.val hs).val.group,
    ends (Fin.last 2) (OrbitSurface.projection (sourceGroup s) x) = 1
  coreInside : ∀ x : ℍ, core (OrbitSurface.projection (sourceGroup s) x) ≠ 0 →
    x ∈ coreDomain (sourceParabolicAtWaist s.val hs).val.group
  initialReadout : ∀ r w : ℝ, 1 < r → 1 < w → ∃ comp : Fin 3 → ℝ,
    OriginalPhysicalGreenInitialTraceReadout literalNormalSourceFamily s r w
      (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)) core
      (actualPositiveGreenMarkedDiagonal s waistRegion ends r w) comp ∧
    let W := signedAreaGreenComplementWeight (-A) (-B)
    let Z := unitCuspGreenComplementWeight (uniformHeight m) (uniformHeight e)
    let C := (uniformHeight e)⁻¹
    (∑ j, comp j) = (physicalTotalCyclicGreenTail s B C W Z (r : ℂ) -
      physicalTotalCyclicGreenTail s B C W Z (w : ℂ)).re

private theorem actual_marked_axis_range_congr {g h : SL(2, ℝ)} (he : g = h)
    (hg : 2 < |Matrix.trace g.val|) (hh : 2 < |Matrix.trace h.val|) :
    range (hyperbolicAxis g hg) = range (hyperbolicAxis h hh) := by
  subst h
  rfl

set_option maxHeartbeats 2000000 in
-- Both attached collars use the same original cutoff and cyclic readouts.
private theorem actual_literal_positive_green_partition_of_embedded_end
    (s : ℝ≥0) (hs : 0 < s.val) (A B d e m : ℝ) (hB : 0 < B) (hBA : B < A)
    (he : 0 < e) (hem : e < m) (hmd : m < d) (hdQ : d ≤ 1 / 4)
    [Fintype (ParabolicCuspClass (sourceGroup s))]
    (hCard : Nat.card (ParabolicCuspClass (sourceGroup s)) = 2)
    (C : Set ℍ) (hC : C = coreDomain (sourceParabolicAtWaist s.val hs).val.group)
    (hInv : Invariant (sourceGroup s) C) (hc : IsClosed C) (hConv : GeodesicallyConvex C)
    (hGeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary (sourceGroup s) C)) = 1)
    (hγ : 2 < |Matrix.trace ((originalWordEquiv s (markedUnitBlock true) : sourceGroup s) :
      SL(2, ℝ)).val|)
    (hPrim : ∀ g : sourceGroup s, ∀ k : ℕ,
      2 ≤ k → g ^ k ≠ originalWordEquiv s (markedUnitBlock true))
    (hLen : translationLength ((originalWordEquiv s (markedUnitBlock true) : sourceGroup s) :
      SL(2, ℝ)) = s.val)
    (i : BoundaryWall C)
    (hi : range (hyperbolicAxis (originalWordEquiv s (markedUnitBlock true)) hγ) = i.val)
    (V : Set ℍ) (hV : IsOpen V) (hWallIn : wallOutside C o ho i ⊆ V)
    (hVSat : ∀ h : Subgroup.zpowers (originalWordEquiv s (markedUnitBlock true)),
      ∀ x, h • x ∈ V ↔ x ∈ V)
    (hVFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection (sourceGroup s) x =
      OrbitSurface.projection (sourceGroup s) y →
      ∃ h : Subgroup.zpowers (originalWordEquiv s (markedUnitBlock true)), h • x = y)
    (θ : OrbitSurface (sourceGroup s) → ℝ)
    (χ : Option (ParabolicCuspClass (sourceGroup s)) → OrbitSurface (sourceGroup s) → ℝ)
    (k : ℝ) (hk : |k| = translationLength ((originalWordEquiv s (markedUnitBlock true) :
      sourceGroup s) : SL(2, ℝ))) (hθ : Continuous θ) (hθK : HasCompactSupport θ)
    (hχ : ∀ j, Continuous (χ j) ∧ tsupport (χ j) ⊆
      j.elim (OrbitSurface.projection (sourceGroup s) '' V) (cuspClassRegionAt (sourceGroup s) d) ∧
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift (sourceGroup s) (fun q => (χ j q : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet)
    (hMark : ∀ x ∈ V, χ none (OrbitSurface.projection (sourceGroup s) x) =
      physicalEndExteriorCutoff (-A) (-B)
        (k * (coordinates (originalWordEquiv s (markedUnitBlock true)) hγ x).1))
    (hOrd : ∀ j x, x ∈ displacementRegion (cuspClassPrimitive (sourceGroup s) j).val d →
      χ (some j) (OrbitSurface.projection (sourceGroup s) x) =
        physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e)
          ((classUnitFrame (sourceGroup s) j)⁻¹ • x).im)
    (hPlateau : ∀ j q, q ∈ cuspClassRegionAt (sourceGroup s) e j → χ (some j) q = 1)
    (hSq : ∀ q, θ q ^ 2 + ∑ j, χ j q ^ 2 = 1)
    (hSide : ∀ x : ℍ, x ∈ wallOutside C o ho i ↔
      0 < k * (coordinates (originalWordEquiv s (markedUnitBlock true)) hγ x).1)
    (hOff : ∀ x ∉ V,
      k * (coordinates (originalWordEquiv s (markedUnitBlock true)) hγ x).1 ≤ -A) :
    ∃ P : ActualLiteralPositiveGreenPartition s hs A B e m, P.waistRegion = V := by
  classical
  let Γ := sourceGroup s
  let γ := originalWordEquiv s (markedUnitBlock true)
  have hγEq : (γ : SL(2, ℝ)) = literalPinchingMarkedWord s.val :=
    original_marked_pinching_word_readout s
  let E := actualPositiveGreenEndIndex s hCard
  let jlast := Fin.last 2
  have hELast : E jlast = none := actualPositiveGreenEndIndex_marked s hCard
  have hEFirst (i : Fin 2) : E i.castSucc = some
      (Quotient.mk (parabolicCuspSetoid Γ) (originalOrdinaryCuspPrimitive s i)) :=
    actualPositiveGreenEndIndex_ordinary s hCard i
  have hOrdQ : ∀ j x, x ∈ displacementRegion (cuspClassPrimitive Γ j).val (1 / 4) →
      χ (some j) (OrbitSurface.projection Γ x) = physicalEndExteriorCutoff (uniformHeight m)
        (uniformHeight e) ((classUnitFrame Γ j)⁻¹ • x).im := by
    intro j
    exact actual_deep_cusp_green_cutoff_on_quarter Γ j d m e he hem hmd hdQ
      (χ (some j)) (hχ (some j)).2.1 (hOrd j)
  have hSupport (j : Option (ParabolicCuspClass Γ)) :
      tsupport (χ j) ⊆ j.elim (OrbitSurface.projection Γ '' V) (cuspClassRegionAt Γ (1/4)) := by
    cases j with
    | none => exact (hχ none).2.1
    | some j =>
      apply (hχ (some j)).2.1.trans
      change cuspClassRegionAt Γ d j ⊆ cuspClassRegionAt Γ (1 / 4) j
      rw [cuspClassRegionAt_representative,cuspClassRegionAt_representative]
      apply image_mono
      intro x hx
      exact hx.trans_le (mul_le_mul_of_nonneg_left hdQ (by norm_num))
  have hEndOpen (j : Fin 3) : IsOpen (actualPositiveGreenEndRegion s V j) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact hV
    · simpa only [actualPositiveGreenEndRegion,Fin.lastCases_castSucc] using
        isOpen_displacementRegion (originalOrdinaryCuspPrimitive s i).val (1 / 4)
  have hEndSupport (j : Fin 3) : tsupport (χ (E j)) ⊆
      OrbitSurface.projection Γ '' actualPositiveGreenEndRegion s V j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [show E (Fin.last 2) = none from hELast]
      exact hSupport none
    · rw [hEFirst i,actualPositiveGreenEndRegion,Fin.lastCases_castSucc]
      exact (hSupport _).trans (actual_original_ordinary_green_region s i (1/4)).subset
  have hOrdSat (i : Fin 2) :
      let g := (originalOrdinaryCuspPrimitive s i).val
      ∀ (h : Subgroup.zpowers g) x,
        h • x ∈ displacementRegion g (1 / 4) ↔ x ∈ displacementRegion g (1 / 4) := by
    intro g h x
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp h.property
    change ((h : Γ) : SL(2, ℝ)) • x ∈ displacementRegion g (1/4) ↔ _
    rw [← hn,Subgroup.coe_zpow]
    exact zpow_mem_displacementRegion g (1/4) n x
  have hEndSat (j : Fin 3) : ∀ (g : Subgroup.zpowers (actualPositiveGreenEndGenerator s j)) x,
      g • x ∈ actualPositiveGreenEndRegion s V j ↔ x ∈ actualPositiveGreenEndRegion s V j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact hVSat
    · fin_cases i
      · exact hOrdSat 0
      · exact hOrdSat 1
  have hEndFibre (j : Fin 3) : ∀ x ∈ actualPositiveGreenEndRegion s V j,
      ∀ y ∈ actualPositiveGreenEndRegion s V j,
        OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
        ∃ h : Subgroup.zpowers (actualPositiveGreenEndGenerator s j), h • x = y := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact hVFibre
    · fin_cases i
      · exact original_parabolic_displacement_cutout_fibres (originalOrdinaryCuspPrimitive s 0).val
          (originalOrdinaryCuspPrimitive s 0).property (1 / 4) le_rfl
      · exact original_parabolic_displacement_cutout_fibres (originalOrdinaryCuspPrimitive s 1).val
          (originalOrdinaryCuspPrimitive s 1).property (1 / 4) le_rfl
  have hExterior (x : ℍ) (hxC : x ∉ C) : χ none (OrbitSurface.projection Γ x) = 1 := by
    have hxQ : OrbitSurface.projection Γ x ∉ imageDomain Γ C := by
      change x ∉ OrbitSurface.projection Γ ⁻¹' imageDomain Γ C
      rwa [preimage_imageDomain Γ C hInv]
    have hxW : OrbitSurface.projection Γ x ∈ OrbitSurface.projection Γ '' wallOutside C o ho i := by
      rw [image_wallOutside_eq_of_single_core_boundary Γ C hInv hc hConv hGeo o ho hOne i]
      exact hxQ
    obtain ⟨y,hy,hyQ⟩ := hxW
    have hCut := hMark y (hWallIn hy)
    have hRight := (physical_end_cutoffs_right (neg_lt_neg hBA)
      ((neg_neg_of_pos hB).le.trans ((hSide y).mp hy).le)).1
    rwa [hRight,hyQ] at hCut
  refine ⟨{ core := θ, ends := χ ∘ E, waistRegion := V, continuousCore := hθ, compactCore := hθK,
             continuousEnds := fun j => (hχ (E j)).1, smoothEnds := fun j => (hχ (E j)).2.2,
             squarePartition := ?_, openEnd := hEndOpen, supportEnd := hEndSupport,
             saturation := hEndSat, fibres := hEndFibre, ordinaryPlateaus := ?_,
             ordinaryReadout := ?_, markedReadout := ?_, markedExterior := ?_, coreInside := ?_,
             initialReadout := ?_ },rfl⟩
  · intro q
    change θ q ^ 2 + ∑ j, χ (E j) q ^ 2 = 1
    rw [E.sum_comp (fun j => χ j q ^ 2)]
    exact hSq q
  · intro i q hq
    change χ (E i.castSucc) q = 1
    rw [hEFirst i]
    exact hPlateau _ q hq
  · intro i y
    rw [actualPositiveGreenEndRegion,Fin.lastCases_castSucc,Function.comp_apply,hEFirst i]
    apply actual_ordinary_green_cutoff_complete_stable_height s i (1/4) (by norm_num)
    · exact hOrdQ _
    · intro b hb
      have hmQ := hmd.trans_le hdQ
      have h₁ : uniformHeight (1/4) ≤ uniformHeight m := by
        unfold uniformHeight
        exact (one_div_lt_one_div_of_lt (mul_pos (by norm_num)
          (Real.sinh_pos_iff.mpr (he.trans hem)))
          (mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr hmQ) (by norm_num))).le
      have h₂ : uniformHeight m < uniformHeight e := by
        unfold uniformHeight
        exact one_div_lt_one_div_of_lt (by positivity)
          (mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr hem) (by norm_num))
      exact (physical_end_cutoffs_left h₂ (hb.trans h₁)).1
  · intro a t'
    change actualGreenEndCutoffLift V (χ (E (Fin.last 2)))
      (literalPositivePinchingPoint s.val hs a t') = _
    rw [hELast]
    exact actual_positive_marked_cutoff_complete_of_native_region s hs C hConv hInv o ho i γ hγ
      hγEq hi k (hk.trans hLen) hSide V (χ none) (physicalEndExteriorCutoff (-A) (-B)) hMark
      (fun x hx => (physical_end_cutoffs_left (neg_lt_neg hBA) (hOff x hx)).1) a t'
  · intro x hx
    change χ (E (Fin.last 2)) (OrbitSurface.projection Γ x) = 1
    rw [hELast]
    exact hExterior x (by rwa [hC])
  · intro x hx
    rw [← hC]
    by_contra hxC
    have hCut := hExterior x hxC
    have hSum := hSq (OrbitSurface.projection Γ x)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (none : Option (ParabolicCuspClass Γ))),hCut,
      one_pow] at hSum
    have hNonneg : 0 ≤ ∑ j ∈ (Finset.univ.erase (none : Option (ParabolicCuspClass Γ))),
        χ j (OrbitSurface.projection Γ x) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact hx (by nlinarith [sq_nonneg (θ (OrbitSurface.projection Γ x))])
  · intro r w hr hw
    exact actual_positive_green_initial_readout_marked s (by exact ne_of_gt hs) hCard r w hr hw
      hγ hPrim hLen V hV hVSat hVFibre e m A B he hem (hmd.trans_le hdQ) hB hBA θ χ hθ hθK
      (fun j => (hχ j).1) hSupport hPlateau hSq k (hk.trans hLen) hMark hOff hOrdQ

/-- The original positive marked observer with the two exact nested
cutoffs needed for the physical end trace. -/
abbrev ActualPositiveMarkedGreenNesting (s : ℝ≥0) (hs : 0 < s.val) (A B e m : ℝ)
    (P : ActualLiteralPositiveGreenPartition s hs A B e m) (A₁ B₁ A₂ B₂ : ℝ) :=
  ActualNestedGreenEndCutoffs (sourceGroup s) P.waistRegion (P.ends (Fin.last 2))
    (fun x : ℝ × ℝ => literalPositivePinchingPoint s.val hs x.1 x.2) (fun x => -x.1)
    (-A₁) (-B₁) (-A₂) (-B₂)

set_option maxHeartbeats 2200000 in
-- The slice uses the original convex core, each actual cusp and the actual marked cyclic end.
private theorem actual_literal_positive_green_partition_of_band
    (s : ℝ≥0) (hs : 0 < s.val) (R A B d e m ε : ℝ) (hR : 0 ≤ R)
    (hCollar : R ≤ Real.arsinh (1 / Real.sinh (s.val / 2)))
    (hB : 0 < B) (hBA : B < A) (hA : A < s.val * Real.sinh R)
    (he : 0 < e) (hem : e < m) (hmd : m < d) (hdQ : d ≤ 1 / 4) (hε : 2 * d ≤ ε)
    (K : Set ℍ)
    (hLift : ∀ (hγ : 2 < |Matrix.trace (literalPinchingMarkedWord s.val).val|) (x : ℍ),
      infDist x (range (hyperbolicAxis (literalPinchingMarkedWord s.val) hγ)) ≤ R →
      OrbitSurface.projection (sourceGroup s) x ∈ OrbitSurface.projection (sourceGroup s) '' K)
    (hGap : ∀ x ∈ K, ∀ g : sourceGroup s, g ≠ 1 → ε ≤ dist x ((g : SL(2, ℝ)) • x))
    (A₁ B₁ A₂ B₂ : ℝ) (hAB₁ : A < B₁) (hBA₁ : B₁ < A₁) (hNest : A₁ < B₂)
    (hBA₂ : B₂ < A₂) (hA₂ : A₂ < s.val * Real.sinh R) :
    ∃ P : ActualLiteralPositiveGreenPartition s hs A B e m,
      Nonempty (ActualPositiveMarkedGreenNesting s hs A B e m P A₁ B₁ A₂ B₂) := by
  classical
  let t : Waist := ⟨s.val,hs⟩
  let Λ := sourceParabolicAtWaist s.val hs
  let Γ := sourceGroup s
  let C := coreDomain Λ.val.group
  let l := literalWaistLift t
  let γ := originalWordEquiv s (markedUnitBlock true)
  let : IsCancelSMul (Deck Λ) ℍ :=
    parabolicSurfaceGroup_free _ (source_waist_parameter_gt_two s.val hs)
  let : DiscreteTopology (Deck Λ) := Λ.property.1
  let hFG := sourceParabolicAtWaist_fg s.val hs
  let hNC := sourceParabolicAtWaist_noncyclic s.val hs
  have hGeo := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Λ) l hFG hNC
  obtain ⟨o,ho⟩ := hGeo.1
  have hInv : Invariant Γ C := FGCore.core_invariant (Deck Λ) l
  have hc := coreDomain_closed Λ.val.group
  have hConv := coreDomain_convex Λ.val.group
  have hBdry := core_boundary_compact (Deck Λ) l hFG hNC
  have hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤ := hGeo.2.2.1
  have hTop := literal_positive_core_exact_topological_type t
  have hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1 := hTop.2.2.2.2.2
  have hCard : Nat.card (ParabolicCuspClass Γ) = 2 := hTop.2.2.2.2.1
  let : Finite (ParabolicCuspClass Γ) := Nat.finite_of_card_ne_zero (by rw [hCard]; norm_num)
  let : Fintype (ParabolicCuspClass Γ) := Fintype.ofFinite _
  obtain ⟨hγ,i,hi,hPrim,hLen⟩ := exists_actual_marked_positive_waist_wall t
  change 2 < |Matrix.trace (γ : SL(2, ℝ)).val| at hγ
  change range (hyperbolicAxis γ hγ) = i.val at hi
  have hγEq : (γ : SL(2, ℝ)) = literalPinchingMarkedWord s.val :=
    original_marked_pinching_word_readout s
  let V := wallOutside C o ho i ∪ {x : ℍ | infDist x i.val < R}
  have hFit : R ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)) :=
    hLen.symm ▸ hCollar
  have hFit' : A < translationLength (γ : SL(2, ℝ)) * Real.sinh R := hLen.symm ▸ hA
  have hLift' (x : ℍ) (hx : infDist x i.val ≤ R) :
      OrbitSurface.projection Γ x ∈ OrbitSurface.projection Γ '' K := by
    have hHyp : 2 < |Matrix.trace (literalPinchingMarkedWord s.val).val| := hγEq ▸ hγ
    have hAxis : range (hyperbolicAxis (literalPinchingMarkedWord s.val) hHyp) = i.val := by
      exact (actual_marked_axis_range_congr hγEq hγ hHyp).symm.trans hi
    exact hLift hHyp x (hAxis.symm ▸ hx)
  have hd : 0 < d := he.trans (hem.trans hmd)
  have hDis := actual_compact_band_disjoint_parabolic_caps_of_displacement Γ C hInv hc hConv
    hGeo.2.1 o ho hOne hBdry hArea i R hR K ε d hd hε hLift' hGap
  obtain ⟨θ,χ,k,hk,hθ,hθK,_,hχ,hMark,hOrd,hPlateau,hSq,hSide,hOff⟩ :=
    exists_actual_standard_positive_green_partition Γ C hInv hc hConv hGeo.2.1 o ho hOne hBdry hArea
      γ hγ hPrim i hi R A B hFit hB hBA hFit' d m e he hem hmd hdQ hDis
  obtain ⟨hV,hVSat,hVFibre⟩ :=
    actual_attached_standard_waist_saturation_fibres Γ C hInv hc hConv hGeo.2.1
      o ho hOne γ hγ hPrim i hi R hFit
  obtain ⟨P,hP⟩ := actual_literal_positive_green_partition_of_embedded_end s hs A B d e m hB hBA
    he hem hmd hdQ hCard C rfl hInv hc hConv hGeo.2.1 o ho hOne hγ hPrim hLen i hi
    V hV subset_union_left hVSat hVFibre θ χ k hk hθ hθK hχ hMark hOrd hPlateau hSq hSide hOff
  obtain ⟨κ,X,k',⟨hκ,hκSupp,hκD⟩,⟨hX,hXSupp,hXD⟩,hk',hκR,hXR,hSide',hOff',_⟩ :=
    exists_actual_nested_standard_marked_green_cutoffs Γ C hInv hc hConv hGeo.2.1 o ho hOne
      γ hγ hPrim i hi R A₁ B₁ A₂ B₂ hFit
      ((hB.trans hBA).trans hAB₁) hBA₁ hNest hBA₂ (hLen.symm ▸ hA₂)
  have hPSupp : tsupport (P.ends (Fin.last 2)) ⊆ OrbitSurface.projection Γ '' P.waistRegion := by
    simpa only [actualPositiveGreenEndRegion,Fin.lastCases_last] using P.supportEnd (Fin.last 2)
  refine ⟨P,?_⟩
  unfold ActualPositiveMarkedGreenNesting
  rw [hP]
  exact actual_positive_marked_green_nesting_of_native_region s hs C hConv hInv o ho i γ hγ hγEq hi
    k' (hk'.trans hLen) hSide' V A B A₁ B₁ A₂ B₂ hBA hAB₁.le hBA₁ hNest.le hBA₂
    (P.ends (Fin.last 2)) κ X (hP ▸ hPSupp) (hP ▸ P.markedReadout)
    hκ hX hκSupp hXSupp hκD hXD hκR hXR hOff'

/-- Each positive parameter has a compact neighborhood with one
choice of the four original physical waist transition depths. -/
theorem exists_actual_literal_positive_green_nesting_window (s₀ : ℝ≥0) (hs₀ : 0 < s₀.val) :
    ∃ (T : Set ℝ≥0) (A B e m A₁ B₁ A₂ B₂ : ℝ),
      IsCompact T ∧ T ∈ 𝓝 s₀ ∧ 0 < B ∧ B < A ∧ 0 < e ∧ e < m ∧ m ≤ 1/16 ∧
      A < B₁ ∧ B₁ < A₁ ∧ A₁ < B₂ ∧ B₂ < A₂ ∧ ∀ s : T, ∃ hs : 0 < s.val.val,
        ∃ P : ActualLiteralPositiveGreenPartition s.val hs A B e m,
          Nonempty (ActualPositiveMarkedGreenNesting s.val hs A B e m P A₁ B₁ A₂ B₂) := by
  obtain ⟨T,K,R,A,B,ε,hT,hTN,_,hR,hB,hBA,hε,hBand⟩ :=
    exists_actual_uniform_positive_waist_band s₀ hs₀
  let d : ℝ := min (1/8) (ε/4)
  let m := d/2
  let e := m/2
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hdBound : d ≤ 1/8 := min_le_left _ _
  have hdQ : d ≤ 1/4 := hdBound.trans (by norm_num)
  have hmBound : m ≤ 1/16 := by dsimp only [m]; linarith
  have he : 0 < e := half_pos (half_pos hd)
  have hem : e < m := half_lt_self (half_pos hd)
  have hmd : m < d := half_lt_self hd
  have hdε : 2*d ≤ ε := by
    have h := min_le_right (1/8 : ℝ) (ε/4)
    dsimp only [d]
    linarith
  let f (s : ℝ≥0) : ℝ := s.val * Real.sinh R
  have hF : Continuous f := NNReal.continuous_coe.mul continuous_const
  obtain ⟨u,hu,hMin⟩ := hT.exists_isMinOn ⟨s₀,mem_of_mem_nhds hTN⟩ hF.continuousOn
  have hD : A < f u := (hBand ⟨u,hu⟩).2.2.1
  let δ := (f u - A) / 5
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let A₁ := A + 2 * δ
  let B₁ := A + δ
  let A₂ := A + 4 * δ
  let B₂ := A + 3 * δ
  have hAB₁ : A < B₁ := by dsimp only [B₁]; linarith
  have hBA₁ : B₁ < A₁ := by dsimp only [B₁,A₁]; linarith
  have hNest : A₁ < B₂ := by dsimp only [A₁,B₂]; linarith
  have hBA₂ : B₂ < A₂ := by dsimp only [B₂,A₂]; linarith
  have hEnd : A₂ < f u := by dsimp only [A₂,δ]; linarith
  refine ⟨T,A,B,e,m,A₁,B₁,A₂,B₂,hT,hTN,hB,hBA,he,hem,hmBound,hAB₁,hBA₁,hNest,hBA₂,?_⟩
  intro s
  obtain ⟨hs,hFit,hDepth,hLift,hGap⟩ := hBand s
  exact ⟨hs,actual_literal_positive_green_partition_of_band s.val hs R A B d e m ε hR.le
    hFit hB hBA hDepth he hem hmd hdQ hdε K hLift hGap A₁ B₁ A₂ B₂ hAB₁ hBA₁ hNest hBA₂
    (hEnd.trans_le (hMin s.property))⟩

/-- At every original positive waist there is a compact parameter window
with fixed physical marked and ordinary cutoffs on its actual surfaces. -/
theorem exists_actual_literal_positive_green_partition_window (s₀ : ℝ≥0) (hs₀ : 0 < s₀.val) :
    ∃ (T : Set ℝ≥0) (A B e m : ℝ), IsCompact T ∧ T ∈ 𝓝 s₀ ∧ 0 < B ∧ B < A ∧
      0 < e ∧ e < m ∧ m < 1/4 ∧ ∀ s : T, ∃ hs : 0 < s.val.val,
        Nonempty (ActualLiteralPositiveGreenPartition s.val hs A B e m) := by
  obtain ⟨T,A,B,e,m,_,_,_,_,hT,hTN,hB,hBA,he,hem,hm,_,_,_,_,hSlice⟩ :=
    exists_actual_literal_positive_green_nesting_window s₀ hs₀
  refine ⟨T,A,B,e,m,hT,hTN,hB,hBA,he,hem,hm.trans_lt (by norm_num),fun s => ?_⟩
  obtain ⟨hs,P,_⟩ := hSlice s
  exact ⟨hs,⟨P⟩⟩

set_option maxHeartbeats 1500000 in
-- The narrow literal displacement chart has the same original embedded end fibres.
/-- Near pinching the positive literal squares use the same fixed marked
signed transition levels as the original zero cusp. -/
theorem exists_actual_literal_short_positive_green_nesting (s : ℝ≥0) (hs : 0 < s.val)
    (hShort : s.val < 1 / 16) (e m : ℝ) (he : 0 < e) (hem : e < m) (hm : m < 1 / 4) :
    ∃ P : ActualLiteralPositiveGreenPartition s hs (1 / 32) (1 / 64) e m,
      Nonempty (ActualPositiveMarkedGreenNesting s hs (1 / 32) (1 / 64) e m P
        (3 / 32) (5 / 64) (5 / 32) (1 / 8)) := by
  classical
  let t : Waist := ⟨s.val,hs⟩
  let Λ := sourceParabolicAtWaist s.val hs
  let Γ := sourceGroup s
  let C := coreDomain Λ.val.group
  let l := literalWaistLift t
  let γ := originalWordEquiv s (markedUnitBlock true)
  let : IsCancelSMul (Deck Λ) ℍ :=
    parabolicSurfaceGroup_free _ (source_waist_parameter_gt_two s.val hs)
  let : DiscreteTopology (Deck Λ) := Λ.property.1
  let hFG := sourceParabolicAtWaist_fg s.val hs
  let hNC := sourceParabolicAtWaist_noncyclic s.val hs
  have hGeo := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Λ) l hFG hNC
  obtain ⟨o,ho⟩ := hGeo.1
  have hInv : Invariant Γ C := FGCore.core_invariant (Deck Λ) l
  have hc := coreDomain_closed Λ.val.group
  have hConv := coreDomain_convex Λ.val.group
  have hBdry := core_boundary_compact (Deck Λ) l hFG hNC
  have hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤ := hGeo.2.2.1
  have hTop := literal_positive_core_exact_topological_type t
  have hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1 := hTop.2.2.2.2.2
  have hCard : Nat.card (ParabolicCuspClass Γ) = 2 := hTop.2.2.2.2.1
  let : Finite (ParabolicCuspClass Γ) := Nat.finite_of_card_ne_zero (by rw [hCard]; norm_num)
  let : Fintype (ParabolicCuspClass Γ) := Fintype.ofFinite _
  obtain ⟨hγ,i,hi,hPrim,hLen⟩ := exists_actual_marked_positive_waist_wall t
  change 2 < |Matrix.trace (γ : SL(2, ℝ)).val| at hγ
  change range (hyperbolicAxis γ hγ) = i.val at hi
  let V := wallOutside C o ho i ∪ displacementRegion γ (1 / 4)
  have hV : IsOpen V := (isOpen_wallOutside C o ho i).union (isOpen_displacementRegion _ _)
  have hWallIn : wallOutside C o ho i ⊆ V := subset_union_left
  have hS (g : Subgroup.zpowers γ) (x : ℍ) : g • x ∈ V ↔ x ∈ V := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp g.property
    change ((g : Γ) : SL(2, ℝ)) • x ∈ V ↔ x ∈ V
    rw [← hn,Subgroup.coe_zpow]
    exact actual_extended_waist_end_saturated Γ C hInv hConv o ho γ hγ i hi (1 / 4) n x
  have hF := actual_zpowers_cutout_fibres γ V
    (actual_extended_waist_end_fibres Γ C hInv hc hConv hGeo.2.1 o ho hOne γ hγ hPrim i hi
      (1 / 4) le_rfl)
  have hLengthSmall : translationLength (γ : SL(2, ℝ)) < 1 / 16 := hLen.symm ▸ hShort
  obtain ⟨θ,χ,k,hk,hθ,hθK,_,hχ,hMark,hOrd,hPlateau,hSq,hSide,hOff⟩ :=
    exists_actual_positive_green_partition_oriented Γ C hInv hc hConv hGeo.2.1 o ho hOne
      hBdry hArea γ hγ hPrim i hi hLengthSmall e m he hem hm
  obtain ⟨P,hP⟩ := actual_literal_positive_green_partition_of_embedded_end s hs (1 / 32) (1 / 64)
    (1 / 4) e m (by norm_num) (by norm_num) he hem hm le_rfl hCard C rfl hInv hc hConv
    hGeo.2.1 o ho hOne hγ hPrim hLen i hi V hV hWallIn hS hF θ χ k hk hθ hθK hχ hMark
    hOrd hPlateau hSq hSide hOff
  obtain ⟨κ,X,k',⟨hκ,hκSupp,hκD⟩,⟨hX,hXSupp,hXD⟩,hk',hκR,hXR,hSide',hOff',_⟩ :=
    exists_actual_nested_short_marked_green_cutoffs Γ C hInv hc hConv hGeo.2.1 o ho hOne
      γ hγ hPrim i hi hLengthSmall
  have hPSupp : tsupport (P.ends (Fin.last 2)) ⊆ OrbitSurface.projection Γ '' P.waistRegion := by
    simpa only [actualPositiveGreenEndRegion,Fin.lastCases_last] using P.supportEnd (Fin.last 2)
  refine ⟨P,?_⟩
  unfold ActualPositiveMarkedGreenNesting
  rw [hP]
  exact actual_positive_marked_green_nesting_of_native_region s hs C hConv hInv o ho i γ hγ
    (original_marked_pinching_word_readout s) hi k' (hk'.trans hLen) hSide' V
    (1 / 32) (1 / 64) (3 / 32) (5 / 64) (5 / 32) (1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (P.ends (Fin.last 2)) κ X (hP ▸ hPSupp) (hP ▸ P.markedReadout)
    hκ hX hκSupp hXSupp hκD hXD hκR hXR hOff'

/-- The original short positive partition uses the same fixed signed
transition as the pinched cusp. -/
theorem exists_actual_literal_short_positive_green_partition (s : ℝ≥0) (hs : 0 < s.val)
    (hShort : s.val < 1 / 16) (e m : ℝ) (he : 0 < e) (hem : e < m) (hm : m < 1 / 4) :
    Nonempty (ActualLiteralPositiveGreenPartition s hs (1 / 32) (1 / 64) e m) := by
  obtain ⟨P,_⟩ := exists_actual_literal_short_positive_green_nesting s hs hShort e m he hem hm
  exact ⟨P⟩

/-- All positive points of one compact neighborhood of zero use exactly
its original marked signed levels and the same ordinary cutoff heights. -/
theorem exists_actual_literal_short_green_partition_window (e m : ℝ)
    (he : 0 < e) (hem : e < m) (hm : m < 1 / 4) :
    ∃ T : Set ℝ≥0, IsCompact T ∧ T ∈ 𝓝 (0 : ℝ≥0) ∧ ∀ s : T, ∀ hs : 0 < s.val.val,
      Nonempty (ActualLiteralPositiveGreenPartition s.val hs (1 / 32) (1 / 64) e m) := by
  let b : ℝ≥0 := ⟨1 / 32,by norm_num⟩
  let T := Icc (0 : ℝ≥0) b
  have hMem : T ∈ 𝓝 (0 : ℝ≥0) := by
    apply mem_of_superset (Iio_mem_nhds (show 0 < b by change 0 < (1 / 32 : ℝ); norm_num))
    exact fun s hs => ⟨zero_le,hs.le⟩
  refine ⟨T,isCompact_Icc,hMem,fun s hs => ?_⟩
  have hUpper : s.val.val ≤ (1 / 32 : ℝ) := s.property.2
  exact exists_actual_literal_short_positive_green_partition s.val hs
    (hUpper.trans_lt (by norm_num)) e m he hem hm

end WP.V5.Spectral.SchulzeExact
