import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualLiteralGreenPartitionNesting
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCommonMarkedGreenEnd

/-! The outer operators and the compact trace use one chosen partition
on the original surface at every waist of a literal window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.CoreCover WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.ActualFilledNormal WP.V5.Task2.CriticalMoving
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff BigOperators Topology

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

/-- All the readouts of one original finite Green localization, for
fixed cutoff levels shared across a parameter window. -/
structure ActualCompleteGreenWindowSlice (s : ℝ≥0) (A B e m A₁ B₁ A₂ B₂ : ℝ) where
  core : OrbitSurface (sourceGroup s) → ℝ
  ends : Fin 3 → OrbitSurface (sourceGroup s) → ℝ
  markedRegion : Set ℍ
  continuousCore : Continuous core
  continuousEnds : ∀ j, Continuous (ends j)
  smoothEnds : ∀ j, ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift (sourceGroup s)
    (fun q => (ends j q : ℂ))) UpperHalfPlane.upperHalfPlaneSet
  squarePartition : ∀ q, core q ^ 2 + ∑ j, ends j q ^ 2 = 1
  openEnd : ∀ j, IsOpen (actualPositiveGreenEndRegion s markedRegion j)
  supportEnd : ∀ j, tsupport (ends j) ⊆
    OrbitSurface.projection (sourceGroup s) '' actualPositiveGreenEndRegion s markedRegion j
  saturation : ∀ j (g : Subgroup.zpowers (actualPositiveGreenEndGenerator s j)) x,
    g • x ∈ actualPositiveGreenEndRegion s markedRegion j ↔
      x ∈ actualPositiveGreenEndRegion s markedRegion j
  fibres : ∀ j, ∀ x ∈ actualPositiveGreenEndRegion s markedRegion j,
    ∀ y ∈ actualPositiveGreenEndRegion s markedRegion j,
    OrbitSurface.projection (sourceGroup s) x = OrbitSurface.projection (sourceGroup s) y →
    ∃ g : Subgroup.zpowers (actualPositiveGreenEndGenerator s j), g • x = y
  ordinaryPlateau : ∀ (i : Fin 2) (q : OrbitSurface (sourceGroup s)),
    q ∈ cuspClassRegionAt (sourceGroup s) e
      (Quotient.mk (parabolicCuspSetoid (sourceGroup s)) (originalOrdinaryCuspPrimitive s i)) →
    ends i.castSucc q = 1
  ordinaryReadout : ∀ (i : Fin 2) (y : ℍ),
    actualGreenEndCutoffLift (displacementRegion (originalOrdinaryCuspPrimitive s i).val (1 / 4))
      (ends i.castSucc) (originalOrdinaryCuspFrame s i • y) =
    physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e) y.im
  markedReadoutPositive : ∀ (hs : 0 < s.val) (a t : ℝ),
    actualGreenEndCutoffLift markedRegion (ends (Fin.last 2))
      (literalPositivePinchingPoint s.val hs a t) = physicalEndExteriorCutoff (-A) (-B) (-a)
  markedReadoutZero : s = 0 → ∀ (a t : ℝ) (ha : 0 < a),
    actualGreenEndCutoffLift markedRegion (ends (Fin.last 2))
      (literalPinchingWorldPoint 0 a t le_rfl ha) = physicalEndExteriorCutoff (-A) (-B) (-a)
  markedExterior : ∀ (hs : 0 < s.val) x,
    x ∉ coreDomain (sourceParabolicAtWaist s.val hs).val.group →
    ends (Fin.last 2) (OrbitSurface.projection (sourceGroup s) x) = 1
  nestedOrdinary : ∀ i : Fin 2, Nonempty (ActualOrdinaryGreenNesting s i (ends i.castSucc))
  nestedMarkedPositive : ∀ hs : 0 < s.val,
    Nonempty (ActualNestedGreenEndCutoffs (sourceGroup s) markedRegion (ends (Fin.last 2))
      (fun x : ℝ × ℝ => literalPositivePinchingPoint s.val hs x.1 x.2) (fun x => -x.1)
      (-A₁) (-B₁) (-A₂) (-B₂))
  nestedMarkedZero : s = 0 →
    Nonempty (ActualNestedGreenEndCutoffs (sourceGroup s) markedRegion (ends (Fin.last 2))
      (fun x : {a : ℝ // 0 < a} × ℝ =>
        literalPinchingWorldPoint 0 x.1.val x.2 le_rfl x.1.property) (fun x => -x.1.val)
      (-A₁) (-B₁) (-A₂) (-B₂))
  initialReadout : ∀ r w : ℝ, 1 < r → 1 < w → ∃ comp : Fin 3 → ℝ,
    OriginalPhysicalGreenInitialTraceReadout literalNormalSourceFamily s r w
      (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)) core
      (actualPositiveGreenMarkedDiagonal s markedRegion ends r w) comp ∧
    let W := signedAreaGreenComplementWeight (-A) (-B)
    let Z := unitCuspGreenComplementWeight (uniformHeight m) (uniformHeight e)
    let D := (uniformHeight e)⁻¹
    (∑ j, comp j) = (physicalTotalCyclicGreenTail s B D W Z (r : ℂ) -
      physicalTotalCyclicGreenTail s B D W Z (w : ℂ)).re

/-- The original positive partition, with its own three pairs of
nested cutoffs, has all the common physical window readouts. -/
def actualCompleteGreenWindowSlicePositive (s : ℝ≥0) (hs : 0 < s.val) (A B e m A₁ B₁ A₂ B₂ : ℝ)
    (P : ActualLiteralPositiveGreenPartition s hs A B e m)
    (hMark : Nonempty (ActualPositiveMarkedGreenNesting s hs A B e m P A₁ B₁ A₂ B₂))
    (hOrd : ∀ i : Fin 2, Nonempty (ActualOrdinaryGreenNesting s i (P.ends i.castSucc))) :
    ActualCompleteGreenWindowSlice s A B e m A₁ B₁ A₂ B₂ where
  core := P.core
  ends := P.ends
  markedRegion := P.waistRegion
  continuousCore := P.continuousCore
  continuousEnds := P.continuousEnds
  smoothEnds := P.smoothEnds
  squarePartition := P.squarePartition
  openEnd := P.openEnd
  supportEnd := P.supportEnd
  saturation := P.saturation
  fibres := P.fibres
  ordinaryPlateau := P.ordinaryPlateaus
  ordinaryReadout := by
    intro i y
    simpa only [actualPositiveGreenEndRegion,Fin.lastCases_castSucc] using P.ordinaryReadout i y
  markedReadoutPositive := fun _ => P.markedReadout
  markedReadoutZero := fun h => (hs.ne' (congrArg Subtype.val h)).elim
  markedExterior := fun _ x => P.markedExterior x
  nestedOrdinary := hOrd
  nestedMarkedPositive := fun _ => hMark
  nestedMarkedZero := fun h => (hs.ne' (congrArg Subtype.val h)).elim
  initialReadout := P.initialReadout

/-- The actual pinched cusp, in the same Green indexing, has every
common physical window readout at the fixed short-waist levels. -/
theorem exists_actual_complete_green_window_slice_zero (e m : ℝ) (he : 0 < e) (hem : e < m)
    (hm : m ≤ 1 / 16) : Nonempty (ActualCompleteGreenWindowSlice 0 (1 / 32) (1 / 64) e m
      (3 / 32) (5 / 64) (5 / 32) (1 / 8)) := by
  obtain ⟨θ,χ,hθ,_,hχ,hSq,hOrdP,hOrd,hMark,hOrdN,hMarkN,hInit⟩ :=
    exists_actual_literal_zero_green_partition_nesting e m he hem hm
  let V := actualZeroGreenEndRegion (Fin.last 2)
  refine ⟨{
    core := θ
    ends := χ
    markedRegion := V
    continuousCore := hθ
    continuousEnds := fun j => (hχ j).1
    smoothEnds := fun j => (hχ j).2.2
    squarePartition := hSq
    openEnd := fun j => (actual_zero_green_end_geometry j).1
    supportEnd := ?_
    saturation := fun j => (actual_zero_green_end_geometry j).2.1
    fibres := fun j => (actual_zero_green_end_geometry j).2.2
    ordinaryPlateau := ?_
    ordinaryReadout := ?_
    markedReadoutPositive := ?_
    markedReadoutZero := fun _ => hMark
    markedExterior := ?_
    nestedOrdinary := hOrdN
    nestedMarkedPositive := ?_
    nestedMarkedZero := fun _ => hMarkN
    initialReadout := ?_ }⟩
  · intro j
    rw [actual_green_end_region_zero j]
    exact (hχ j).2.1
  · intro i q hq
    apply hOrdP i q
    rwa [actualZeroGreenEndIndex_ordinary i]
  · intro i y
    simpa only [actualZeroGreenEndRegion,originalEndpointCuspPrimitive,Fin.lastCases_castSucc] using
      hOrd i y
  · exact fun hs => (lt_irrefl (0 : ℝ) hs).elim
  · exact fun hs => (lt_irrefl (0 : ℝ) hs).elim
  · exact fun hs => (lt_irrefl (0 : ℝ) hs).elim
  · intro r w hr hw
    rw [actual_green_initial_marked_diagonal_zero]
    exact hInit r w hr hw

/-- All parameters in a genuine compact neighborhood of pinching,
including zero, have the exact same physical levels. -/
theorem exists_actual_complete_green_window_near_zero :
    ∃ S : Set ℝ≥0, IsCompact S ∧ S ∈ 𝓝 (0 : ℝ≥0) ∧
      ∀ s : S, Nonempty (ActualCompleteGreenWindowSlice s.val (1 / 32) (1 / 64) (1 / 128) (1 / 64)
        (3 / 32) (5 / 64) (5 / 32) (1 / 8)) := by
  obtain ⟨S,hS,hN,hCut⟩ := exists_actual_literal_short_green_partition_nesting_window
    (1 / 128) (1 / 64) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨S,hS,hN,?_⟩
  rintro ⟨s,hs⟩
  by_cases h0 : s = 0
  · subst s
    exact exists_actual_complete_green_window_slice_zero _ _
      (by norm_num) (by norm_num) (by norm_num)
  · have hp : 0 < s.val := NNReal.coe_pos.mpr (zero_lt_iff.mpr h0)
    obtain ⟨P,hMark,hOrd⟩ := hCut ⟨s,hs⟩ hp
    exact ⟨actualCompleteGreenWindowSlicePositive s hp _ _ _ _ _ _ _ _ P hMark hOrd⟩

/-- Every positive waist has a genuine compact neighborhood with all
of the same common physical window data. -/
theorem exists_actual_complete_green_window_of_positive (s₀ : ℝ≥0) (hs₀ : 0 < s₀.val) :
    ∃ (S : Set ℝ≥0) (A B e m A₁ B₁ A₂ B₂ : ℝ), IsCompact S ∧ S ∈ 𝓝 s₀ ∧
      0 < B ∧ B < A ∧ 0 < e ∧ e < m ∧ m ≤ 1/16 ∧ A < B₁ ∧ B₁ < A₁ ∧ A₁ < B₂ ∧ B₂ < A₂ ∧
      (∀ s : S, 0 < s.val.val) ∧
      ∀ s : S, Nonempty (ActualCompleteGreenWindowSlice s.val A B e m A₁ B₁ A₂ B₂) := by
  obtain ⟨T,A,B,e,m,A₁,B₁,A₂,B₂,hT,hTN,hB,hBA,he,hem,hm,hAB₁,hBA₁,hAB₂,hBA₂,hCut⟩ :=
    exists_actual_literal_positive_complete_green_nesting_window s₀ hs₀
  refine ⟨T,A,B,e,m,A₁,B₁,A₂,B₂,hT,hTN,hB,hBA,he,hem,hm,hAB₁,hBA₁,hAB₂,hBA₂,
    (fun s => by
      obtain ⟨hs,_⟩ := hCut s
      exact hs),?_⟩
  intro s
  obtain ⟨hs,P,hMark,hOrd⟩ := hCut s
  exact ⟨actualCompleteGreenWindowSlicePositive s.val hs A B e m A₁ B₁ A₂ B₂ P hMark hOrd⟩

end WP.V5.Spectral.SchulzeExact
