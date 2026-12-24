import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualLiteralPositiveGreenPartitionWindow
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualLiteralZeroGreenPartition
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalZeroMarkedGreenNesting

/-! The same literal partition, including the exact original Green
initial trace, supplies both outer cutoffs at each of its three ends. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps WP.V5.Task2.CriticalMoving
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff BigOperators Topology

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

/-- The two original ordinary slots of the positive literal partition
each have the required physical pair in their own exact marked frame. -/
theorem actual_literal_positive_ordinary_green_nesting (s : ℝ≥0) (hs : 0 < s.val)
    (A B e m : ℝ) (he : 0 < e) (hem : e < m) (hm : m ≤ 1 / 16)
    (P : ActualLiteralPositiveGreenPartition s hs A B e m) :
    ∀ i : Fin 2, Nonempty (ActualOrdinaryGreenNesting s i (P.ends i.castSucc)) := by
  intro i
  apply exists_actual_fixed_ordinary_green_nesting s i e m he hem hm (P.ends i.castSucc)
  · simpa only [actualPositiveGreenEndRegion,Fin.lastCases_castSucc] using P.supportEnd i.castSucc
  · simpa only [actualPositiveGreenEndRegion,Fin.lastCases_castSucc] using P.ordinaryReadout i

/-- At the original zero waist the compact observer and all three cusp
multipliers give the original initial trace, with their own outer pairs. -/
theorem exists_actual_literal_zero_green_partition_nesting (e m : ℝ) (he : 0 < e) (hem : e < m)
    (hm : m ≤ 1 / 16) :
    let Γ := sourceGroup 0
    ∃ (θ : OrbitSurface Γ → ℝ) (χ : Fin 3 → OrbitSurface Γ → ℝ),
      Continuous θ ∧ HasCompactSupport θ ∧
      (∀ j, Continuous (χ j) ∧
        tsupport (χ j) ⊆ OrbitSurface.projection Γ '' actualZeroGreenEndRegion j ∧
        ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (χ j q : ℂ)))
          UpperHalfPlane.upperHalfPlaneSet) ∧
      (∀ q, θ q ^ 2 + ∑ j, χ j q ^ 2 = 1) ∧
      (∀ (i : Fin 2) (q : OrbitSurface Γ),
        q ∈ cuspClassRegionAt Γ e (actualZeroGreenEndIndex i.castSucc) → χ i.castSucc q = 1) ∧
      (∀ (i : Fin 2) (y : ℍ),
        actualGreenEndCutoffLift (actualZeroGreenEndRegion i.castSucc)
          (χ i.castSucc) (originalOrdinaryCuspFrame 0 i • y) =
        physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e) y.im) ∧
      (∀ a t : ℝ, ∀ ha : 0 < a,
        actualGreenEndCutoffLift (actualZeroGreenEndRegion (Fin.last 2)) (χ (Fin.last 2))
          (literalPinchingWorldPoint 0 a t le_rfl ha) =
        physicalEndExteriorCutoff (-(1 / 32)) (-(1 / 64)) (-a)) ∧
      (∀ i : Fin 2, Nonempty (ActualOrdinaryGreenNesting 0 i (χ i.castSucc))) ∧
      Nonempty (ActualNestedGreenEndCutoffs Γ (actualZeroGreenEndRegion (Fin.last 2))
        (χ (Fin.last 2)) (fun x : {a : ℝ // 0 < a} × ℝ =>
          literalPinchingWorldPoint 0 x.1.val x.2 le_rfl x.1.property) (fun x => -x.1.val)
        (-(3 / 32)) (-(5 / 64)) (-(5 / 32)) (-(1 / 8))) ∧
      ∀ r w : ℝ, 1 < r → 1 < w → ∃ comp : Fin 3 → ℝ,
        OriginalPhysicalGreenInitialTraceReadout literalNormalSourceFamily 0 r w
          (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)) θ
          (actualZeroGreenMarkedDiagonal χ r w) comp ∧
        let C := (uniformHeight e)⁻¹
        let W := signedAreaGreenComplementWeight (-(1 / 32)) (-(1 / 64))
        let Z := unitCuspGreenComplementWeight (uniformHeight m) (uniformHeight e)
        (∑ j, comp j) = (physicalTotalCyclicGreenTail 0 (1 / 64) C W Z (r : ℂ) -
          physicalTotalCyclicGreenTail 0 (1 / 64) C W Z (w : ℂ)).re := by
  intro Γ
  obtain ⟨θ,χ,hθ,hθK,hχ,hSq,hOrdP,hOrd,hMark,hInit⟩ :=
    exists_actual_literal_zero_green_partition e m he hem (hm.trans_lt (by norm_num))
  refine ⟨θ,χ,hθ,hθK,hχ,hSq,hOrdP,hOrd,hMark,?_,?_,hInit⟩
  · intro i
    exact exists_actual_fixed_ordinary_green_nesting 0 i e m he hem hm (χ i.castSucc)
      (by simpa only [actualZeroGreenEndRegion,originalEndpointCuspPrimitive,Fin.lastCases_castSucc]
        using (hχ i.castSucc).2.1)
      (by simpa only [actualZeroGreenEndRegion,originalEndpointCuspPrimitive,Fin.lastCases_castSucc]
        using hOrd i)
  · unfold actualZeroGreenEndRegion originalEndpointCuspPrimitive
    rw [Fin.lastCases_last]
    exact exists_actual_original_zero_marked_green_nesting (χ (Fin.last 2))
      (by simpa only [actualZeroGreenEndRegion,originalEndpointCuspPrimitive,Fin.lastCases_last]
        using (hχ (Fin.last 2)).2.1)
      (fun x => by
        simpa only [actualZeroGreenEndRegion,originalEndpointCuspPrimitive,Fin.lastCases_last]
          using hMark x.1.val x.2 x.1.property)

/-- All positive points near zero use the original short charts and all
three fixed outer cutoffs in the same compact window as the zero cusp. -/
theorem exists_actual_literal_short_green_partition_nesting_window (e m : ℝ)
    (he : 0 < e) (hem : e < m) (hm : m ≤ 1 / 16) :
    ∃ T : Set ℝ≥0, IsCompact T ∧ T ∈ 𝓝 (0 : ℝ≥0) ∧ ∀ s : T, ∀ hs : 0 < s.val.val,
      ∃ P : ActualLiteralPositiveGreenPartition s.val hs (1 / 32) (1 / 64) e m,
        Nonempty (ActualPositiveMarkedGreenNesting s.val hs (1 / 32) (1 / 64) e m P
          (3 / 32) (5 / 64) (5 / 32) (1 / 8)) ∧
        ∀ i : Fin 2, Nonempty (ActualOrdinaryGreenNesting s.val i (P.ends i.castSucc)) := by
  let b : ℝ≥0 := ⟨1 / 32,by norm_num⟩
  let T := Icc (0 : ℝ≥0) b
  have hMem : T ∈ 𝓝 (0 : ℝ≥0) := by
    apply mem_of_superset (Iio_mem_nhds (show 0 < b by change 0 < (1 / 32 : ℝ); norm_num))
    exact fun s hs => ⟨zero_le,hs.le⟩
  refine ⟨T,isCompact_Icc,hMem,fun s hs => ?_⟩
  have hUpper : s.val.val ≤ (1 / 32 : ℝ) := s.property.2
  obtain ⟨P,hP⟩ := exists_actual_literal_short_positive_green_nesting s.val hs
    (hUpper.trans_lt (by norm_num)) e m he hem (hm.trans_lt (by norm_num))
  exact ⟨P,hP,actual_literal_positive_ordinary_green_nesting s.val hs _ _ e m he hem hm P⟩

/-- Every positive waist admits one genuine compact localization window
with all three nested pairs in its actual original end models. -/
theorem exists_actual_literal_positive_complete_green_nesting_window (s₀ : ℝ≥0) (hs₀ : 0 < s₀.val) :
    ∃ (T : Set ℝ≥0) (A B e m A₁ B₁ A₂ B₂ : ℝ),
      IsCompact T ∧ T ∈ 𝓝 s₀ ∧ 0 < B ∧ B < A ∧ 0 < e ∧ e < m ∧ m ≤ 1/16 ∧
      A < B₁ ∧ B₁ < A₁ ∧ A₁ < B₂ ∧ B₂ < A₂ ∧ ∀ s : T, ∃ hs : 0 < s.val.val,
        ∃ P : ActualLiteralPositiveGreenPartition s.val hs A B e m,
          Nonempty (ActualPositiveMarkedGreenNesting s.val hs A B e m P A₁ B₁ A₂ B₂) ∧
          ∀ i : Fin 2, Nonempty (ActualOrdinaryGreenNesting s.val i (P.ends i.castSucc)) := by
  obtain ⟨T,A,B,e,m,A₁,B₁,A₂,B₂,hT,hTN,hB,hBA,he,hem,hm,hAB₁,hBA₁,hAB₂,hBA₂,hP⟩ :=
    exists_actual_literal_positive_green_nesting_window s₀ hs₀
  refine ⟨T,A,B,e,m,A₁,B₁,A₂,B₂,hT,hTN,hB,hBA,he,hem,hm,hAB₁,hBA₁,hAB₂,hBA₂,?_⟩
  intro s
  obtain ⟨hs,P,hMark⟩ := hP s
  exact ⟨hs,P,hMark,actual_literal_positive_ordinary_green_nesting s.val hs A B e m he hem hm P⟩

end WP.V5.Spectral.SchulzeExact
