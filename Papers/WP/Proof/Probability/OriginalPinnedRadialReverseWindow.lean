import Papers.WP.Proof.Probability.OriginalWienerFutureBridgeSplit
import Papers.WP.Proof.Probability.OriginalWienerRadialWindowTerminalLaw
import Papers.WP.Proof.Probability.OriginalWienerReversedIncrement
import Papers.WP.Proof.Probability.OriginalPinnedRadialWindowCutoffs
import Papers.WP.Proof.Probability.OriginalPinnedRadialTailSplit

/-! The physical reversed window of the original pinned radial path,
conditioned on its entire original pinned prefix. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev P := radialWienerCoordinatesLaw
private abbrev Ω := RadialWienerCoordinates
private abbrev CutData (c : ℝ≥0) := (Fin 3 → C(Iic c,ℝ)) × WienerTerminalCoordinates

/-- The right window read backwards from the actual physical terminal time. -/
def pinnedRadialReverseWindow (c b : ℝ≥0) (B : Ω) : C(Iic b,ℝ) :=
  (pinnedRadialWiener (c+b) B).comp ⟨fun t => (c+b)-t.val,by fun_prop⟩

private def cutEndpoint (c : ℝ≥0) : Iic c := ⟨c,mem_Iic.mpr le_rfl⟩

private def cutCoordinate (c b : ℝ≥0) (Z : CutData c) (i : Fin 3) (u : Iic c) : ℝ :=
  Z.1 i u - ((u.val:ℝ)/((c+b:ℝ≥0):ℝ)) * (Z.1 i (cutEndpoint c) + Z.2 i)

private def cutVector (c b : ℝ≥0) (Z : CutData c) (u : Iic c) : R3 :=
  toLp 2 (fun i => cutCoordinate c b Z i u)

private theorem measurable_cutVector (c b : ℝ≥0) (u : Iic c) :
    Measurable (fun Z => cutVector c b Z u) := by
  apply (PiLp.continuous_toLp _ _).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  have h (v : Iic c) : Measurable (fun Z : CutData c => Z.1 i v) :=
    (ContinuousMap.measurable_eval v).comp ((measurable_pi_apply i).comp measurable_fst)
  exact (h u).sub (measurable_const.mul ((h _).add
    ((measurable_pi_apply i).comp measurable_snd)))

private def cutRadius (c b : ℝ≥0) (Z : CutData c) : C(Iic c,ℝ) :=
  ⟨fun u => ‖cutVector c b Z u‖,by
    apply Continuous.norm
    apply (PiLp.continuous_toLp _ _).comp
    exact continuous_pi fun _ => by unfold cutCoordinate; fun_prop⟩

private theorem measurable_cutRadius (c b : ℝ≥0) : Measurable (cutRadius c b) := by
  let _ : CompactSpace (Iic c) := compact_wienerTime c
  exact ContinuousMap.measurable_iff_eval.mpr fun u => (measurable_cutVector c b u).norm

private def actualCutData (c b : ℝ≥0) (B : Ω) : CutData c :=
  (futureBridgeHistory c B,wienerTerminalCoordinates b (futureBridgeIncrements c B))

private theorem cutVector_eq_global (c b : ℝ≥0) (B : Ω) (u : Iic c) :
    cutVector c b (actualCutData c b B) u =
      toLp 2 (fun i => wienerVectorBridge (c+b) B i
        ⟨u.val, u.property.trans (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ b from zero_le))⟩) := by
  ext i
  change B i u.val - ((u.val:ℝ)/((c+b:ℝ≥0):ℝ))*(B i c+(B i (c+b)-B i c)) =
    B i u.val-((u.val:ℝ)/((c+b:ℝ≥0):ℝ))*B i (c+b)
  ring

private theorem cutRadius_eq_prefix (c b : ℝ≥0) (B : Ω) :
    cutRadius c b (actualCutData c b B) =
      restrictRadialPrefix c b (wienerCompactPinnedRadius (c+b) B) := by
  ext u
  let u' : Iic (c+b) := ⟨u.val, u.property.trans (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ b from zero_le))⟩
  change ‖cutVector c b (actualCutData c b B) u‖ =
    wienerCompactPinnedRadius (c+b) B u'
  rw [cutVector_eq_global, wienerCompactPinnedRadius_apply] <;> rfl

private theorem pinnedRadialReverseWindow_eq_residual (c b : ℝ≥0) (hb : 0 < b) (B : Ω) :
    pinnedRadialReverseWindow c b B =
      reconstructWienerRadius b (ofLp (-cutVector c b (actualCutData c b B) (cutEndpoint c)),
        negReverseVectorResidual b (wienerVectorBridge b (futureBridgeIncrements c B))) := by
  ext r
  have hrT : r.val ≤ c+b := r.property.trans (le_add_of_nonneg_left (show (0:ℝ≥0) ≤ c from zero_le))
  have hTime : (c+b)-r.val = c+(b-r.val) := by
    apply NNReal.eq
    rw [NNReal.coe_sub hrT, NNReal.coe_add, NNReal.coe_add, NNReal.coe_sub r.property]
    ring
  let g := wienerVectorBridge b (futureBridgeIncrements c B)
  let u : Iic b := ⟨b-r.val, mem_Iic.mpr tsub_le_self⟩
  let v := cutVector c b (actualCutData c b B) (cutEndpoint c)
  let Z : R3 := toLp 2 (fun i =>
    negReverseVectorResidual b g i r + ((r.val:ℝ)/(b:ℝ)) * (ofLp (-v)) i)
  change pinnedRadialWiener (c+b) B ((c+b)-r.val) = ‖Z‖
  let r' : Iic (c+b) :=
    ⟨c+(b-r.val), mem_Iic.mpr (add_le_add (le_refl c) (show b-r.val ≤ b from tsub_le_self))⟩
  have hCompact : pinnedRadialWiener (c+b) B (c+(b-r.val)) =
      wienerCompactPinnedRadius (c+b) B r' :=
    congrArg (fun p : C(Iic (c+b),ℝ) => p r') (wienerPast_pinnedRadialWiener (c+b) B)
  rw [hTime, hCompact, wienerCompactPinnedRadius_reverse_tail_split c b r.val hb r.property B,
    ← norm_neg Z]
  apply congrArg norm
  ext i
  change g i u + ((r.val:ℝ)/(b:ℝ)) *
      wienerVectorBridge (c+b) B i ⟨c, mem_Iic.mpr le_self_add⟩ =
    -(negReverseVectorResidual b g i r + ((r.val:ℝ)/(b:ℝ)) * (ofLp (-v)) i)
  rw [negReverseVectorResidual_apply]
  have hV : (ofLp v) i = wienerVectorBridge (c+b) B i ⟨c, mem_Iic.mpr le_self_add⟩ :=
    congrArg (fun x : R3 => ofLp x i) (cutVector_eq_global c b B (cutEndpoint c))
  rw [← hV]
  change g i u + ((r.val:ℝ)/(b:ℝ)) * (ofLp v) i =
    -(-g i u + ((r.val:ℝ)/(b:ℝ)) * (-(ofLp v) i))
  ring

/-- The entire actual reversed right window, given the pinned radial
prefix, has the original height-conditioned radial window law. -/
theorem original_pinnedRadial_reverseWindow_conditional_of_residual_reverse
    (c b : ℝ≥0) (hb : 0 < b)
    (hReverse : (P.map (wienerVectorBridge b)).map (negReverseVectorResidual b) =
      P.map (wienerVectorBridge b))
    (φ : C(Iic c,ℝ) × C(Iic b,ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    let F (B : Ω) := restrictRadialPrefix c b (wienerCompactPinnedRadius (c+b) B)
    (∫⁻ B, φ (F B,pinnedRadialReverseWindow c b B) ∂P) =
      ∫⁻ B, ∫⁻ p, φ (F B,p) ∂wienerRadialWindowGivenHeight b (F B (cutEndpoint c)) ∂P := by
  intro F
  let K := P.map (wienerVectorBridge b)
  let R := negReverseVectorResidual b
  let V (Z : CutData c) := cutVector c b Z (cutEndpoint c)
  let ψ (p : (Fin 3 → C(Iic c,ℝ)) × (WienerTerminalCoordinates × VectorBridgeCoordinates b)) :=
    φ (cutRadius c b (p.1,p.2.1),reconstructWienerRadius b (ofLp (-V (p.1,p.2.1)),R p.2.2))
  have hData : Measurable (fun p : (Fin 3 → C(Iic c,ℝ)) ×
      (WienerTerminalCoordinates × VectorBridgeCoordinates b) => (p.1,p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hVector : Measurable (fun Z : CutData c => ofLp (-V Z)) :=
    (PiLp.continuous_ofLp _ _).measurable.comp (measurable_cutVector c b _).neg
  have hψ : Measurable ψ :=
    hφ.comp (((measurable_cutRadius c b).comp hData).prodMk
      ((measurable_reconstructWienerRadius b).comp
        ((hVector.comp hData).prodMk ((measurable_negReverseVectorResidual b).comp measurable_snd.snd))))
  calc
    _ = ∫⁻ B, ψ (futureBridgeHistory c B,
        wienerTerminalCoordinates b (futureBridgeIncrements c B),
        wienerVectorBridge b (futureBridgeIncrements c B)) ∂P := by
      apply lintegral_congr
      intro B
      change φ (F B,pinnedRadialReverseWindow c b B) =
        φ (cutRadius c b (actualCutData c b B),reconstructWienerRadius b
          (ofLp (-V (actualCutData c b B)),R (wienerVectorBridge b (futureBridgeIncrements c B))))
      rw [cutRadius_eq_prefix,pinnedRadialReverseWindow_eq_residual c b hb]
    _ = ∫⁻ B, ∫⁻ g, ψ (futureBridgeHistory c B,
        wienerTerminalCoordinates b (futureBridgeIncrements c B),g) ∂K ∂P :=
      original_wienerFutureBridge_split_lintegral c b hb ψ hψ
    _ = _ := by
      apply lintegral_congr
      intro B
      let Z := actualCutData c b B
      let f (p : C(Iic b,ℝ)) := φ (F B,p)
      let D (g : VectorBridgeCoordinates b) := reconstructWienerRadius b (ofLp (-V Z),g)
      have hf : Measurable f := hφ.comp measurable_prodMk_left
      have hD : Measurable D := (measurable_reconstructWienerRadius b).comp measurable_prodMk_left
      have hCut : cutRadius c b Z = F B := cutRadius_eq_prefix c b B
      have hK : K.map D = wienerRadialWindowGivenHeight b (F B (cutEndpoint c)) := by
        have h := congrArg (fun q : C(Iic c,ℝ) => q (cutEndpoint c)) hCut
        change ‖V Z‖ = F B (cutEndpoint c) at h
        change wienerRadialWindowGivenVector b (-V Z) = _
        rw [wienerRadialWindowGivenVector_eq_givenHeight,norm_neg,h]
      change (∫⁻ g, φ (cutRadius c b Z,D (R g)) ∂K) = _
      rw [hCut]
      change (∫⁻ g, (f ∘ D) (R g) ∂K) =
        ∫⁻ p, f p ∂wienerRadialWindowGivenHeight b (F B (cutEndpoint c))
      calc
        _ = ∫⁻ g, (f ∘ D) g ∂K.map R :=
          (lintegral_map (hf.comp hD) (measurable_negReverseVectorResidual b)).symm
        _ = ∫⁻ g, (f ∘ D) g ∂K := by rw [show K.map R = K from hReverse]
        _ = ∫⁻ p, f p ∂K.map D := (lintegral_map hf hD).symm
        _ = _ := by rw [hK]

/-- The whole backward terminal window conditioned on the original pinned
prefix is the height kernel from that prefix's terminal observation. -/
theorem original_pinnedRadial_reverseWindow_conditional
    (c b : ℝ≥0) (hb : 0 < b)
    (φ : C(Iic c, ℝ) × C(Iic b, ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    let F (B : Ω) := restrictRadialPrefix c b (wienerCompactPinnedRadius (c+b) B)
    (∫⁻ B, φ (F B, pinnedRadialReverseWindow c b B) ∂P) =
      ∫⁻ B, ∫⁻ p, φ (F B, p) ∂wienerRadialWindowGivenHeight b (F B (cutEndpoint c)) ∂P :=
  original_pinnedRadial_reverseWindow_conditional_of_residual_reverse c b hb
    (original_wienerVectorResidual_negReverse_law b hb) φ hφ

end WP.Probability.Wiener
