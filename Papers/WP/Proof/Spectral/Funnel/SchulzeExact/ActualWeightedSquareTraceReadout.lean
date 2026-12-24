import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialResolvent
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalWeightedChartTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.RectangularTraceKernelReadout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.VaryingChartResolventTrace

/-! The literal compact Fourier trace at real Euler parameters is its
weighted kernel diagonal, with the original eigenmass accounted for. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory UnitAddTorus InnerProductSpace ContinuousLinearMap
open scoped NNReal UpperHalfPlane InnerProductSpace ENNReal ComplexConjugate
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Task2.CriticalMoving.Next WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Spectral.ModelZeta

namespace WP.V5.Spectral.SchulzeExact

local instance weightedSquareTraceHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev Square := UnitAddTorus (Fin 2)

private abbrev SquareL2 := Lp ℂ 2 squareTorusMeasure

private theorem literal_source_green_euler_resolvent (s : ℝ≥0) (v : ℝ) (hv : 1 < v) :
    literalSourceSphericalGreen s v hv =
      partialResolvent (normalSourceOperator literalNormalSourceFamily s)
        ((v : ℂ) * (1 - (v : ℂ))) := by
  let _ := literalNormalSourceFamily.discrete s
  let _ := literalNormalSourceFamily.free s
  rw [literal_source_spherical_green_eq_partialResolvent]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 900000 in
-- Both shifted inverse factors use the chosen original Hilbert carrier.
/-- The full signed weighted chart has the diagonal integral of its
original continuous kernel. The Hilbert–Schmidt factors both come
from the same original inverse at spectral value `-1`. -/
theorem actual_weighted_square_full_relative_trace_hasSum
    (s : ℝ≥0) (r w : ℝ) (hr : 1 < r) (hw : 1 < w)
    (hwRef : (w : ℂ) * (1 - (w : ℂ)) = -1)
    (U V : normalSourceHilbert literalNormalSourceFamily s →L[ℂ] SquareL2)
    (hUV : U.comp (normalSourceReferenceInverse literalNormalSourceFamily s) =
      compactChartFourierSmoothing.comp V)
    (X : SquareL2 →L[ℂ] SquareL2)
    (K : Square → Square → ℂ) (hK : Continuous (Function.uncurry K))
    (hMatrix : let e := mFourierBasis (d := Fin 2)
      ∀ i j, inner ℂ (e i) (X (U
        (literalSourceSphericalGreen s r hr (U.adjoint (e j)) -
          literalSourceSphericalGreen s w hw (U.adjoint (e j))))) =
        ∫ a, conj (e i a) * (∫ b, K a b * e j b ∂squareTorusMeasure) ∂squareTorusMeasure) :
    let e := mFourierBasis (d := Fin 2)
    HasSum (fun i => inner ℂ (e i) (X (U
      (literalSourceSphericalGreen s r hr (U.adjoint (e i)) -
        literalSourceSphericalGreen s w hw (U.adjoint (e i))))))
      (∫ a, K a a ∂squareTorusMeasure) := by
  let F := literalNormalSourceFamily
  let _ := F.discrete s
  let _ := F.free s
  let H := normalSourceHilbert F s
  let A := normalSourceOperator F s
  let β : ℂ := (r : ℂ) * (1 - (r : ℂ))
  let R := partialResolvent A β
  let S := normalSourceReferenceInverse F s
  let D := S.comp U.adjoint
  let B : H →L[ℂ] H := (β + 1) • (1 + (β + 1) • R)
  let e := mFourierBasis (d := Fin 2)
  obtain ⟨J,f,_⟩ := exists_hilbertBasis ℂ H
  obtain ⟨hS,_,hSR,_,_⟩ := normalSourceReferenceInverse_spec F s
  have hRR : IsResolventAt A β :=
    initial_eisenstein_parameter_resolvent (sourceGroup s) (F.graph s) (r : ℂ) hr
  have hRef : literalSourceSphericalGreen s w hw = S := by
    rw [literal_source_green_euler_resolvent s w hw,hwRef]
    rfl
  have hRa : literalSourceSphericalGreen s r hr = R :=
    literal_source_green_euler_resolvent s r hr
  have hD : D = V.adjoint.comp compactChartFourierSmoothing := by
    have h := congrArg ContinuousLinearMap.adjoint hUV
    rw [adjoint_comp,adjoint_comp,hS.adjoint_eq,compactChartFourierSmoothing_adjoint] at h
    exact h
  have hDSq : Summable (fun i => ‖D (e i)‖ ^ 2) := by
    have h := compactChartFourierSmoothing_isHilbertSchmidt.mul_left (‖V.adjoint‖ ^ 2)
    apply h.of_nonneg_of_le (fun _ => sq_nonneg _)
    intro i
    rw [hD,comp_apply,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (V.adjoint.le_opNorm _) 2
  have hSandwich (u : SquareL2) :
      U (literalSourceSphericalGreen s r hr (U.adjoint u) -
        literalSourceSphericalGreen s w hw (U.adjoint u)) = D.adjoint (B (D u)) := by
    rw [hRa,hRef]
    have h := rectangular_localized_resolvent_sandwich A β (-1) R S U hS.adjoint_eq
      (partialResolvent_left A β hRR) (partialResolvent_left A (-1) hSR)
      (partialResolvent_right A β hRR) (partialResolvent_right A (-1) hSR) u
    change U (R (U.adjoint u) - S (U.adjoint u)) =
      (β - (-1 : ℂ)) • D.adjoint (D u + (β - (-1 : ℂ)) • R (D u)) at h
    simpa only [B,sub_neg_eq_add,smul_apply,add_apply,one_def,id_apply,map_smul] using h
  have h := weighted_rectangular_hilbert_trace_of_kernel_matrix squareTorusMeasure e f D B X
    hDSq K hK (fun i j => by rw [← hSandwich]; exact hMatrix i j)
  apply h.congr_fun
  intro i
  change inner ℂ (e i) (X (U
    (literalSourceSphericalGreen s r hr (U.adjoint (e i)) -
      literalSourceSphericalGreen s w hw (U.adjoint (e i))))) = _
  exact congrArg (fun x => inner ℂ (e i) (X x)) (hSandwich (e i))

set_option maxHeartbeats 850000 in
-- The actual negative spectrum and the removed projection use the same original graph.
/-- The full real chart diagonal has the exact reduced relative trace
plus the actual projected weighted small-mode energy. -/
theorem actual_weighted_square_reduced_trace_readout
    (s : ℝ≥0) (r w : ℝ) (hr : 1 < r) (hw : 1 < w)
    (u : normalSourceHilbert literalNormalSourceFamily s)
    (hu : normalSourcePoleProjection literalNormalSourceFamily s = rankOne ℂ u u)
    (U : normalSourceHilbert literalNormalSourceFamily s →L[ℂ] SquareL2)
    (X : SquareL2 →L[ℂ] SquareL2) (mass : ℂ)
    (hTrace : let e := mFourierBasis (d := Fin 2)
      HasSum (fun i => inner ℂ (e i) (X (U
        (literalSourceSphericalGreen s r hr (U.adjoint (e i)) -
          literalSourceSphericalGreen s w hw (U.adjoint (e i)))))) mass) :
    let F := literalNormalSourceFamily
    let e := mFourierBasis (d := Fin 2)
    let k (z : ℂ) := ((modelEnergy s.val : ℂ) - z * (1 - z))⁻¹
    HasSum (fun i => inner ℂ (e i) (X (U
      (normalSourceReducedResolvent F s (r : ℂ) (U.adjoint (e i)) -
        normalSourceReducedResolvent F s (w : ℂ) (U.adjoint (e i))))))
      (mass - (k (r : ℂ) - k (w : ℂ)) * inner ℂ (U u) (X (U u))) := by
  let F := literalNormalSourceFamily
  let Q := normalSourceReducedResolvent F s
  let P := normalSourcePoleProjection F s
  let k (z : ℂ) := ((modelEnergy s.val : ℂ) - z * (1 - z))⁻¹
  let e := mFourierBasis (d := Fin 2)
  have hEnergy : 0 ≤ modelEnergy s.val := by
    rcases lt_or_eq_of_le s.property with hp | h₀
    · exact (modelEnergy_positive s.val hp).le
    · rw [← h₀,modelEnergy_at_zero]
  have hRegular (v : ℝ) (hv : 1 < v) :
      literalSourceSphericalGreen s v hv = k (v : ℂ) • P + Q (v : ℂ) := by
    have hDom : (v : ℂ) ∈ rightHalfPlane (1 / 2) := (by norm_num : (1 / 2 : ℝ) < 1).trans hv
    have hNe : (v : ℂ) * (1 - (v : ℂ)) ≠ (modelEnergy s.val : ℂ) := by
      intro he
      have hEq := congrArg Complex.re he
      simp only [Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero] at hEq
      have hNeg : v * (1 - v) < 0 :=
        mul_neg_of_pos_of_neg (zero_lt_one.trans hv) (sub_neg.mpr hv)
      linarith only [hNeg,hEq,hEnergy]
    rw [literal_source_green_euler_resolvent]
    exact ((normalSourceReducedResolvent_spec F s).2.2.2.2 _ hDom hNe).2
  have hMass :
      HasSum (fun i => inner ℂ (e i) (X (U (P (U.adjoint (e i))))))
        (inner ℂ (U u) (X (U u))) := by
    refine (e.hasSum_inner_mul_inner (U u) (X (U u))).congr_fun ?_
    intro i
    rw [show P = rankOne ℂ u u from hu,rankOne_apply,map_smul,map_smul,inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right]
  have hPole := hMass.mul_left (k (r : ℂ) - k (w : ℂ))
  refine (hTrace.sub hPole).congr_fun ?_
  intro i
  have hEq (v : ℝ) (hv : 1 < v) :
      literalSourceSphericalGreen s v hv (U.adjoint (e i)) =
        k (v : ℂ) • P (U.adjoint (e i)) + Q (v : ℂ) (U.adjoint (e i)) := by
    rw [hRegular v hv,add_apply,smul_apply]
  symm
  change inner ℂ (e i) (X (U (literalSourceSphericalGreen s r hr (U.adjoint (e i)) -
    literalSourceSphericalGreen s w hw (U.adjoint (e i))))) -
    (k (r : ℂ) - k (w : ℂ)) * inner ℂ (e i) (X (U (P (U.adjoint (e i))))) = _
  rw [hEq r hr,hEq w hw]
  simp only [map_sub,map_add,map_smul,inner_sub_right,inner_add_right,inner_smul_right]
  ring

end WP.V5.Spectral.SchulzeExact
