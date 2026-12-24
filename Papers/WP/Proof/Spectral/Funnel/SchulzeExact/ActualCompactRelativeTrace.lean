import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualWeightedFourierGreenMatrix
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualWeightedSquareTraceReadout

/-! The compact contribution uses one actual weighted, pole-free Fourier
trace both for its analytic continuation and for its real Green diagonal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory UnitAddTorus InnerProductSpace ContinuousLinearMap
open scoped NNReal UpperHalfPlane InnerProductSpace ENNReal ComplexConjugate ContDiff Topology
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.Geometry.HyperbolicModel
open WP.V5.Spectral.ModelZeta

namespace WP.V5.Spectral.SchulzeExact

local instance compactRelativeTraceHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev Square := UnitAddTorus (Fin 2)

private abbrev SquareL2 := Lp ℂ 2 squareTorusMeasure

/-- The exact weighted regularized compact trace has an absolutely
summable Fourier diagonal on the whole right half-plane. -/
theorem summable_actual_weighted_compact_reduced_reference_diagonal
    (s : ℝ≥0) (z : ℂ) (hz : z ∈ rightHalfPlane (1 / 2))
    (U V : normalSourceHilbert literalNormalSourceFamily s →L[ℂ] SquareL2)
    (hUV : U.comp (normalSourceReferenceInverse literalNormalSourceFamily s) =
      compactChartFourierSmoothing.comp V) (X : SquareL2 →L[ℂ] SquareL2) :
    let F := literalNormalSourceFamily
    let e := mFourierBasis (d := Fin 2)
    Summable (fun i => ‖inner ℂ (e i) (X (U ((normalSourceReducedResolvent F s z -
      normalSourceReferenceInverse F s) (U.adjoint (e i)))))‖) := by
  let F := literalNormalSourceFamily
  let e := mFourierBasis (d := Fin 2)
  let K := compactChartFourierSmoothing
  let S := normalSourceReferenceInverse F s
  let Q := normalSourceReducedResolvent F s z
  let M := V.comp ((normalSourceReducedMiddle F s z).comp V.adjoint)
  have hS := (normalSourceReferenceInverse_spec F s).1.adjoint_eq
  have hUV' := congrArg ContinuousLinearMap.adjoint hUV
  rw [adjoint_comp,adjoint_comp,hS] at hUV'
  have hSand (v : SquareL2) : U ((Q - S) (U.adjoint v)) = K (M (K.adjoint v)) := by
    rw [show Q - S = S.comp ((normalSourceReducedMiddle F s z).comp S) from
      normal_source_reduced_fixed_inverse_sandwich F s z hz]
    change (U.comp S) (normalSourceReducedMiddle F s z ((S.comp U.adjoint) v)) = _
    rw [hUV,hUV']
    rfl
  have hLeft := (weighted_adjoint_rows_square_bound e e K
    compactChartFourierSmoothing_isHilbertSchmidt X).1
  have hRight : Summable (fun i => ‖K.adjoint (e i)‖ ^ 2) := by
    rw [show K.adjoint = K from compactChartFourierSmoothing_adjoint]
    exact compactChartFourierSmoothing_isHilbertSchmidt
  let a (i : Fin 2 → ℤ) := ‖K.adjoint (X.adjoint (e i))‖
  let b (i : Fin 2 → ℤ) := ‖K.adjoint (e i)‖
  have hDom : Summable (fun i => ‖M‖ * ((a i) ^ 2 + (b i) ^ 2) / 2) :=
    ((hLeft.add hRight).mul_left ‖M‖).div_const 2
  apply hDom.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro i
  change ‖inner ℂ (e i) (X (U ((Q - S) (U.adjoint (e i)))))‖ ≤ _
  rw [hSand,← X.adjoint_inner_left,← K.adjoint_inner_left]
  calc
    _ ≤ a i * ‖M (K.adjoint (e i))‖ := norm_inner_le_norm _ _
    _ ≤ a i * (‖M‖ * b i) := mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖M‖ * (a i ^ 2 + b i ^ 2) / 2 := by
      have h : a i * b i ≤ (a i ^ 2 + b i ^ 2) / 2 := by
        nlinarith only [sq_nonneg (a i - b i)]
      rw [show a i * (‖M‖ * b i) = ‖M‖ * (a i * b i) by ring,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- At real initial parameters the difference of reference-normalized
reduced chart traces equals the integral of the actual weighted kernel
diagonal with its original projected eigenmass removed. -/
theorem actual_weighted_compact_reduced_reference_difference
    (s : ℝ≥0) (r w : ℝ) (hr : 1 < r) (hw : 1 < w)
    (hwRef : (w : ℂ) * (1 - (w : ℂ)) = -1)
    (U V : normalSourceHilbert literalNormalSourceFamily s →L[ℂ] SquareL2)
    (hUV : U.comp (normalSourceReferenceInverse literalNormalSourceFamily s) =
      compactChartFourierSmoothing.comp V)
    (X : SquareL2 →L[ℂ] SquareL2) (K : Square → Square → ℂ)
    (hK : Continuous (Function.uncurry K))
    (hMatrix : let e := mFourierBasis (d := Fin 2)
      ∀ i j, inner ℂ (e i) (X (U
        (literalSourceSphericalGreen s r hr (U.adjoint (e j)) -
          literalSourceSphericalGreen s w hw (U.adjoint (e j))))) =
        ∫ a, conj (e i a) * (∫ b, K a b * e j b ∂squareTorusMeasure) ∂squareTorusMeasure)
    (u : normalSourceHilbert literalNormalSourceFamily s)
    (hu : normalSourcePoleProjection literalNormalSourceFamily s = rankOne ℂ u u) :
    let F := literalNormalSourceFamily
    let e := mFourierBasis (d := Fin 2)
    let L (z : ℂ) := ∑' i, inner ℂ (e i) (X (U ((normalSourceReducedResolvent F s z -
      normalSourceReferenceInverse F s) (U.adjoint (e i)))))
    let k (z : ℂ) := ((modelEnergy s.val : ℂ) - z * (1 - z))⁻¹
    L (r : ℂ) - L (w : ℂ) =
      (∫ a, K a a ∂squareTorusMeasure) - (k (r : ℂ) - k (w : ℂ)) * inner ℂ (U u) (X (U u)) := by
  let F := literalNormalSourceFamily
  let e := mFourierBasis (d := Fin 2)
  let Q := normalSourceReducedResolvent F s
  let S := normalSourceReferenceInverse F s
  let f (z : ℂ) (i : Fin 2 → ℤ) := inner ℂ (e i) (X (U ((Q z - S) (U.adjoint (e i)))))
  let k (z : ℂ) := ((modelEnergy s.val : ℂ) - z * (1 - z))⁻¹
  let C := ∫ a, K a a ∂squareTorusMeasure
  let A := C - (k (r : ℂ) - k (w : ℂ)) * inner ℂ (U u) (X (U u))
  have hDom (v : ℝ) (hv : 1 < v) : (v : ℂ) ∈ rightHalfPlane (1 / 2) :=
    (by norm_num : (1 / 2 : ℝ) < 1).trans hv
  have hR : Summable (f (r : ℂ)) := (summable_actual_weighted_compact_reduced_reference_diagonal
    s r (hDom r hr) U V hUV X).of_norm
  have hW : Summable (f (w : ℂ)) := (summable_actual_weighted_compact_reduced_reference_diagonal
    s w (hDom w hw) U V hUV X).of_norm
  have hFull := actual_weighted_square_full_relative_trace_hasSum s r w hr hw hwRef U V hUV
    X K hK hMatrix
  have hReduced := actual_weighted_square_reduced_trace_readout s r w hr hw u hu U X C hFull
  have hSum : HasSum (fun i => f (r : ℂ) i - f (w : ℂ) i) A := by
    apply hReduced.congr_fun
    intro i
    dsimp only [f]
    simp only [sub_apply,map_sub,inner_sub_right]
    ring
  change (∑' i, f (r : ℂ) i) - (∑' i, f (w : ℂ) i) = A
  rw [← hR.tsum_sub hW]
  exact hSum.tsum_eq

end WP.V5.Spectral.SchulzeExact
