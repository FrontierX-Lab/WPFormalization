import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalFourierTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.WeightedCompactFourierTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.BoundedBasisMatrixContinuity
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Fixed physical chart observations can be weighted by the jointly
moving original compact interior cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory UnitAddTorus InnerProductSpace ContinuousLinearMap
open scoped ContDiff MatrixGroups UpperHalfPlane NNReal Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ModelZeta WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving.Next

local instance weightedChartHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
private abbrev SquareL2 := Lp ℂ 2 squareTorusMeasure

set_option maxHeartbeats 850000 in
-- The four simultaneous physical Fourier tests are all tied to the same original chart.
/-- The fixed physical chart has jointly continuous general Fourier
matrix coefficients, including the off-diagonal entries. -/
theorem continuous_actual_normal_reduced_fourier_chart_matrix
    (T : Set ℝ≥0) (c : ℂ) (δ B : ℝ) (hδ : 0 < δ)
    (W : Set ℂ) (hW : IsOpen W) (hWS : W ⊆ physicalHalfOpenSquare c δ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hHeight : ∀ x ∈ physicalHalfOpenSquare c δ, x.im ≤ B)
    (hInj : ∀ s : T, InjOn (OrbitSurface.projection (sourceGroup s))
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (η : ℂ → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)
    (U : ∀ s : T, normalSourceHilbert literalNormalSourceFamily s →L[ℂ] SquareL2)
    (hU : let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
      ∀ (s : T) (u : normalSourceHilbert literalNormalSourceFamily s),
        U s u =ᵐ[squareTorusMeasure] fun t => η (p t) *
          u (OrbitSurface.projection (sourceGroup s) (UpperHalfPlane.ofComplex (p t))))
    (i j : Fin 2 → ℤ) :
    Continuous (fun p : T × RightSpectralParameter => inner ℂ ((mFourierBasis (d := Fin 2)) i)
      (U p.1 ((normalSourceReducedResolvent literalNormalSourceFamily p.1 p.2.val -
        normalSourceReferenceInverse literalNormalSourceFamily p.1)
        ((U p.1).adjoint ((mFourierBasis (d := Fin 2)) j))))) := by
  let F := literalNormalSourceFamily
  let e := mFourierBasis (d := Fin 2)
  let P (p : T × RightSpectralParameter) : SquareL2 →L[ℂ] SquareL2 :=
    (U p.1).comp ((normalSourceReducedResolvent F p.1 p.2.val -
      normalSourceReferenceInverse F p.1).comp (U p.1).adjoint)
  have hDiag (v : SquareL2) (ψ : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
      (hV : v =ᵐ[squareTorusMeasure] ψ ∘ affinePhysicalSquare c δ ∘ compactTorusSquareReadout) :
      Continuous (fun p => inner ℂ v (P p v)) := by
    obtain ⟨K,f,hK,hf,hKI,u,hRead⟩ := exists_actual_normal_chart_adjoint_compact_profile
      T c δ hδ B W hW hWS hUpper hHeight hInj η ψ hη hψ hηc hηW U v hU hV
    apply (continuous_actual_normal_compact_reduced_diagonal T K hK f hf hKI u).congr
    intro p
    change inner ℂ ((u p.1).memLp.toLp (u p.1).value)
      ((normalSourceReducedResolvent F p.1 p.2.val - normalSourceReferenceInverse F p.1)
        ((u p.1).memLp.toLp (u p.1).value)) = inner ℂ v (P p v)
    rw [← hRead p.1]
    exact (U p.1).adjoint_inner_left _ _
  have hComb (a : ℂ) : Continuous (fun p => inner ℂ (e i + a • e j) (P p (e i + a • e j))) := by
    let ψ (z : ℂ) := affinePhysicalFourierProfile c δ i z + a * affinePhysicalFourierProfile c δ j z
    apply hDiag (e i + a • e j) ψ
    · exact (contDiff_affinePhysicalFourierProfile c δ i).add
        (contDiff_const.mul (contDiff_affinePhysicalFourierProfile c δ j))
    · have hi := squareFourierBasis_ae_affinePhysicalProfile c δ hδ i
      have hj := squareFourierBasis_ae_affinePhysicalProfile c δ hδ j
      filter_upwards [Lp.coeFn_add (e i) (a • e j),Lp.coeFn_smul a (e j), hi,hj] with
        t htAdd htSmul htI htJ
      change (e i + a • e j) t = ψ (affinePhysicalSquare c δ (compactTorusSquareReadout t))
      rw [htAdd,Pi.add_apply,htSmul,Pi.smul_apply,htI,htJ]
      rfl
  let q (v : SquareL2) (p : T × RightSpectralParameter) := inner ℂ v (P p v)
  have hA : Continuous (q (e i + e j)) := by simpa only [q,one_smul] using hComb 1
  have hB : Continuous (q (e i - e j)) := by
    simpa only [q,neg_one_smul,sub_eq_add_neg] using hComb (-1)
  have hC : Continuous (q (e i + Complex.I • e j)) := hComb Complex.I
  have hD : Continuous (q (e i - Complex.I • e j)) := by
    simpa only [q,neg_smul,sub_eq_add_neg] using hComb (-Complex.I)
  have h := (((hA.sub hB).sub ((continuous_const (y := Complex.I)).mul hC)).add
    ((continuous_const (y := Complex.I)).mul hD)).div_const (4 : ℂ)
  apply h.congr
  intro p
  change (q (e i + e j) p - q (e i - e j) p - Complex.I * q (e i + Complex.I • e j) p +
    Complex.I * q (e i - Complex.I • e j) p) / 4 = inner ℂ (e i) (P p (e j))
  simp only [q,map_add,map_sub,map_smul,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_I]
  linear_combination (norm := ring) Complex.I_sq *
    ((inner ℂ (e j) (P p (e i)) - inner ℂ (e i) (P p (e j))) / 2)

private theorem compactChartFourierSmoothing_eigenvalue_nonzero (i : Fin 2 → ℤ) :
    ∃ a : ℂ, a ≠ 0 ∧
      compactChartFourierSmoothing.adjoint (mFourierBasis i) = a • mFourierBasis i := by
  let a : ℂ := ((1 + (i 0 : ℝ) ^ 2 + (i 1 : ℝ) ^ 2)⁻¹ : ℝ)
  refine ⟨a,Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity)),?_⟩
  rw [compactChartFourierSmoothing_adjoint,compactChartFourierSmoothing_on_basis]
  rfl

set_option maxHeartbeats 1300000 in
-- The compressed middle uses the original dependent Hilbert carrier at each waist.
/-- The same original reduced chart trace remains jointly continuous
with a moving bounded multiplication in the fixed physical chart. -/
theorem continuousOn_actual_normal_weighted_compact_chart_trace
    (T : Set ℝ≥0) (U : ∀ s : T, normalSourceHilbert literalNormalSourceFamily s →L[ℂ] SquareL2)
    (X : T → SquareL2 →L[ℂ] SquareL2) (hX : Continuous X)
    (D : Set (T × RightSpectralParameter)) (B₀ C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ p ∈ D, ‖normalSourceReducedMiddle literalNormalSourceFamily p.1 p.2.val‖ ≤ C)
    (hFactor : ∀ s : T, ∃ V : normalSourceHilbert literalNormalSourceFamily s →L[ℂ] SquareL2,
      ‖V‖ ≤ B₀ ∧ (U s).comp (normalSourceReferenceInverse literalNormalSourceFamily s) =
        compactChartFourierSmoothing.comp V)
    (hEntries : ∀ i j : Fin 2 → ℤ,
      Continuous (fun p : T × RightSpectralParameter => inner ℂ ((mFourierBasis (d := Fin 2)) i)
        (U p.1 ((normalSourceReducedResolvent literalNormalSourceFamily p.1 p.2.val -
          normalSourceReferenceInverse literalNormalSourceFamily p.1)
          ((U p.1).adjoint ((mFourierBasis (d := Fin 2)) j)))))) :
    ContinuousOn (fun p : T × RightSpectralParameter => ∑' i : Fin 2 → ℤ,
      inner ℂ ((mFourierBasis (d := Fin 2)) i)
        (X p.1 (U p.1 ((normalSourceReducedResolvent literalNormalSourceFamily p.1 p.2.val -
          normalSourceReferenceInverse literalNormalSourceFamily p.1)
          ((U p.1).adjoint ((mFourierBasis (d := Fin 2)) i)))))) D := by
  let F := literalNormalSourceFamily
  let e := mFourierBasis (d := Fin 2)
  let K := compactChartFourierSmoothing
  choose V hVBound hV using hFactor
  let R (p : T × RightSpectralParameter) := (U p.1).comp
    ((normalSourceReducedResolvent F p.1 p.2.val - normalSourceReferenceInverse F p.1).comp
      (U p.1).adjoint)
  let M (p : D) := (V p.val.1).comp
    ((normalSourceReducedMiddle F p.val.1 p.val.2.val).comp (V p.val.1).adjoint)
  have hRM (p : D) : R p.val = K.comp ((M p).comp K.adjoint) := by
    have hS := (normalSourceReferenceInverse_spec F p.val.1).1.adjoint_eq
    have h := congrArg ContinuousLinearMap.adjoint (hV p.val.1)
    rw [adjoint_comp,adjoint_comp,hS] at h
    dsimp only [R]
    rw [normal_source_reduced_fixed_inverse_sandwich F p.val.1 p.val.2.val p.val.2.property]
    simp only [M]
    calc
      _ = ((U p.val.1).comp (normalSourceReferenceInverse F p.val.1)).comp
          ((normalSourceReducedMiddle F p.val.1 p.val.2.val).comp
            ((normalSourceReferenceInverse F p.val.1).comp ((U p.val.1).adjoint))) := by
        simp only [comp_assoc]
      _ = _ := by rw [hV p.val.1,h]; simp only [K,comp_assoc]
  have hNorm (p : D) : ‖M p‖ ≤ |B₀| * (C * |B₀|) := by
    let r := normalSourceReducedMiddle F p.val.1 p.val.2.val
    let v := V p.val.1
    have hb : ‖v‖ ≤ |B₀| := (hVBound _).trans (le_abs_self _)
    change ‖v.comp (r.comp v.adjoint)‖ ≤ _
    apply (opNorm_comp_le _ _).trans
    apply mul_le_mul hb _ (norm_nonneg _) (abs_nonneg _)
    apply (opNorm_comp_le _ _).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul (hM p.val p.property) hb (norm_nonneg _) hC
  have hEntry (i j : Fin 2 → ℤ) : Continuous (fun p : D => inner ℂ (e i) (M p (e j))) := by
    obtain ⟨a,ha,hA⟩ := compactChartFourierSmoothing_eigenvalue_nonzero i
    obtain ⟨b,hb,hB⟩ := compactChartFourierSmoothing_eigenvalue_nonzero j
    have hA' : K.adjoint (e i) = a • e i := hA
    have hB' : K.adjoint (e j) = b • e j := hB
    have hAB : (starRingEnd ℂ a) * b ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr ha) hb
    apply (((hEntries i j).comp continuous_subtype_val).div_const ((starRingEnd ℂ a) * b)).congr
    intro p
    change inner ℂ (e i) (R p.val (e j)) / ((starRingEnd ℂ a) * b) = _
    rw [hRM p,comp_apply,comp_apply,← K.adjoint_inner_left _ (e i),hA',hB',map_smul,
      inner_smul_left,inner_smul_right,← mul_assoc,mul_div_cancel_left₀ _ hAB]
  have hWeak := continuous_operator_coefficient_of_basis e M (|B₀| * (C * |B₀|)) hNorm hEntry
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (continuous_weighted_compact_trace e e K compactChartFourierSmoothing_isHilbertSchmidt
    (fun p : D => X p.val.1) (hX.comp (continuous_fst.comp continuous_subtype_val)) M
    (|B₀| * (C * |B₀|)) (by positivity) hNorm hWeak).congr
  intro p
  apply tsum_congr
  intro i
  change inner ℂ (e i) (X p.val.1 (K (M p (K.adjoint (e i))))) =
    inner ℂ (e i) (X p.val.1 (R p.val (e i)))
  rw [hRM p]
  rfl

set_option maxHeartbeats 850000 in
-- The functional calculus and compact conjugation are on the exact original waist Hilbert carrier.
/-- The bounded weighted fixed-chart trace is analytic in spectral
parameters on the same original reduced resolvent. -/
theorem actual_normal_weighted_compact_chart_trace_analyticOnNhd
    (F : NormalSourceFamily) (s : ℝ≥0)
    (U V : normalSourceHilbert F s →L[ℂ] SquareL2) (X : SquareL2 →L[ℂ] SquareL2)
    (hUV : U.comp (normalSourceReferenceInverse F s) = compactChartFourierSmoothing.comp V) :
    AnalyticOnNhd ℂ (fun z => ∑' i : Fin 2 → ℤ,
      inner ℂ ((mFourierBasis (d := Fin 2)) i)
        (X (U ((normalSourceReducedResolvent F s z - normalSourceReferenceInverse F s)
          (U.adjoint ((mFourierBasis (d := Fin 2)) i)))))) (rightHalfPlane (1 / 2)) := by
  let H := normalSourceHilbert F s
  let A := normalSourceReducedMiddle F s
  let M (z : ℂ) := V.comp ((A z).comp V.adjoint)
  let K := compactChartFourierSmoothing
  let e := mFourierBasis (d := Fin 2)
  have hA : AnalyticOnNhd ℂ A (rightHalfPlane (1 / 2)) := by
    intro z hz
    let δ (w : ℂ) := w * (1 - w) + 1
    have hδ : AnalyticAt ℂ δ z :=
      (analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).add analyticAt_const
    have hQ := (normalSourceReducedResolvent_spec F s).2.2.2.1 z hz
    exact ((hδ.smul analyticAt_const).add ((hδ.pow 2).smul hQ)).sub
      ((analyticAt_const.add hδ).smul analyticAt_const)
  let L : (H →L[ℂ] H) →L[ℂ] SquareL2 →L[ℂ] SquareL2 :=
    (compL ℂ SquareL2 H SquareL2 V).comp ((compL ℂ SquareL2 H H).flip V.adjoint)
  have hM : AnalyticOnNhd ℂ M (rightHalfPlane (1 / 2)) := by
    intro z hz
    exact AnalyticAt.comp (f := A) (L.analyticAt (A z)) (hA z hz)
  have hS := (normalSourceReferenceInverse_spec F s).1.adjoint_eq
  have hUV' := congrArg ContinuousLinearMap.adjoint hUV
  rw [adjoint_comp,adjoint_comp,hS] at hUV'
  apply AnalyticOnNhd.congr (rightHalfPlane_isOpen _)
    (analytic_weighted_compact_trace e e K compactChartFourierSmoothing_isHilbertSchmidt X M
      (rightHalfPlane (1 / 2)) (rightHalfPlane_isOpen _) hM)
  intro z hz
  apply tsum_congr
  intro i
  rw [normal_source_reduced_fixed_inverse_sandwich F s z hz]
  have hEq : U.comp (((normalSourceReferenceInverse F s).comp
        ((A z).comp (normalSourceReferenceInverse F s))).comp U.adjoint) =
      K.comp ((M z).comp K.adjoint) := by
    calc
      _ = (U.comp (normalSourceReferenceInverse F s)).comp
          ((A z).comp ((normalSourceReferenceInverse F s).comp U.adjoint)) := by
        simp only [comp_assoc]
      _ = _ := by rw [hUV,hUV']; simp only [M,K,comp_assoc]
  have hApply := congrArg (fun S : SquareL2 →L[ℂ] SquareL2 => S (e i)) hEq
  exact congrArg (inner ℂ (e i) ∘ X) hApply.symm

end WP.V5.Spectral.SchulzeExact
