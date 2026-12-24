import Papers.WP.Proof.Spectral.Huang.WeakKernelBase
import Papers.WP.Proof.Spectral.Huang.WeakKernelLower
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangPolynomialNorm

/-! Pointwise domination of signed native Abel diagonals by the positive bump. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Polynomial
open scoped CStarAlgebra InnerProductSpace MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Spectral WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.HuangContinuous
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral

namespace WP.V5.AmbientSpectral

private theorem weak_polynomial_signed
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : E →L[ℂ] E) (hSelf : IsSelfAdjoint M) (hNonneg : 0 ≤ M) (b : HuangBump)
    (hLe : M ≤ algebraMap ℝ (E →L[ℂ] E) (huangMultiplierA b))
    (ha : 1 < huangMultiplierA b) (p : Polynomial ℝ) (v : E)
    (t : ℝ) (ht : t = 1 ∨ t = -1) :
    0 ≤ huangPolynomialNorm b p * (inner ℂ v (aeval M (Polynomial.X * (1 : Polynomial ℝ)) v)).re +
      t * (inner ℂ v (aeval M (Polynomial.X * p) v)).re := by
  let c := huangPolynomialNorm b p
  let q : Polynomial ℝ := C c * (Polynomial.X * (1 : Polynomial ℝ)) + C t * (Polynomial.X * p)
  have hRange : spectrum ℝ M ⊆ Icc 0 (huangMultiplierA b) := fun x hx =>
    ⟨(StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) M hSelf).mp hNonneg x hx,
      (le_algebraMap_iff_spectrum_le hSelf).mp hLe x hx⟩
  have hp (x : ℝ) (hx : x ∈ spectrum ℝ M) : 0 ≤ q.eval x := by
    have hz : |p.eval x| ≤ c :=
      (huangPolynomialBound_norm b p (zero_le_one.trans ha.le)).2 x (hRange hx)
    have hpos : 0 ≤ c + t * p.eval x := by
      rcases ht with rfl | rfl <;> linarith [(abs_le.mp hz).1, (abs_le.mp hz).2]
    simp only [q, eval_add, eval_mul, eval_C, eval_X, eval_one]
    nlinarith only [mul_nonneg (hRange hx).1 hpos]
  have hPos : 0 ≤ aeval M q := by
    rw [← cfc_polynomial q M hSelf]
    exact cfc_nonneg hp
  have h := (ContinuousLinearMap.nonneg_iff_isPositive.mp hPos).re_inner_nonneg_right v
  dsimp only [q] at h
  rw [map_add, map_mul, map_mul (aeval M) (C t), aeval_C, aeval_C] at h
  change 0 ≤ (inner ℂ v (c • (aeval M (Polynomial.X * (1 : Polynomial ℝ)) v) +
    t • (aeval M (Polynomial.X * p) v))).re at h
  simp only [inner_add_right, ← algebraMap_smul ℂ c, ← algebraMap_smul ℂ t,
    show ∀ x : ℝ, algebraMap ℝ ℂ x = (x : ℂ) from fun _ => rfl, inner_smul_right,
    Complex.add_re, Complex.re_ofReal_mul] at h
  exact h

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
  [IsFiniteMeasure (ActualPDE.surfaceArea l.group)]
  (hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface l.group)))

local notation "Q" => ActualPDE.Surface l.group
local notation "μ" => ActualPDE.surfaceArea l.group

include hG hNC in
theorem weak_abel_diagonal_domination (b : HuangBump) (ha : 1 < huangMultiplierA b)
    (p : Polynomial ℝ) (q : Q) :
    |orbitAbelKernel l.group (huangPolynomialTest b (Polynomial.X * p)) q q| ≤
      huangPolynomialNorm b p * orbitAbelKernel l.group
        (huangPolynomialTest b (Polynomial.X * (1 : Polynomial ℝ))) q q := by
  let U := nativeHuangMultiplier l.group hG hNC (traceMovingMultiplier b)
  have hSelf := nativeHuangMultiplier_selfAdjoint l.group hG hNC (traceMovingMultiplier b)
  have hP := nativeHuangMultiplier_positive l.group hG hNC (traceMovingMultiplier b)
  rw [trace_moving_multiplier_endpoint] at hP
  let : (μ).IsOpenPosMeasure := ActualOperator.actual_surfaceArea_isOpenPosMeasure l.group
  let K (r : Polynomial ℝ) := orbitAbelKernel l.group (huangPolynomialTest b (Polynomial.X * r))
  have hc (r : Polynomial ℝ) : Continuous (Function.uncurry (K r)) := by
    obtain ⟨T, hT, hSmooth, hEven, hSupp, _⟩ := huangBruin_radial_multiplier_data b r
    exact continuous_orbitAbelKernel l.group _ hSmooth hEven T hT hSupp
  have hd (t : ℝ) (ht : t = 1 ∨ t = -1) :
      0 ≤ huangPolynomialNorm b p * K 1 q q + t * K p q q := by
    apply weak_kernel_signed μ (K 1) (K p) (hc 1) (hc p)
    intro v hv N hN hV
    have h := weak_polynomial_signed U hSelf hP.1 b hP.2 ha p (hV.toLp v) t ht
    dsimp only [U] at h
    rw [originalNativeHuangPolynomial_inner_eq_full_Abel_kernel Γ l hG hNC b 1 v v
      hv hv N N hN hN hV hV,
      originalNativeHuangPolynomial_inner_eq_full_Abel_kernel Γ l hG hNC b p v v
      hv hv N N hN hN hV hV] at h
    exact h
  change |K p q q| ≤ huangPolynomialNorm b p * K 1 q q
  exact abs_le.mpr ⟨by linarith [hd 1 (Or.inl rfl)], by linarith [hd (-1) (Or.inr rfl)]⟩

end WP.V5.AmbientSpectral
