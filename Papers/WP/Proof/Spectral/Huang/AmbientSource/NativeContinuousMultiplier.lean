import Papers.WP.Proof.Spectral.OperatorFormCore.NonnegativeGraphShiftedInverse
import Papers.WP.Proof.Spectral.Classical.UnboundedResolventReduction
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements
import Papers.WP.Proof.Spectral.Huang.AmbientSource.ResolventScalar
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.InnerProductSpace.Positive

noncomputable section
set_option autoImplicit false
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open MeasureTheory Set Filter
open WP.V5.Spectral.FunnelSmallSpectrumProof
open scoped UpperHalfPlane MatrixGroups CStarAlgebra
namespace WP.V5.Spectral.HuangContinuous
section HilbertCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def realHilbertCalc (q : ℝ → ℝ) (R : E →L[ℂ] E) : E →L[ℂ] E :=
  cfc (p := IsSelfAdjoint) q R

private theorem realHilbertCalc_selfAdjoint (q : ℝ → ℝ) (R : E →L[ℂ] E) :
    IsSelfAdjoint (realHilbertCalc q R) :=
  cfc_predicate q R

private theorem huangHilbertCalc_positive (R : E →L[ℂ] E) (hR : IsSelfAdjoint R)
    (hSpectrum : spectrum ℝ R ⊆ Icc 0 1) (b : HuangMultiplier) :
    0 ≤ realHilbertCalc (resolventValue b) R ∧
    realHilbertCalc (resolventValue b) R ≤ algebraMap ℝ (E →L[ℂ] E) b.endpoint := by
  unfold realHilbertCalc
  have hValue : ∀ x ∈ spectrum ℝ R, resolventValue b x ∈ Icc 0 b.endpoint :=
    fun _ hx => resolventValue_range b (hSpectrum hx)
  exact ⟨cfc_nonneg (fun x hx => (hValue x hx).1),
    cfc_le_algebraMap _ _ _ (fun x hx => (hValue x hx).2)
      (resolventValue_continuous b).continuousOn hR⟩

private theorem huangHilbertCalc_sqrt (R : E →L[ℂ] E)
    (hSpectrum : spectrum ℝ R ⊆ Icc 0 1) (b : HuangMultiplier) :
    IsSelfAdjoint (realHilbertCalc (Real.sqrt ∘ resolventValue b) R) ∧
    realHilbertCalc (Real.sqrt ∘ resolventValue b) R *
      realHilbertCalc (Real.sqrt ∘ resolventValue b) R =
      realHilbertCalc (resolventValue b) R := by
  unfold realHilbertCalc
  let q := Real.sqrt ∘ resolventValue b
  have hQ : Continuous q := Real.continuous_sqrt.comp (resolventValue_continuous b)
  refine ⟨cfc_predicate q R,?_⟩
  rw [← cfc_mul q q R hQ.continuousOn hQ.continuousOn]
  apply cfc_congr
  intro x hx
  change Real.sqrt (resolventValue b x) * Real.sqrt (resolventValue b x) = resolventValue b x
  exact Real.mul_self_sqrt (resolventValue_range b (hSpectrum hx)).1

end HilbertCalculus

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

private def ShiftedInverseData (R : ActualPDE.L2Space Γ →L[ℂ] ActualPDE.L2Space Γ) : Prop :=
  (∀ y, ∃ hR : R y ∈ (ActualOperator.laplacian Γ hG).domain,
    ActualOperator.laplacian Γ hG ⟨R y,hR⟩ + R y = y) ∧
  (∀ v : (ActualOperator.laplacian Γ hG).domain,
    R (ActualOperator.laplacian Γ hG v + (v : ActualPDE.L2Space Γ)) = v) ∧
  IsSelfAdjoint R ∧ spectrum ℝ R ⊆ Icc 0 1

theorem native_laplacian_negative_resolvent
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
    (hNC : ¬ IsCompact (Set.univ : Set (ActualPDE.Surface Γ))) :
    ∃ R, ShiftedInverseData Γ hG R := by
  have hClosed : (ActualOperator.laplacian Γ hG).IsClosed := by
    change IsClosed (((ActualOperator.laplacian Γ hG).graph : Submodule ℂ
      (ActualPDE.L2Space Γ × ActualPDE.L2Space Γ)) : Set (ActualPDE.L2Space Γ × ActualPDE.L2Space Γ))
    rw [ActualOperator.laplacian_graph]
    exact isClosed_closure
  exact WP.V5.Spectral.OperatorFormCore.nonnegative_selfAdjoint_graph_shiftedInverse _
    (ActualOperator.laplacian_selfAdjoint Γ hG) hClosed (ActualOperator.laplacian_nonnegative Γ hG)

/-- The bounded inverse of `Δ + 1` on its real resolvent domain. The zero
value outside its domain of definition is a totalization; the native
finite-area resolvent theorem proves the inverse case applies here. -/
def nativeShiftedInverse
    [_finite : IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
    (_hNC : ¬ IsCompact (Set.univ : Set (ActualPDE.Surface Γ))) :
    ActualPDE.L2Space Γ →L[ℂ] ActualPDE.L2Space Γ := by
  classical
  exact if h : ∃ R, ShiftedInverseData Γ hG R then h.choose else 0

variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

theorem nativeShiftedInverse_spec
    (hNC : ¬ IsCompact (Set.univ : Set (ActualPDE.Surface Γ))) :
    ShiftedInverseData Γ hG (nativeShiftedInverse Γ hG hNC) := by
  have h := native_laplacian_negative_resolvent Γ hG hNC
  simpa only [nativeShiftedInverse, dite_eq_left h] using h.choose_spec

theorem nativeShiftedInverse_selfAdjoint
    (hNC : ¬ IsCompact (Set.univ : Set (ActualPDE.Surface Γ))) :
    IsSelfAdjoint (nativeShiftedInverse Γ hG hNC) :=
  (nativeShiftedInverse_spec Γ hG hNC).2.2.1

theorem nativeShiftedInverse_spectrum
    (hNC : ¬ IsCompact (Set.univ : Set (ActualPDE.Surface Γ))) :
    spectrum ℝ (nativeShiftedInverse Γ hG hNC) ⊆ Icc 0 1 :=
  (nativeShiftedInverse_spec Γ hG hNC).2.2.2

/-- The original bounded (A_X) on the same physical L² as the native
closed differential graph. The real continuous calculus uses its
specified two-sided resolvent at −1. -/
def nativeHuangMultiplier
    (hNC : ¬ IsCompact (Set.univ : Set (ActualPDE.Surface Γ)))
    (b : HuangMultiplier) : ActualPDE.L2Space Γ →L[ℂ] ActualPDE.L2Space Γ :=
  realHilbertCalc (resolventValue b) (nativeShiftedInverse Γ hG hNC)

def nativeHuangSqrt
    (hNC : ¬ IsCompact (Set.univ : Set (ActualPDE.Surface Γ)))
    (b : HuangMultiplier) : ActualPDE.L2Space Γ →L[ℂ] ActualPDE.L2Space Γ :=
  realHilbertCalc (Real.sqrt ∘ resolventValue b) (nativeShiftedInverse Γ hG hNC)

theorem nativeHuangMultiplier_selfAdjoint
    (hNC : ¬ IsCompact (Set.univ : Set (ActualPDE.Surface Γ))) (b : HuangMultiplier) :
    IsSelfAdjoint (nativeHuangMultiplier Γ hG hNC b) :=
  realHilbertCalc_selfAdjoint (resolventValue b) (nativeShiftedInverse Γ hG hNC)

theorem nativeHuangMultiplier_positive
    (hNC : ¬ IsCompact (Set.univ : Set (ActualPDE.Surface Γ))) (b : HuangMultiplier) :
    0 ≤ nativeHuangMultiplier Γ hG hNC b ∧
      nativeHuangMultiplier Γ hG hNC b ≤
        algebraMap ℝ (ActualPDE.L2Space Γ →L[ℂ] ActualPDE.L2Space Γ) b.endpoint :=
  huangHilbertCalc_positive (nativeShiftedInverse Γ hG hNC)
    (nativeShiftedInverse_selfAdjoint Γ hG hNC) (nativeShiftedInverse_spectrum Γ hG hNC) b

theorem nativeHuangSqrt_square
    (hNC : ¬ IsCompact (Set.univ : Set (ActualPDE.Surface Γ))) (b : HuangMultiplier) :
    IsSelfAdjoint (nativeHuangSqrt Γ hG hNC b) ∧
      nativeHuangSqrt Γ hG hNC b * nativeHuangSqrt Γ hG hNC b =
        nativeHuangMultiplier Γ hG hNC b :=
  huangHilbertCalc_sqrt (nativeShiftedInverse Γ hG hNC)
    (nativeShiftedInverse_spectrum Γ hG hNC) b

/-- Evaluation of the real functional calculus on an eigenvector, using the
difference quotient of the multiplier at its actual real eigenvalue. -/
theorem selfAdjoint_cfc_apply_eigen
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : E →L[ℂ] E) (hR : IsSelfAdjoint R) (u : E) (r : ℝ) (hU : R u = (r:ℂ) • u)
    (q : ℝ → ℝ) (hQ : Continuous q) (hD : DifferentiableAt ℝ q r) :
    cfc (p := IsSelfAdjoint) q R u = (q r : ℂ) • u := by
  let d := dslope q r
  have hd : Continuous d := by
    rw [← continuousOn_univ]
    exact (continuousOn_dslope univ_mem).mpr ⟨hQ.continuousOn,hD⟩
  have heq : q = fun x => q r+d x*(x-r) := by
    funext x
    have h := sub_smul_dslope q r x
    change (x-r)*d x = q x-q r at h
    linarith only [h]
  have hC : cfc q R = cfc (fun _ : ℝ => q r) R +
      cfc d R * (R - algebraMap ℝ (E →L[ℂ] E) r) := by
    conv_lhs => rw [heq]
    rw [cfc_add R _ _ continuous_const.continuousOn (by fun_prop),
      cfc_mul d (fun x => x-r) R hd.continuousOn (by fun_prop),
      cfc_sub (fun x : ℝ => x) (fun _ : ℝ => r) R continuous_id.continuousOn continuous_const.continuousOn,
      cfc_id' ℝ R hR,cfc_const r R hR]
  rw [hC,cfc_const _ R hR]
  change (q r : ℂ) • u + cfc d R (R u-(r:ℂ) • u) = _
  rw [hU,sub_self,map_zero,add_zero]

/-- The same actual resolvent calculus on any of the native eigenmodes
below the quarter threshold. -/
theorem nativeHuangMultiplier_eigen
    (hNC : ¬ IsCompact (Set.univ : Set (ActualPDE.Surface Γ))) (b : HuangMultiplier)
    (ell : ℝ) (hell : 0 ≤ ell) (hq : ell < 1/4)
    (v : ActualPDE.L2Space Γ) (hv : v ∈ eigenspace (ActualOperator.laplacian Γ hG) ell) :
    nativeHuangMultiplier Γ hG hNC b v = (laplaceValue b ell : ℂ) • v := by
  let R := nativeShiftedInverse Γ hG hNC
  let r := (ell+1)⁻¹
  have hE : 0 < ell+1 := by positivity
  have hr : 0 < r := inv_pos.mpr hE
  have hValue : r⁻¹-1 = ell := by dsimp only [r]; rw [inv_inv,add_sub_cancel_right]
  obtain ⟨hDomain,hEq⟩ := (mem_eigenspace_iff (ActualOperator.laplacian Γ hG) ell v).mp hv
  have hLeft : R (ActualOperator.laplacian Γ hG ⟨v,hDomain⟩ + v) = v :=
    (nativeShiftedInverse_spec Γ hG hNC).2.1 ⟨v,hDomain⟩
  have hScaled : ((ell:ℂ)+1) • R v = v := by
    rw [hEq,show (ell:ℂ) • v + v = ((ell:ℂ)+1) • v by rw [add_smul,one_smul],map_smul] at hLeft
    exact hLeft
  have hProd : (r:ℂ)*((ell:ℂ)+1) = 1 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_mul]
    have hUnit : r*(ell+1) = 1 := inv_mul_cancel₀ hE.ne'
    rw [hUnit]
  have hRv : R v = (r:ℂ) • v := by
    calc
      _ = ((r:ℂ)*((ell:ℂ)+1)) • R v := by rw [hProd,one_smul]
      _ = _ := by rw [mul_smul,hScaled]
  unfold nativeHuangMultiplier realHilbertCalc
  rw [selfAdjoint_cfc_apply_eigen R (nativeShiftedInverse_selfAdjoint Γ hG hNC)
    v r hRv _ (resolventValue_continuous b)
    (resolventValue_differentiableAt_below_quarter b r hr (hValue ▸ hq))]
  rw [resolventValue,ite_eq_left hr,hValue]

theorem nativeHuangMultiplier_constant
    (hNC : ¬ IsCompact (Set.univ : Set (ActualPDE.Surface Γ))) (b : HuangMultiplier) :
    nativeHuangMultiplier Γ hG hNC b (ActualOperator.oneL2 Γ) =
      (b.endpoint : ℂ) • ActualOperator.oneL2 Γ := by
  let u := ActualOperator.oneL2 Γ
  have hU : u ∈ eigenspace (ActualOperator.laplacian Γ hG) 0 :=
    WP.V5.Spectral.OriginalRayleigh.source_oneL2_mem_eigenspace_zero Γ hG
  obtain ⟨hUD,hEq⟩ := (mem_eigenspace_iff (ActualOperator.laplacian Γ hG) 0 u).mp hU
  have hZero : ActualOperator.laplacian Γ hG ⟨u,hUD⟩ = 0 := by simpa using hEq
  have hR : nativeShiftedInverse Γ hG hNC u = u := by
    have he := (nativeShiftedInverse_spec Γ hG hNC).2.1 ⟨u,hUD⟩
    simpa only [hZero,zero_add] using he
  unfold nativeHuangMultiplier realHilbertCalc
  have hFixed : nativeShiftedInverse Γ hG hNC u = ((1:ℝ):ℂ) • u := by simpa using hR
  rw [selfAdjoint_cfc_apply_eigen _ (nativeShiftedInverse_selfAdjoint Γ hG hNC)
    u 1 hFixed _ (resolventValue_continuous b) (resolventValue_differentiableAt_one b),
    resolventValue_one]

end WP.V5.Spectral.HuangContinuous
