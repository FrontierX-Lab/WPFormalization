import Papers.WP.Proof.AlgebraicGeometry.ActualComplexIntegralDensities

/-! Oriented integration, independence of the partition and Stokes on the chart diagram. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

open MeasureTheory Function ContinuousAlternatingMap

variable {I A : Type} {m n N M : ℕ}

namespace TracePartition

open IntegralOperator
variable {C : OpenSmoothChartArrows I A (RealChartPoint m)} (U : TracePartition C N)

theorem integrable_weight (β : C.forms m) (k : Fin N) :
    Integrable ((multiply β).val (U.chart k) (U.weight k)) :=
  ((multiply β).compact _ _ (U.smooth k) (U.compact k) (U.inside k)).1

def top : C.forms m →ₗ[ℝ] ℝ where
  toFun β := ∑ k, ∫ z, (multiply β).val (U.chart k) (U.weight k) z
  map_add' α β := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_add (U.integrable_weight α k) (U.integrable_weight β k)]
    simp [multiply, mul_add]
  map_smul' c β := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with z
    simp [multiply, mul_left_comm]

theorem top_eq {V : TracePartition C M} (h : U.Exchange V) : V.top = U.top := by
  ext α
  simpa only [top, LinearMap.coe_mk, AddHom.coe_mk, multiply, one_mul] using
    U.exchange_sum V h (multiply α)

variable {B : OpenSmoothChartArrows I A (RealChartPoint (n + 1))}
variable (V : TracePartition B N)

theorem chart_stokes (α : B.forms n) (k : Fin N) :
    (∫ z, (multiply (B.differential n α)).val (V.chart k) (V.weight k) z) +
      (∫ z, (derivative α).val (V.chart k) (V.weight k) z) = 0 := by
  let i := V.chart k
  let b := Pi.basisFun ℝ (Fin (n + 1))
  let χ := V.weight k
  let cut := fun x => χ x • α.val i x
  have hCut : ContDiff ℝ ∞ cut :=
    contDiff_chartCutoff (B.chartOpen i) (V.smooth k) (V.inside k) (α.property.1 i)
  have hc : HasCompactSupport cut := (V.compact k).smul_right
  have hs : tsupport cut ⊆ B.chart i :=
    (tsupport_smul_subset_left χ (α.val i)).trans (V.inside k)
  obtain ⟨hint,ht⟩ :=
    (derivative α).compact i χ (V.smooth k) (V.compact k) (V.inside k)
  rw [← integral_add (V.integrable_weight _ k) hint]
  have hZero := realModelTopIntegral_extDeriv_eq_zero cut (hCut.of_le (by simp)) hc
  have hBasis : (b : Fin (n + 1) → RealChartPoint (n + 1)) = fun j => Pi.single j 1 :=
    funext fun j => Pi.basisFun_apply ℝ (Fin (n + 1)) j
  rw [realModelTopIntegral, ← hBasis] at hZero
  refine Eq.trans ?_ hZero
  apply integral_congr_ae
  filter_upwards with z
  change χ z * (B.differential n α).val i z b + (derivative α).val i χ z = extDeriv cut z b
  by_cases hz : z ∈ B.chart i
  · have H := extDeriv_chartCutoff ((V.smooth k).differentiable (by simp) z)
      ((B.smoothAt α i hz).differentiableAt (by simp))
    simpa only [cut, χ, derivative, B.differential_apply α i hz,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      using congrArg (fun η : RealChartPoint (n + 1) [⋀^Fin (n + 1)]→L[ℝ] ℝ =>
        η b) H.symm
  · have hχ : χ z = 0 := by
      by_contra h
      exact hz (V.inside k (subset_tsupport _ h))
    have hD : (derivative α).val i χ z = 0 := by
      by_contra h
      exact hz (V.inside k (ht h))
    have hT : z ∉ tsupport cut := fun h => hz (hs h)
    simp only [hχ, hD, zero_mul, add_zero, extDeriv, fderiv_of_notMem_tsupport ℝ hT,
      ← alternatizeUncurryFinCLM_apply, _root_.map_zero, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply]

theorem stokes (h : V.Exchange V) (α : B.forms n) : V.top (B.differential n α) = 0 := by
  have hz := Finset.sum_eq_zero (s := Finset.univ) fun k _ => V.chart_stokes α k
  rw [Finset.sum_add_distrib, V.exchange_sum V h (derivative α)] at hz
  simpa only [top, LinearMap.coe_mk, AddHom.coe_mk, derivative_one, mul_zero, integral_zero,
    Finset.sum_const_zero, add_zero] using hz

theorem boundaries (h : U.Exchange U) :
    C.exactForms m ≤ LinearMap.ker (U.top.comp (C.closedForms m).subtype) := by
  cases m with
  | zero => exact C.exactForms_le_ker_integral_zero U.top
  | succ n => exact C.exactForms_le_ker_integral_succ U.top (U.stokes h)

def integral (h : U.Exchange U) : C.closedFormQuotient m →ₗ[ℝ] ℝ :=
  C.integrateQuotient m U.top (U.boundaries h)

theorem integral_eq {V : TracePartition C M}
    (hu : U.Exchange U) (hv : V.Exchange V) (h : U.Exchange V) :
    V.integral hv = U.integral hu := by
  ext β
  change V.top β.val = U.top β.val
  rw [U.top_eq h]

end TracePartition

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
