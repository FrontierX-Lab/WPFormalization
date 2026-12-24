import Papers.WP.Proof.Local.TwoRootKernelUpper.Integrated

/-! Literal actual WP root integrals divided by their OWN actual volume.
Zero-volume cases are proved directly from the same zero measure; no
positivity, desired normalization, or independence field is added. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairKernelFold
open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre WP.V5.Spectral
open WP.V5.Local.BorderedSource
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)

/-- A literal actual I_f vanishes if its OWN actual WP volume is zero,
since the original finite measure itself is then zero. -/
theorem actual_root_integral_zero_of_volume_zero (h a k : ℕ) (st : WP.Stable h (a+k))
    (x : Fin k→ℝ) (hx : ∀i,0<x i) (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : BorelWindowTest R j)
    (hv : wpVolume G h (a+k) (carrierBoundaryLengths a x)=0) :
    sourceWPIntegral F h a k st x hx R hR j hj f=0:=by
  have hfin:=G.finite_volume h (a+k) (carrierBoundaryLengths a x) st
    (carrier_lengths_nonnegative a x hx)
  have hm : G.wpMeasure h (a+k) (carrierBoundaryLengths a x)=0:=by
    apply MeasureTheory.Measure.measure_univ_eq_zero.mp
    exact (ENNReal.toReal_eq_zero_iff _).mp hv |>.resolve_right hfin
  simp only [sourceWPIntegral,hm,integral_zero_measure]

/-- Exact root-volume cancellation for the original source I_f, including
zero-volume and signed-test cases. No division-by-positive-volume premise. -/
theorem actual_root_ratio_volume (h a k : ℕ) (st : WP.Stable h (a+k))
    (x : Fin k→ℝ) (hx : ∀i,0<x i) (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : BorelWindowTest R j) :
    (sourceWPIntegral F h a k st x hx R hR j hj f /
      wpVolume G h (a+k) (carrierBoundaryLengths a x))*
        wpVolume G h (a+k) (carrierBoundaryLengths a x)=
      sourceWPIntegral F h a k st x hx R hR j hj f:=by
  by_cases hv : wpVolume G h (a+k) (carrierBoundaryLengths a x)=0
  · rw [actual_root_integral_zero_of_volume_zero F h a k st x hx R hR j hj f hv]
    simp
  · exact div_mul_cancel₀ _ hv

/-- The NN root functional factor is its actual signed ratio times the
actual finite WP mass, with exact coefficient one. -/
theorem actual_root_ofReal_ratio_volume (h a k : ℕ) (st : WP.Stable h (a+k))
    (x : Fin k→ℝ) (hx : ∀i,0<x i) (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : BorelWindowTest R j) :
    ENNReal.ofReal (sourceWPIntegral F h a k st x hx R hR j hj f /
      wpVolume G h (a+k) (carrierBoundaryLengths a x))*
        ENNReal.ofReal (wpVolume G h (a+k) (carrierBoundaryLengths a x))=
      ENNReal.ofReal (sourceWPIntegral F h a k st x hx R hR j hj f):=by
  have hvn : 0≤wpVolume G h (a+k) (carrierBoundaryLengths a x):=ENNReal.toReal_nonneg
  rw [←ENNReal.ofReal_mul' hvn,
    actual_root_ratio_volume F h a k st x hx R hR j hj f]

end WP.V5.Stage1.PairKernelFold
