import Papers.WP.Proof.Geometry.LineDifferenceAtlas

/-! The connection coefficients computed from the genuine frames recover the
actual action on arbitrary differentiable sections. -/
noncomputable section
open scoped ContDiff Manifold Topology
namespace WP.Geometry.LineConnection
open ProjectiveNodal ProjectiveLineBundle ProjectiveDeRham FubiniStudy
open Bundle Set

theorem globalFrame_localCoefficient (i : Bool) :
    hyperplaneLocalCoefficient i (globalFrame i) = fun _ => 1 := by
  funext z
  change hyperplaneSectionCoefficient i (globalFrame i) (pointPatch i z) = 1
  rw [hyperplaneSectionCoefficient_eq i _ _ (pointPatch_mem_lineChart i z)]
  exact globalFrame_coordinate i _ _

theorem connectionChartLinear_fubiniStudy (i : Bool) (z v : ℂ) :
    connectionChartLinear hyperplaneCovariantDerivative i z v = connectionCoeff z * v := by
  have h := hyperplaneCovariantDerivative_local i (globalFrame i) (pointPatch i z)
    (pointPatch_mem_lineChart i z) ((globalFrame_smooth i).mdifferentiableAt (by simp))
    (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z v)
  change connectionChartLinear hyperplaneCovariantDerivative i z v = _ at h
  rw [globalFrame_localCoefficient, lineChart_pointPatch] at h
  have hc : fderiv ℝ (fun _ : ℂ => (1 : ℂ)) z = 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (x := z) (c := (1 : ℂ))).fderiv
  rw [localCovariantDerivative, hc] at h
  simp only [_root_.zero_apply, zero_add, mul_one] at h
  have hv := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (chart_patch_derivative_identity i z)
  exact h.trans (congrArg (fun w => connectionCoeff z * w) hv)

theorem differenceChartLinear_intrinsic (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    (i : Bool) (p : PLine) (hp : p ∈ (lineChart i).source)
    (v : TangentSpace projectiveRealModel p) :
    differenceChartLinear D E i (lineChart i p)
      (mvfderiv projectiveRealModel (lineChart i) p v) = scalarDifference D E p v := by
  rw [differenceChartLinear_actual_pullback D E hD hE]
  change scalarDifference D E (pointPatch i (lineChart i p))
    (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) (lineChart i p)
      (mvfderiv projectiveRealModel (lineChart i) p v)) = _
  have he : pointPatch i (lineChart i p) = p := (lineChart i).left_inv hp
  rw [he]
  exact congrArg (scalarDifference D E p)
    (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (patch_chart_derivative_identity i p hp))

def localOperator (D : Connection) (i : Bool) (s : ℂ → ℂ) (z v : ℂ) : ℂ :=
  fderiv ℝ s z v + connectionChartLinear D i z v * s z

/-- No connection formula is assumed: the original Mathlib operator agrees
with the derivative plus the coefficient obtained from its own actual frame. -/
theorem connection_actual_local (D : Connection) (hD : ComplexCompatible D)
    (i : Bool) (s : ∀ p, HyperplaneFiber p) (p : PLine) (hp : p ∈ (lineChart i).source)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p) (v : TangentSpace projectiveRealModel p) :
    hyperplaneFiberEquiv i p hp (D s p v) =
      localOperator D i (hyperplaneLocalCoefficient i s) (lineChart i p)
        (mvfderiv projectiveRealModel (lineChart i) p v) := by
  have h := congrArg (hyperplaneFiberEquiv i p hp)
    (scalarDifference_section D hyperplaneCovariantDerivative hD fubiniStudy_complexCompatible s p hs v)
  rw [(hyperplaneFiberEquiv i p hp).map_sub, (hyperplaneFiberEquiv i p hp).map_smul,
    smul_eq_mul, hyperplaneCovariantDerivative_local i s p hp hs v,
    ← differenceChartLinear_intrinsic D hyperplaneCovariantDerivative hD
      fubiniStudy_complexCompatible i p hp v] at h
  change hyperplaneFiberEquiv i p hp (D s p v) -
    localCovariantDerivative (hyperplaneLocalCoefficient i s) (lineChart i p)
      (mvfderiv projectiveRealModel (lineChart i) p v) =
    (connectionChartLinear D i (lineChart i p) (mvfderiv projectiveRealModel (lineChart i) p v) -
      connectionChartLinear hyperplaneCovariantDerivative i (lineChart i p)
        (mvfderiv projectiveRealModel (lineChart i) p v)) * hyperplaneFiberEquiv i p hp (s p) at h
  rw [connectionChartLinear_fubiniStudy] at h
  have he : hyperplaneLocalCoefficient i s (lineChart i p) = hyperplaneFiberEquiv i p hp (s p) := by
    change hyperplaneSectionCoefficient i s (pointPatch i (lineChart i p)) = _
    have hpp : pointPatch i (lineChart i p) = p := (lineChart i).left_inv hp
    rw [hpp, hyperplaneSectionCoefficient_eq i s p hp]
  simp only [localOperator, localCovariantDerivative, he] at h ⊢
  linear_combination h

theorem scalarDifference_conformal (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) (p : PLine) :
    scalarDifference (ConformalChern.conformalCovariantDerivative φ hφ)
      hyperplaneCovariantDerivative p = ConformalChern.partialAt φ hφ p := by
  apply ContinuousLinearMap.ext
  intro v
  let i := preferredChart p
  have hp := preferredChart_mem p
  have h := scalarDifference_section _ _ (conformal_complexCompatible φ hφ)
    fubiniStudy_complexCompatible (globalFrame i) p
    ((globalFrame_smooth i).mdifferentiableAt (by simp)) v
  rw [ConformalChern.conformalCovariantDerivative_apply, add_sub_cancel_left] at h
  have hh := congrArg (hyperplaneFiberEquiv i p hp) h
  simpa only [(hyperplaneFiberEquiv i p hp).map_smul, globalFrame_coordinate,
    smul_eq_mul, mul_one] using hh.symm

end WP.Geometry.LineConnection
