import Papers.WP.Proof.Geometry.QuotientHausdorff.FundamentalDomain
import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.QuotientH1
open WP.Geometry.HyperbolicModel

variable (Gamma:Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

omit [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] in
/-- The literal discrete isometric action preserves normalized H1.
This is independent of Poincare VOLUME invariance. -/
theorem hausdorff_one_smulInvariant:
    SMulInvariantMeasure Gamma ℍ (Measure.hausdorffMeasure 1:Measure ℍ):=inferInstance

/-- Genuine H1 fundamental-domain unfolding for ANY nonnegative test.
The actual countable deck group is reused; no SFinite hypothesis occurs. -/
theorem hausdorff_one_lintegral_eq_tsum_fundamentalDomain (f:ℍ → ℝ≥0∞):
    (∫⁻z,f z ∂(Measure.hausdorffMeasure 1:Measure ℍ))=
      ∑'g:Gamma,∫⁻z in OrbitSurface.fundamentalDomain Gamma,f (g • z)
        ∂(Measure.hausdorffMeasure 1:Measure ℍ):=
  (isFundamentalDomain_hausdorff_one Gamma).lintegral_eq_tsum'' f

/-- Exact integral normalization of ACTUAL quotient H1 through the SAME
Borel transversal. Measurability is the original quotient Borel structure. -/
theorem quotient_lintegral_eq_fundamentalDomain
    (f:OrbitSurface Gamma → ℝ≥0∞) (hf:Measurable f):
    (∫⁻q,f q ∂(Measure.hausdorffMeasure 1:Measure (OrbitSurface Gamma)))=
      ∫⁻z in OrbitSurface.fundamentalDomain Gamma,f (OrbitSurface.projection Gamma z)
        ∂(Measure.hausdorffMeasure 1:Measure ℍ):=
  ((projection_fundamentalDomain_hausdorff_one_measurePreserving Gamma).lintegral_comp hf).symm

/-- The same normalization on EVERY Borel quotient set, rather than only
on total mass or an almost-everywhere scalar surrogate. -/
theorem quotient_setLIntegral_eq_fundamentalDomain
    (T:Set (OrbitSurface Gamma)) (hT:MeasurableSet T)
    (f:OrbitSurface Gamma → ℝ≥0∞) (hf:Measurable f):
    (∫⁻q in T,f q ∂(Measure.hausdorffMeasure 1:Measure (OrbitSurface Gamma)))=
      ∫⁻z in OrbitSurface.projection Gamma ⁻¹' T∩OrbitSurface.fundamentalDomain Gamma,
        f (OrbitSurface.projection Gamma z) ∂(Measure.hausdorffMeasure 1:Measure ℍ):=by
  have h:=(projection_fundamentalDomain_hausdorff_one_measurePreserving Gamma).setLIntegral_comp_preimage hT hf
  rw [Measure.restrict_restrict ((OrbitSurface.measurable_projection Gamma) hT)] at h
  exact h.symm

end WP.V5.Stage1.QuotientH1
