import Papers.WP.Proof.Spectral.Supercritical.TrimmedMassRatio.EdgeEuler
import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualFiniteTrimmedArea

/-! Actual total trimming has a uniform relative area error. The denominator
is the original full quotient area; no retained-mass fraction or geometric
comparison estimate is supplied as an input field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.Stage1.TrimmedMassRatio
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory
open WP.V5.Stage1.FermiCollar
variable (Gamma:Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

/-- The original actual total area is positive in the same finite-area
normal setting. No empty-sInf or arbitrary normalization is used. -/
lemma actual_total_area_toReal_pos (hf:OrbitSurface.area Gamma univ≠⊤):
    0<(OrbitSurface.area Gamma univ).toReal:=by
  rw [CompleteFiniteType.geometric_gauss_bonnet Gamma hf,
    ENNReal.toReal_ofReal (by positivity)]
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (Nat.cast_pos.mpr (CompleteFiniteType.negativeEuler_pos Gamma hf))

/-- Uniformly for EVERY actual finite simple/disjoint cut, the SAME literal
remaining area ratio is between 1-3b/(2pi) and 1. Empty cuts are included. -/
theorem actual_trimmed_total_area_ratio
    (F:Finset (Classes.Primitive Gamma))
    (hs:∀c∈F,InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (hf:OrbitSurface.area Gamma univ≠⊤)(b:ℝ)(hb0:0≤b)
    (hb:∀c∈F,Classes.length Gamma c<b)(hsmall:b≤(2*Real.exp 1)⁻¹):
    (OrbitSurface.area Gamma (actualTrimmedAmbient Gamma F b)).toReal/
      (OrbitSurface.area Gamma univ).toReal∈Icc (1-3*b/(2*Real.pi)) 1:=by
  have hA:=actual_total_area_toReal_pos Gamma hf
  have hfin:OrbitSurface.area Gamma (actualTrimmedAmbient Gamma F b)≠⊤:=
    (lt_of_le_of_lt (measure_mono (subset_univ _)) (lt_top_iff_ne_top.mpr hf)).ne
  have hle:(OrbitSurface.area Gamma (actualTrimmedAmbient Gamma F b)).toReal≤
      (OrbitSurface.area Gamma univ).toReal:=ENNReal.toReal_mono hf (measure_mono (subset_univ _))
  have hloss:((F.card:ℝ≥0∞)*ENNReal.ofReal (2*b))≠⊤:=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hm:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin,hloss⟩)
    (actual_trimmed_total_mass_lower Gamma F hs b hb hsmall)
  rw [ENNReal.toReal_add hfin hloss,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hb0)] at hm
  have he:2*(F.card:ℝ)≤3*(CompleteFiniteType.negativeEuler Gamma hf:ℝ):=by
    exact_mod_cast actual_finite_cut_edge_euler_bound Gamma F hs hd hf
  have hGB:(OrbitSurface.area Gamma univ).toReal=
      2*Real.pi*(CompleteFiniteType.negativeEuler Gamma hf:ℝ):=by
    rw [CompleteFiniteType.geometric_gauss_bonnet Gamma hf,ENNReal.toReal_ofReal (by positivity)]
  have hfac:(1-3*b/(2*Real.pi))*(OrbitSurface.area Gamma univ).toReal=
      (OrbitSurface.area Gamma univ).toReal-3*b*(CompleteFiniteType.negativeEuler Gamma hf:ℝ):=by
    rw [hGB]
    field_simp
  constructor
  · apply (le_div_iff₀ hA).mpr
    rw [hfac]
    nlinarith [mul_le_mul_of_nonneg_left he hb0]
  · exact (div_le_one hA).mpr hle

end WP.V5.Stage1.TrimmedMassRatio
