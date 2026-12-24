import Papers.WP.Proof.Local.ActualJointPrintedFamily.Parameters
import Papers.WP.Proof.Local.SourceMeanScaling.Functional

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set Filter MeasureTheory
open scoped BigOperators Classical Topology UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.CriticalAllWindows
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.SourceSlotRealization WP.Critical WP.V5.RootRegularity WP.V5.CompleteMean
open WP.V5.RawFibre WP.V5.Local.SphereFamily WP.V5.MeanScale WP.V5.RootLength
open WP.V5.Local.ParameterLaw WP.V5.AnnularMean WP.V5.NativeRootBudget
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
   F a b st L hL R hR j hj f
     ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val))


include hF in
/-- Genuine positive homogeneity of the original critical candidate integral. -/
theorem critical_pattern_integral_scale {k:ℕ}(p:SlotPattern k)(h a:ℕ)
    (st:WP.Stable h (a+k))(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
    (c:ℝ)(hc:0≤c)(f:BorelWindowTest R j) :
    criticalPatternIntegral F p h a st R hR j hj (scaleTest c hc f)=
      c*criticalPatternIntegral F p h a st R hR j hj f := by
  unfold criticalPatternIntegral
  simp_rw [sourceWPIntegral_scale W0 S F hF]
  rw [←integral_const_mul]
  congr 1
  funext y
  ring

include hF in
/-- All actual finite critical pattern/type/factorial sums retain the same scale. -/
theorem critical_full_formula_scale (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
    (c:ℝ)(hc:0≤c)(f:BorelWindowTest R j) :
    criticalFullFormula F R hR j hj (scaleTest c hc f)=
      c*criticalFullFormula F R hR j hj f := by
  unfold criticalFullFormula
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [mul_left_comm c]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _hh
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _ha
  by_cases hcap : 2*h.val+a.val+k.val≤rootCap R j+2
  · simp only [hcap,ite_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _hp
    by_cases hb : p.blocks.Nonempty
    · simp only [dite_eq_left hb]
      by_cases st : WP.Stable h.val (a.val+k.val)
      · simp only [dite_eq_left st]
        exact critical_pattern_integral_scale W0 S F hF (p.exterior hb)
          h.val a.val st R hR j hj c hc f
      · simp only [dite_eq_right st,mul_zero]
    · simp only [dite_eq_right hb,mul_zero]
  · simp only [hcap,ite_false,mul_zero]

include hF in
/-- The same explicit three-part critical functional is genuinely linear
under positive scaling of every original bounded test. -/
theorem critical_total_functional_scale (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
    (c:ℝ)(hc:0≤c)(f:BorelWindowTest R j) :
    criticalTotalFunctional F R hR j hj (scaleTest c hc f)=
      c*criticalTotalFunctional F R hR j hj f := by
  unfold criticalTotalFunctional
  rw [parabolicWindowFibre_scale, critical_full_formula_scale W0 S F hF]
  have he : (fun t:ℝ=>annularWeight R j (scaleTest c hc f).val t*t*
      criticalAnnularDensity (G:=G) t)=
      fun t=>c*(annularWeight R j f.val t*t*criticalAnnularDensity (G:=G) t) := by
    funext t
    rw [annularWeight_scale]
    ring
  rw [he,integral_const_mul]
  ring

include hF in
/-- Existing genuine unit-test infinity transfer at every real window,
written with the SAME full printed finite-density functional. -/
theorem unit_printed_infinity_tendsto (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
    (f:BorelWindowTest R j)(hf:∀a,|f.val a|≤1) :
    Tendsto (fun p:PositiveDensity=>fullPrintedLimitFunctional F p.val R hR j hj f)
      infinityParameterFilter (𝓝 (criticalTotalFunctional F R hR j hj f)) := by
  have ht : Tendsto (fun p:PositiveDensity=>WP.V5.FiniteMean.totalLimitFunctional
      F p.val R hR j hj f) infinityParameterFilter
      (𝓝 (criticalTotalFunctional F R hR j hj f)) := by
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    filter_upwards [(actual_family_infinity_uniform W0 S F hF R hR j hj
      (eps/2) (by positivity)).comap (fun p:PositiveDensity=>p.val)] with p hp
    simpa only [Real.dist_eq] using (hp f hf).trans_lt (by linarith : eps/2<eps)
  exact ht.congr' (Eventually.of_forall (fun p=>
    total_functional_eq_full_printed W0 S F hF p.val p.property R hR j hj f))

include hF in
/-- No arbitrary outside-unit scalar extension: actual critical homogeneity
and actual bounded-test normalization give the original ALL-bounded limit. -/
theorem bounded_printed_infinity_tendsto (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
    (f:BorelWindowTest R j) :
    Tendsto (fun p:PositiveDensity=>fullPrintedLimitFunctional F p.val R hR j hj f)
      infinityParameterFilter (𝓝 (criticalTotalFunctional F R hR j hj f)) := by
  obtain ⟨C,hC,hf⟩ := f.property.2
  obtain ⟨q,hq,he⟩ := exists_unit_rescaling f C hC hf
  rw [he]
  have hh := (unit_printed_infinity_tendsto W0 S F hF R hR j hj q hq).const_mul (C+1)
  simpa only [fullPrintedLimitFunctional_scale W0 S F hF,
    critical_total_functional_scale W0 S F hF] using hh

end WP.V5.Local.CriticalAllWindows
