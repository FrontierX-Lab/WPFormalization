import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.RealInverseGerm
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ActualCellRealBounds
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.MarkedRealBounds
import Mathlib.Analysis.Analytic.IsolatedZeros
import Papers.WP.Proof.Analysis.CoefficientScaling

/-! OWN actual-cell identification. A common small-x bounded triangle
contraction identifies the SAME cell-series family with the actual Bessel
inverse. Analytic uniqueness then identifies every coefficient exactly. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis Set Filter MeasureTheory
open WP.V5.BC (criticalZ criticalXi criticalXi_pos)
open scoped Topology

lemma angularRealModel_zero_outside (y θ:ℝ) (hθ:θ∉Ico (0:ℝ) Real.pi) :
    angularRealModel y θ=0 := Set.indicator_of_notMem hθ _

lemma actual_cell_family_real_right :
    ∀ᶠ x:ℝ in 𝓝[>] 0,∀ θ ∈ Ico (0:ℝ) Real.pi,
      actualCellGerm θ (x:ℂ)=markedEntire θ (actualInverseGerm (x:ℂ)) := by
  have hR:∀ᶠ x:ℝ in 𝓝[>] 0,x<cellSeriesRadius:=
    (eventually_lt_nhds cellSeriesRadius_pos).filter_mono nhdsWithin_le_nhds
  have hTiny:∀ᶠ x:ℝ in 𝓝[>] 0,x<1/(16*Real.pi^2):=
    (eventually_lt_nhds (by positivity : (0:ℝ)<1/(16*Real.pi^2))).filter_mono nhdsWithin_le_nhds
  have hξ:∀ᶠ x:ℝ in 𝓝[>] 0,x<criticalXi:=
    (eventually_lt_nhds criticalXi_pos).filter_mono nhdsWithin_le_nhds
  filter_upwards [actualInverseGerm_real_right,hR,hTiny,hξ,self_mem_nhdsWithin] with x hW hxR hxTiny hxξ hx0
  have hx:0<x:=hx0
  have hxAbs:|x|<cellSeriesRadius:=by rw [abs_of_pos hx];exact hxR
  have ht:x*(16*Real.pi^2)<1:=(lt_div_iff₀ (by positivity)).mp hxTiny
  have hSmall:4*Real.pi^2*x ≤ 1/2:=by nlinarith
  let y:ℝ:=scaledRealInverse x
  have hy:y ∈ Icc 0 criticalZ:=⟨hW.2.1.le,hW.2.2.1.le⟩
  have hS:scaledInverseMap (y:ℂ)=(x:ℂ):=(scaledRealInverse_root x ⟨hx.le,hxξ⟩).2
  have hFG:actualCellReal x=angularRealModel y := by
    apply actual_small_triangle_fixedpoint_unique (actualCellReal x) (angularRealModel y) x (4*x)
      (actualCellReal_measurable x hxAbs) (angularRealModel_measurable y) (by positivity)
    · intro t
      exact (actualCellReal_abs_bound x hx.le hxR hSmall t).trans (by linarith)
    · intro t
      exact (angularRealModel_bound y hy t).trans (by linarith [hW.2.2.2])
    · nlinarith
    · exact actualCellReal_zero_outside x hxAbs
    · exact angularRealModel_zero_outside y
    · exact actualCellReal_equation x hx.le hxR
    · intro θ hθ
      rw [boxedOperator_eq_full (angularRealModel y) (angularRealModel_zero_outside y) θ]
      exact angularRealModel_equation y x θ hθ hS
  intro θ hθ
  rw [actualCellGerm_real θ x hxAbs,hW.1,markedEntire_real]
  change (actualCellReal x θ:ℂ)=(markedReal θ y:ℂ)
  rw [congrFun hFG θ,angularRealModel,Set.indicator_of_mem hθ]

lemma analytic_complex_germ_eq_of_real_right (f g:ℂ→ℂ)
    (hf:AnalyticAt ℂ f 0) (hg:AnalyticAt ℂ g 0)
    (he:∀ᶠ x:ℝ in 𝓝[>] 0,f (x:ℂ)=g (x:ℂ)) : f=ᶠ[𝓝 0]g := by
  have ht:Tendsto (fun x:ℝ=>(x:ℂ)) (𝓝[>] 0) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [mem_compl_iff,mem_singleton_iff]
      exact_mod_cast (ne_of_gt (hx:0<x))
  exact (hf.frequently_eq_iff_eventually_eq hg).mp (ht.frequently he.frequently)

lemma actual_cell_marked_germ (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi) :
    actualCellGerm θ=ᶠ[𝓝 0](fun z:ℂ=>markedEntire θ (actualInverseGerm z)) := by
  apply analytic_complex_germ_eq_of_real_right _ _
    (actualCellGerm_analytic θ 0 (by simpa only [norm_zero] using cellSeriesRadius_pos))
    (analyticMarkedGerm_analytic θ)
  exact actual_cell_family_real_right.mono (fun x hx=>hx θ hθ)

lemma actual_cell_marked_coefficient (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi) (N:ℕ) :
    ((treeCoefficient N θ).toReal:ℂ)=
      WP.coeff (fun z:ℂ=>markedEntire θ (actualInverseGerm z)) N := by
  rw [←actualCellGerm_coeff]
  exact coeff_congr_of_eventuallyEq _ _ (actual_cell_marked_germ θ hθ) N

end WP.V5.Brownian.BC.CoefficientRoot
