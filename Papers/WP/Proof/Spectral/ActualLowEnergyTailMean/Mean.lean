import Papers.WP.Proof.Spectral.ActualLowEnergyTailMean.Budget
import Papers.WP.Proof.Spectral.Huang.AmbientFullMultiplicity.Measure
import Papers.WP.Proof.Spectral.Huang.LowEnergyTailTransfer.Counter

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Spectral.ActualLowMean
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.InverseShort
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Geometry.ConformalNormal
open WP.V5.Spectral.FullMultiplicity WP.V5.AmbientSpectral
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}
 (Top:MulticurveTopology.{u,v,w,z} G H) (A:AmbientRealization H)
 (AC:AmbientCurveCompatibility A Top) (B:SourceBundle A AC.complete_domain) (W:ClassicalWPSource B)
 (hGraph:SourceGraphCertificates W) (S:SpectralGeometry H) (RH:AmbientSpectralRealization A S)

include S RH

/-- Genuine actual count Borel regularity via the existing A-free
same-source full-multiplicity identity and original indexed Borel counts. -/
lemma actual_source_prefix_measurable (g n:ℕ) (hs:Stable g n) (t:ℝ) (ht:t < 1/4) :
    Measurable (fun X:G.Moduli g n (fun _=>0)=>
      ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val ≤ t}) := by
  have he:(fun X:G.Moduli g n (fun _=>0)=>
      ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val ≤ t})=
      fun X=>sourceEnergyMeasure S X {e|e.val ≤ t} := by
    funext X
    rw [WP.V5.AmbientMultiplicity.actual_lowEnergyMeasure_eq_source S A RH B W hGraph g n hs X]
  rw [he]
  exact WP.V5.Spectral.LowEnergyTailTransfer.source_prefix_measurable S g n t ht

variable (MI:MirzakhaniIntegration G H Top) (Slices:ClassicalBorderedSlices W)
 (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)

include MI Slices M N

/-- Actual appO Step3: ALL genera, original WP law and physical count.
The sole still-explicit OWN geometric input is the exact uniform actual
injectivity property, to be discharged by the separately proved supplier.
Borel count regularity, true real integrability/expectation and NN budget
are outputs; no modified-area measurability or wanted mean is a field. -/
theorem actual_low_tail_mean_of_uniform_injectivity (eps:ℝ) (heps:0 < eps)
    (hInj:∀(Gamma:SurfaceGroup)(n:ℕ)(C:LabelledCuspGeometry Gamma n),
      letI : DiscreteTopology C.lift.group:=C.discrete
      letI : IsCancelSMul C.lift.group ℍ:=C.free
      ENNReal.ofReal eps<globalInjectivityRadius (actualWeight C)) :
    ∃t0:ℝ,0 < t0 ∧ t0 < 1/4 ∧ ∀alpha:ℝ,0 < alpha→∃C:ℝ,0 < C ∧∃n0:ℕ,
      ∀(g n:ℕ)(hs:Stable g n),(g:ℝ) ≤ alpha*(n:ℝ)→n0 ≤ n→∀t:ℝ,0 < t→t ≤ t0→
        Measurable (fun X:G.Moduli g n (fun _=>0)=>
          ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val ≤ t}) ∧
        Integrable (fun X:G.Moduli g n (fun _=>0)=>
          (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val ≤ t}).toReal)
          (wpProbability G g n) ∧
        (∫X:G.Moduli g n (fun _=>0),
          (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val ≤ t}).toReal
          ∂wpProbability G g n)≤C*(n:ℝ)*Real.sqrt t ∧
        (∫⁻X:G.Moduli g n (fun _=>0),
          ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val ≤ t}
          ∂wpProbability G g n)≤ENNReal.ofReal (C*(n:ℝ)*Real.sqrt t) := by
  obtain ⟨J,r,hJ,hr,hCount⟩:=WP.V5.Spectral.FilledLowSpace.actual_low_count_bound_of_injectivity eps heps
  refine ⟨min r (1/8),lt_min hr (by norm_num),lt_of_le_of_lt (min_le_right _ _) (by norm_num),?_⟩
  intro alpha ha
  obtain ⟨Ci,hCi,N0,hN0,hInv⟩:=WP.V5.Spectral.AllGenusShort.actual_source_short_class_mean_all_genera
    Top A AC MI B W Slices M N (1/alpha) (one_div_pos.mpr ha)
  let q:ℝ:=100*collarB^2
  let base:ℝ:=2*Real.pi*(2*alpha+1)
  let V:ℝ:=base+q*Ci*collarDelta
  have hq:0 ≤ q:=by dsimp only [q];positivity
  have hbase:0 < base:=by dsimp only [base];positivity
  have hV:0 < V:=hbase.trans_le (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hq hCi.le) collarDelta_positive.le))
  refine ⟨J*V,mul_pos hJ hV,N0,?_⟩
  intro g n hs hgn hn t ht htr
  have hden:(1/alpha)*(g:ℝ) ≤ (n:ℝ) := by
    rw [one_div,mul_comm,←div_eq_mul_inv]
    exact (div_le_iff₀ ha).mpr (by nlinarith)
  have hti:t ≤ r:=htr.trans (min_le_left _ _)
  have htq:t < 1/4:=lt_of_le_of_lt (htr.trans (min_le_right _ _)) (by norm_num)
  let mu:=wpProbability G g n
  let :IsFiniteMeasure mu:=WP.RandomGeometry.wpProbability_isFinite G g n
  let I:G.Moduli g n (fun _=>0)→ℝ:=fun X=>shortInverseClassSum (sourceLift W g n hs X).group
    (source_actual_area_finite W hs X) collarDelta
  let F:G.Moduli g n (fun _=>0)→ℝ:=fun X=>base*(n:ℝ)+q*I X
  let K:G.Moduli g n (fun _=>0)→ℝ≥0∞:=fun X=>
    ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X) {e|e.val ≤ t}
  obtain ⟨hI,hEI⟩:=hInv g n hn hden hs collarDelta collarDelta_positive.le source_collarDelta_le_quarter
  have hI':Integrable I mu:=hI
  have hFI:Integrable F mu:=(integrable_const (base*(n:ℝ))).add (hI'.const_mul q)
  have hFD:Integrable (fun X=>J*F X*Real.sqrt t) mu:=(hFI.const_mul J).mul_const _
  have hK:Measurable K:=actual_source_prefix_measurable Top A AC B W hGraph S RH g n hs t htq
  have hpoint:∀X,(K X).toReal ≤ J*F X*Real.sqrt t := by
    intro X
    have hc:=hCount _ _ (sourceC Top A AC B W g n hs X) (hGraph g n hs X)
      (hInj _ _ (sourceC Top A AC B W g n hs X)) t ⟨ht,hti⟩
    exact hc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (actual_modified_area_source_upper Top A AC B W alpha g n hs hgn X) hJ.le)
      (Real.sqrt_nonneg t))
  have hKI:Integrable (fun X=>(K X).toReal) mu:=hFD.mono' hK.ennreal_toReal.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun X=>by
      rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
      exact hpoint X))
  have hmass:mu.real univ≤1 := by
    have hm:mu univ≤1 := by
      change (G.wpMeasure g n (fun _=>0) univ)⁻¹*G.wpMeasure g n (fun _=>0) univ≤1
      by_cases h0:G.wpMeasure g n (fun _=>0) univ=0
      · simp [h0]
      by_cases htop:G.wpMeasure g n (fun _=>0) univ=⊤
      · simp [htop]
      exact (ENNReal.inv_mul_cancel h0 htop).le
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hm).trans_eq (by simp)
  have hEF:(∫X,F X ∂mu)≤V*(n:ℝ) := by
    rw [integral_add (integrable_const (base*(n:ℝ))) (hI'.const_mul q),integral_const,integral_const_mul]
    change mu.real univ*(base*(n:ℝ))+q*(∫X,I X ∂mu)≤V*(n:ℝ)
    have hconst:=mul_le_mul_of_nonneg_right hmass (mul_nonneg hbase.le (Nat.cast_nonneg n))
    have hi:=mul_le_mul_of_nonneg_left hEI hq
    calc
      _ ≤ base*(n:ℝ)+q*(Ci*(n:ℝ)*collarDelta) :=add_le_add (by simpa only [one_mul] using hconst) hi
      _ = V*(n:ℝ):=by dsimp only [V];ring
  have hMean:(∫X,(K X).toReal ∂mu)≤(J*V)*(n:ℝ)*Real.sqrt t := by
    calc
      _ ≤ ∫X,J*F X*Real.sqrt t ∂mu:=integral_mono hKI hFD hpoint
      _ = J*(∫X,F X ∂mu)*Real.sqrt t :=by rw [integral_mul_const,integral_const_mul]
      _ ≤ J*(V*(n:ℝ))*Real.sqrt t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEF hJ.le) (Real.sqrt_nonneg _)
      _ = (J*V)*(n:ℝ)*Real.sqrt t:=by ring
  have hfinite:∀X,K X≠⊤:=fun X=>(WP.V5.Stage1.CriticalMatching.actualLowMeasure_window_lt_top
    (sourceLift W g n hs X).group (hGraph g n hs X) t).ne
  have hNN:(∫⁻X,K X ∂mu)=ENNReal.ofReal (∫X,(K X).toReal ∂mu) := by
    calc
      _ = ∫⁻X,ENNReal.ofReal (K X).toReal ∂mu:=lintegral_congr (fun X=>(ENNReal.ofReal_toReal (hfinite X)).symm)
      _ = _ :=(ofReal_integral_eq_lintegral_ofReal hKI (Filter.Eventually.of_forall (fun _=>ENNReal.toReal_nonneg))).symm
  exact ⟨hK,hKI,hMean,by rw [hNN];exact ENNReal.ofReal_le_ofReal hMean⟩
end WP.V5.Spectral.ActualLowMean
