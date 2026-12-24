import Papers.WP.Proof.Geometry.SimpleSmallWaist.SimpleWeights
import Papers.WP.Proof.Coefficients.V5SimpleWaistBounds.Cutoff
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.WaistTest

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.SmallWaist
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.CoefficientsVolume.SimpleWaist

/-- Strict original removed waist interval; the endpoint d is retained by
the closed [d,T] truncation, and zero has no primitive curve. -/
def smallWeight (W : ℝ→ℝ) (d : ℝ) : ℝ→ℝ :=
  (Iio d).indicator (fun t => |simpleWaistWeight W t|)

lemma smallWeight_nonneg (W : ℝ→ℝ) (d t : ℝ) : 0 ≤ smallWeight W d t := by
  by_cases h : t<d <;> simp [smallWeight,Set.indicator,h]

lemma smallWeight_le_abs (W : ℝ→ℝ) (d t : ℝ) :
    smallWeight W d t≤|simpleWaistWeight W t| := by
  by_cases h : t<d <;> simp [smallWeight,Set.indicator,h]

lemma smallWeight_measurable (W : ℝ→ℝ) (hW : Measurable W) (d : ℝ) :
    Measurable (smallWeight W d) :=
  ((waist_weight_measurable W hW).abs).indicator measurableSet_Iio

/-- The literal finite sum over ALL actual unoriented simple primitive
curves of length strictly less than d; all repetitions stay in J_W. -/
def smallStatistic {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G) (W : ℝ→ℝ) (d : ℝ)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) : ℝ :=
  simpleSum H X d (smallWeight W d)

/-- Genuine logarithmic repetition integration at the origin. This NN
version proves finiteness as well as the source's d²(1+|log d|) bound. -/
lemma small_weight_jacobian_bound (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W)
    (hsupport : HasCompactSupport W) (heven : ∀t : ℝ,W (-t)=W t) :
    ∃C : ℝ,0<C ∧ ∀d∈Icc (0 : ℝ) 1,
      (∫⁻t in Icc 0 d,ENNReal.ofReal (smallWeight W d t)*ENNReal.ofReal t)≤
        ENNReal.ofReal (C*d^2*(1+|Real.log d|)) := by
  obtain ⟨C,hC,hbound⟩ := simple_waist_logarithmic_bound_proof W hsmooth hsupport heven
  refine ⟨C,hC,?_⟩
  intro d hd
  by_cases hd0 : d=0
  · subst d
    simp
  have hdp : 0<d := lt_of_le_of_ne hd.1 (Ne.symm hd0)
  let B : ℝ := C*d*(1+|Real.log d|)
  have hB : 0≤B := by dsimp only [B];positivity
  have hpoint (t : ℝ) (ht : t∈Icc (0 : ℝ) d) : t*smallWeight W d t≤B := by
    by_cases ht0 : t=0
    · subst t
      simpa only [zero_mul] using hB
    have htp : 0<t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    calc
      _ ≤ t*|simpleWaistWeight W t| := mul_le_mul_of_nonneg_left (smallWeight_le_abs W d t) ht.1
      _ ≤ t*(C*(1+|Real.log t|)) :=
        mul_le_mul_of_nonneg_left (hbound t ⟨htp,ht.2.trans hd.2⟩) ht.1
      _ = C*(t*(1+|Real.log t|)) := by ring
      _ ≤ C*(d*(1+|Real.log d|)) :=
        mul_le_mul_of_nonneg_left (logarithmic_cutoff_monotone t d htp ht.2 hd.2) hC.le
      _ = B := by dsimp only [B];ring
  calc
    _ ≤ ∫⁻_t in Icc 0 d,ENNReal.ofReal B := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      rw [mul_comm,←ENNReal.ofReal_mul ht.1]
      exact ENNReal.ofReal_le_ofReal (hpoint t ht)
    _ = ENNReal.ofReal (B*d) := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
        ←ENNReal.ofReal_mul hB]
    _ = _ := by congr 1;dsimp only [B];ring

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include T MI in
/-- ORIGINAL actual small-waist estimate, uniform for n/g in any fixed
compact subinterval of (0,infinity). Both real integrability and the true
first mean are derived from the same MI and ALL-edge coefficient bounds.
The initial genus prefix is unrestricted. No desired density/mean field. -/
theorem simple_small_waist_first_mean (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W)
    (hsupport : HasCompactSupport W) (heven : ∀t : ℝ,W (-t)=W t)
    (a b : ℝ) (ha : 0<a) :
    ∃C : ℝ,0<C ∧ ∃N : ℕ,∀g : ℕ,N≤g → ∀n : ℕ,
      (n : ℝ)/(g : ℝ)∈Icc a b → ∀d∈Icc (0 : ℝ) 1,
      Integrable (fun X : G.Moduli g n (fun _ => 0) => smallStatistic H W d X) (wpProbability G g n) ∧
      (∫X : G.Moduli g n (fun _ => 0),smallStatistic H W d X ∂wpProbability G g n)/(g : ℝ)≤
        C*d^2*(1+|Real.log d|) := by
  obtain ⟨A,hA,N,hN⟩ := simple_weighted_nn_compact_upper H T MI a b ha
  obtain ⟨B,hB,hweight⟩ := small_weight_jacobian_bound W hsmooth hsupport heven
  refine ⟨A*B,mul_pos hA hB,max 2 N,?_⟩
  intro g hg n hn d hd
  have hg2 : 2≤g := (le_max_left _ _).trans hg
  have hgp : 0<(g : ℝ) := by exact_mod_cast (by omega : 0<g)
  let f : ℝ→ℝ≥0∞ := fun t => ENNReal.ofReal (smallWeight W d t)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (smallWeight_measurable W hsmooth.continuous.measurable d)
  have hm := simpleSum_nn_measurable H T MI (g:=g) (n:=n) (by omega) d f hf
  have hi := hN g ((le_max_right _ _).trans hg) n hn d hd.2 f hf
  have hup : (∫⁻X : G.Moduli g n (fun _ => 0),simpleSum H X d f ∂wpProbability G g n)≤
      ENNReal.ofReal ((g : ℝ)*A)*ENNReal.ofReal (B*d^2*(1+|Real.log d|)) :=
    hi.trans (mul_le_mul' le_rfl (hweight d hd))
  have hfin : (∫⁻X : G.Moduli g n (fun _ => 0),simpleSum H X d f ∂wpProbability G g n)≠⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hup
  have he : (fun X : G.Moduli g n (fun _ => 0) => (simpleSum H X d f).toReal)=
      fun X => smallStatistic H W d X := by
    funext X
    exact simpleSum_ofReal_toReal H X d _ (smallWeight_nonneg W d)
  have hint := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  rw [he] at hint
  refine ⟨hint,?_⟩
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hup
  have hreal := integral_toReal (μ:=wpProbability G g n) hm.aemeasurable
    (Eventually.of_forall fun X => lt_top_iff_ne_top.mpr (simpleSum_ofReal_ne_top H X d (smallWeight W d)))
  rw [←hreal,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤(g : ℝ)*A),
    ENNReal.toReal_ofReal (by positivity : 0≤B*d^2*(1+|Real.log d|))] at ht
  apply (div_le_iff₀ hgp).mpr
  nlinarith only [ht]

end WP.V5.Stage1.SmallWaist
