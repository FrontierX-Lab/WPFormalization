import Papers.WP.Proof.Critical.PantsTrimming.Count
import Papers.WP.Proof.Critical.PantsTrimming.Scalar
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
open scoped ENNReal Topology
namespace WP.V5.Stage1.PantsTrimming
open Set MeasureTheory Filter WP.External
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)

/-- Original literal integer count, physical (0,L], exact positive K+1
threshold and actual normalized WP measure, including K=0. -/
theorem pantsCount_tail_probability_le (MI:MirzakhaniIntegration G H T)
    {g n:ℕ}(hg:1≤g)(L:ℝ)(K:ℕ) :
    MeasurableSet {X:G.Moduli g n (fun _=>0)|K<H.pantsCount X L} ∧
    (wpProbability G g n) {X|K<H.pantsCount X L}≤
      (∫⁻X,(H.pantsCount X L:ℝ≥0∞) ∂wpProbability G g n)/((K+1:ℕ):ℝ≥0∞) := by
  have hN:=pantsCount_nat_measurable T MI (n:=n) hg L
  have hE:=pantsCount_ennreal_measurable T MI (n:=n) hg L
  refine ⟨measurableSet_lt measurable_const hN,?_⟩
  have hM:=meas_ge_le_lintegral_div (μ:=wpProbability G g n) hE.aemeasurable
    (by positivity:((K+1:ℕ):ℝ≥0∞)≠0) (by finiteness:((K+1:ℕ):ℝ≥0∞)≠⊤)
  apply (measure_mono (show {X:G.Moduli g n (fun _=>0)|K<H.pantsCount X L}⊆
      {X|((K+1:ℕ):ℝ≥0∞)≤(H.pantsCount X L:ℝ≥0∞)} from ?_)).trans hM
  intro X hX
  change K<H.pantsCount X L at hX
  exact_mod_cast (show K+1≤H.pantsCount X L by omega)

/-- One tail constant BEFORE every critical cusp sequence. The same eventual
mean bound controls ALL integer K at once; no PPP or second moment is used. -/
theorem critical_pants_count_uniform_tail (MI:MirzakhaniIntegration G H T)
    (S:ℝ)(hS:0≤S)(c:ℝ)(hc:0≤c) :
    ∃B:ℝ,0<B ∧ ∀n:ℕ→ℕ,Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c)→
      ∀ᶠg in atTop,∀K:ℕ,
        MeasurableSet {X:G.Moduli g (n g) (fun _=>0)|K<H.pantsCount X S} ∧
        (wpProbability G g (n g)) {X|K<H.pantsCount X S}≤
          ENNReal.ofReal (B/((K+1:ℕ):ℝ)) := by
  let B:=mass c S+1
  have hB:0<B:=by dsimp only [B];linarith [mass_nonneg c S]
  refine ⟨B,hB,?_⟩
  intro n hn
  have hMean:=pantsCount_mean_tendsto T MI n c hc hn S hS
  have hLt:ENNReal.ofReal (mass c S)<ENNReal.ofReal B:=
    (ENNReal.ofReal_lt_ofReal_iff hB).mpr (by dsimp only [B];linarith)
  have hEvent:∀ᶠg in atTop,(∫⁻X:G.Moduli g (n g) (fun _=>0),
      (H.pantsCount X S:ℝ≥0∞) ∂wpProbability G g (n g))<ENNReal.ofReal B:=
    hMean.eventually (gt_mem_nhds hLt)
  filter_upwards [hEvent,eventually_ge_atTop (1:ℕ)] with g hm hg K
  obtain ⟨hMeas,hBound⟩:=pantsCount_tail_probability_le T MI hg S K
  refine ⟨hMeas,hBound.trans ?_⟩
  calc
    _≤ENNReal.ofReal B/((K+1:ℕ):ℝ≥0∞):=by gcongr
    _=ENNReal.ofReal (B/((K+1:ℕ):ℝ)):=by
      rw [ENNReal.ofReal_div_of_pos (by positivity)]
      simp only [ENNReal.ofReal_natCast]

/-- Source O_c(d^2) small-waist probability. C precedes ALL sequences n and
ALL fixed d in [0,1]; the eventual genus may depend on n and d. The d=0
branch is the actual empty original count, not a finite-prefix surrogate. -/
theorem critical_small_waist_quadratic (MI:MirzakhaniIntegration G H T)
    (c:ℝ)(hc:0≤c) :
    ∃C:ℝ,0<C ∧ ∀n:ℕ→ℕ,Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c)→
      ∀d:ℝ,0≤d→d≤1→∀ᶠg in atTop,
        MeasurableSet {X:G.Moduli g (n g) (fun _=>0)|0<H.pantsCount X d} ∧
        (wpProbability G g (n g)) {X|0<H.pantsCount X d}≤ENNReal.ofReal (C*d^2) := by
  let C:=c^2/(8*Real.pi^2)*Real.exp (1/2:ℝ)+1
  have hC:0<C:=by dsimp only [C];positivity
  refine ⟨C,hC,?_⟩
  intro n hn d hd hd1
  by_cases hd0:d=0
  · subst d
    refine Eventually.of_forall (fun g=>?_)
    simp only [pantsCount_zero (H:=H),lt_self_iff_false,Set.ofPred_false,measure_empty,
      zero_pow (by decide:2≠0),mul_zero,ENNReal.ofReal_zero]
    exact ⟨MeasurableSet.empty,le_rfl⟩
  · have hdPos:0<d:=lt_of_le_of_ne hd (Ne.symm hd0)
    have hMass:mass c d<C*d^2:=by
      have h:=mass_quadratic_bound c d hd hd1
      have hp:=sq_pos_of_pos hdPos
      dsimp only [C]
      nlinarith
    have hPos:0<C*d^2:=mul_pos hC (sq_pos_of_pos hdPos)
    have hLt:ENNReal.ofReal (mass c d)<ENNReal.ofReal (C*d^2):=
      (ENNReal.ofReal_lt_ofReal_iff hPos).mpr hMass
    have hMean:=pantsCount_mean_tendsto T MI n c hc hn d hd
    have hEvent:∀ᶠg in atTop,(∫⁻X:G.Moduli g (n g) (fun _=>0),
        (H.pantsCount X d:ℝ≥0∞) ∂wpProbability G g (n g))<ENNReal.ofReal (C*d^2):=
      hMean.eventually (gt_mem_nhds hLt)
    filter_upwards [hEvent,eventually_ge_atTop (1:ℕ)] with g hm hg
    obtain ⟨hMeas,hBound⟩:=pantsCount_tail_probability_le T MI hg d 0
    refine ⟨hMeas,?_⟩
    simp only [Nat.zero_add,Nat.cast_one,div_one] at hBound
    exact hBound.trans hm.le

end WP.V5.Stage1.PantsTrimming
