import Papers.WP.Proof.Critical.PantsTrimming.Bounds

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
open scoped ENNReal Topology
namespace WP.V5.Stage1.PantsTrimming
open Set MeasureTheory Filter WP.External
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)

/-- Genuine source K/d truncation of the SAME original pants process.
Choose d and K BEFORE all critical cusp sequences; after the eventual genus,
EVERY smaller d' and larger K' works simultaneously. No PPP, moment,
probability law, truncation conclusion or spectral interface is a premise. -/
theorem original_pants_two_cutoff_trimming
    (MI:MirzakhaniIntegration G H T)(S:ℝ)(hS:0<S)(c:ℝ)(hc:0≤c)
    (ε:ℝ)(hε:0<ε) :
    ∃d:ℝ,0<d ∧ d<S ∧ d≤1 ∧ ∃K:ℕ,
      ∀n:ℕ→ℕ,Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c)→
      ∀ᶠg in atTop,∀d':ℝ,0≤d'→d'≤d→∀K':ℕ,K≤K'→
        MeasurableSet ({X:G.Moduli g (n g) (fun _=>0)|0<H.pantsCount X d'}∪
          {X|K'<H.pantsCount X S}) ∧
        (wpProbability G g (n g)) ({X|0<H.pantsCount X d'}∪{X|K'<H.pantsCount X S})≤
          ENNReal.ofReal ε := by
  obtain ⟨C,hC,hSmall⟩:=critical_small_waist_quadratic T MI c hc
  obtain ⟨B,hB,hTail⟩:=critical_pants_count_uniform_tail T MI S hS.le c hc
  let d:=min (S/2) (min 1 (Real.sqrt (ε/(4*C))))
  have hr:0<ε/(4*C):=by positivity
  have hd:0<d:=lt_min (by linarith) (lt_min zero_lt_one (Real.sqrt_pos.mpr hr))
  have hdS:d<S:=(min_le_left _ _).trans_lt (by linarith)
  have hd1:d≤1:=(min_le_right _ _).trans (min_le_left _ _)
  have hdRoot:d≤Real.sqrt (ε/(4*C)):=(min_le_right _ _).trans (min_le_right _ _)
  have hdSq:d^2≤ε/(4*C):=by
    have h:=pow_le_pow_left₀ hd.le hdRoot 2
    rwa [Real.sq_sqrt hr.le] at h
  have hSmallε:C*d^2≤ε/4:=by
    calc
      C*d^2≤C*(ε/(4*C)):=mul_le_mul_of_nonneg_left hdSq hC.le
      _=ε/4:=by field_simp [hC.ne']
  obtain ⟨K,hK⟩:=exists_nat_gt (4*B/ε)
  have hTailε:B/((K+1:ℕ):ℝ)≤ε/4:=by
    apply (div_le_iff₀ (by positivity:0<((K+1:ℕ):ℝ))).mpr
    have hMul:4*B<(K:ℝ)*ε:=(div_lt_iff₀ hε).mp hK
    simp only [Nat.cast_add,Nat.cast_one]
    nlinarith
  refine ⟨d,hd,hdS,hd1,K,?_⟩
  intro n hn
  filter_upwards [hSmall n hn d hd.le hd1,hTail n hn,eventually_ge_atTop (1:ℕ)] with g hs ht hg
  intro d' _hd' hdd K' hKK
  have hMeasS:=pantsCount_nat_measurable T MI (n:=n g) hg d'
  have hMeasL:=pantsCount_nat_measurable T MI (n:=n g) hg S
  refine ⟨(measurableSet_lt measurable_const hMeasS).union
    (measurableSet_lt measurable_const hMeasL),?_⟩
  have hSub:({X:G.Moduli g (n g) (fun _=>0)|0<H.pantsCount X d'}∪
      {X|K'<H.pantsCount X S})⊆
      ({X|0<H.pantsCount X d}∪{X|K<H.pantsCount X S}):=by
    intro X hX
    rcases hX with hX|hX
    · exact Or.inl (hX.trans_le (pantsCount_mono (H:=H) X hdd))
    · exact Or.inr (lt_of_le_of_lt hKK hX)
  calc
    _≤(wpProbability G g (n g)) ({X|0<H.pantsCount X d}∪{X|K<H.pantsCount X S}):=
      measure_mono hSub
    _≤(wpProbability G g (n g)) {X|0<H.pantsCount X d}+
        (wpProbability G g (n g)) {X|K<H.pantsCount X S}:=measure_union_le _ _
    _≤ENNReal.ofReal (C*d^2)+ENNReal.ofReal (B/((K+1:ℕ):ℝ)):=add_le_add hs.2 (ht K).2
    _≤ENNReal.ofReal ε:=by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

end WP.V5.Stage1.PantsTrimming
