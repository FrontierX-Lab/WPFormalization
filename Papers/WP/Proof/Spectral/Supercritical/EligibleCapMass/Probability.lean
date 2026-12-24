import Papers.WP.Proof.Spectral.Supercritical.EligibleCapMass.Mean
import Papers.WP.Proof.RandomGeometry.GeneralPlanarDensitySaddle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The genuine all-eligible-cap budget is negligible compared to genus.
The actual retained-cut mass still needs its geometric inclusion dictionary. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.EligibleCapMass
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open scoped ENNReal _root_.Topology
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    (H:HyperbolicCurveGeometry.{u,v,w} G)(T:MulticurveTopology.{u,v,w,z} G H)
    (MI:MirzakhaniIntegration G H T)

lemma actual_effective_scale_le_genus (M:ℝ)(g n:ℕ)(hg:1≤g)(hden:(n:ℝ)≤M*(g:ℝ)):
    primitivePlanarEffectiveScale g n≤(M*xCritical/(4*physicalP))*(g:ℝ):=by
  have hP:0<physicalP:=by unfold physicalP; positivity
  have hx:=primitive_saddle_mem_closed g n hg
  unfold primitivePlanarEffectiveScale
  change (n:ℝ)*primitiveSaddleX g n/(4*physicalP)≤_
  calc
    _≤(n:ℝ)*xCritical/(4*physicalP):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg _)) (by positivity)
    _≤(M*(g:ℝ))*xCritical/(4*physicalP):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hden Analysis.xCritical_pos_parameter.le) (by positivity)
    _=_:=by ring

include T MI in
/-- True probability control on the SAME actual area-weighted waist count.
No retained area, rho estimate or good event has been supplied as a field. -/
theorem actual_eligible_cap_area_negligible (M:ℝ)(hM:0<M)(n:ℕ→ℕ)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop atTop)
    (hden:∀ᶠg in atTop,(n g:ℝ)≤M*(g:ℝ))(tau:ℕ→ℝ)
    (htau:∀ᶠg in atTop,0≤tau g)(hlim:Tendsto tau atTop (𝓝 0))(epsilon:ℝ)(hepsilon:0<epsilon):
    (∀g,MeasurableSet {X:G.Moduli g (n g) (fun _=>0)|epsilon<eligibleCapAreaBudget H X (tau g)/(g:ℝ)}) ∧
    Tendsto (fun g=>(wpProbability G g (n g))
      {X|epsilon<eligibleCapAreaBudget H X (tau g)/(g:ℝ)}) atTop (𝓝 0):=by
  refine ⟨fun g=>measurableSet_lt measurable_const ((eligibleCapAreaBudget_measurable H _).div_const _),?_⟩
  obtain ⟨C,hC,hmean⟩:=actual_eligible_cap_area_mean H T MI M hM
  let D:ℝ:=M*xCritical/(4*physicalP)
  have hxc:0<xCritical:=Analysis.xCritical_pos_parameter
  have hD:0<D:=by dsimp [D,physicalP];positivity
  have hbound:∀ᶠg:ℕ in atTop,(wpProbability G g (n g)).real
      {X|epsilon<eligibleCapAreaBudget H X (tau g)/(g:ℝ)}≤C*D*(tau g)^2/epsilon:=by
    filter_upwards [hmean n hn hden tau htau hlim,hden,eventually_ge_atTop (2:ℕ)] with g hg hng hg2
    have hgp:0<(g:ℝ):=by exact_mod_cast (show 0<g by omega)
    have hQ:=actual_effective_scale_le_genus M g (n g) (by omega) hng
    have hnorm:(∫X:G.Moduli g (n g) (fun _=>0),eligibleCapAreaBudget H X (tau g)/(g:ℝ)∂wpProbability G g (n g))≤C*D*(tau g)^2:=by
      rw [integral_div]
      apply (div_le_iff₀ hgp).mpr
      calc
        _≤C*primitivePlanarEffectiveScale g (n g)*(tau g)^2:=hg
        _≤C*(D*(g:ℝ))*(tau g)^2:=by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hC.le) (sq_nonneg _)
        _=_:=by ring
    have hmarkov:=mul_meas_ge_le_integral_of_nonneg (μ:=wpProbability G g (n g))
      (f:=fun X=>eligibleCapAreaBudget H X (tau g)/(g:ℝ))
      (ae_of_all _ (fun X=>div_nonneg (eligibleCapAreaBudget_nonneg H X _) hgp.le))
      ((eligibleCapAreaBudget_integrable H T MI hg2 _).div_const _) epsilon
    let :=wpProbability_isFinite G g (n g)
    have hsub:(wpProbability G g (n g)).real {X|epsilon<eligibleCapAreaBudget H X (tau g)/(g:ℝ)}≤
        (wpProbability G g (n g)).real {X|epsilon≤eligibleCapAreaBudget H X (tau g)/(g:ℝ)}:=by
      apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono _)
      intro X hX
      exact (show epsilon<eligibleCapAreaBudget H X (tau g)/(g:ℝ) from hX).le
    apply (le_div_iff₀ hepsilon).mpr
    nlinarith [mul_le_mul_of_nonneg_right hsub hepsilon.le]
  have hz:Tendsto (fun g=>C*D*(tau g)^2/epsilon) atTop (𝓝 0):=by
    simpa using ((hlim.pow 2).const_mul (C*D)).div_const epsilon
  have hr:Tendsto (fun g=>(wpProbability G g (n g)).real
      {X|epsilon<eligibleCapAreaBudget H X (tau g)/(g:ℝ)}) atTop (𝓝 0):=
    squeeze_zero' (Eventually.of_forall (fun _=>ENNReal.toReal_nonneg)) hbound hz
  have h:=(ENNReal.continuous_ofReal.tendsto 0).comp hr
  simp only [ENNReal.ofReal_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro g
  let :=wpProbability_isFinite G g (n g)
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- The exact fifth coordinate of the existing paper cutoff tuple tends to
zero. No alternative exponent or normalization is substituted. -/
lemma literal_supercritical_tau_tendsto (n:ℕ→ℕ)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop atTop)(CM:ℝ):
    (∀ᶠg:ℕ in atTop,0≤(supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) CM).2.2.2.2) ∧
    Tendsto (fun g=>(supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) CM).2.2.2.2)
      atTop (𝓝 0):=by
  have hQ:=primitive_planar_scale_tendsto_atTop n hn
  have hpos:∀ᶠg:ℕ in atTop,0<primitivePlanarEffectiveScale g (n g):=hQ.eventually_gt_atTop 0
  refine ⟨hpos.mono (fun g hg=>div_nonneg (Real.rpow_pos_of_pos hg _).le (Real.sqrt_nonneg _)),?_⟩
  have h:=(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<9/20)).comp hQ
  apply h.congr'
  filter_upwards [hpos] with g hg
  change Real.rpow (primitivePlanarEffectiveScale g (n g)) (-(9/20):ℝ)=
    Real.rpow (primitivePlanarEffectiveScale g (n g)) (1/20:ℝ)/Real.sqrt (primitivePlanarEffectiveScale g (n g))
  simp only [Real.rpow_eq_pow,Real.sqrt_eq_rpow]
  rw [←Real.rpow_sub hg]
  congr 1
  norm_num

include T MI in
/-- The all-eligible-area error vanishes for the source's actual tau=R/sqrtQ.
This supplies a true statistical budget; identifying a selected retained-cut
mass below it remains a separate geometric proof obligation. -/
theorem literal_paper_eligible_cap_area_negligible (M:ℝ)(hM:0<M)(n:ℕ→ℕ)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop atTop)
    (hden:∀ᶠg in atTop,(n g:ℝ)≤M*(g:ℝ))(CM:ℝ)(epsilon:ℝ)(hepsilon:0<epsilon):
    Tendsto (fun g=>(wpProbability G g (n g))
      {X|epsilon<eligibleCapAreaBudget H X
        (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) CM).2.2.2.2/(g:ℝ)}) atTop (𝓝 0):=by
  have h:=literal_supercritical_tau_tendsto n hn CM
  exact (actual_eligible_cap_area_negligible H T MI M hM n hn hden _ h.1 h.2 epsilon hepsilon).2

end WP.V5.Stage1.EligibleCapMass
