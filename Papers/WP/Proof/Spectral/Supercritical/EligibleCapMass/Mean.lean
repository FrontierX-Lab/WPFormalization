import Papers.WP.Proof.Spectral.Supercritical.EligibleCapMass.Count
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCompactMoment
import Papers.WP.Proof.RandomGeometry.GeneralPlanarTypeTailAsymptotics

/-! The source retained-mass first-mean budget, bounded by ALL eligible
physical waists. Uniformity does not depend on a retained-cut supplier. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.EligibleCapMass
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseM2
open WP.V5.Stage1.SupercriticalPlanarScore WP.V5.Stage1.SinglePlanar
open scoped ENNReal _root_.Topology Classical
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    (H:HyperbolicCurveGeometry.{u,v,w} G)(T:MulticurveTopology.{u,v,w,z} G H)
    (MI:MirzakhaniIntegration G H T)

include T MI in
lemma actual_shrinking_waist_type_mean (M:ℝ)(hM:0<M):
    ∃B q:ℝ,0<B ∧ q∈Ioo (0:ℝ) 1 ∧ ∀n:ℕ→ℕ,
      Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop atTop→
      (∀ᶠg in atTop,(n g:ℝ)≤M*(g:ℝ))→
      ∀tau:ℕ→ℝ,(∀ᶠg in atTop,0≤tau g)→Tendsto tau atTop (𝓝 0)→
      ∀ᶠg:ℕ in atTop,0<primitivePlanarEffectiveScale g (n g) ∧
        ∀k:ℕ,2≤k→k≤n g→
        (∫X:G.Moduli g (n g) (fun _=>0),
          (H.planarCount X k (physicalP*tau g*((k:ℝ)-1)):ℝ)∂wpProbability G g (n g))≤
            B*primitivePlanarEffectiveScale g (n g)*(tau g)^2*((k:ℝ)-1)^2*q^k:=by
  have hP:0<physicalP:=by unfold physicalP; positivity
  obtain ⟨b,hb,hcompact⟩:=bounded_density_saddle_compact M hM
  let b1:ℝ:=(b+xCritical)/2
  have hb1:b1∈Ico (0:ℝ) xCritical:=by dsimp [b1];constructor <;> linarith [hb.1,hb.2]
  have hbb1:b<b1:=by dsimp [b1];linarith [hb.2]
  obtain ⟨C,q,hC,hq,hw⟩:=compact_type_weight_exponential P b1 hb1
  obtain ⟨A,hA,hbound⟩:=actual_supercritical_one_waist_bound H T MI
  let B:ℝ:=3*physicalP^2*C*Real.exp 1+1
  have hB:0<B:=by dsimp [B];positivity
  refine ⟨B,q,hB,hq,?_⟩
  intro n hn hden tau htau hlim
  have hninf:=pants_fast_cusps_tendsto_atTop n hn
  have halpha:Tendsto (fun g=>physicalP*tau g) atTop (𝓝 0):=by simpa using hlim.const_mul physicalP
  have htilt:Tendsto (fun g=>b*Real.exp (physicalP*tau g)) atTop (𝓝 b):=by
    simpa using (((Real.continuous_exp.continuousAt.tendsto).comp halpha).const_mul b)
  filter_upwards [hden,htau,eventually_ge_atTop (2:ℕ),hninf.eventually_ge_atTop 2,
    primitive_planar_size_eventually n hninf A,
    halpha.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1)),
    htilt.eventually (gt_mem_nhds hbb1)] with g hng ht hg hnn hsize halpha1 htilt1
  obtain ⟨hQ,hmean⟩:=hbound g (n g) hg hnn hsize
  refine ⟨hQ,?_⟩
  intro k hk hkn
  have hx:=hcompact g (n g) hg (by omega) hng
  have hxtilt:primitiveSaddleX g (n g)*Real.exp (physicalP*tau g)∈Icc (0:ℝ) b1:=by
    exact ⟨mul_nonneg hx.1 (Real.exp_pos _).le,
      (mul_le_mul_of_nonneg_right hx.2 (Real.exp_pos _).le).trans htilt1.le⟩
  have hk0:0≤(k:ℝ)-1:=by
    have h:(2:ℝ)≤k:=by exact_mod_cast hk
    linarith
  have hm:=hmean k hk hkn (physicalP*tau g*((k:ℝ)-1)) (mul_nonneg (mul_nonneg hP.le ht) hk0)
  have hweight:=hw _ hxtilt k hk
  calc
    _≤(3*primitivePlanarEffectiveScale g (n g)*physicalP^2*(tau g)^2*((k:ℝ)-1)^2)*
        (generalPlanarTypeWeight P k (primitiveSaddleX g (n g))*Real.exp (physicalP*tau g*((k:ℝ)-1))):=by
      convert hm using 1; ring
    _=(3*primitivePlanarEffectiveScale g (n g)*physicalP^2*(tau g)^2*((k:ℝ)-1)^2)*
        (generalPlanarTypeWeight P k (primitiveSaddleX g (n g)*Real.exp (physicalP*tau g))*Real.exp (physicalP*tau g)):=by
      rw [type_weight_score_tilt P k hk]
    _≤(3*primitivePlanarEffectiveScale g (n g)*physicalP^2*(tau g)^2*((k:ℝ)-1)^2)*
        ((C*q^k)*Real.exp 1):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hweight (Real.exp_le_exp.mpr halpha1.le) (Real.exp_pos _).le
        (mul_nonneg hC.le (pow_nonneg hq.1.le _))
    _=(3*physicalP^2*C*Real.exp 1)*(primitivePlanarEffectiveScale g (n g)*(tau g)^2*((k:ℝ)-1)^2*q^k):=by ring
    _≤B*(primitivePlanarEffectiveScale g (n g)*(tau g)^2*((k:ℝ)-1)^2*q^k):=by
      apply mul_le_mul_of_nonneg_right (by dsimp [B];linarith)
      exact mul_nonneg (mul_nonneg (mul_nonneg hQ.le (sq_nonneg _)) (sq_nonneg _)) (pow_nonneg hq.1.le _)
    _=_:=by ring

include T MI in
/-- ONE constant before ALL fast bounded-density sequences and all shrinking
physical waist thresholds. With tau=R/sqrt(Q), this is the literal O(R^2)
all-eligible-cap area budget in Section 17. -/
theorem actual_eligible_cap_area_mean (M:ℝ)(hM:0<M):
    ∃C:ℝ,0<C ∧ ∀n:ℕ→ℕ,
      Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop atTop→
      (∀ᶠg in atTop,(n g:ℝ)≤M*(g:ℝ))→
      ∀tau:ℕ→ℝ,(∀ᶠg in atTop,0≤tau g)→Tendsto tau atTop (𝓝 0)→
      ∀ᶠg:ℕ in atTop,(∫X:G.Moduli g (n g) (fun _=>0),eligibleCapAreaBudget H X (tau g)∂wpProbability G g (n g))≤
        C*primitivePlanarEffectiveScale g (n g)*(tau g)^2:=by
  obtain ⟨B,q,hB,hq,hmean⟩:=actual_shrinking_waist_type_mean H T MI M hM
  let f:ℕ→ℝ:=fun j=>((j:ℝ)+1)^3*q^(j+2)
  have hs:Summable f:=cubic_geometric_summable q hq
  have hf:∀j,0≤f j:=fun j=>mul_nonneg (by positivity) (pow_nonneg hq.1.le _)
  let D:ℝ:=∑'j,f j
  have hD:0≤D:=tsum_nonneg hf
  let C:ℝ:=2*Real.pi*B*(D+1)
  have hC:0<C:=by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro n hn hden tau htau hlim
  filter_upwards [hmean n hn hden tau htau hlim,eventually_ge_atTop (2:ℕ)] with g hg hg2
  have hQ:=hg.1
  unfold eligibleCapAreaBudget
  rw [integral_const_mul,integral_finsetSum _
    (fun j _=>(single_planar_integrable G T MI hg2 _ _).const_mul ((j.val:ℝ)+1))]
  simp_rw [integral_const_mul]
  calc
    _≤2*Real.pi*∑j:Fin (n g-1),((j.val:ℝ)+1)*
        (B*primitivePlanarEffectiveScale g (n g)*(tau g)^2*((j.val:ℝ)+1)^2*q^(j.val+2)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      have hh:=hg.2 (j.val+2) (by omega) (by omega)
      have he:((j.val+2:ℕ):ℝ)-1=(j.val:ℝ)+1:=by push_cast;ring
      rw [he] at hh
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    _=(2*Real.pi*B*primitivePlanarEffectiveScale g (n g)*(tau g)^2)*∑j:Fin (n g-1),f j.val:=by
      simp only [Finset.mul_sum,f]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _≤(2*Real.pi*B*primitivePlanarEffectiveScale g (n g)*(tau g)^2)*D:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Fin.sum_univ_eq_sum_range f]
      exact hs.sum_le_tsum _ (fun j _=>hf j)
    _≤(2*Real.pi*B*primitivePlanarEffectiveScale g (n g)*(tau g)^2)*(D+1):=by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _=C*primitivePlanarEffectiveScale g (n g)*(tau g)^2:=by dsimp [C];ring

end WP.V5.Stage1.EligibleCapMass
