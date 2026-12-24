import Papers.WP.Proof.Spectral.Supercritical.NestedPlanar.Rectangles
import Papers.WP.Proof.RandomGeometry.GeneralPlanarTypeTailAsymptotics

/-! Source all-type two-rectangle estimate and the literal growing-score,
shrinking-waist cutoff limit. These are the complete numerical length/volume
prefactor step; an actual nested-orbit MI identity is a separate obligation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.NestedPlanar
open WP WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseM2 Set Filter
open scoped Topology

/-- The source O((Q/n) R^2 delta^2) bound, for every allowed cusp allocation
including the root-coefficient endpoint. The threshold precedes ALL g,n,R,delta. -/
theorem actual_nested_rectangle_prefactor_bound (P:PsiTheory)(M:ℝ)(hM:0<M):
    ∃A C:ℝ,0<A ∧ 0<C ∧∀g n:ℕ,2≤g→1≤n→(n:ℝ)≤M*(g:ℝ)→
      A≤ min (2*(g:ℝ)-1) ((n-1:ℕ):ℝ)→
      0<primitivePlanarEffectiveScale g n→∀R delta:ℝ,0≤R→0≤delta→
      nestedZeroBoundaryRectangleSum P g n R delta≤
        C*(primitivePlanarEffectiveScale g n/(n:ℝ))*R^2*delta^2:=by
  obtain ⟨A,B,hA,hB,hsum⟩:=actual_nested_weighted_prefactor_sum P M hM
  have hP:0<physicalP:=by unfold physicalP;positivity
  refine ⟨A,4*physicalP^2*B,hA,by positivity,?_⟩
  intro g n hg hn hden hsize hQ R delta hR hd
  have hnR:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hx:0<primitiveSaddleX g n:=by
    have he:(n:ℝ)*primitiveSaddleX g n>0:=(div_pos_iff_of_pos_right (show 0<4*(2*Real.pi^2) by positivity)).mp hQ
    exact (mul_pos_iff_of_pos_left hnR).mp he
  calc
    _≤R^2*delta^2/(4*primitivePlanarEffectiveScale g n)*nestedWeightedPrefactorSum P g n:=
      nested_zero_boundary_rectangle_sum_upper P g n hn R delta hQ hR hd
    _≤R^2*delta^2/(4*primitivePlanarEffectiveScale g n)*(B*(n:ℝ)*(primitiveSaddleX g n)^2):=
      mul_le_mul_of_nonneg_left (hsum g n hg hn hden hsize) (by positivity)
    _=_:=by
      unfold primitivePlanarEffectiveScale physicalP
      field_simp

/-- Finite physical-boundary error exp(2 delta) does not spoil the all-type
limit. The parameters are chosen before every sample; no moment/count-law,
nested-pair or geometric isolation conclusion is assumed. -/
theorem nested_rectangle_prefactor_tendsto_zero (P:PsiTheory)(M:ℝ)(hM:0<M)
    (n:ℕ→ℕ)(hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop atTop)
    (hden:∀ᶠg in atTop,(n g:ℝ)≤M*(g:ℝ))
    (R delta:ℕ→ℝ)(hR:∀ᶠg in atTop,0≤R g)(hd:∀ᶠg in atTop,0≤delta g)
    (hdlim:Tendsto delta atTop (𝓝 0))
    (hprod:Tendsto (fun g=>R g*delta g) atTop (𝓝 0)):
    Tendsto (fun g=>Real.exp (2*delta g)*nestedZeroBoundaryRectangleSum P g (n g) (R g) (delta g))
      atTop (𝓝 0):=by
  obtain ⟨A,C,hA,hC,hbound⟩:=actual_nested_rectangle_prefactor_bound P M hM
  obtain ⟨z,hz,hcompact⟩:=bounded_density_saddle_compact M hM
  have hP:0<physicalP:=by unfold physicalP;positivity
  have hninf:=pants_fast_cusps_tendsto_atTop n hn
  let B:ℝ:=C*xCritical/(4*physicalP)
  have hupper:Tendsto (fun g=>B*(R g*delta g)^2*Real.exp (2*delta g)) atTop (𝓝 0):=by
    have hh:=((hprod.pow 2).const_mul B).mul ((Real.continuous_exp.continuousAt.tendsto).comp (hdlim.const_mul 2))
    simpa using hh
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [hR,hd,hninf.eventually_ge_atTop 1] with g hRg hdg hng
    exact mul_nonneg (Real.exp_pos _).le (nested_zero_boundary_rectangle_sum_nonneg P g (n g) hng _ _ hRg hdg)
  · filter_upwards [hR,hd,hden,eventually_ge_atTop (2:ℕ),hninf.eventually_ge_atTop 1,
      primitive_planar_size_eventually n hninf A,(primitive_planar_scale_tendsto_atTop n hn).eventually_gt_atTop 0]
      with g hRg hdg hng hg hnn hsize hQ
    have hx:=hcompact g (n g) hg hnn hng
    have hnR:0<(n g:ℝ):=by exact_mod_cast (show 0<n g by omega)
    have hratio:primitivePlanarEffectiveScale g (n g)/(n g:ℝ)≤xCritical/(4*physicalP):=by
      have he:primitivePlanarEffectiveScale g (n g)/(n g:ℝ)=primitiveSaddleX g (n g)/(4*physicalP):=by
        unfold primitivePlanarEffectiveScale physicalP
        field_simp
      rw [he]
      exact div_le_div_of_nonneg_right (hx.2.trans hz.2.le) (by positivity)
    calc
      _≤Real.exp (2*delta g)*(C*(primitivePlanarEffectiveScale g (n g)/(n g:ℝ))*(R g)^2*(delta g)^2):=
        mul_le_mul_of_nonneg_left (hbound g (n g) hg hnn hng hsize hQ _ _ hRg hdg) (Real.exp_pos _).le
      _≤Real.exp (2*delta g)*(C*(xCritical/(4*physicalP))*(R g)^2*(delta g)^2):=by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio hC.le) (sq_nonneg _)) (sq_nonneg _)) (Real.exp_pos _).le
      _=_:=by dsimp [B];ring

/-- Exact fourth/first source cutoffs: R=Q^(1/20), delta=Q^(-1/10).
Their product is Q^(-1/20), without a fixed-score truncation. -/
theorem literal_nested_rectangle_prefactor_tendsto_zero (P:PsiTheory)(M:ℝ)(hM:0<M)
    (n:ℕ→ℕ)(hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop atTop)
    (hden:∀ᶠg in atTop,(n g:ℝ)≤M*(g:ℝ))(D:ℝ):
    Tendsto (fun g=>
      let Q:=primitivePlanarEffectiveScale g (n g)
      let delta:=(supercriticalCutoffs Q D).1
      let R:=(supercriticalCutoffs Q D).2.2.2.1
      Real.exp (2*delta)*nestedZeroBoundaryRectangleSum P g (n g) R delta)
      atTop (𝓝 0):=by
  have hQ:=primitive_planar_scale_tendsto_atTop n hn
  have hd:Tendsto (fun g=>Real.rpow (primitivePlanarEffectiveScale g (n g)) (-1/10:ℝ)) atTop (𝓝 0):=
    by simpa only [Function.comp_def,Real.rpow_eq_pow,neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1/10)).comp hQ)
  have hprod:Tendsto (fun g=>Real.rpow (primitivePlanarEffectiveScale g (n g)) (1/20:ℝ)*
      Real.rpow (primitivePlanarEffectiveScale g (n g)) (-1/10:ℝ)) atTop (𝓝 0):=by
    have hh:=(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1/20)).comp hQ
    apply hh.congr'
    filter_upwards [hQ.eventually_gt_atTop 0] with g hg
    dsimp only [Function.comp_def]
    simp only [Real.rpow_eq_pow]
    rw [←Real.rpow_add hg]
    congr 1
    norm_num
  simpa only [supercriticalCutoffs,Real.rpow_eq_pow] using (nested_rectangle_prefactor_tendsto_zero P M hM n hn hden _ _
    ((hQ.eventually_gt_atTop 0).mono (fun _ hg=>Real.rpow_nonneg hg.le _))
    ((hQ.eventually_gt_atTop 0).mono (fun _ hg=>Real.rpow_nonneg hg.le _)) hd hprod)

end WP.V5.Stage1.NestedPlanar
