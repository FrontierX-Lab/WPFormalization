import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScalarSpectralMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! Scalar spectral atoms are the squared components in the actual
eigenspaces of the same bounded self-adjoint operator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Filter MeasureTheory Set
open scoped CStarAlgebra InnerProductSpace Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private theorem cfcHom_real_square_norm
    (R : V →L[ℂ] V) (hR : IsSelfAdjoint R) (u : V)
    (η : Measure (spectrum ℝ R))
    (hη : ∀ f : C(spectrum ℝ R,ℝ), (∫ t,f t ∂η) = (⟪u,(cfcHom hR f) u⟫_ℂ).re)
    (f : C(spectrum ℝ R,ℝ)) :
    ‖(cfcHom hR f) u‖^2 = ∫ t,(f t)^2 ∂η := by
  have hf : star f=f := by ext t; rfl
  have h := hη (star f*f)
  rw [map_mul,map_star] at h
  change (∫ t, (star f*f) t ∂η) = (⟪u,(star (cfcHom hR f)) ((cfcHom hR f) u)⟫_ℂ).re at h
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] at h
  change (∫ t,(star f*f) t ∂η) = RCLike.re ⟪(cfcHom hR f) u,(cfcHom hR f) u⟫_ℂ at h
  rw [←norm_sq_eq_re_inner (𝕜:=ℂ),hf] at h
  simpa only [ContinuousMap.mul_apply,pow_two] using h.symm

/-- The atom at `a` has the norm of the orthogonal component of the
given vector in the eigenspace of the literal bounded operator. -/
theorem scalar_spectral_measure_atom
    (R : V →L[ℂ] V) (hR : IsSelfAdjoint R) (u : V)
    (η : Measure (spectrum ℝ R)) [IsFiniteMeasure η]
    (hη : ∀ f : C(spectrum ℝ R,ℝ), (∫ t,f t ∂η) = (⟪u,(cfcHom hR f) u⟫_ℂ).re)
    (a : ℝ) :
    ∃ v : V, R v=(a:ℂ) • v ∧
      (∀ w : V, R w=(a:ℂ) • w → ⟪w,u-v⟫_ℂ=0) ∧
      η.real {t : spectrum ℝ R | t.val=a}=‖v‖^2 := by
  let S := spectrum ℝ R
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (spectrum.isCompact R)
  let P : Set S := {t | t.val=a}
  have hP : MeasurableSet P := (measurableSet_singleton a).preimage measurable_subtype_coe
  let J : S→ℝ := P.indicator fun _ => 1
  have hJ : Measurable J := measurable_const.indicator hP
  have hJ01 (t : S) : J t∈Icc (0:ℝ) 1 := by
    by_cases ht : t∈P <;> simp [J,ht]
  let k (n : ℕ) (t : S) := 1+(n:ℝ)*(t.val-a)^2
  have hk (n : ℕ) (t : S) : 1≤k n t := by
    dsimp [k]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  let f (n : ℕ) : C(S,ℝ) :=
    ⟨fun t => (k n t)⁻¹,
      ((continuous_const.add (continuous_const.mul ((continuous_subtype_val.sub continuous_const).pow 2)) :
        Continuous (k n))).inv₀ fun t => ne_of_gt (zero_lt_one.trans_le (hk n t))⟩
  have hf01 (n : ℕ) (t : S) : f n t∈Icc (0:ℝ) 1 := by
    change 0≤(k n t)⁻¹ ∧ (k n t)⁻¹≤1
    exact ⟨inv_nonneg.mpr ((zero_le_one : (0:ℝ)≤1).trans (hk n t)), inv_le_one_of_one_le₀ (hk n t)⟩
  have hfLim (t : S) : Tendsto (fun n => f n t) atTop (𝓝 (J t)) := by
    by_cases ht : t∈P
    · have he : t.val=a := ht
      simp [f,k,he,J,ht]
    · have he : t.val-a≠0 := sub_ne_zero.mpr ht
      have hSq : 0<(t.val-a)^2 := sq_pos_of_ne_zero he
      have hMul := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hSq
      have hSum : Tendsto (fun n : ℕ => k n t) atTop atTop := by
        simpa only [k,add_comm] using tendsto_atTop_add_const_right _ (1:ℝ) hMul
      rw [show J t=0 from indicator_of_notMem ht _]
      exact tendsto_inv_atTop_zero.comp hSum
  let v (n : ℕ) := (cfcHom hR (f n)) u
  let e (n : ℕ) (t : S) := (f n t-J t)^2
  have heM (n : ℕ) : AEStronglyMeasurable (e n) η := ((f n).continuous.measurable.sub hJ |>.pow_const 2).aestronglyMeasurable
  have he01 (n : ℕ) (t : S) : e n t∈Icc (0:ℝ) 1 := by
    change 0≤(f n t-J t)^2 ∧ (f n t-J t)^2≤1
    have hI := hf01 n t
    have hJt := hJ01 t
    refine ⟨sq_nonneg _,?_⟩
    rw [←one_pow 2]
    apply sq_le_sq.mpr
    rw [abs_one,abs_sub_le_iff]
    exact ⟨by linarith [hI.2,hJt.1],by linarith [hI.1,hJt.2]⟩
  have heBound (n : ℕ) : ∀ᵐ t ∂η, ‖e n t‖≤(1:ℝ) :=
    ae_of_all _ fun t => by rw [Real.norm_of_nonneg (he01 n t).1]; exact (he01 n t).2
  have heInt (n : ℕ) : Integrable (e n) η := (integrable_const (1:ℝ)).mono' (heM n) (heBound n)
  have heLim : Tendsto (fun n => ∫ t,e n t ∂η) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ:=η) (f:=fun _ : S => (0:ℝ))
      (fun _ => 1) heM (integrable_const _) heBound (ae_of_all _ fun t => by
        simpa only [e,sub_self,zero_pow (by decide : 2≠0)] using ((hfLim t).sub_const (J t)).pow 2)
    simpa only [integral_zero] using h
  have hDiff (n m : ℕ) : ‖v n-v m‖^2 ≤ 2*(∫ t,e n t ∂η)+2*(∫ t,e m t ∂η) := by
    have heq : v n-v m=(cfcHom hR (f n-f m)) u := by
      rw [map_sub]
      rfl
    rw [heq,cfcHom_real_square_norm R hR u η hη]
    rw [←integral_const_mul,←integral_const_mul,←integral_add ((heInt n).const_mul _) ((heInt m).const_mul _)]
    apply integral_mono ((f n-f m).continuous.pow 2 |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (((heInt n).const_mul _).add ((heInt m).const_mul _))
    intro t
    change (f n t-f m t)^2 ≤ 2*(f n t-J t)^2+2*(f m t-J t)^2
    nlinarith only [sq_nonneg (f n t+f m t-2*J t)]
  have hC : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hlim := heLim.eventually (Iio_mem_nhds (show 0<δ^2/4 by positivity))
    obtain ⟨N,hN⟩ := eventually_atTop.mp hlim
    refine ⟨N,fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    have hx := hDiff n m
    have hn' := hN n hn
    have hm' := hN m hm
    change (∫ t,e n t ∂η)<δ^2/4 at hn'
    change (∫ t,e m t ∂η)<δ^2/4 at hm'
    apply (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp
    linarith only [hx,hn',hm']
  obtain ⟨v₀,hv₀⟩ := cauchySeq_tendsto_of_complete hC
  let q : C(S,ℝ) := ((ContinuousMap.id ℝ).restrict S)-ContinuousMap.const S a
  have hq (t : S) : q t=t.val-a := rfl
  have hqC : cfcHom hR q=R-algebraMap ℝ (V→L[ℂ]V) a := by
    have ha : ContinuousMap.const S a=algebraMap ℝ C(S,ℝ) a := rfl
    change cfcHom hR (((ContinuousMap.id ℝ).restrict S)-ContinuousMap.const S a)=_
    rw [map_sub,ha,AlgHomClass.commutes (cfcHom hR) a]
    rw [show cfcHom hR ((ContinuousMap.id ℝ).restrict S)=R from cfcHom_id hR]
  have hWeighted (g : C(S,ℝ)) :
      Tendsto (fun n => ∫ t, (g t*f n t)^2 ∂η) atTop (𝓝 (∫ t,(g t*J t)^2 ∂η)) := by
    obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
    let B := max 0 M
    apply tendsto_integral_of_dominated_convergence (fun _ => B^2)
    · intro n
      exact ((g.continuous.mul (f n).continuous).pow 2).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun t => by
        have hGt : ‖g t‖≤B := (hM t (mem_univ _)).trans (le_max_right _ _)
        have hFt := hf01 n t
        rw [norm_pow]
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        rw [norm_mul,Real.norm_of_nonneg hFt.1]
        calc
          _ ≤ ‖g t‖*1 := mul_le_mul_of_nonneg_left hFt.2 (norm_nonneg _)
          _ ≤ B := by simpa only [mul_one] using hGt
    · exact ae_of_all _ fun t => (tendsto_const_nhds.mul (hfLim t)).pow 2
  have hQZero : Tendsto (fun n => ‖(cfcHom hR q) (v n)‖^2) atTop (𝓝 0) := by
    have h := hWeighted q
    have h0 (t : S) : q t*J t=0 := by
      by_cases ht : t∈P
      · simp [hq,J,ht,show t.val=a from ht]
      · simp [J,ht]
    simp only [h0,zero_pow (by decide : 2≠0),integral_zero] at h
    apply h.congr
    intro n
    rw [show (cfcHom hR q) (v n) = (cfcHom hR (q*f n)) u from by rw [map_mul]; rfl,
      cfcHom_real_square_norm R hR u η hη]
    rfl
  have hvEig : R v₀=(a:ℂ) • v₀ := by
    have hT := (((cfcHom hR q).continuous.continuousAt.tendsto.comp hv₀).norm).pow 2
    have h0 := tendsto_nhds_unique hT hQZero
    have he : (cfcHom hR q) v₀=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    rw [hqC] at he
    exact sub_eq_zero.mp he
  have hFix (n : ℕ) (w : V) (hw : R w=(a:ℂ) • w) : (cfcHom hR (f n)) w=w := by
    let d : C(S,ℝ) :=
      ⟨fun t => -((n:ℝ)*q t)*(f n t),
        ((continuous_const.mul q.continuous).neg.mul (f n).continuous)⟩
    have hd : f n=1+d*q := by
      ext t
      change (k n t)⁻¹=1+(-((n:ℝ)*q t)*(k n t)⁻¹)*q t
      have hkt : k n t≠0 := ne_of_gt (zero_lt_one.trans_le (hk n t))
      field_simp [hkt]
      simp only [k,hq]
      ring
    rw [hd,map_add,map_one,map_mul]
    have hqw : (cfcHom hR q) w=0 := by rw [hqC]; exact sub_eq_zero.mpr hw
    change w+(cfcHom hR d) ((cfcHom hR q) w)=w
    rw [hqw,map_zero,add_zero]
  have hvPerp (w : V) (hw : R w=(a:ℂ) • w) : ⟪w,u-v₀⟫_ℂ=0 := by
    have hPair (n : ℕ) : ⟪w,v n⟫_ℂ=⟪w,u⟫_ℂ := by
      have hf : star (f n)=f n := by ext t; rfl
      have hA : ContinuousLinearMap.adjoint (cfcHom hR (f n))=cfcHom hR (f n) := by
        rw [←ContinuousLinearMap.star_eq_adjoint,←map_star,hf]
      change ⟪w,(cfcHom hR (f n)) u⟫_ℂ=_
      rw [←ContinuousLinearMap.adjoint_inner_left,hA,hFix n w hw]
    have hT := ((innerSL ℂ w).continuous.continuousAt.tendsto.comp hv₀)
    have hEq := tendsto_nhds_unique hT (tendsto_const_nhds.congr fun n => (hPair n).symm)
    rw [inner_sub_right,sub_eq_zero]
    exact hEq.symm
  have hMass : Tendsto (fun n => ‖v n‖^2) atTop (𝓝 (η.real P)) := by
    have h := hWeighted (1 : C(S,ℝ))
    have he (t : S) : (J t)^2=J t := by by_cases ht : t∈P <;> simp [J,ht]
    simp only [ContinuousMap.one_apply,one_mul,he,J] at h
    rw [show (∫ t : S, P.indicator (fun _ => (1:ℝ)) t ∂η)=η.real P from integral_indicator_one hP] at h
    exact h.congr fun n => (cfcHom_real_square_norm R hR u η hη (f n)).symm
  exact ⟨v₀,hvEig,hvPerp,(tendsto_nhds_unique (hv₀.norm.pow 2) hMass).symm⟩

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
