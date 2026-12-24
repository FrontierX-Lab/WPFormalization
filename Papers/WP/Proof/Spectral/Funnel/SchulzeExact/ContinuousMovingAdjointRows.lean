import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.WeightedCompactFourierTrace

/-! Square-summable physical rows transfer to the adjoint without
changing the actual model Hilbert norm or its continuous dependence. -/

noncomputable section
set_option autoImplicit false

open Filter Set InnerProductSpace ContinuousLinearMap
open scoped ENNReal Topology lp

namespace WP.V5.Spectral.SchulzeExact

/-- The adjoint families of the exact moving measured model Green rows
are continuous in their square-summable physical row norms. -/
theorem exists_continuous_moving_adjoint_rows
    {T E H I J : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis I ℂ E) (e : HilbertBasis J ℂ H)
    (K : T → E →L[ℂ] H) (v : T → lp (fun _ : I => H) 2)
    (hv : Continuous v) (hRow : ∀ t i, v t i = K t (b i)) :
    ∃ u : T → lp (fun _ : J => E) 2, Continuous u ∧
      ∀ t j, u t j = (K t).adjoint (e j) := by
  have hTwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hSq (x : lp (fun _ : I => H) 2) : Summable (fun i => ‖x i‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (memℓp_gen_iff hTwo).mp x.property
  have hSummable (t : T) : Summable (fun i => ‖K t (b i)‖ ^ 2) := by
    simpa only [hRow] using hSq (v t)
  let W := ContinuousLinearMap.id ℂ H
  let u (t : T) : lp (fun _ : J => E) 2 :=
    ⟨fun j => (K t).adjoint (e j), (memℓp_gen_iff hTwo).mpr (by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two,W,adjoint_id,id_apply] using
        (weighted_adjoint_rows_square_bound b e (K t) (hSummable t) W).1)⟩
  have hL (t s : T) : ‖u t - u s‖ ≤ ‖v t - v s‖ := by
    let A := K t - K s
    have hA (i : I) : A (b i) = (v t-v s) i := by
      simp only [A,sub_apply,lp.coeFn_sub,Pi.sub_apply,hRow]
    have hA' : Summable (fun i => ‖A (b i)‖ ^ 2) := by
      simpa only [hA] using hSq (v t-v s)
    have hAAdj (j : J) : A.adjoint (W.adjoint (e j)) = (u t-u s) j := by
      change A.adjoint (W.adjoint (e j)) = (K t).adjoint (e j) - (K s).adjoint (e j)
      simp only [A,W,adjoint_id,id_apply,map_sub,sub_apply]
    have hI := lp.norm_rpow_eq_tsum hTwo (v t-v s)
    have hO := lp.norm_rpow_eq_tsum hTwo (u t-u s)
    simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hI hO
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hI,hO]
    have h := (weighted_adjoint_rows_square_bound b e A hA' W).2
    simp only [hA,hAAdj] at h
    refine h.trans ?_
    have hW : ‖W‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hW' : ‖W‖ ^ 2 ≤ 1 := by nlinarith only [hW,norm_nonneg W]
    exact (mul_le_mul_of_nonneg_right hW' (tsum_nonneg fun _ => sq_nonneg _)).trans_eq (one_mul _)
  refine ⟨u,?_,fun _ _ => rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    (Eventually.of_forall (fun t => hL t s))
  have hC : ContinuousAt (fun t => ‖v t-v s‖) s :=
    ((hv.continuousAt.sub continuousAt_const).norm)
  simpa only [sub_self,norm_zero] using hC.tendsto

end WP.V5.Spectral.SchulzeExact
