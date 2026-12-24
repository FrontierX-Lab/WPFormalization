import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The separated end trace remains continuous when both rectangular
kernel factors vary in their actual square-summable row norms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set InnerProductSpace
open scoped Topology ENNReal lp

namespace WP.V5.Spectral.SchulzeExact

variable {E I X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [TopologicalSpace X]

private abbrev SquareRows (E I : Type*) [NormedAddCommGroup E] := lp (fun _ : I => E) 2

/-- The actual two rectangular row arrays contract against a bounded
middle operator. -/
def contractedRowsTrace (M : E →L[ℂ] E) (u v : SquareRows E I) : ℂ :=
  ∑' i, inner ℂ (u i) (M (v i))

private theorem contracted_rows_summable (M : E →L[ℂ] E) (u v : SquareRows E I) :
    Summable (fun i => ‖inner ℂ (u i) (M (v i))‖) := by
  have hpq : ((2 : ℝ≥0∞).toReal).HolderConjugate ((2 : ℝ≥0∞).toReal) := by
    rw [Real.holderConjugate_iff]
    norm_num
  apply ((lp.summable_mul hpq u v).mul_left ‖M‖).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro i
  calc
    _ ≤ ‖u i‖ * ‖M (v i)‖ := norm_inner_le_norm _ _
    _ ≤ ‖u i‖ * (‖M‖ * ‖v i‖) := mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

/-- The exact contracted trace is the sum of the diagonal entries of its
original crossed band operator in the same physical output basis. -/
theorem contracted_rows_trace_hasSum {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace E] [CompleteSpace H]
    (e : HilbertBasis I ℂ H) (K L : E →L[ℂ] H) (M : E →L[ℂ] E)
    (u v : SquareRows E I) (hU : ∀ i, u i = K.adjoint (e i))
    (hV : ∀ i, v i = L.adjoint (e i)) :
    HasSum (fun i => inner ℂ (e i) (K (M (L.adjoint (e i))))) (contractedRowsTrace M u v) := by
  refine (contracted_rows_summable M u v).of_norm.hasSum.congr_fun ?_
  intro i
  rw [hU i,hV i,ContinuousLinearMap.adjoint_inner_left]

/-- The exact contraction has its two square-summable row norm bound. -/
theorem contracted_rows_trace_norm_le (M : E →L[ℂ] E) (u v : SquareRows E I) :
    ‖contractedRowsTrace M u v‖ ≤ ‖M‖ * ‖u‖ * ‖v‖ := by
  have hpq : ((2 : ℝ≥0∞).toReal).HolderConjugate ((2 : ℝ≥0∞).toReal) := by
    rw [Real.holderConjugate_iff]
    norm_num
  obtain ⟨hP,hN⟩ := lp.tsum_mul_le_mul_norm hpq u v
  have hS := contracted_rows_summable M u v
  calc
    _ ≤ ∑' i, ‖inner ℂ (u i) (M (v i))‖ := norm_tsum_le_tsum_norm hS
    _ ≤ ∑' i, ‖M‖ * (‖u i‖ * ‖v i‖) := hS.tsum_le_tsum (fun i => by
      calc
        _ ≤ ‖u i‖ * ‖M (v i)‖ := norm_inner_le_norm _ _
        _ ≤ ‖u i‖ * (‖M‖ * ‖v i‖) := mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _)
        _ = _ := by ring) (hP.mul_left _)
    _ ≤ _ := by rw [tsum_mul_left,mul_assoc]; exact mul_le_mul_of_nonneg_left hN (norm_nonneg _)

private theorem contracted_rows_trace_sub (M : E →L[ℂ] E) (u u₀ v v₀ : SquareRows E I) :
    contractedRowsTrace M u v - contractedRowsTrace M u₀ v₀ =
      contractedRowsTrace M (u-u₀) v + contractedRowsTrace M u₀ (v-v₀) := by
  unfold contractedRowsTrace
  rw [← (contracted_rows_summable M u v).of_norm.tsum_sub (contracted_rows_summable M u₀ v₀).of_norm,
    ← (contracted_rows_summable M (u-u₀) v).of_norm.tsum_add
      (contracted_rows_summable M u₀ (v-v₀)).of_norm]
  apply tsum_congr
  intro i
  simp only [lp.coeFn_sub,Pi.sub_apply,inner_sub_left,inner_sub_right,map_sub]
  abel

/-- Continuity of both actual Hilbert–Schmidt row arrays and weak
continuity of their uniformly bounded middle suffice for joint continuity
of the separated trace. -/
theorem continuous_contracted_rows_trace
    (M : X → E →L[ℂ] E) (u v : X → SquareRows E I) (hu : Continuous u) (hv : Continuous v)
    (C : ℝ) (hC : 0 ≤ C) (hM : ∀ p, ‖M p‖ ≤ C)
    (hWeak : ∀ a b : E, Continuous (fun p => inner ℂ a (M p b))) :
    Continuous (fun p => contractedRowsTrace (M p) (u p) (v p)) := by
  have hpq : ((2 : ℝ≥0∞).toReal).HolderConjugate ((2 : ℝ≥0∞).toReal) := by
    rw [Real.holderConjugate_iff]
    norm_num
  apply continuous_iff_continuousAt.mpr
  intro p₀
  let u₀ := u p₀
  let v₀ := v p₀
  let H (p : X) := contractedRowsTrace (M p) (u p) (v p)
  let G (p : X) := contractedRowsTrace (M p) u₀ v₀
  have hG : Continuous G := by
    exact continuous_tsum (fun i => hWeak (u₀ i) (v₀ i)) ((lp.summable_mul hpq u₀ v₀).mul_left C)
      (fun i p => by
      calc
        _ ≤ ‖u₀ i‖ * ‖M p (v₀ i)‖ := norm_inner_le_norm _ _
        _ ≤ ‖u₀ i‖ * (C * ‖v₀ i‖) := mul_le_mul_of_nonneg_left
          (((M p).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM p) (norm_nonneg _))) (norm_nonneg _)
        _ = _ := by ring)
  have hVBound : ∀ᶠ p in 𝓝 p₀, ‖v p‖ ≤ ‖v₀‖+1 :=
    ((hv.continuousAt.norm).eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  have hUδ : Tendsto (fun p => ‖u p-u₀‖) (𝓝 p₀) (𝓝 0) := by
    have hC : ContinuousAt (fun p => ‖u p-u₀‖) p₀ :=
      (hu.continuousAt.sub continuousAt_const).norm
    simpa only [u₀,sub_self,norm_zero] using hC.tendsto
  have hVδ : Tendsto (fun p => ‖v p-v₀‖) (𝓝 p₀) (𝓝 0) := by
    have hC : ContinuousAt (fun p => ‖v p-v₀‖) p₀ :=
      (hv.continuousAt.sub continuousAt_const).norm
    simpa only [v₀,sub_self,norm_zero] using hC.tendsto
  have hEnv : Tendsto (fun p => C * ‖u p-u₀‖ * (‖v₀‖+1) + C * ‖u₀‖ * ‖v p-v₀‖) (𝓝 p₀) (𝓝 0) := by
    simpa only [mul_zero,zero_mul,add_zero] using
      ((hUδ.const_mul C).mul_const (‖v₀‖+1)).add (hVδ.const_mul (C*‖u₀‖))
  have hDiff : Tendsto (fun p => H p-G p) (𝓝 p₀) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hEnv
    filter_upwards [hVBound] with p hp
    change ‖contractedRowsTrace (M p) (u p) (v p)-contractedRowsTrace (M p) u₀ v₀‖ ≤ _
    rw [contracted_rows_trace_sub]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (contracted_rows_trace_norm_le (M p) (u p-u₀) (v p)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right (hM p) (norm_nonneg _)) hp (norm_nonneg _)
          (mul_nonneg hC (norm_nonneg _)))
    · exact (contracted_rows_trace_norm_le (M p) u₀ (v p-v₀)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM p) (norm_nonneg _)) (norm_nonneg _))
  have hGT : Tendsto G (𝓝 p₀) (𝓝 (H p₀)) := hG.continuousAt.tendsto
  have hT := hDiff.add hGT
  change Tendsto H (𝓝 p₀) (𝓝 (H p₀))
  simpa only [sub_add_cancel,zero_add] using hT

/-- An operator-valued analytic family with genuinely moving square-summable
rows has a holomorphic trace when its diagonal scalar entries are holomorphic.
The original row tails converge uniformly on each compact spectral subset. -/
theorem analytic_contracted_rows_trace (V : Set ℂ) (hV : IsOpen V)
    (M : ℂ → E →L[ℂ] E) (u v : ℂ → SquareRows E I)
    (hu : ContinuousOn u V) (hv : ContinuousOn v V)
    (hM : ∀ K : Set ℂ, IsCompact K → K ⊆ V → ∃ C ≥ (0 : ℝ), ∀ z ∈ K, ‖M z‖ ≤ C)
    (hDiag : ∀ i, AnalyticOnNhd ℂ (fun z => inner ℂ (u z i) (M z (v z i))) V) :
    AnalyticOnNhd ℂ (fun z => contractedRowsTrace (M z) (u z) (v z)) V := by
  classical
  let P (J : Finset I) (z : ℂ) : SquareRows E I := ∑ i ∈ J, lp.single 2 i (u z i)
  let L (J : Finset I) (z : ℂ) : ℝ := ‖u z-P J z‖
  let T (J : Finset I) (z : ℂ) := ∑ i ∈ J, inner ℂ (u z i) (M z (v z i))
  let F (z : ℂ) := contractedRowsTrace (M z) (u z) (v z)
  have hR (J : Finset I) (z : ℂ) :
      contractedRowsTrace (M z) (P J z) (v z) = T J z := by
    unfold contractedRowsTrace T
    have hP (i : I) : P J z i = if i ∈ J then u z i else 0 := by
      simp only [P,lp.coeFn_sum,lp.coeFn_single,Finset.sum_apply,Finset.sum_pi_single]
    rw [tsum_eq_sum (s := J)]
    · exact Finset.sum_congr rfl (fun i hi => by rw [hP,ite_eq_left hi])
    · intro i hi
      rw [hP,ite_eq_right hi,inner_zero_left]
  have hDiff (J : Finset I) (z : ℂ) :
      F z-T J z = contractedRowsTrace (M z) (u z-P J z) (v z) := by
    rw [← hR]
    change contractedRowsTrace (M z) (u z) (v z) - contractedRowsTrace (M z) (P J z) (v z) = _
    rw [contracted_rows_trace_sub,sub_self,show contractedRowsTrace (M z) (P J z) 0 = 0 by
      simp [contractedRowsTrace],add_zero]
  have hLcont (J : Finset I) : ContinuousOn (L J) V := by
    have hP : ContinuousOn (P J) V := by
      apply continuousOn_finsetSum
      intro i _
      exact ((lp.singleContinuousLinearMap ℂ (fun _ : I => E) 2 i).continuous.comp_continuousOn
        ((lp.lipschitzWith_one_eval 2 i).continuous.comp_continuousOn hu))
    exact (hu.sub hP).norm
  have hLanti (z : ℂ) : Antitone (fun J => L J z) := by
    intro J J' hJJ'
    have hPow (S : Finset I) : L S z^2 = ‖u z‖^2 - ∑ i ∈ S, ‖u z i‖^2 := by
      simpa only [L,P,ENNReal.toReal_ofNat,Real.rpow_two] using
        lp.norm_compl_sum_single (show 0 < (2 : ℝ≥0∞).toReal by norm_num) (u z) S
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hPow,hPow]
    exact sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg hJJ'
      (fun i _ _ => sq_nonneg ‖u z i‖)) _
  have hLt (z : ℂ) : Tendsto (fun J => L J z) atTop (𝓝 0) := by
    have hSum : Tendsto (fun J : Finset I => P J z) atTop (𝓝 (u z)) :=
      lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (u z)
    have hSub : Tendsto (fun J : Finset I => u z - P J z) atTop (𝓝 (u z-u z)) :=
      tendsto_const_nhds.sub hSum
    simpa only [L,sub_self,norm_zero] using hSub.norm
  have hLim : TendstoLocallyUniformlyOn T F atTop V := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mpr
    intro K hKV hK
    obtain ⟨C,hC,hC'⟩ := hM K hK hKV
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hv.mono hKV)
    have hL := Antitone.tendstoUniformlyOn_of_forall_tendsto hK
      (fun J => (hLcont J).mono hKV) (fun z _ => hLanti z) continuousOn_const (fun z _ => hLt z)
    rw [Metric.tendstoUniformlyOn_iff] at hL ⊢
    intro ε hε
    let D := (C+1)*(max B 0+1)
    have hD : 0 < D := by dsimp only [D]; positivity
    filter_upwards [hL (ε/D) (div_pos hε hD)] with J hJ z hz
    have hLj : L J z < ε/D := by
      have h := hJ z hz
      rw [dist_comm,dist_zero_right,Real.norm_of_nonneg (show 0 ≤ L J z from norm_nonneg _)] at h
      exact h
    have hBound : ‖F z-T J z‖ ≤ D*L J z := by
      rw [hDiff]
      refine (contracted_rows_trace_norm_le (M z) (u z-P J z) (v z)).trans ?_
      have hB' : ‖v z‖ ≤ max B 0 := (hB z hz).trans (le_max_left _ _)
      change ‖M z‖ * L J z * ‖v z‖ ≤ D * L J z
      calc
        _ = ‖M z‖ * ‖v z‖ * L J z := by ring
        _ ≤ D * L J z := mul_le_mul_of_nonneg_right
          (mul_le_mul ((hC' z hz).trans (le_add_of_nonneg_right zero_le_one))
            (hB'.trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _) (by linarith)) (norm_nonneg _)
    rw [dist_eq_norm]
    exact hBound.trans_lt (by nlinarith only [(lt_div_iff₀ hD).mp hLj])
  exact (hLim.differentiableOn (Eventually.of_forall (fun J =>
    DifferentiableOn.fun_sum (fun i _ => (hDiag i).differentiableOn))) hV).analyticOnNhd hV

end WP.V5.Spectral.SchulzeExact
