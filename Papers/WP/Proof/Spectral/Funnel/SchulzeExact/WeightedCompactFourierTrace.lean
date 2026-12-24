import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MovingRectangularTraceRows
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A continuously varying bounded cutoff weight may be applied inside
one fixed physical compact chart Hilbert–Schmidt trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open InnerProductSpace ContinuousLinearMap
open scoped ENNReal lp

namespace WP.V5.Spectral.SchulzeExact

variable {I J E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace E] in
private theorem basis_coefficient_square (b : HilbertBasis I ℂ E) (x : E) :
    Summable (fun i => ‖inner ℂ (b i) x‖ ^ 2) ∧
      (∑' i, ‖inner ℂ (b i) x‖ ^ 2) = ‖x‖ ^ 2 := by
  let u := b.repr x
  have h₂ : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hS := (memℓp_gen_iff h₂).mp (lp.memℓp u)
  have hN := lp.norm_rpow_eq_tsum h₂ u
  rw [show ‖u‖ = ‖x‖ from b.repr.norm_map x] at hN
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hS hN
  simp_rw [← b.repr_apply_apply]
  exact ⟨hS,hN.symm⟩

/-- Composing with a bounded compact-chart weight preserves the exact
square-summable adjoint row norm. -/
theorem weighted_adjoint_rows_square_bound (b : HilbertBasis I ℂ E) (e : HilbertBasis J ℂ H)
    (K : E →L[ℂ] H) (hK : Summable (fun i => ‖K (b i)‖ ^ 2)) (W : H →L[ℂ] H) :
    Summable (fun j => ‖K.adjoint (W.adjoint (e j))‖ ^ 2) ∧
      (∑' j, ‖K.adjoint (W.adjoint (e j))‖ ^ 2) ≤ ‖W‖ ^ 2 * ∑' i, ‖K (b i)‖ ^ 2 := by
  let f (i : I) (j : J) : ℝ := ‖inner ℂ (e j) (W (K (b i)))‖ ^ 2
  have hRow i : Summable (f i) ∧ (∑' j, f i j) = ‖W (K (b i))‖ ^ 2 :=
    basis_coefficient_square e (W (K (b i)))
  have hCol j : Summable (fun i => f i j) ∧ (∑' i, f i j) = ‖K.adjoint (W.adjoint (e j))‖ ^ 2 := by
    have h (i : I) : f i j = ‖inner ℂ (b i) (K.adjoint (W.adjoint (e j)))‖ ^ 2 := by
      unfold f
      rw [← W.adjoint_inner_left,← K.adjoint_inner_left,norm_inner_symm]
    simpa only [← h] using basis_coefficient_square b (K.adjoint (W.adjoint (e j)))
  have hBound (i : I) : (∑' j, f i j) ≤ ‖W‖ ^ 2 * ‖K (b i)‖ ^ 2 := by
    rw [(hRow i).2,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (W.le_opNorm _) 2
  have hS : Summable (fun i => ∑' j, f i j) := (hK.mul_left _).of_nonneg_of_le
    (fun i => tsum_nonneg (fun j => sq_nonneg _)) hBound
  have hProd : Summable (fun p : I × J => f p.1 p.2) :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun i => (hRow i).1,hS⟩
  have hSwap : Summable (fun p : J × I => f p.2 p.1) :=
    (Equiv.prodComm J I).summable_iff.mpr hProd
  have hSwapCol : Summable (fun j => ∑' i, f i j) :=
    ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hSwap).2
  refine ⟨hSwapCol.congr (fun j => (hCol j).2),?_⟩
  calc
    _ = ∑' j, ∑' i, f i j := tsum_congr (fun j => (hCol j).2.symm)
    _ = ∑' p : J × I, f p.2 p.1 := (hSwap.tsum_prod' (fun j => (hCol j).1)).symm
    _ = ∑' p : I × J, f p.1 p.2 := by
      simpa only [Equiv.prodComm_apply,Prod.swap] using
        (Equiv.prodComm J I).tsum_eq (fun p : I × J => f p.1 p.2)
    _ = ∑' i, ∑' j, f i j := hProd.tsum_prod' (fun i => (hRow i).1)
    _ ≤ _ := by rw [← tsum_mul_left]; exact hS.tsum_le_tsum hBound (hK.mul_left _)

/-- The actual weighted adjoint rows on a fixed chart are continuous
in the Hilbert–Schmidt norm for operator-norm continuous weights. -/
theorem exists_continuous_weighted_adjoint_rows {X : Type*} [TopologicalSpace X]
    (b : HilbertBasis I ℂ E) (e : HilbertBasis J ℂ H)
    (K : E →L[ℂ] H) (hK : Summable (fun i => ‖K (b i)‖ ^ 2))
    (W : X → H →L[ℂ] H) (hW : Continuous W) :
    ∃ u : X → lp (fun _ : J => E) 2, Continuous u ∧
      ∀ p j, u p j = K.adjoint ((W p).adjoint (e j)) := by
  let u (p : X) : lp (fun _ : J => E) 2 :=
    ⟨fun j => K.adjoint ((W p).adjoint (e j)),
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (by
        simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
          (weighted_adjoint_rows_square_bound b e K hK (W p)).1)⟩
  let C := ∑' i, ‖K (b i)‖ ^ 2
  have hC : 0 ≤ C := tsum_nonneg (fun _ => sq_nonneg _)
  have hL (p q : X) : ‖u p - u q‖ ≤ ‖W p - W q‖ * Real.sqrt C := by
    have hSq := (weighted_adjoint_rows_square_bound b e K hK (W p - W q)).2
    have hEq := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (u p - u q)
    have hRead (j : J) : (u p - u q) j = K.adjoint ((W p - W q).adjoint (e j)) := by
      change K.adjoint ((W p).adjoint (e j)) - K.adjoint ((W q).adjoint (e j)) = _
      simp only [map_sub,sub_apply]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,hRead] at hEq
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hEq,mul_pow,Real.sq_sqrt hC]
    exact hSq
  refine ⟨u,?_,fun _ _ => rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    (Filter.Eventually.of_forall (fun q => hL q p))
  have hDiff : ContinuousAt (fun q => ‖W q - W p‖ * Real.sqrt C) p :=
    ((hW.continuousAt.sub continuousAt_const).norm).mul continuousAt_const
  simpa only [sub_self,norm_zero,zero_mul] using hDiff.tendsto

/-- Applying a continuously varying bounded weight to a fixed physical
chart smoothing preserves continuity of its exact weighted trace. -/
theorem continuous_weighted_compact_trace {X : Type*} [TopologicalSpace X]
    (b : HilbertBasis I ℂ E) (e : HilbertBasis J ℂ H)
    (K : E →L[ℂ] H) (hK : Summable (fun i => ‖K (b i)‖ ^ 2))
    (W : X → H →L[ℂ] H) (hW : Continuous W) (M : X → E →L[ℂ] E)
    (B : ℝ) (hB : 0 ≤ B) (hNorm : ∀ p, ‖M p‖ ≤ B)
    (hWeak : ∀ a b : E, Continuous (fun p => inner ℂ a (M p b))) :
    Continuous (fun p => ∑' j, inner ℂ (e j) (W p (K (M p (K.adjoint (e j)))))) := by
  obtain ⟨u,hu,hU⟩ := exists_continuous_weighted_adjoint_rows b e K hK W hW
  obtain ⟨v,hv,hV⟩ := exists_continuous_weighted_adjoint_rows b e K hK
    (fun _ : X => ContinuousLinearMap.id ℂ H) continuous_const
  apply (continuous_contracted_rows_trace M u v hu hv B hB hNorm hWeak).congr
  intro p
  unfold contractedRowsTrace
  apply tsum_congr
  intro j
  rw [hU,hV,adjoint_id,id_apply,adjoint_inner_left,adjoint_inner_left]

/-- At a fixed physical cutoff, analyticity of the compact middle gives
analyticity of the actual weighted trace on the original spectral domain. -/
theorem analytic_weighted_compact_trace
    (b : HilbertBasis I ℂ E) (e : HilbertBasis J ℂ H)
    (K : E →L[ℂ] H) (hK : Summable (fun i => ‖K (b i)‖ ^ 2))
    (W : H →L[ℂ] H) (M : ℂ → E →L[ℂ] E) (V : Set ℂ) (hV : IsOpen V)
    (hA : AnalyticOnNhd ℂ M V) :
    AnalyticOnNhd ℂ (fun z => ∑' j, inner ℂ (e j) (W (K (M z (K.adjoint (e j)))))) V := by
  obtain ⟨u,hu,hU⟩ := exists_continuous_weighted_adjoint_rows (X := ℂ) b e K hK
    (fun _ => W) continuous_const
  obtain ⟨v,hv,hVr⟩ := exists_continuous_weighted_adjoint_rows (X := ℂ) b e K hK
    (fun _ => ContinuousLinearMap.id ℂ H) continuous_const
  have hDom (S : Set ℂ) (hS : IsCompact S) (hSV : S ⊆ V) :
      ∃ B ≥ (0 : ℝ), ∀ z ∈ S, ‖M z‖ ≤ B := by
    obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn (hA.continuousOn.mono hSV)
    exact ⟨max 0 C,le_max_left _ _,fun z hz => (hC z hz).trans (le_max_right _ _)⟩
  have hEntry (j : J) : AnalyticOnNhd ℂ (fun z => inner ℂ (u z j) (M z (v z j))) V := by
    let a := K.adjoint (W.adjoint (e j))
    let c := K.adjoint (e j)
    let A : (E →L[ℂ] E) →L[ℂ] E := (ContinuousLinearMap.apply ℂ E) c
    have hEq : Set.EqOn (fun z => inner ℂ a (M z c))
        (fun z => inner ℂ (u z j) (M z (v z j))) V := by
      intro z _
      change inner ℂ a (M z c) = inner ℂ (u z j) (M z (v z j))
      rw [hU,hVr,adjoint_id,id_apply]
    apply AnalyticOnNhd.congr hV _ hEq
    intro z hz
    have hApply : AnalyticAt ℂ (fun w => M w c) z := (A.analyticAt (M z)).comp (hA z hz)
    change AnalyticAt ℂ ((innerSL ℂ a) ∘ (fun w => M w c)) z
    exact AnalyticAt.comp (f := fun w : ℂ => M w c)
      ((innerSL ℂ a).analyticAt (M z c)) hApply
  have h := analytic_contracted_rows_trace V hV M u v hu.continuousOn hv.continuousOn hDom hEntry
  apply AnalyticOnNhd.congr hV h
  intro z _
  unfold contractedRowsTrace
  apply tsum_congr
  intro j
  rw [hU,hVr,adjoint_id,id_apply,adjoint_inner_left,adjoint_inner_left]

end WP.V5.Spectral.SchulzeExact
