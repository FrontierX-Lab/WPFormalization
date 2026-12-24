import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.TruncationHilbertDiagonal
import Papers.WP.Proof.Analysis.Painleve.GIKM.ProductBoundContourKernel

/-! The rectangular actual chart sandwich uses the existing signed local
kernel diagonal theorem with its genuine normalized Borel cells. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set InnerProductSpace ContinuousLinearMap
open scoped ENNReal Topology ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.AmbientSpectral
open WP.Analysis.PainleveCauchyActual

variable {E H I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace E] in
private theorem basis_sum_norm_square (e : HilbertBasis I ℂ E) (u : E) :
    (∑' i, ENNReal.ofReal (‖inner ℂ (e i) u‖ ^ 2)) = ENNReal.ofReal (‖u‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (e.repr u)
  have hS : HasSum (fun i => ‖inner ℂ (e i) u‖ ^ 2) (‖u‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,e.repr_apply_apply,
      LinearIsometryEquiv.norm_map] using h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hS.summable,hS.tsum_eq]

/-- Square summability exchanges original rectangular columns and adjoint rows. -/
theorem rectangular_adjoint_basis_square_summable
    (e : HilbertBasis I ℂ E) (f : HilbertBasis J ℂ H) (A : E →L[ℂ] H)
    (hA : Summable (fun i => ‖A (e i)‖ ^ 2)) :
    Summable (fun j => ‖A.adjoint (f j)‖ ^ 2) := by
  have hEq : (∑' j, ENNReal.ofReal (‖A.adjoint (f j)‖ ^ 2)) =
      ∑' i, ENNReal.ofReal (‖A (e i)‖ ^ 2) := calc
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (e i) (A.adjoint (f j))‖ ^ 2) :=
      tsum_congr (fun j => (basis_sum_norm_square e _).symm)
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (f j) (A (e i))‖ ^ 2) := by
      apply tsum_congr
      intro j
      apply tsum_congr
      intro i
      rw [adjoint_inner_right,norm_inner_symm]
    _ = ∑' i, ∑' j, ENNReal.ofReal (‖inner ℂ (f j) (A (e i))‖ ^ 2) := ENNReal.tsum_comm
    _ = _ := tsum_congr (fun i => basis_sum_norm_square f _)
  have hFin := hEq.trans_ne hA.tsum_ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hFin

/-- The actual rectangular square-summable chart operator produces a
rank-one trace-class series for every bounded middle operator. -/
theorem rectangular_hilbert_schmidt_rankOne_series
    (e : HilbertBasis I ℂ E) (f : HilbertBasis J ℂ H) (A : E →L[ℂ] H) (B : H →L[ℂ] H)
    (hA : Summable (fun i => ‖A (e i)‖ ^ 2)) :
    let K (j : J) := rankOne ℂ (A.adjoint (B (f j))) (A.adjoint (f j))
    Summable (fun j => ‖K j‖) ∧ HasSum K (A.adjoint.comp (B.comp A)) := by
  dsimp only
  let C := B.adjoint.comp A
  have hC : Summable (fun i => ‖C (e i)‖ ^ 2) := by
    apply ((hA.mul_left (‖B.adjoint‖ ^ 2))).of_nonneg_of_le (fun i => sq_nonneg _)
    intro i
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.adjoint.le_opNorm (A (e i))) _
  let K (j : J) := rankOne ℂ (A.adjoint (B (f j))) (A.adjoint (f j))
  have hCAdj (j : J) : C.adjoint (f j) = A.adjoint (B (f j)) := by
    rw [show C = B.adjoint.comp A from rfl,adjoint_comp,adjoint_adjoint,comp_apply]
  have hAb := rectangular_adjoint_basis_square_summable e f A hA
  have hCb := rectangular_adjoint_basis_square_summable e f C hC
  have hSum : Summable (fun j => ‖K j‖) := by
    apply ((hCb.add hAb).div_const 2).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro j
    change ‖K j‖ ≤ (‖C.adjoint (f j)‖ ^ 2 + ‖A.adjoint (f j)‖ ^ 2) / 2
    rw [hCAdj,show ‖K j‖ = ‖A.adjoint (B (f j))‖ * ‖A.adjoint (f j)‖ by simp [K]]
    nlinarith only [sq_nonneg (‖A.adjoint (B (f j))‖ - ‖A.adjoint (f j)‖)]
  refine ⟨hSum,?_⟩
  convert hSum.of_norm.hasSum using 1
  apply ContinuousLinearMap.ext
  intro x
  let ev := (ContinuousLinearMap.apply ℂ E) x
  let F := A.adjoint.comp B
  have hEval := ev.hasSum hSum.of_norm.hasSum
  have hExpand := F.hasSum (f.hasSum_repr (A x))
  have hExpand' : HasSum (fun j => K j x) (A.adjoint (B (A x))) := by
    simpa only [K,F,ContinuousLinearMap.comp_apply,map_smul,f.repr_apply_apply,
      rankOne_apply,ContinuousLinearMap.adjoint_inner_left] using hExpand
  exact hExpand'.unique hEval

private theorem exact_kernel_operator_of_matrix
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (e : HilbertBasis I ℂ (Lp ℂ 2 μ)) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (K : X → X → ℂ) (hK : Continuous (Function.uncurry K))
    (hMatrix : ∀ i j, inner ℂ (e i) (T (e j)) =
      ∫ x, conj (e i x) * (∫ y, K x y * e j y ∂μ) ∂μ) :
    ∀ u : Lp ℂ 2 μ, (T u : X → ℂ) =ᵐ[μ] fun x => ∫ y, K x y * u y ∂μ := by
  have hCompact : IsCompact (Set.univ : Set (X × X)) := isCompact_univ
  obtain ⟨C,hC⟩ := hCompact.exists_bound_of_continuousOn hK.continuousOn
  let M := max C 0
  have hDom (x y : X) : ‖Function.uncurry K (x,y)‖ ≤ ‖M‖ * ‖(1:ℝ)‖ := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _),norm_one,mul_one]
    exact (hC (x,y) (mem_univ _)).trans (le_max_left _ _)
  let hM : MemLp (fun _ : X => M) 2 μ := memLp_const M
  let hOne : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
  let V := productBoundContourKernelCLM hK.measurable hM hOne hDom
  have hVK (u : Lp ℂ 2 μ) : (V u : X → ℂ) =ᵐ[μ] fun x => ∫ y, K x y * u y ∂μ :=
    productBoundContourKernelCLM_ae hK.measurable hM hOne hDom u
  have hVE (i j : I) : inner ℂ (e i) (V (e j)) = inner ℂ (e i) (T (e j)) := by
    rw [hMatrix i j,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hVK (e j)] with x hx
    rw [RCLike.inner_apply,hx,mul_comm]
  have hMode (j : I) : V (e j) = T (e j) := by
    apply e.repr.injective
    apply Subtype.ext
    funext i
    rw [e.repr_apply_apply,e.repr_apply_apply,hVE]
  have hEq : V = T := by
    apply ContinuousLinearMap.ext
    intro u
    have hV := V.hasSum (e.hasSum_repr u)
    have hT := T.hasSum (e.hasSum_repr u)
    simp only [map_smul] at hV hT
    simp_rw [hMode] at hV
    exact hV.unique hT
  rw [← hEq]
  exact hVK

/-- A bounded weighting of the original rectangular chart trace is the
integral of its genuine continuous weighted kernel on the diagonal. -/
theorem weighted_rectangular_hilbert_trace_of_kernel_matrix
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (e : HilbertBasis I ℂ (Lp ℂ 2 μ)) (f : HilbertBasis J ℂ H)
    (A : Lp ℂ 2 μ →L[ℂ] H) (B : H →L[ℂ] H) (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hA : Summable (fun i => ‖A (e i)‖ ^ 2))
    (K : X → X → ℂ) (hK : Continuous (Function.uncurry K))
    (hMatrix : ∀ i j, inner ℂ (e i) (W (A.adjoint (B (A (e j))))) =
      ∫ x, conj (e i x) * (∫ y, K x y * e j y ∂μ) ∂μ) :
    HasSum (fun i => inner ℂ (e i) (W (A.adjoint (B (A (e i)))))) (∫ x, K x x ∂μ) := by
  let L := Lp ℂ 2 μ
  let T := W.comp (A.adjoint.comp (B.comp A))
  let P (j : J) := rankOne ℂ (A.adjoint (B (f j))) (A.adjoint (f j))
  let Q (j : J) := rankOne ℂ (W (A.adjoint (B (f j)))) (A.adjoint (f j))
  let ℒ : (L →L[ℂ] L) →L[ℂ] L →L[ℂ] L := compL ℂ L L L W
  obtain ⟨hS,hSeries⟩ := rectangular_hilbert_schmidt_rankOne_series e f A B hA
  have hQ (j : J) : ℒ (P j) = Q j := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ℒ,P,Q,compL_apply,comp_apply,rankOne_apply,map_smul]
  have hNorm : Summable (fun j => ‖Q j‖) :=
    (hS.mul_left ‖ℒ‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
      rw [← hQ j]
      exact ℒ.le_opNorm (P j))
  have hSeries' : HasSum P (A.adjoint.comp (B.comp A)) := hSeries
  have hSum : HasSum Q T := by
    have h : HasSum (fun j => ℒ (P j)) T := ℒ.hasSum hSeries'
    rwa [funext hQ] at h
  have hInt := exact_kernel_operator_of_matrix μ e T K hK hMatrix
  have h := truncation_kernel_hasSum_rankOne_diagonal μ
    (C := Set.univ) (D := Set.univ) MeasurableSet.univ isCompact_univ subset_rfl
    e 1 T (fun x => by simp) (fun j => W (A.adjoint (B (f j)))) (fun j => A.adjoint (f j))
    hNorm (by simpa only [ContinuousLinearMap.one_def,id_comp,comp_id,Q] using hSum) (fun _ => rfl)
    K hK.continuousOn (fun s hs _ _ => by
      simpa only [ContinuousLinearMap.one_def,id_apply] using inner_normalizedCellIndicator_kernel μ T K hInt hs)
  simpa only [ContinuousLinearMap.one_def,id_apply,T,comp_apply,Measure.restrict_univ]
    using h

end WP.V5.Spectral.SchulzeExact
