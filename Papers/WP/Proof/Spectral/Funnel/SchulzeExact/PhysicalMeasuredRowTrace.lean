import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalRowKernelComposition
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalMeasuredRowTraceBasis
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.UpperHalfPlaneL2Area
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The contraction of two square-integrable physical kernel rows
has its literal integrable diagonal on the full original period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open InnerProductSpace MeasureTheory Filter
open WP.V5.Task2.CriticalMoving.ActualOperator
open scoped ComplexConjugate ENNReal

namespace WP.V5.Spectral.SchulzeExact

variable {X E F I : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Countable I]

private theorem physical_lp_sq (μ : Measure X) (v : Lp ℂ 2 μ) :
    (∫ x, ‖v x‖ ^ 2 ∂μ) = ‖v‖ ^ 2 := by
  simpa only [Lp.toLp_coeFn] using (complexLp_norm_sq_eq_integral (Lp.memLp v)).symm

/-- The actual contracted diagonal is integrable and equals the trace
pairing of the two physical Hilbert rows on the same measured end. -/
theorem physical_measured_row_trace_of_contracted_diagonal
    (μ : Measure X) (e : HilbertBasis I ℂ F)
    (u : X → E) (v : X → F) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (K : E →L[ℂ] Lp ℂ 2 μ) (L : F →L[ℂ] Lp ℂ 2 μ) (M : F →L[ℂ] E)
    (hK : ∀ f, K f =ᵐ[μ] fun x => inner ℂ (u x) f)
    (hL : ∀ f, L f =ᵐ[μ] fun x => inner ℂ (v x) f)
    (hK₂ : Summable (fun i => ‖K (M (e i))‖ ^ 2))
    (hL₂ : Summable (fun i => ‖L (e i)‖ ^ 2)) :
    Integrable (fun x => inner ℂ (u x) (M (v x))) μ ∧
      HasSum (fun i => inner ℂ (L (e i)) (K (M (e i))))
        (∫ x, inner ℂ (u x) (M (v x)) ∂μ) := by
  let P (i : I) (x : X) := conj (L (e i) x) * K (M (e i)) x
  have hP (i : I) : Integrable (P i) μ :=
    (Lp.memLp (L (e i))).star.integrable_mul (Lp.memLp (K (M (e i))))
  have hMV : MemLp (fun x => M (v x)) 2 μ := M.comp_memLp' hv
  have hDiag : Integrable (fun x => inner ℂ (u x) (M (v x))) μ := by
    refine (hu.norm.integrable_mul hMV.norm).mono'
      (hu.aestronglyMeasurable.inner hMV.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => norm_inner_le_norm _ _
  have hAbs : Summable (fun i => ∫ x, ‖P i x‖ ∂μ) := by
    apply ((hL₂.add hK₂).div_const 2).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _)
    intro i
    let g := L (e i)
    let f := K (M (e i))
    have hSqG := (Lp.memLp g).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have hSqF := (Lp.memLp f).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    change (∫ x, ‖P i x‖ ∂μ) ≤ (‖g‖ ^ 2 + ‖f‖ ^ 2) / 2
    rw [← physical_lp_sq μ g,← physical_lp_sq μ f,← integral_add hSqG hSqF,← integral_div]
    apply integral_mono (hP i).norm ((hSqG.add hSqF).div_const 2)
    intro x
    change ‖conj (g x) * f x‖ ≤ (‖g x‖ ^ 2 + ‖f x‖ ^ 2) / 2
    rw [norm_mul,Complex.norm_conj]
    nlinarith only [sq_nonneg (‖g x‖ - ‖f x‖)]
  have hPoint : (fun x => ∑' i, P i x) =ᵐ[μ] fun x => inner ℂ (u x) (M (v x)) := by
    have hU : ∀ᵐ x ∂μ, ∀ i, K (M (e i)) x = inner ℂ (u x) (M (e i)) :=
      ae_all_iff.mpr fun i => hK (M (e i))
    have hV : ∀ᵐ x ∂μ, ∀ i, L (e i) x = inner ℂ (v x) (e i) :=
      ae_all_iff.mpr fun i => hL (e i)
    filter_upwards [hU,hV] with x hxU hxV
    have hSum := e.hasSum_inner_mul_inner (M.adjoint (u x)) (v x)
    rw [M.adjoint_inner_left] at hSum
    refine (hSum.congr_fun ?_).tsum_eq
    intro i
    simp only [P,hxV i,hxU i,M.adjoint_inner_left,inner_conj_symm,mul_comm]
  refine ⟨hDiag,?_⟩
  have h := hasSum_integral_of_summable_integral_norm hP hAbs
  rw [integral_congr_ae hPoint] at h
  refine h.congr_fun fun i => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [P,RCLike.inner_apply,mul_comm]

/-- The moving contraction in the full physical end basis equals the
integral of its pointwise original contracted diagonal. -/
theorem physical_measured_row_full_period_trace
    {J : Type*} (μ : Measure X) (e : HilbertBasis I ℂ F) (b : HilbertBasis J ℂ (Lp ℂ 2 μ))
    (u : X → E) (v : X → F) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (K : E →L[ℂ] Lp ℂ 2 μ) (L : F →L[ℂ] Lp ℂ 2 μ) (M : F →L[ℂ] E)
    (hK : ∀ f, K f =ᵐ[μ] fun x => inner ℂ (u x) f)
    (hL : ∀ f, L f =ᵐ[μ] fun x => inner ℂ (v x) f)
    (hK₂ : Summable (fun i => ‖K (M (e i))‖ ^ 2))
    (hL₂ : Summable (fun i => ‖L (e i)‖ ^ 2)) :
    Integrable (fun x => inner ℂ (u x) (M (v x))) μ ∧
      (∑' j, inner ℂ (K.adjoint (b j)) (M (L.adjoint (b j)))) =
        ∫ x, inner ℂ (u x) (M (v x)) ∂μ := by
  obtain ⟨hInt,hTrace⟩ := physical_measured_row_trace_of_contracted_diagonal
    μ e u v hu hv K L M hK hL hK₂ hL₂
  refine ⟨hInt,?_⟩
  simp_rw [K.adjoint_inner_left]
  exact (physical_measured_row_trace_swap b e L (K.comp M) hL₂ hK₂).trans hTrace.tsum_eq

end WP.V5.Spectral.SchulzeExact
