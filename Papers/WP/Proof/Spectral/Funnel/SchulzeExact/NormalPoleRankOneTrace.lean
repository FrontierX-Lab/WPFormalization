import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalReducedData
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The genuine small-mode projection has its true rank-one localized
trace. A normalized global partition counts the pole once. -/

noncomputable section
set_option autoImplicit false

open Set InnerProductSpace ContinuousLinearMap
open scoped MatrixGroups UpperHalfPlane NNReal InnerProductSpace

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.GoodPantsLowerCount

/-- At every original waist the selected projection is precisely the
rank-one operator of a unit vector in the original small eigenspace. -/
theorem exists_normal_source_pole_unit_vector (F : NormalSourceFamily) (s : ℝ≥0) :
    ∃ u : normalSourceHilbert F s, ‖u‖ = 1 ∧
      normalSourcePoleProjection F s = rankOne ℂ u u := by
  let _ := F.discrete s
  let _ := F.free s
  let A := normalSourceOperator F s
  let P := normalSourcePoleProjection F s
  let V := eigenspace A (modelEnergy s.val)
  have hDim : Module.finrank ℂ V = 1 := (actual_normal_small_spectral_data F s).2
  obtain ⟨v,hv, _⟩ := (finrank_eq_one_iff' (K := ℂ) (V := V)).mp hDim
  have hv₀ : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : V := ((‖v‖ : ℂ)⁻¹) • v
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv₀,
      inv_mul_cancel₀ hv₀.ne']
  have hu₀ : u ≠ 0 := by intro h; rw [h,norm_zero] at hu; exact zero_ne_one hu
  obtain ⟨hP,hMem,hFix,_,_⟩ := normalSourceReducedResolvent_spec F s
  refine ⟨u.val,hu,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨c,hc⟩ := ((finrank_eq_one_iff_of_nonzero' u hu₀).mp hDim) ⟨P x,hMem x⟩
  have hC : c • u.val = P x := congrArg Subtype.val hc
  have hPu : P u.val = u.val := hFix u.val u.property
  have hPr : inner ℂ u.val (P x) = inner ℂ u.val x := by
    rw [← (P.adjoint_inner_left x u.val),hP.adjoint_eq,hPu]
  change P x = rankOne ℂ u.val u.val x
  rw [rankOne_apply,← hPr,← hC,inner_smul_right,
    inner_self_eq_norm_sq_to_K,show ‖u.val‖ = 1 from hu]
  change c • u.val = (c * (1 : ℂ) ^ 2) • u.val
  simp

/-- The original pole contributes exactly the squared observed norm in
each compact rectangle, independently of its fixed Hilbert basis. -/
theorem normal_source_pole_chart_trace_hasSum (F : NormalSourceFamily) (s : ℝ≥0)
    {K I : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : HilbertBasis I ℂ K) (U : normalSourceHilbert F s →L[ℂ] K)
    (u : normalSourceHilbert F s) (hu : normalSourcePoleProjection F s = rankOne ℂ u u) :
    HasSum (fun i => inner ℂ (e i) (U (normalSourcePoleProjection F s (U.adjoint (e i)))))
      ((‖U u‖^2 : ℝ) : ℂ) := by
  have hNorm : inner ℂ (U u) (U u) = (((‖U u‖ ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (U u)
  rw [← hNorm]
  refine (e.hasSum_inner_mul_inner (U u) (U u)).congr_fun ?_
  intro i
  rw [hu,rankOne_apply,map_smul,inner_smul_right,ContinuousLinearMap.adjoint_inner_right]

end WP.V5.Spectral.SchulzeExact
