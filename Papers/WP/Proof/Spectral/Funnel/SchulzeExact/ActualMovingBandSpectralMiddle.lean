import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalPoleParameter
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The reduced original resolvent and its exact pole projection give
bounded weakly continuous middle operators on the common actual band. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric InnerProductSpace ContinuousLinearMap
open scoped NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.ModelZeta

set_option maxHeartbeats 1200000 in
-- Compact spectral subtypes and the dependent original band are elaborated together.
/-- On one compact physical window, the genuine reduced and pole
coefficients give the corresponding analytic middle operators, with
uniform bounds on a common spectral neighborhood. -/
theorem actual_moving_band_spectral_middle
    {T E : Type*} [TopologicalSpace T] [CompactSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (s : T → ℝ≥0) (hs : Continuous s)
    (V : ∀ t : T, normalSourceHilbert literalNormalSourceFamily (s t) →L[ℂ] E)
    (hV : ∀ t, ‖V t‖ ≤ 1) (hIso : ∀ t, Isometry (V t).adjoint)
    (u : ∀ t : T, normalSourceHilbert literalNormalSourceFamily (s t))
    (hu : ∀ t, ‖u t‖ = 1)
    (huP : ∀ t, normalSourcePoleProjection literalNormalSourceFamily (s t) = rankOne ℂ (u t) (u t))
    (hP : ∀ f g : E, Continuous (fun t => inner ℂ ((V t).adjoint f)
      (normalSourcePoleProjection literalNormalSourceFamily (s t) ((V t).adjoint g))))
    (hQ : ∀ f g : E, Continuous (fun a : T × RightSpectralParameter => inner ℂ ((V a.1).adjoint f)
      (normalSourceReducedResolvent literalNormalSourceFamily (s a.1) a.2.val ((V a.1).adjoint g)))) :
    let A (t : T) (z : ℂ) := (V t).comp
      ((normalSourceReducedResolvent literalNormalSourceFamily (s t) z).comp (V t).adjoint)
    let B (t : T) (_ : ℂ) := (V t).comp
      ((normalSourcePoleProjection literalNormalSourceFamily (s t)).comp (V t).adjoint)
    (∀ t, AnalyticOnNhd ℂ (A t) (rightHalfPlane (1 / 2))) ∧
    (∀ t, AnalyticOnNhd ℂ (B t) (rightHalfPlane (1 / 2))) ∧
    (∀ f g : E, Continuous (fun p : T × RightSpectralParameter => inner ℂ f (A p.1 p.2.val g))) ∧
    (∀ f g : E, Continuous (fun p : T × RightSpectralParameter => inner ℂ f (B p.1 p.2.val g))) ∧
    (∀ z₀ ∈ rightHalfPlane (1 / 2), ∃ O : Set ℂ, IsOpen O ∧ z₀ ∈ O ∧
      O ⊆ rightHalfPlane (1 / 2) ∧ ∃ C ≥ (0 : ℝ), ∀ t, ∀ z ∈ O, ‖A t z‖ ≤ C) ∧
    (∀ z₀ ∈ rightHalfPlane (1 / 2), ∃ O : Set ℂ, IsOpen O ∧ z₀ ∈ O ∧
      O ⊆ rightHalfPlane (1 / 2) ∧ ∃ C ≥ (0 : ℝ), ∀ t, ∀ z ∈ O, ‖B t z‖ ≤ C) := by
  intro A B
  let D := rightHalfPlane (1 / 2)
  have hOpen : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  let F := literalNormalSourceFamily
  have hAdj (t : T) : ‖(V t).adjoint‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul,(hIso t).norm_map_of_map_zero (map_zero _) x]
  have hBound (t : T) (L : normalSourceHilbert F (s t) →L[ℂ] normalSourceHilbert F (s t)) :
      ‖(V t).comp (L.comp (V t).adjoint)‖ ≤ ‖L‖ := by
    calc
      _ ≤ ‖V t‖ * (‖L‖ * ‖(V t).adjoint‖) :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖L‖ * 1) := by gcongr <;> first | exact hV t | exact hAdj t
      _ = ‖L‖ := by rw [mul_one,one_mul]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro t
    let H := normalSourceHilbert F (s t)
    let C : (H →L[ℂ] H) →L[ℂ] E →L[ℂ] E :=
      (compL ℂ E H E (V t)).comp ((compL ℂ E H H).flip (V t).adjoint)
    intro z hz
    exact (C.analyticAt _).comp ((normalSourceReducedResolvent_spec F (s t)).2.2.2.1 z hz)
  · exact fun _ => analyticOnNhd_const
  · intro f g
    apply (hQ f g).congr
    intro p
    exact (V p.1).adjoint_inner_left _ _
  · intro f g
    apply ((hP f g).comp continuous_fst).congr
    intro p
    exact (V p.1).adjoint_inner_left _ _
  · intro z₀ hz₀
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hz₀)
    let D₀ := closedBall z₀ (r / 2)
    have hD₀ : D₀ ⊆ D := fun z hz => hBall
      (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (half_lt_self hr)))
    let Z : Set RightSpectralParameter := Subtype.val ⁻¹' D₀
    have hZ : IsCompact Z := by
      apply Subtype.isCompact_iff.mpr
      rw [image_preimage_eq_inter_range,Subtype.range_coe,inter_eq_left.mpr hD₀]
      exact isCompact_closedBall _ _
    obtain ⟨C,hC,hC'⟩ := exists_norm_bound_actual_normal_reduced_resolvent F (range s) Z
      (isCompact_range hs) hZ
    refine ⟨ball z₀ (r / 2),isOpen_ball,mem_ball_self (half_pos hr),
      ball_subset_closedBall.trans hD₀,C,hC,?_⟩
    intro t z hz
    have hz' := ball_subset_closedBall hz
    exact (hBound t _).trans (hC' (s t) (mem_range_self t) ⟨z,hD₀ hz'⟩ hz')
  · intro z₀ hz₀
    refine ⟨D,hOpen,hz₀,subset_rfl,1,zero_le_one,?_⟩
    intro t z _
    refine (hBound t _).trans ?_
    rw [huP t,norm_rankOne,hu t,mul_one]

end WP.V5.Spectral.SchulzeExact
