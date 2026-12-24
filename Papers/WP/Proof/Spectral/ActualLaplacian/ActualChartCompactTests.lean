import Papers.WP.Proof.Geometry.ActualCuspAmbientCoordinates
import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.DeckGerm
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.ActualLaplacianDescent

noncomputable section

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ContDiff Manifold Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Stage1.MarkedQuotientTransport

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The compact smooth graph contains each compact smooth Euclidean test
on an actual quotient coordinate neighborhood, with its exact hyperbolic
Laplacian and without extending the support beyond that chart. -/
theorem exists_actual_chart_test
    (p : ActualPDE.Surface Γ) (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ (chartAt ℂ p).target) :
    ∃ F D : ActualPDE.Surface Γ → ℂ,
      ActualPDE.IsSmoothSquareIntegrable Γ F ∧ HasCompactSupport F ∧
      Continuous D ∧ MemLp D 2 (ActualPDE.surfaceArea Γ) ∧
      tsupport F ⊆ (chartAt ℂ p).source ∧ tsupport D ⊆ (chartAt ℂ p).source ∧
      (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ F z = D (OrbitSurface.projection Γ z)) ∧
      ∀ z ∈ (chartAt ℂ p).target,
        F ((chartAt ℂ p).symm z) = φ z ∧
        D ((chartAt ℂ p).symm z) =
          -((z.im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian φ z := by
  classical
  let e := chartAt ℂ p
  let K := e.symm '' tsupport φ
  let F (x : ActualPDE.Surface Γ) := if x ∈ e.source then φ (e x) else 0
  have hK : IsCompact K := hφc.image_of_continuousOn (e.symm.continuousOn.mono hsub)
  have hKsub : K ⊆ e.source :=
    fun x ⟨z, hz, hzx⟩ => hzx ▸ e.map_target (hsub hz)
  have hFzero (x : ActualPDE.Surface Γ) (hx : x ∉ K) : F x = 0 := by
    by_cases hs : x ∈ e.source
    · have hz : e x ∉ tsupport φ := fun h => hx ⟨e x, h, e.left_inv hs⟩
      simp only [F, if_pos hs, image_eq_zero_of_notMem_tsupport hz]
    · simp only [F, if_neg hs]
  have hFsup : tsupport F ⊆ K :=
    closure_minimal (fun x hx => by
      by_contra h
      exact hx (hFzero x h)) hK.isClosed
  have hFc : HasCompactSupport F := hK.of_isClosed_subset (isClosed_tsupport F) hFsup
  have hFchart (z : ℂ) (hz : z ∈ e.target) : F (e.symm z) = φ z := by
    simp only [F, if_pos (e.map_target hz), e.right_inv hz]
  let π := OrbitSurface.projection Γ
  let P : ℂ → ActualPDE.Surface Γ := π ∘ UpperHalfPlane.ofComplex
  have hUp : IsOpen ActualPDE.upperHalfPlaneSet := isOpen_lt continuous_const Complex.continuous_im
  have hLift (z : ℂ) (hz : 0 < z.im) : ActualPDE.zeroExtendedLift Γ F z = F (P z) := by
    simp only [ActualPDE.zeroExtendedLift, dite_eq_left hz, P, Function.comp_apply, π,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  have hFsm : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ F) ActualPDE.upperHalfPlaneSet := by
    intro z hz
    have hp : 0 < z.im := hz
    let w : ℍ := ⟨z, hp⟩
    have hw : UpperHalfPlane.ofComplex z = w := UpperHalfPlane.ofComplex_apply_of_im_pos hp
    have hP : ContinuousAt P z :=
      (OrbitSurface.continuous_projection Γ).continuousAt.comp
        ((UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ∞ω)) hp).continuousAt)
    by_cases hs : P z ∈ e.source
    · have hs' : π w ∈ e.source := by simpa only [P, Function.comp_apply, hw] using hs
      obtain ⟨γ, hγ⟩ := oldChart_projection_deck_germ Γ p w hs'
      have hAct : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun u : ℍ => γ • u)
          (UpperHalfPlane.ofComplex z) := by rw [hw]; exact OrbitSurface.analytic_action Γ γ w
      have hCoe : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun u : ℍ => (u : ℂ))
          (γ • UpperHalfPlane.ofComplex z) := UpperHalfPlane.contMDiff_coe _
      have hAn := hCoe.comp z (hAct.comp z (UpperHalfPlane.contMDiffAt_ofComplex hp))
      have hDiff : ContDiffAt ℝ ∞ (mobiusComplex (γ : SL(2, ℝ))) z :=
        ((WP.Geometry.HyperbolicCusps.real_contMDiffAt_of_complex hAn).of_le (by simp : (⊤ : ℕ∞) ≤ (ω : ℕ∞ω))).contDiffAt
      have hGerm : ActualPDE.zeroExtendedLift Γ F =ᶠ[𝓝 z]
          (fun v => φ (mobiusComplex (γ : SL(2, ℝ)) v)) := by
        filter_upwards [hUp.mem_nhds hz, hP (e.open_source.mem_nhds hs), hγ] with v hu hv hEq
        rw [hLift v hu]
        exact (if_pos hv).trans (congrArg φ hEq)
      exact ((hφ.contDiffAt.comp z hDiff).congr_of_eventuallyEq hGerm).contDiffWithinAt
    · have hn : P z ∈ Kᶜ := fun h => hs (hKsub h)
      have hZero : ActualPDE.zeroExtendedLift Γ F =ᶠ[𝓝 z] (fun _ : ℂ => (0 : ℂ)) := by
        filter_upwards [hUp.mem_nhds hz, hP (hK.isClosed.isOpen_compl.mem_nhds hn)] with v hv hn
        exact (hLift v hv).trans (hFzero _ hn)
      exact ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hZero).contDiffWithinAt
  have hFcont : Continuous F := by
    apply (OrbitSurface.continuous_iff Γ F).mpr
    have hi := hFsm.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun w => w.im_pos)
    convert hi using 1
    funext w
    simpa only [P, Function.comp_apply, UpperHalfPlane.ofComplex_apply] using
      (hLift (w : ℂ) w.im_pos).symm
  obtain ⟨D, hDc, _, hDlp, hDE⟩ := exists_actual_compact_laplacian Γ F hFsm hFc
  have hDsup : tsupport D ⊆ tsupport F := by
    apply closure_minimal _ (isClosed_tsupport F)
    intro x hx
    by_contra h
    obtain ⟨w, rfl⟩ := OrbitSurface.projection_surjective Γ x
    exact hx ((hDE w).symm.trans (positive_expression_off_support Γ F w h))
  refine ⟨F, D, ⟨hFsm, hFcont.memLp_of_hasCompactSupport hFc⟩, hFc, hDc, hDlp,
    hFsup.trans hKsub, hDsup.trans (hFsup.trans hKsub), hDE, ?_⟩
  intro z hz
  refine ⟨hFchart z hz, ?_⟩
  have hzpos : 0 < z.im := oldChart_target_im Γ p z hz
  let w : ℍ := ⟨z, hzpos⟩
  have hw : UpperHalfPlane.ofComplex z = w := UpperHalfPlane.ofComplex_apply_of_im_pos hzpos
  have hGerm : ActualPDE.zeroExtendedLift Γ F =ᶠ[𝓝 z] φ := by
    filter_upwards [e.open_target.mem_nhds hz] with v hv
    have hp : 0 < v.im := oldChart_target_im Γ p v hv
    rw [hLift v hp, show P v = e.symm v from (oldChart_inverse Γ p v).symm]
    exact hFchart v hv
  have hLap := (InnerProductSpace.laplacian_congr_nhds hGerm).eq_of_nhds
  have he : e.symm z = OrbitSurface.projection Γ w := by rw [oldChart_inverse, hw]
  rw [he, ← hDE w]
  exact congrArg (fun h : ℂ => -((z.im ^ 2 : ℝ) : ℂ) * h) hLap

end WP.V5.Task2.CriticalMoving.ActualOperator
