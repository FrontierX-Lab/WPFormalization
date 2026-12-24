import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticRightIdentification

/-! The height-one graph functional reads the literal scattering entry
whenever the chosen physical cutoff vanishes on that period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal ContDiff

namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "V" => ActualOperator.H Γ
local notation "μ" => ActualPDE.surfaceArea Γ

theorem original_scattering_eq_resolvent_graph_readout
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ ≠ ⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (i j : Fin C.count) (s : ℂ) (hs : 1 / 2 < s.re) (hr : s.im ≠ 0 ∨ 1 < s.re)
    {T : ℝ} (hT : C.height j < T)
    (hCut : ∀ t ∈ Icc (0 : ℝ) 1, originalIncomingCuspWave Γ C j s T
      (Cusps.horocyclePoint Γ (C.scaling i) t ⟨1, by norm_num⟩) = 0)
    (F : V) (hF : (F : Q → ℂ) =ᵐ[μ] explicitActualCuspForce Γ C j s T)
    (hRes : IsResolventAt (laplacian Γ hG) (s * (1 - s)))
    (L : (laplacian Γ hG).graph →L[ℂ] ℂ)
    (hL : ∀ x : (laplacian Γ hG).graph, ∀ u : Q → ℂ, Continuous u →
      u =ᵐ[μ] (x.val.1 : Q → ℂ) →
        L x = ∫ t in Icc (0 : ℝ) 1, u (Cusps.horocyclePoint Γ (C.scaling i) t ⟨1, by norm_num⟩))
    (x : (laplacian Γ hG).graph)
    (hx : x.val.1 = -(partialResolvent (laplacian Γ hG) (s * (1 - s)) F)) :
    scatteringMatrix Γ C E s i j = L x - (if i = j then 1 else 0) := by
  let b := originalIncomingCuspWave Γ C j s T
  have hWave : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ (E j s))
      UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ (E j s) z =
        s * (1 - s) * E j s (OrbitSurface.projection Γ z)) ∧
      MemLp (E j s - b) 2 μ := by
    rcases hr with h | h
    · exact original_eisenstein_nonreal_right_smooth Γ C j hG E hE hArea s hs h hT
    · obtain ⟨hu, huE⟩ := original_initial_eisenstein_smooth_eigenfunction Γ C E hE j s h
      exact ⟨hu, huE, initial_eisenstein_minus_incoming_memLp Γ C E hE hArea j s h hT⟩
  obtain ⟨hu, huE, huL⟩ := hWave
  have huw : Continuous (E j s - b) :=
    (continuous_of_zeroExtendedLift_continuousOn Γ hu.continuousOn).sub
      (continuous_of_zeroExtendedLift_continuousOn Γ (original_incoming_cusp_wave_smooth Γ C j s hT).continuousOn)
  have hClass : huL.toLp (E j s - b) = x.val.1 := by
    rw [hx]
    exact actual_resolvent_remainder_eq_of_smooth Γ C j hG hT s hRes F hF _ hu huE huL
  have hAE : (E j s - b) =ᵐ[μ] (x.val.1 : Q → ℂ) := by
    rw [← hClass]
    exact huL.coeFn_toLp.symm
  rw [hL x _ huw hAE]
  unfold scatteringMatrix
  apply congrArg (fun a : ℂ => a - (if i = j then 1 else 0))
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  let p := Cusps.horocyclePoint Γ (C.scaling i) t ⟨1, by norm_num⟩
  change E j s p = E j s p - b p
  rw [show b p = 0 from hCut t ht, sub_zero]

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
