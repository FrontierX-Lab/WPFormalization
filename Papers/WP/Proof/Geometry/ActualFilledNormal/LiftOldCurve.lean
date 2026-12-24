import Papers.WP.Proof.Geometry.ActualFilledNormal.PunctureAvoidance
import Papers.WP.Proof.Geometry.ActualFilledNormal.UpstairsCurveLength

/-! A genuine old-only filled curve lifts with its exact physical length
to the original upper half-plane, up to its terminal deck choice. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ContDiff ENNReal Interval unitInterval

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "A" => groupActualAtlas Γ
local notation "W" => groupActualWeight Γ

private theorem group_old_curve_lift_c1 (γ : ℝ → FilledPoint Γ) (hγ : IsC1Curve A γ)
    (L : ℝ → ℍ) (hL : Continuous L)
    (hProj : ∀ t, oldPoint Γ (OrbitSurface.projection Γ (L t)) = γ t) :
    ContDiff ℝ 1 (fun t => (L t : ℂ)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  let p := OrbitSurface.projection Γ (L t)
  let F := (chartAt ℂ (oldPoint Γ p)) ∘ γ
  have hMem : γ t ∈ (chartAt ℂ (oldPoint Γ p)).source := by
    rw [← hProj t]
    exact oldFilledChart_mem_source Γ p
  have hF : ContDiffAt ℝ 1 F t := (group_curve_speed_readout Γ γ hγ (oldPoint Γ p) t hMem).1
  obtain ⟨b,hDeck⟩ := oldChart_projection_deck_germ Γ p (L t) (mem_chart_source ℂ p)
  have hNear : F =ᶠ[𝓝 t] (fun s => (((b : SL(2,ℝ)) • L s : ℍ) : ℂ)) := by
    filter_upwards [(UpperHalfPlane.continuous_coe.comp hL).continuousAt.eventually hDeck] with s hs
    change oldFilledChart Γ p (γ s) = _
    rw [← hProj s,oldFilledChart_oldPoint]
    simpa only [Function.comp_apply,mobiusComplex,UpperHalfPlane.ofComplex_apply] using hs
  have hAnal := UpperHalfPlane.analyticAt_smul
    (g := Matrix.SpecialLinearGroup.mapGL ℝ (b : SL(2,ℝ))⁻¹) (by simp) ((b : SL(2,ℝ)) • L t)
  have hB : ContDiffAt ℝ 1 (mobiusComplex (b : SL(2,ℝ))⁻¹) (F t) := by
    rw [hNear.self_of_nhds]
    change AnalyticAt ℂ (mobiusComplex (b : SL(2,ℝ))⁻¹) (((b : SL(2,ℝ)) • L t : ℍ) : ℂ) at hAnal
    have hDiff : ContDiffAt ℂ 1 (mobiusComplex (b : SL(2,ℝ))⁻¹)
        (((b : SL(2,ℝ)) • L t : ℍ) : ℂ) := hAnal.contDiffAt
    exact hDiff.restrict_scalars ℝ
  have hCancel : (fun s => (L s : ℂ)) =ᶠ[𝓝 t] (mobiusComplex (b : SL(2,ℝ))⁻¹ ∘ F) := by
    filter_upwards [hNear] with s hs
    change (L s : ℂ) = mobiusComplex (b : SL(2,ℝ))⁻¹ (F s)
    rw [hs]
    simp only [mobiusComplex,UpperHalfPlane.ofComplex_apply,inv_smul_smul]
  exact (hB.comp t hF).congr_of_eventuallyEq hCancel

/-- A genuine C¹ arc avoiding cusp centers over its unit segment lifts to
a genuine global C¹ upper-plane curve after smooth endpoint flattening.
Its weighted upstairs length is its unchanged physical filled length. -/
theorem exists_group_lift_old_curve_length (γ : ℝ → FilledPoint Γ) (hγ : IsC1Curve A γ)
    (hOld : γ '' Icc 0 1 ⊆ range (oldPoint Γ)) (z w : ℍ)
    (h0 : γ 0 = oldPoint Γ (OrbitSurface.projection Γ z))
    (h1 : γ 1 = oldPoint Γ (OrbitSurface.projection Γ w)) :
    ∃ (b : Γ) (α : ℝ → ℂ), ContDiff ℝ 1 α ∧ (∀ t, 0 < (α t).im) ∧
      α 0 = (z : ℂ) ∧ α 1 = (((b : SL(2,ℝ)) • w : ℍ) : ℂ) ∧
      (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (groupOldWeight Γ (α t)) *
        ‖fderiv ℝ α t (1 : ℝ)‖)) = curveLength W γ := by
  let e := oldInclusionPartial Γ
  let g (t : unitInterval) := e.symm (γ t.val)
  have hm (t : unitInterval) : γ t.val ∈ e.target := by
    rw [show e.target = range (oldPoint Γ) from oldInclusionPartial_target Γ]
    exact hOld ⟨t.val,t.property,rfl⟩
  have hg : Continuous g :=
    e.continuousOn_symm.comp_continuous (hγ.1.comp continuous_subtype_val) hm
  let p : C(unitInterval, OrbitSurface Γ) := ⟨g,hg⟩
  have hp0 : OrbitSurface.projection Γ z = p 0 := by
    change OrbitSurface.projection Γ z = e.symm (γ 0)
    rw [h0]
    exact (oldPartial_symm_oldPoint Γ _).symm
  obtain ⟨L,hL,hL0⟩ := (OrbitSurface.projection_isCoveringMap Γ).exists_path_lifts p z hp0.symm
  let s (t : ℝ) : unitInterval := ⟨Real.smoothTransition t,
    Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
  let lift := L ∘ s
  let β := γ ∘ Real.smoothTransition
  have hs : Continuous s :=
    (Real.smoothTransition.contDiff (n := 1)).continuous.subtype_mk _
  have hβ : IsC1Curve A β := group_curve_comp_parameter Γ hγ Real.smoothTransition.contDiff
  have hProj (t : ℝ) : oldPoint Γ (OrbitSurface.projection Γ (lift t)) = β t := by
    have h : OrbitSurface.projection Γ (lift t) = g (s t) := congrFun hL (s t)
    rw [h]
    exact e.right_inv (hm (s t))
  have hs0 : s 0 = 0 := Subtype.ext (Real.smoothTransition.zero_of_nonpos le_rfl)
  have hs1 : s 1 = 1 := Subtype.ext (Real.smoothTransition.one_of_one_le le_rfl)
  have hLift0 : lift 0 = z := by simpa only [lift,Function.comp_apply,hs0] using hL0
  have hLift1 : OrbitSurface.projection Γ w = OrbitSurface.projection Γ (lift 1) := by
    have h := hProj 1
    rw [show β 1 = γ 1 from congrArg γ (Real.smoothTransition.one_of_one_le le_rfl),h1] at h
    exact (oldPoint_isOpenEmbedding Γ).injective h.symm
  obtain ⟨b,hb⟩ := (OrbitSurface.projection_eq_iff Γ w (lift 1)).mp hLift1
  let α (t : ℝ) : ℂ := ↑(lift t)
  have hC : ContDiff ℝ 1 α := group_old_curve_lift_c1 Γ β hβ lift (L.continuous.comp hs) hProj
  have hUpper (t : ℝ) : 0 < (α t).im := (lift t).im_pos
  have hReal : groupOldProjection Γ ∘ α = β := by
    funext t
    simpa only [Function.comp_apply,groupOldProjection,α,UpperHalfPlane.ofComplex_apply] using hProj t
  refine ⟨b,α,hC,hUpper,congrArg UpperHalfPlane.coe hLift0,congrArg UpperHalfPlane.coe hb.symm,?_⟩
  rw [← group_old_projection_curve_length Γ α hC hUpper,hReal]
  rw [group_curveLength_eq_integral Γ β hβ,group_curveLength_eq_integral Γ γ hγ,
    group_integral_speed_comp_monotone Γ hγ Real.smoothTransition.contDiff
      Real.smoothTransition.monotone,
    Real.smoothTransition.zero_of_nonpos le_rfl,Real.smoothTransition.one_of_one_le le_rfl]

end WP.V5.Spectral.ActualFilledNormal
