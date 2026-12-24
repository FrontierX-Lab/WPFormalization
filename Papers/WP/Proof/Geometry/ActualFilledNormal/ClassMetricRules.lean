import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassCurveChange
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Symmetry and triangle inequality for the actual filled intrinsic
distance. Concatenation uses global C¹ fillings with a constant seam
interval, so it produces competitors of the original infimum. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ContDiff ENNReal Interval

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "A" => groupActualAtlas Γ
local notation "W" => groupActualWeight Γ

private theorem group_c1_of_local_curves {γ : ℝ → FilledPoint Γ}
    (h : ∀ t : ℝ, ∃ β : ℝ → FilledPoint Γ, IsC1Curve A β ∧ γ =ᶠ[𝓝 t] β) :
    IsC1Curve A γ := by
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr (fun t => by
    obtain ⟨β,hβ,hEq⟩ := h t
    exact hβ.1.continuousAt.congr hEq.symm)
  refine ⟨hcont,?_⟩
  intro i t ht
  obtain ⟨β,hβ,hEq⟩ := h t
  have hB : β t ∈ ((groupActualAtlas Γ).chart i).source := by
    rw [← hEq.self_of_nhds]
    exact ht
  have hNear := hβ.1.continuousAt.eventually (((groupActualAtlas Γ).chart i).open_source.mem_nhds hB)
  have hC : ContDiffAt ℝ 1 (((groupActualAtlas Γ).chart i) ∘ β) t := (hβ.2 i).contDiffAt hNear
  exact (hC.congr_of_eventuallyEq (hEq.fun_comp ((groupActualAtlas Γ).chart i))).contDiffWithinAt

private theorem group_speed_eq_of_local_curves (γ β : ℝ → FilledPoint Γ) (t : ℝ)
    (hEq : γ =ᶠ[𝓝 t] β) : curveSpeed W γ t = curveSpeed W β t := by
  unfold curveSpeed
  rw [hEq.self_of_nhds]
  exact congrArg (coordinateSpeed W (chartIndex A (β t)) (((groupActualAtlas Γ).chart (chartIndex A (β t))) (β t)))
    (congrArg (fun F : ℝ →L[ℝ] ℂ => F 1)
      (hEq.fun_comp ((groupActualAtlas Γ).chart (chartIndex A (β t)))).fderiv_eq)

/-- Two consecutive original arcs can be smoothly joined with their exact
combined length, and no point outside their two original traces is visited. -/
theorem group_exists_curve_join
    (γ β : ℝ → FilledPoint Γ) (hγ : IsC1Curve A γ) (hβ : IsC1Curve A β) (hjoin : γ 1 = β 0) :
    ∃ α : ℝ → FilledPoint Γ, IsC1Curve A α ∧ α 0 = γ 0 ∧ α 1 = β 1 ∧
      range α ⊆ γ '' Icc 0 1 ∪ β '' Icc 0 1 ∧
      curveLength W α = curveLength W γ + curveLength W β := by
  let f : ℝ → ℝ := fun t => Real.smoothTransition (3*t)
  let g : ℝ → ℝ := fun t => Real.smoothTransition (3*t-2)
  let F := γ ∘ f
  let G := β ∘ g
  let α := (Iic (1/2 : ℝ)).piecewise F G
  have hf : ContDiff ℝ 1 f := (Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop : ContDiff ℝ 1 (fun t : ℝ => 3*t))
  have hg : ContDiff ℝ 1 g := (Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop : ContDiff ℝ 1 (fun t : ℝ => 3*t-2))
  have hfmono : Monotone f := fun x y h => Real.smoothTransition.monotone (by linarith)
  have hgmono : Monotone g := fun x y h => Real.smoothTransition.monotone (by linarith)
  have hf₀ : f 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hf₁ : f (1/2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hg₀ : g (1/2) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hg₁ : g 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hF := group_curve_comp_parameter Γ hγ hf
  have hG := group_curve_comp_parameter Γ hβ hg
  have hMatch : F =ᶠ[𝓝 (1/2 : ℝ)] G := by
    have hNear : Ioo (1/3 : ℝ) (2/3) ∈ 𝓝 (1/2 : ℝ) := isOpen_Ioo.mem_nhds (by norm_num)
    filter_upwards [hNear] with t ht
    change γ (f t) = β (g t)
    rw [show f t = 1 from Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
      show g t = 0 from Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])]
    exact hjoin
  have hEqF (t : ℝ) (ht : t ≤ 1/2) : α =ᶠ[𝓝 t] F := by
    rcases lt_or_eq_of_le ht with hlt | h
    · filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
      exact piecewise_eq_of_mem _ F G (mem_Iic.mpr (mem_Iio.mp hs).le)
    · subst t
      filter_upwards [hMatch] with s hs
      classical
      by_cases h : s ∈ Iic (1/2 : ℝ)
      · exact piecewise_eq_of_mem _ F G h
      · exact (piecewise_eq_of_notMem _ F G h).trans hs.symm
  have hEqG (t : ℝ) (ht : 1/2 ≤ t) : α =ᶠ[𝓝 t] G := by
    rcases lt_or_eq_of_le ht with hlt | h
    · filter_upwards [isOpen_Ioi.mem_nhds hlt] with s hs
      exact piecewise_eq_of_notMem _ F G (fun h => (not_le.mpr (mem_Ioi.mp hs)) (mem_Iic.mp h))
    · subst t
      exact (hEqF (1/2) le_rfl).trans hMatch
  have hα : IsC1Curve A α := by
    apply group_c1_of_local_curves Γ
    intro t
    rcases le_total t (1/2) with h | h
    · exact ⟨F,hF,hEqF t h⟩
    · exact ⟨G,hG,hEqG t h⟩
  refine ⟨α,hα,?_,?_,?_,?_⟩
  · rw [(hEqF 0 (by norm_num)).self_of_nhds]
    exact congrArg γ hf₀
  · rw [(hEqG 1 (by norm_num)).self_of_nhds]
    exact congrArg β hg₁
  · rintro _ ⟨t,rfl⟩
    classical
    by_cases ht : t ∈ Iic (1/2 : ℝ)
    · rw [show α t = F t from piecewise_eq_of_mem _ F G ht]
      exact Or.inl ⟨f t,⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,rfl⟩
    · rw [show α t = G t from piecewise_eq_of_notMem _ F G ht]
      exact Or.inr ⟨g t,⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,rfl⟩
  rw [group_curveLength_eq_integral Γ α hα,group_curveLength_eq_integral Γ γ hγ,
    group_curveLength_eq_integral Γ β hβ]
  let v := curveSpeed W α
  have hV := group_curveSpeed_continuous Γ α hα
  have hSplit : (∫ t in (0 : ℝ)..(1/2), v t) + (∫ t in (1/2 : ℝ)..1, v t) =
      ∫ t in (0 : ℝ)..1, v t :=
    intervalIntegral.integral_add_adjacent_intervals (hV.intervalIntegrable _ _) (hV.intervalIntegrable _ _)
  have hL : (∫ t in (0 : ℝ)..(1/2), v t) = ∫ t in (0 : ℝ)..1, curveSpeed W γ t := by
    calc
      _ = ∫ t in (0 : ℝ)..(1/2), curveSpeed W F t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/2)] at ht
        exact group_speed_eq_of_local_curves Γ α F t (hEqF t ht.2)
      _ = _ := by rw [group_integral_speed_comp_monotone Γ hγ hf hfmono,hf₀,hf₁]
  have hR : (∫ t in (1/2 : ℝ)..1, v t) = ∫ t in (0 : ℝ)..1, curveSpeed W β t := by
    calc
      _ = ∫ t in (1/2 : ℝ)..1, curveSpeed W G t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (1/2 : ℝ) ≤ 1)] at ht
        exact group_speed_eq_of_local_curves Γ α G t (hEqG t ht.1)
      _ = _ := by rw [group_integral_speed_comp_monotone Γ hβ hg hgmono,hg₀,hg₁]
  change ENNReal.ofReal (∫ t in (0 : ℝ)..1, v t) = _
  rw [← hSplit,hL,hR,ENNReal.ofReal_add
    (intervalIntegral.integral_nonneg_of_forall zero_le_one (group_curveSpeed_nonneg Γ γ))
    (intervalIntegral.integral_nonneg_of_forall zero_le_one (group_curveSpeed_nonneg Γ β))]

theorem group_intrinsicEDist_symm (p q : FilledPoint Γ) :
    intrinsicEDist W p q = intrinsicEDist W q p := by
  have h (x y : FilledPoint Γ) : intrinsicEDist W x y ≤ intrinsicEDist W y x := by
    refine le_iInf fun γ => le_iInf fun hγ => le_iInf fun hp => le_iInf fun hq => ?_
    rw [← group_curveLength_reverse Γ γ hγ]
    have hg : ContDiff ℝ 1 (fun t : ℝ => 1-t) := contDiff_const.sub contDiff_id
    exact intrinsicEDist_le_curveLength W (group_curve_comp_parameter Γ hγ hg)
      (by simpa only [Function.comp_apply,sub_zero] using hq)
      (by simpa only [Function.comp_apply,sub_self] using hp)
  exact le_antisymm (h p q) (h q p)

theorem group_intrinsicEDist_triangle (p q r : FilledPoint Γ) :
    intrinsicEDist W p r ≤ intrinsicEDist W p q + intrinsicEDist W q r := by
  unfold intrinsicEDist
  simp_rw [ENNReal.iInf_add,ENNReal.add_iInf]
  refine le_iInf fun γ => le_iInf fun hγ => le_iInf fun h₀ => le_iInf fun h₁ => ?_
  refine le_iInf fun β => le_iInf fun hβ => le_iInf fun h₂ => le_iInf fun h₃ => ?_
  obtain ⟨α,hα,ha,hb,_,hL⟩ := group_exists_curve_join Γ γ β hγ hβ (h₁.trans h₂.symm)
  exact (intrinsicEDist_le_curveLength W hα (ha.trans h₀) (hb.trans h₃)).trans_eq hL

end WP.V5.Spectral.ActualFilledNormal
