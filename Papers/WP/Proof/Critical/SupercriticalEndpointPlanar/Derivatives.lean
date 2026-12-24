import Papers.WP.Proof.RandomGeometry.V5Dense.DenseMomentCritical
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EvaluationSeries
import Mathlib.Analysis.Complex.Liouville

/-! Cauchy control at the moving endpoint for the actual planar derivatives. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.EndpointPlanar
open Set Filter Metric WP.Analysis WP.V5.DenseGeometry WP.V5.DenseM2
open scoped Topology

/-- The endpoint third derivative bound obtained from the proved planar
Puiseux expansion of the same generating function. -/
theorem marked_third_endpoint (P : PsiTheory) :
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ x₀ < xCritical ∧
      ∀ x ∈ Ioo x₀ xCritical,
        markedF P 0 3 x ≤ C/Real.sqrt (1-x/xCritical) := by
  obtain ⟨d⟩ := exists_criticalFoldData
  let C := |d.c⁻¹|+1
  have hC : 0 < C := by dsimp [C]; linarith [abs_nonneg (d.c⁻¹)]
  have hcLt : d.c⁻¹ < C := by dsimp [C]; linarith [le_abs_self (d.c⁻¹)]
  have hlim := (sqrt_deficit_universalV P d).eventually_lt_const hcLt
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hlim)
  let x₀ := max (xCritical/2) (xCritical-δ/2)
  have hx0 : 0 < x₀ := (half_pos xCritical_pos_parameter).trans_le (le_max_left _ _)
  have hx0c : x₀ < xCritical := max_lt_iff.mpr
    ⟨half_lt_self xCritical_pos_parameter,by linarith⟩
  refine ⟨C,x₀,hC,hx0,hx0c,?_⟩
  intro x hx
  have hnearx : dist x xCritical < δ := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hx.2)]
    have hb : xCritical-δ/2 ≤ x₀ := le_max_right _ _
    linarith [hx.1]
  have hbound := hnear hnearx hx.2
  change Real.sqrt (1-x/xCritical)*markedF P 0 3 x < C at hbound
  have heps : 0 < 1-x/xCritical :=
    sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hx.2)
  exact (le_div_iff₀ (Real.sqrt_pos.mpr heps)).mpr (by simpa only [mul_comm] using hbound.le)

/-- The source r≥3 branch's analytic factor. Writing r=j+3 exposes
ε^(5/2-r) as 1/(ε^j sqrt ε) and gives the sharper (r−3)! bound. -/
theorem marked_higher_endpoint (P : PsiTheory) :
    ∃ C B x₀ : ℝ, 0 < C ∧ 0 < B ∧ 0 < x₀ ∧ x₀ < xCritical ∧
      ∀ x ∈ Ioo x₀ xCritical, ∀ j : ℕ,
        markedF P 0 (j+3) x ≤ C*B^j*(j.factorial:ℝ)/
          ((1-x/xCritical)^j*Real.sqrt (1-x/xCritical)) := by
  obtain ⟨C,x₀,hC,hx0,hx0c,h3⟩ := marked_third_endpoint P
  refine ⟨C*Real.sqrt 2,2/xCritical, x₀,by positivity,
    div_pos (by norm_num) xCritical_pos_parameter,hx0,hx0c,?_⟩
  intro x hx j
  let d : ℝ := (xCritical-x)/2
  let y : ℝ := x+d
  let ε : ℝ := 1-x/xCritical
  have hd : 0 < d := by dsimp [d]; linarith [hx.2]
  have hxpos : 0 < x := hx0.trans hx.1
  have hy : y ∈ Ioo x₀ xCritical := by
    constructor <;> dsimp [y,d] <;> linarith [hx.1,hx.2]
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hx.2)
  have he : 1-y/xCritical=ε/2 := by
    dsimp [y,d,ε]
    field_simp [xCritical_pos_parameter.ne'] <;> ring
  have hde : d=(xCritical/2)*ε := by
    dsimp [d,ε]
    field_simp [xCritical_pos_parameter.ne'] <;> ring
  have hs : markedF P 0 3 y ≤ C*Real.sqrt 2/Real.sqrt ε := by
    have hb := h3 y hy
    rw [he, Real.sqrt_div hε.le] at hb
    rwa [div_div_eq_mul_div] at hb
  have hyPos := hx0.trans hy.1
  have hball (z : ℂ) (hz : z ∈ closedBall (x:ℂ) d) : ‖z‖ ≤ y := by
    have hdist : ‖z-(x:ℂ)‖ ≤ d := by
      simpa only [mem_closedBall,dist_eq_norm] using hz
    have hnorm : ‖(x:ℂ)‖=x := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hxpos]
    calc
      ‖z‖ = ‖(z-(x:ℂ))+(x:ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖z-(x:ℂ)‖ + ‖(x:ℂ)‖ := norm_add_le _ _
      _ ≤ y := by rw [hnorm]; dsimp [y]; linarith
  have hf : DifferentiableOn ℂ (iteratedDeriv 3 (Phi P 0)) (closedBall (x:ℂ) d) := by
    intro z hz
    have hAnalytic := (Phi_analyticAt_open_disk P 0 z ((hball z hz).trans_lt hy.2)).iterated_deriv 3
    simpa only [iteratedDeriv_eq_iterate] using
      (hAnalytic.differentiableAt.differentiableWithinAt :
        DifferentiableWithinAt ℂ (deriv^[3] (Phi P 0)) (closedBall (x:ℂ) d) z)
  have hSphere (z : ℂ) (hz : z ∈ sphere (x:ℂ) d) :
      ‖iteratedDeriv 3 (Phi P 0) z‖ ≤ C*Real.sqrt 2/Real.sqrt ε :=
    (EvaluationBridge.marked_norm_le P 0 3 (by omega) y ⟨hyPos.le,hy.2⟩ z
      (hball z (sphere_subset_closedBall hz))).trans hs
  have ht := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hd
    ((hf.mono closure_ball_subset_closedBall).diffContOnCl) hSphere
  rw [iteratedDeriv_iteratedDeriv_eq] at ht
  have hcalc : (j.factorial:ℝ)*(C*Real.sqrt 2/Real.sqrt ε)/d^j =
        C*Real.sqrt 2*(2/xCritical)^j*(j.factorial:ℝ)/(ε^j*Real.sqrt ε) := by
    rw [hde,mul_pow,div_pow,div_pow]
    field_simp [xCritical_pos_parameter.ne',hε.ne',(Real.sqrt_pos.mpr hε).ne']
  apply (Complex.re_le_norm _).trans
  exact ht.trans_eq hcalc

end WP.V5.EndpointPlanar
