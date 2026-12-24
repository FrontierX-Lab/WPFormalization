import Papers.WP.Proof.Analysis.PsiAnalyticFactors
import Papers.WP.Proof.Analysis.RatioSaddleCurvature

/-! A P-free global dimensionless variance comparison. The actual analytic
critical factor and the actual compact interval control both endpoints. -/
noncomputable section
namespace WP.V5.Stage1.NormalizedRadius
open WP WP.Analysis Set Filter
open scoped Topology

def varianceScale (x : ℝ) : ℝ := deriv Psi x*(1-x/xCritical)^2

lemma critical_gap_pos (x : ℝ) (hx : x < xCritical) : 0 < 1-x/xCritical := by
  have he := (div_lt_one critical_x_pos).mpr hx
  linarith

lemma varianceScale_pos (x : ℝ) (hx : x ∈ Ico (0:ℝ) xCritical) : 0 < varianceScale x :=
  mul_pos (Psi_deriv_pos_interior x hx) (sq_pos_of_pos (critical_gap_pos x hx.2))

lemma varianceScale_critical_tendsto :
    Tendsto varianceScale (𝓝[<] xCritical) (𝓝 ((5/4:ℝ)/xCritical)) := by
  obtain ⟨r,hr,f₀,f₁,f₂,_,hf₁,_,_,hf₁0,hf⟩ := Psi_critical_analytic_factors
  have hgap : Tendsto (fun x : ℝ => 1-x/xCritical) (𝓝[<] xCritical) (𝓝 0) := by
    have he : ContinuousAt (fun x : ℝ => 1-x/xCritical) xCritical := by fun_prop
    simpa only [div_self critical_x_pos.ne',sub_self] using he.tendsto.mono_left nhdsWithin_le_nhds
  have hroot : Tendsto (fun x : ℝ => Real.sqrt (1-x/xCritical)) (𝓝[<] xCritical) (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hgap
  have hformula : (fun x : ℝ => f₁ (Real.sqrt (1-x/xCritical))) =ᶠ[𝓝[<] xCritical]
      (fun x : ℝ => euler Psi x*(1-x/xCritical)^2) := by
    filter_upwards [self_mem_nhdsWithin,hroot.eventually (eventually_lt_nhds hr)] with x hx hs
    have heps := critical_gap_pos x hx
    have hsq : (Real.sqrt (1-x/xCritical))^2 = 1-x/xCritical := Real.sq_sqrt heps.le
    have hxarg : xCritical*(1-(Real.sqrt (1-x/xCritical))^2)=x := by
      rw [hsq]
      field_simp [critical_x_pos.ne']
      ring
    have he := (hf (Real.sqrt (1-x/xCritical)) ⟨Real.sqrt_pos.mpr heps,hs⟩).2.1
    rw [hxarg,show (Real.sqrt (1-x/xCritical))^4=(1-x/xCritical)^2 by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,hsq]] at he
    exact he.symm
  have hvar : Tendsto (fun x : ℝ => euler Psi x*(1-x/xCritical)^2)
      (𝓝[<] xCritical) (𝓝 (5/4:ℝ)) := by
    have he := hf₁.continuousAt.tendsto.comp hroot
    rw [hf₁0] at he
    exact he.congr' hformula
  have hlim := hvar.div
    (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun x : ℝ => x) (𝓝[<] xCritical) (𝓝 xCritical))
    critical_x_pos.ne'
  apply hlim.congr'
  filter_upwards [(eventually_gt_nhds critical_x_pos).filter_mono nhdsWithin_le_nhds] with x hx
  dsimp only [varianceScale,euler,Pi.div_apply,id_eq]
  field_simp [hx.ne']

lemma varianceScale_global_bounds :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ x ∈ Ioo (0:ℝ) xCritical,
      a ≤ varianceScale x ∧ varianceScale x ≤ B := by
  let L : ℝ := (5/4:ℝ)/xCritical
  have hL : 0 < L := by dsimp [L]; exact div_pos (by norm_num) critical_x_pos
  have hevent : ∀ᶠ x : ℝ in 𝓝[<] xCritical, L/2 < varianceScale x ∧ varianceScale x < 2*L :=
    varianceScale_critical_tendsto.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hevent)
  let η : ℝ := min δ (xCritical/2)
  let b : ℝ := xCritical-η/2
  have hη : 0 < η := lt_min hδ (half_pos critical_x_pos)
  have hb : 0 < b := by have he := min_le_right δ (xCritical/2); dsimp [b,η]; linarith
  have hbc : b < xCritical := by dsimp [b]; linarith
  have hc : ContinuousOn varianceScale (Icc (0:ℝ) b) := by
    intro x hx
    exact (((Psi_analyticAt_interior x ⟨hx.1,hx.2.trans_lt hbc⟩).deriv.continuousAt).mul
      ((continuousAt_const.sub (continuousAt_id.div_const xCritical)).pow 2)).continuousWithinAt
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn (f:=varianceScale) ⟨0,⟨le_rfl,hb.le⟩⟩ hc
  have hapos := varianceScale_pos a ⟨ha.1,ha.2.trans_lt hbc⟩
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let alow : ℝ := min (varianceScale a) (L/2)
  let Bup : ℝ := max (max B (2*L)) 1
  refine ⟨alow,Bup,lt_min hapos (half_pos hL),zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro x hx
  by_cases hxb : x ≤ b
  · have hxi : x ∈ Icc (0:ℝ) b := ⟨hx.1.le,hxb⟩
    exact ⟨(min_le_left _ _).trans (hmin hxi),
      (le_abs_self _).trans ((hB x hxi).trans ((le_max_left _ _).trans (le_max_left _ _)))⟩
  · have hdist : dist x xCritical < δ := by
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hx.2)]
      have he : η ≤ δ := min_le_left _ _
      dsimp [b] at hxb
      linarith
    have hn := hnear hdist hx.2
    exact ⟨(min_le_right _ _).trans hn.1.le,
      hn.2.le.trans ((le_max_right _ _).trans (le_max_left _ _))⟩

end WP.V5.Stage1.NormalizedRadius
