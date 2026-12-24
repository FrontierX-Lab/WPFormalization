import Papers.WP.Proof.Analysis.Painleve.CCH.NativeParameterBounds

/-! The normal solution is the actual inverse coordinate transform of each original h. -/
noncomputable section
namespace WP.Analysis.PainleveNativeParameter
open Set Filter
open scoped Topology
open WP.External.PainleveAnalytic

def nativeNormalLift (h : ℂ → ℂ) (z : ℂ) : Fin 2 → ℂ :=
  (piNormalInverse z⁻¹).mulVec ![h z, deriv h z]

lemma nativeNormalLift_project (h : ℂ → ℂ) (z : ℂ)
    (hd : (16 : ℂ) + (z⁻¹)^2 ≠ 0) :
    (piNormalMatrix z⁻¹).mulVec (nativeNormalLift h z) = ![h z, deriv h z] := by
  have hi := piNormalInverse_mul z⁻¹ hd
  have hi' : piNormalMatrix z⁻¹ * piNormalInverse z⁻¹ = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (Fin 2) (Fin 2) ℂ rfl).mp hi
  simp only [nativeNormalLift, Matrix.mulVec_mulVec, hi', Matrix.one_mulVec]

lemma nativeNormalLift_analyticAt (h : ℂ → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hd : (16 : ℂ) + (z⁻¹)^2 ≠ 0) (hh : AnalyticAt ℂ h z) :
    AnalyticAt ℂ (nativeNormalLift h) z := by
  have hh' := hh.deriv
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i <;>
    simp [nativeNormalLift, piNormalInverse, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  all_goals fun_prop (disch := first | exact hz | exact pow_ne_zero _ hz |
    simpa only [inv_pow] using hd)

/-- Exact normal form from the actual scalar ODE at a point. No normal-system premise is added. -/
theorem nativeNormalLift_hasDerivAt (h : ℂ → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hd : (16 : ℂ) + (z⁻¹)^2 ≠ 0) (hh : AnalyticAt ℂ h z)
    (he : deriv (deriv h) z + deriv h z / z - h z - (h z)^2 / 2 -
      (392 / 625 : ℂ) / z^4 = 0) :
    HasDerivAt (nativeNormalLift h) (piNormalRHS z⁻¹ (nativeNormalLift h z)) z := by
  have ha := nativeNormalLift_analyticAt h z hz hd hh
  have hy := ha.differentiableAt.hasDerivAt
  have hj : HasDerivAt (fun w => ![h w, deriv h w])
      (piNativeRHS z⁻¹ ![h z, deriv h z]) z := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [piNativeRHS] using hh.differentiableAt.hasDerivAt
    · have he' : deriv (deriv h) z =
          h z - z⁻¹ * deriv h z + (392 / 625 : ℂ) * (z⁻¹)^4 + (h z)^2 / 2 := by
        simp only [div_eq_mul_inv, inv_pow] at he ⊢
        linear_combination he
      simpa [piNativeRHS, he'] using hh.deriv.differentiableAt.hasDerivAt
  have hc : ContinuousAt (fun w : ℂ => (16 : ℂ) + (w⁻¹)^2) z := by
    fun_prop (disch := exact hz)
  have hevent : (fun w => ![h w, deriv h w]) =ᶠ[𝓝 z]
      (fun w => (piNormalMatrix w⁻¹).mulVec (nativeNormalLift h w)) := by
    filter_upwards [hc.eventually_ne hd] with w hw
    exact (nativeNormalLift_project h w hw).symm
  have hj' := hj.congr_of_eventuallyEq hevent.symm
  rw [← nativeNormalLift_project h z hd] at hj'
  have heq := (piNormal_ode_iff_native (nativeNormalLift h)
    (deriv (nativeNormalLift h) z) z hz hd hy).mpr hj'
  exact heq ▸ hy

/-- NativeSmall itself supplies every mathematical hypothesis of the actual ray normal form. -/
theorem nativeSmall_selected_normal_form (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ∃ R : ℝ, 1 < R ∧ ∀ t : ℝ, R < t →
      AnalyticAt ℂ (nativeNormalLift h) (ray (selectedAngle s) t) ∧
      (piNormalMatrix (ray (selectedAngle s) t)⁻¹).mulVec
        (nativeNormalLift h (ray (selectedAngle s) t)) =
        ![h (ray (selectedAngle s) t), deriv h (ray (selectedAngle s) t)] ∧
      HasDerivAt (nativeNormalLift h)
        (piNormalRHS (ray (selectedAngle s) t)⁻¹
          (nativeNormalLift h (ray (selectedAngle s) t))) (ray (selectedAngle s) t) := by
  obtain ⟨R, hR, hr⟩ := nativeSmall_selected_ray_data s h hn
  refine ⟨R, hR, ?_⟩
  intro t ht
  obtain ⟨hz, hh, he⟩ := hr t ht
  let z := ray (selectedAngle s) t
  have hz0 : z ≠ 0 := by
    intro hzero
    have hzn := hz
    change 1 < ‖z‖ at hzn
    norm_num [hzero] at hzn
  have hq : ‖z⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hz.le
  have hd : (16 : ℂ) + (z⁻¹)^2 ≠ 0 := by
    intro hzero
    have hb := piNormal_denominator_norm_lower z⁻¹ hq
    rw [hzero] at hb
    norm_num at hb
  exact ⟨nativeNormalLift_analyticAt h z hz0 hd hh, nativeNormalLift_project h z hd,
    nativeNormalLift_hasDerivAt h z hz0 hd hh he⟩

end WP.Analysis.PainleveNativeParameter
