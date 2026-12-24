import Papers.WP.Proof.Analysis.V5SourcePhasePrecoordinate
import Papers.WP.Proof.Analysis.V5SourcePhaseInverse
import Papers.WP.Proof.Analysis.PoissonPhaseInverse
import Papers.WP.Proof.Statements.PhaseChangeDefinitions

noncomputable section
namespace WP.Analysis.V5
open Filter
open scoped Topology

lemma exists_source_phase_germ (S : ℂ → ℂ) (hS : AnalyticAt ℂ S 0)
    (hspos : 0 < (deriv S 0).re) :
    ∃ x Q : ℂ → ℂ, ∃ η Y q : ℂ × ℂ → ℂ,
      AnalyticAt ℂ x 0 ∧ AnalyticAt ℂ Q 0 ∧ AnalyticAt ℂ η 0 ∧
      AnalyticAt ℂ Y 0 ∧ AnalyticAt ℂ q 0 ∧
      x 0 = 0 ∧ deriv x 0 = (deriv S 0)⁻¹ ∧ Q 0 = deriv S 0 ∧
      η 0 = iteratedDeriv 2 S 0/2 ∧ Y 0 = 0 ∧
      (∀ᶠ ν : ℂ in 𝓝 0,
        x ν*deriv S (x ν) = ν ∧ Q ν = deriv S (x ν) ∧
        (ν ≠ 0 → Q ν = ν/x ν) ∧ Y (ν,0) = 0 ∧ Y (ν,ν) = x ν) ∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 0,
        Summable (sourceEtaTail x Q v (η v)) ∧ sourceEtaEquation S x Q v (η v) = 0) ∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 0, sourceForwardPhase x Q η (Y v,v.1) = v.2) ∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 0, Y (v.2,sourceForwardPhase x Q η v) = v.1) ∧
      (∀ᶠ z : ℂ in 𝓝 0, sourceForwardPhase x Q η (z,0) = S z-S 0) ∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 0,
        q v ≠ 0 ∧ Y v = v.2*q v ∧
        q v = (if v.2 = 0 then deriv (fun u : ℂ => Y (v.1,u)) 0 else Y v/v.2) ∧
        S (Y v)-v.2-v.1*Complex.log (q v) =
          S (x v.1)-v.1+v.1*Complex.log (Q v.1)) := by
  obtain ⟨x,Q,η,C,hx,hQ,hη,hC,hx0,hxd,hQ0,hη0,hC0,hCf,hsad,hηSource,hphase⟩ :=
    exists_source_phase_precoordinate S hS hspos
  have hCne : C 0 ≠ 0 := by rw [hC0]; intro he; rw [he,Complex.zero_re] at hspos; exact (lt_irrefl _ hspos)
  obtain ⟨Y,hY,hY0,hInv,haxes,hback⟩ := exists_source_phase_inverse C x hC hCne hx hx0
    (by filter_upwards [hsad] with ν hν; exact hν.2.2.2)
  obtain ⟨q,hq,hunit,hqaxis⟩ := analytic_inverse_coordinate_unit C Y hC hY hY0
    (by filter_upwards [haxes] with ν hν; exact hν.1) hInv
  have hfwd (v : ℂ × ℂ) : sourceForwardPhase x Q η v = v.1*C v := by
    rw [hCf v]
    rfl
  have hMt : Tendsto (fun v : ℂ × ℂ => (Y v,v.1)) (𝓝 0) (𝓝 (0:ℂ × ℂ)) := by
    convert (hY.continuousAt.prodMk continuous_fst.continuousAt).tendsto using 1
    simp [hY0,Prod.mk_zero_zero]
  have hfst : Tendsto (fun v : ℂ × ℂ => v.1) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt.tendsto
  refine ⟨x,Q,η,Y,q,hx,hQ,hη,hY,hq,hx0,hxd,hQ0,hη0,hY0,?_,hηSource,?_,?_,?_,?_⟩
  · filter_upwards [hsad,haxes] with ν hs ha
    exact ⟨hs.1,hs.2.1,hs.2.2.1,ha.1,ha.2⟩
  · filter_upwards [hInv] with v hv
    rw [hfwd]
    exact hv
  · simpa only [hfwd] using hback
  · have ht : Tendsto (fun z : ℂ => (z,(0:ℂ))) (𝓝 0) (𝓝 (0:ℂ × ℂ)) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto
    filter_upwards [ht.eventually hphase] with z hz
    rw [hfwd]
    have he := hz.2
    simp only [hx0,zero_mul,sub_zero,add_zero] at he
    linear_combination -he
  · filter_upwards [hunit,hInv,hMt.eventually hphase,hfst.eventually hqaxis] with v hu hi hp ha
    have hqne : q v ≠ 0 := by intro he; rw [he,zero_mul] at hu; exact zero_ne_one hu.2
    have hqi : q v = (C (Y v,v.1))⁻¹ := by
      apply mul_right_cancel₀ hp.1
      rw [hu.2,inv_mul_cancel₀ hp.1]
    refine ⟨hqne,hu.1,?_,?_⟩
    · by_cases hz : v.2 = 0
      · rw [ite_eq_left hz]
        have hv : v = (v.1,0) := Prod.ext rfl hz
        exact (congrArg q hv).trans ha
      · rw [ite_eq_right hz,hu.1]
        simpa only [mul_comm] using (mul_div_cancel_right₀ (q v) hz).symm
    · simpa only [hi,←hqi] using hp.2

end WP.Analysis.V5
