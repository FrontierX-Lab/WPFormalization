import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactFormSpectralIsolation
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Ring.Units

/-! A spectral projection removes the single possible pole of the bounded
form resolvent, with the complementary inverse analytic at the same point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Filter Set
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]

local notation "𝒜" => D →L[ℂ] D

private theorem inverse_eq_of_two_sided {A R : 𝒜} (hl : A*R=1) (hr : R*A=1) :
    Ring.inverse A = R := by
  have hUnit : IsUnit A := ⟨⟨A,R,hl,hr⟩,rfl⟩
  calc
    _ = Ring.inverse A * (A*R) := by rw [hl,mul_one]
    _ = R := by rw [←mul_assoc,Ring.inverse_mul_cancel A hUnit,one_mul]

/-- The bounded form resolvent has a meromorphic continuation near a
spectral value once its complementary projection makes the shift invertible. -/
theorem compact_form_resolvent_meromorphicAt_of_projection
    (B P : 𝒜) (e : ℂ) (he : e≠0)
    (hP : P*P=P) (hBP : B*P=e • P) (hPB : P*B=e • P)
    (hUnit : IsUnit ((1 : 𝒜)-e⁻¹ • B+P)) :
    MeromorphicAt (fun t : ℂ => Ring.inverse ((1 : 𝒜)-t • B)) e⁻¹ := by
  let T (t : ℂ) : 𝒜 := 1-t • B
  let U (t : ℂ) : 𝒜 := T t+P
  let r (t : ℂ) := 1-t*e
  let M (t : ℂ) : 𝒜 := Ring.inverse (U t)*(1-P)+(r t)⁻¹ • P
  have hU : AnalyticAt ℂ U e⁻¹ :=
    (analyticAt_const.sub (analyticAt_id.smul analyticAt_const)).add analyticAt_const
  have hR : AnalyticAt ℂ r e⁻¹ := analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
  have hInv : AnalyticAt ℂ (fun t => Ring.inverse (U t)) e⁻¹ :=
    ((analyticOnNhd_inverse (𝕜 := ℂ)) (U e⁻¹) hUnit).comp (f := U) hU
  have hM : MeromorphicAt M e⁻¹ :=
    (hInv.mul analyticAt_const).meromorphicAt.add (hR.meromorphicAt.inv.smul (MeromorphicAt.const _ _))
  apply hM.congr
  have hNear : ∀ᶠ t in 𝓝[≠] e⁻¹, IsUnit (U t) :=
    (hU.continuousAt.tendsto.eventually (Units.isOpen.mem_nhds hUnit)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hNear,self_mem_nhdsWithin] with t ht htNe
  have hn : t≠e⁻¹ := htNe
  have hr : r t≠0 := by
    intro h
    have h' : t*e=1 := (sub_eq_zero.mp h).symm
    exact hn ((eq_div_iff he).mpr h' |>.trans (one_div _))
  have hTU : T t=U t-P := by simp [U]
  have hTP : T t*P=r t • P := by
    change ((1:𝒜)-t • B)*P=(1-t*e) • P
    rw [sub_mul,one_mul,smul_mul_assoc,hBP,smul_smul,sub_smul,one_smul]
  have hPT : P*T t=r t • P := by
    change P*((1:𝒜)-t • B)=(1-t*e) • P
    rw [mul_sub,mul_one,mul_smul_comm,hPB,smul_smul,sub_smul,one_smul]
  have hPU : Commute P (U t) := by
    change P*(T t+P)=(T t+P)*P
    rw [mul_add,add_mul,hPT,hTP]
  have hPI : Commute P (Ring.inverse (U t)) := by
    obtain ⟨u,hu⟩ := ht
    rw [←hu,Ring.inverse_unit]
    have hComm : Commute P (u : 𝒜) := hu.symm ▸ hPU
    exact hComm.units_inv_right
  have hZ : P*(1-P)=0 := by rw [mul_sub,mul_one,hP,sub_self]
  have hZ' : (1-P)*P=0 := by rw [sub_mul,one_mul,hP,sub_self]
  have hI : (1-P)*Ring.inverse (U t) = Ring.inverse (U t)*(1-P) := by
    rw [sub_mul,mul_sub,one_mul,mul_one,hPI.eq]
  have hL : T t*(Ring.inverse (U t)*(1-P)) = 1-P := by
    rw [←mul_assoc,hTU,sub_mul,Ring.mul_inverse_cancel _ ht,sub_mul,one_mul,
      hPI.eq,mul_assoc,hZ,mul_zero,sub_zero]
  have hR' : (Ring.inverse (U t)*(1-P))*T t = 1-P := by
    rw [←hI,mul_assoc,hTU,mul_sub,Ring.inverse_mul_cancel _ ht,mul_sub,mul_one,
      ←mul_assoc,hI,mul_assoc,hZ',mul_zero,sub_zero]
  have hPoleL : T t*((r t)⁻¹ • P)=P := by
    rw [mul_smul_comm,hTP,smul_smul,inv_mul_cancel₀ hr,one_smul]
  have hPoleR : ((r t)⁻¹ • P)*T t=P := by
    rw [smul_mul_assoc,hPT,smul_smul,inv_mul_cancel₀ hr,one_smul]
  have hL' : T t*M t=1 := by
    change T t*(Ring.inverse (U t)*(1-P)+(r t)⁻¹ • P)=1
    rw [mul_add,hL,hPoleL,sub_add_cancel]
  have hR'' : M t*T t=1 := by
    change (Ring.inverse (U t)*(1-P)+(r t)⁻¹ • P)*T t=1
    rw [add_mul,hR',hPoleR,sub_add_cancel]
  exact (inverse_eq_of_two_sided hL' hR'').symm

#print axioms compact_form_resolvent_meromorphicAt_of_projection

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
