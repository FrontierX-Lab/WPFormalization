import Papers.WP.Proof.Spectral.Huang.Simple.SimpleKernelMeasurability

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External Finset Real

def endpointKernelCoefficient {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {R n:ℕ}(e:AvailableRetainedEndpoint R n)(j:ℕ)(x:ℝ) : ℝ :=
  endpointPrefactor G e x*(if endpointDeficit e ≤ j then ((8*Real.pi^2)^(endpointDeficit e))⁻¹*
    localShiftedCoefficient G n e.val.2.val.1 (endpointDeficit e) (n-e.val.2.val.2) 1
      (fun _=>x) (j-endpointDeficit e) else 0)

lemma actual_endpoint_coefficient_growth (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    {R n:ℕ}(e:AvailableRetainedEndpoint R n)(j:ℕ) :
    ∃M:ℝ,0 ≤ M ∧ ∀x:ℝ,0 ≤ x → |endpointKernelCoefficient G e j x| ≤ M*(1+x)^(2*j)*exp x := by
  by_cases hd:endpointDeficit e ≤ j
  · obtain ⟨B,hB,hpref⟩:=actual_endpoint_prefactor_bound P G
    obtain ⟨c,hc,hlocal⟩:=local_shifted_volume_classical G
    let δ:=endpointDeficit e
    let J:=j-δ
    let L:=J+(e.val.2.val.1:ℕ)+δ+1
    let A:ℝ:=(n+1:ℝ)^(e.val.2.val.2:ℕ)*(B^δ*(δ.factorial:ℝ))
    let Q:ℝ:=(n+1:ℝ)^J*((c*L:ℕ):ℝ)^(c*J)
    let b:ℝ:=((8*Real.pi^2)^δ)⁻¹
    have hB0:0 ≤ B:=by linarith
    have hA:0 ≤ A:=by dsimp [A];positivity
    have hQ:0 ≤ Q:=by dsimp [Q];positivity
    have hb:0 ≤ b:=by dsimp [b];positivity
    refine ⟨A*(b*Q),by positivity,?_⟩
    intro x hx
    obtain ⟨hδ,hR,hp,hdim,hh,ha⟩:=endpoint_local_conditions e
    have hbound:=(hlocal J e.val.2.val.1 δ n (n-e.val.2.val.2) 1 (fun _=>x)
      hδ hp hdim (fun _=>hx)).2 J le_rfl
    have hsum:(∑i:Fin 1,(fun _=>x) i)=x:=by simp
    rw [hsum] at hbound
    have hP:=hpref e x hx
    have hp0:=endpoint_prefactor_nonneg G e x
    have hlen:(1+x)^(2*J) ≤ (1+x)^(2*j):=pow_le_pow_right₀ (by linarith) (by dsimp [J];omega)
    have he:exp (x/2)*exp (x/2)=exp x:=by rw [←exp_add];congr 1;ring
    unfold endpointKernelCoefficient
    rw [ite_eq_left hd,abs_mul,abs_of_nonneg hp0,abs_mul,abs_of_nonneg hb]
    calc
      _ ≤ (A*exp (x/2))*(b*(Q*(1+x)^(2*J)*exp (x/2))):=
        mul_le_mul hP (mul_le_mul_of_nonneg_left hbound hb) (mul_nonneg hb (abs_nonneg _)) (by positivity)
      _ = (A*(b*Q))*(1+x)^(2*J)*(exp (x/2)*exp (x/2)):=by ring
      _ = (A*(b*Q))*(1+x)^(2*J)*exp x:=by rw [he]
      _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by positivity)) (exp_pos _).le
  · refine ⟨0,le_rfl,?_⟩
    intro x hx
    simp only [endpointKernelCoefficient,ite_eq_right hd,mul_zero,abs_zero,zero_mul,le_refl]

/-- Genuine physical growth bound of the actual finite separating coefficients;
only existence of a finite fixed-order constant is needed for signed repetition
integrability. No genus remainder or limit premise is introduced. -/
theorem actual_separating_coefficient_growth (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (n R j:ℕ) : ∃M:ℝ,0 ≤ M ∧ ∀x:ℝ,0 ≤ x →
      |separatingKernelCoefficient G n R j x| ≤ M*(1+x)^(2*j)*exp x := by
  classical
  choose M hM hbound using fun e:AvailableRetainedEndpoint R n=>actual_endpoint_coefficient_growth P G e j
  refine ⟨∑e,M e,sum_nonneg (fun e _=>hM e),?_⟩
  intro x hx
  unfold separatingKernelCoefficient
  calc
    _ ≤ ∑e:AvailableRetainedEndpoint R n,|endpointKernelCoefficient G e j x|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑e:AvailableRetainedEndpoint R n,M e*(1+x)^(2*j)*exp x:=sum_le_sum (fun e _=>hbound e x hx)
    _ = _:=by rw [←sum_mul,←sum_mul]

end WP.V5.Spectral.RetainedProof
