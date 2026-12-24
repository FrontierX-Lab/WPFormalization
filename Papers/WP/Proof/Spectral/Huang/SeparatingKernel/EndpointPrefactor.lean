import Papers.WP.Proof.Spectral.Huang.SeparatingKernel.EndpointLocalError
import Papers.WP.Proof.Spectral.Huang.LocalRecords.FiniteSmallVolumes

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External RawFollowup Finset Real

lemma endpoint_label_bound {R n:ℕ}(e:AvailableRetainedEndpoint R n) :
    (Nat.choose n e.val.2.val.2:ℝ) ≤ (n+1:ℝ)^(e.val.2.val.2:ℕ) := by
  let a:ℕ:=e.val.2.val.2
  have ha:(1:ℝ) ≤ a.factorial:=by exact_mod_cast Nat.factorial_pos a
  have hap:(0:ℝ)<a.factorial:=by exact_mod_cast Nat.factorial_pos a
  rw [choose_cast_eq_descFactorial]
  calc
    _ ≤ (n.descFactorial a:ℝ):=(div_le_iff₀ hap).mpr (le_mul_of_one_le_right (Nat.cast_nonneg _) ha)
    _ ≤ (n:ℝ)^a:=by exact_mod_cast Nat.descFactorial_le_pow n a
    _ ≤ (n+1:ℝ)^a:=pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _

lemma endpoint_prefactor_nonneg {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {R n:ℕ}(e:AvailableRetainedEndpoint R n)(x:ℝ) : 0 ≤ endpointPrefactor G e x := by
  unfold endpointPrefactor endpointSmallBoundaryVolume wpVolume
  positivity

/-- Actual stable small volume and exact label factor; the marked-point power
is kept as a0, rather than replaced separately in each factor. -/
theorem actual_endpoint_prefactor_bound (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P) :
    ∃B:ℝ,1 ≤ B ∧ ∀{R n:ℕ}(e:AvailableRetainedEndpoint R n)(x:ℝ),0 ≤ x →
      endpointPrefactor G e x ≤ (n+1:ℝ)^(e.val.2.val.2:ℕ)*
        (B^(endpointDeficit e)*((endpointDeficit e).factorial:ℝ))*exp (x/2) := by
  obtain ⟨U,hU,hvol⟩:=stable_volume_factorial_upper P G
  let B:ℝ:=U*(4*Real.pi^2)
  have hU0:0 ≤ U:=by linarith
  have hβ:(1:ℝ) ≤ 4*Real.pi^2:=by nlinarith [Real.pi_gt_three]
  have hB:1 ≤ B:=by dsimp [B];nlinarith
  refine ⟨B,hB,?_⟩
  intro R n e x hx
  let h:ℕ:=e.val.2.val.1
  let a:ℕ:=e.val.2.val.2
  let δ:=endpointDeficit e
  let d:=2*h+(a+1)-3
  have hs:=e.val.2.property.1
  have hstable:Stable h (a+1):=by dsimp [h,a];unfold Stable;omega
  have hδ:1 ≤ δ:=(endpoint_deficit_bounds e).1
  have hd:d ≤ δ:=by dsimp [d,δ,endpointDeficit,h,a];omega
  have hv:=hvol h (a+1) hstable
  have hUδ:U ≤ U^δ:=le_self_pow₀ hU (by omega)
  have hfac:(d.factorial:ℝ) ≤ (δ.factorial:ℝ):=by exact_mod_cast Nat.factorial_le hd
  have hz:cuspVolume G h (a+1) ≤ B^δ*(δ.factorial:ℝ):=by
    calc
      _ ≤ U*(4*Real.pi^2)^d*(d.factorial:ℝ):=hv
      _ ≤ U^δ*(4*Real.pi^2)^δ*(δ.factorial:ℝ):=mul_le_mul
        (mul_le_mul hUδ (pow_le_pow_right₀ hβ hd) (by positivity) (by positivity)) hfac (by positivity) (by positivity)
      _ = _:=by dsimp [B];simp only [mul_pow]
  have hL:∀i,0 ≤ Fin.append (fun _ : Fin a=>0) (fun _ : Fin 1=>x) i:=by
    intro i
    refine Fin.addCases (fun j=>by simp) (fun j=>by simpa using hx) i
  have hb:=actual_stable_boundary_upper G h (a+1) hstable (by omega)
    (Fin.append (fun _ : Fin a=>0) (fun _ : Fin 1=>x)) hL
  have hsum:(∑i,Fin.append (fun _ : Fin a=>0) (fun _ : Fin 1=>x) i)=x:=by
    rw [Fin.sum_univ_add]
    simp
  rw [hsum] at hb
  have hsmall:endpointSmallBoundaryVolume G e x ≤ B^δ*(δ.factorial:ℝ)*exp (x/2):=
    hb.trans (mul_le_mul_of_nonneg_right hz (exp_pos _).le)
  have hl:=endpoint_label_bound e
  unfold endpointPrefactor
  calc
    _ ≤ (n+1:ℝ)^a*(B^δ*(δ.factorial:ℝ)*exp (x/2)):=
      mul_le_mul hl hsmall (by unfold endpointSmallBoundaryVolume wpVolume;positivity) (by positivity)
    _ = _:=by ring

end WP.V5.Spectral.RetainedProof
