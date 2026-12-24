import Papers.WP.Proof.Spectral.Huang.SeparatingKernel.EndpointPrefactor

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External RawFollowup Finset Real

def endpointCost (B:ℝ)(c:ℕ){R n:ℕ}(e:AvailableRetainedEndpoint R n) : ℝ :=
  let δ:=endpointDeficit e
  let J:=R-δ
  let L:=J+(e.val.2.val.1:ℕ)+δ+1
  B^δ*(δ.factorial:ℝ)*((c*L:ℕ):ℝ)^(c*(J+1))

/-- Genuine same-G one-endpoint weighted error, with the exact marked-cusp
power and one boundary exponential. -/
theorem actual_endpoint_error_sharp (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P) :
    ∃B:ℝ,∃c C:ℕ,1 ≤ B ∧ 2 ≤ c ∧ 8 ≤ C ∧
      ∀(R n g:ℕ)(e:AvailableRetainedEndpoint R n)(x:ℝ),0 ≤ x →
      ((C*(R+1):ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      |endpointPrefactor G e x*(endpointGiantBoundaryRatio G g e x-endpointPrefix G e g x)| ≤
        (n+1:ℝ)^((e.val.2.val.2:ℕ)+(R-endpointDeficit e)+1)/(g:ℝ)^(R+1)*endpointCost B c e*(1+x)^(2*R+2)*exp x := by
  obtain ⟨B,hB,hpref⟩:=actual_endpoint_prefactor_bound P G
  obtain ⟨c,C,hc,hC,hlocal⟩:=actual_endpoint_local_error P G
  refine ⟨B,c,C,hB,hc,hC,?_⟩
  intro R n g e x hx hdom
  let δ:=endpointDeficit e
  let J:=R-δ
  let L:=J+(e.val.2.val.1:ℕ)+δ+1
  have hδ:1 ≤ δ:=(endpoint_deficit_bounds e).1
  have hd:δ ≤ R:=(endpoint_deficit_bounds e).2
  have ha:(e.val.2.val.2:ℕ) ≤ δ+1:=(endpoint_local_conditions e).2.2.2.2.2
  have hB0:0 ≤ B:=by linarith
  have hcost:0 ≤ endpointCost B c e:=by unfold endpointCost;positivity
  have hP:=hpref e x hx
  have hE:=hlocal R n g e x hx hdom
  have hpre0:=endpoint_prefactor_nonneg G e x
  have hstep:=mul_le_mul hP hE (abs_nonneg _) (by positivity :
    (0:ℝ) ≤ (n+1:ℝ)^(e.val.2.val.2:ℕ)*(B^δ*(δ.factorial:ℝ))*exp (x/2))
  have hcup : (n+1:ℝ)^(e.val.2.val.2:ℕ)*(n+1:ℝ)^(J+1) =
      (n+1:ℝ)^((e.val.2.val.2:ℕ)+(R-endpointDeficit e)+1) := by
    rw [←pow_add,add_assoc]
  have hlength:(1+x)^(2*J+2) ≤ (1+x)^(2*R+2):=
    pow_le_pow_right₀ (by linarith) (by dsimp [J];omega)
  have hexp:exp (x/2)*exp (x/2)=exp x:=by rw [←exp_add];congr 1;ring
  rw [abs_mul,abs_of_nonneg hpre0]
  calc
    _ ≤ ((n+1:ℝ)^(e.val.2.val.2:ℕ)*(B^δ*(δ.factorial:ℝ))*exp (x/2))*
      ((1/(g:ℝ)^(R+1))*(n+1:ℝ)^(J+1)*((c*L:ℕ):ℝ)^(c*(J+1))*(1+x)^(2*J+2)*exp (x/2)):=hstep
    _ = ((n+1:ℝ)^(e.val.2.val.2:ℕ)*(n+1:ℝ)^(J+1))/(g:ℝ)^(R+1)*endpointCost B c e*
        (1+x)^(2*J+2)*(exp (x/2)*exp (x/2)):=by unfold endpointCost;dsimp [δ,J,L];ring
    _ = ((n+1:ℝ)^(e.val.2.val.2:ℕ)*(n+1:ℝ)^(J+1))/(g:ℝ)^(R+1)*endpointCost B c e*
        (1+x)^(2*J+2)*exp x:=by rw [hexp]
    _ ≤ _:=mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcup.le (by positivity)) hcost)
        hlength (by positivity) (by positivity)) (exp_pos _).le

/-- The coarse cusp exponent used when summing over all endpoints. -/
theorem actual_endpoint_error (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P) :
    ∃B:ℝ,∃c C:ℕ,1 ≤ B ∧ 2 ≤ c ∧ 8 ≤ C ∧
      ∀(R n g:ℕ)(e:AvailableRetainedEndpoint R n)(x:ℝ),0 ≤ x →
      ((C*(R+1):ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      |endpointPrefactor G e x*(endpointGiantBoundaryRatio G g e x-endpointPrefix G e g x)| ≤
        (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*endpointCost B c e*(1+x)^(2*R+2)*exp x := by
  obtain ⟨B,c,C,hB,hc,hC,h⟩ := actual_endpoint_error_sharp P G
  refine ⟨B,c,C,hB,hc,hC,?_⟩
  intro R n g e x hx hdom
  have hA : (e.val.2.val.2:ℕ)+(R-endpointDeficit e)+1 ≤ R+2 := by
    obtain ⟨_,hd,_,_,_,ha⟩ := endpoint_local_conditions e
    omega
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hcost : 0 ≤ endpointCost B c e := by unfold endpointCost; positivity
  exact (h R n g e x hx hdom).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hA) (by positivity))
        hcost) (by positivity)) (by positivity))

end WP.V5.Spectral.RetainedProof
