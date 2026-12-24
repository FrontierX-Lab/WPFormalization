import Papers.WP.Proof.Spectral.Huang.SeparatingKernel.SeparatingKernelPrefix

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External RawFollowup Finset Real

lemma endpoint_local_conditions {R n:ℕ}(e:AvailableRetainedEndpoint R n) :
    1 ≤ endpointDeficit e ∧ endpointDeficit e ≤ R ∧
    1 ≤ n-e.val.2.val.2+1 ∧
    n-e.val.2.val.2+1+endpointDeficit e=n+2*(e.val.2.val.1:ℕ) ∧
    (e.val.2.val.1:ℕ) ≤ R+1 ∧ (e.val.2.val.2:ℕ) ≤ endpointDeficit e+1 := by
  have hs:=e.val.2.property.1
  have hd:=e.val.2.property.2
  have hn:=e.property
  unfold endpointDeficit
  omega

/-- Actual one-endpoint shifted-ratio error on a genuinely linear source
threshold; there is no positive-tail or desired kernel bound premise. -/
theorem actual_endpoint_local_error (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P) :
    ∃c C:ℕ,2 ≤ c ∧ 8 ≤ C ∧ ∀(R n g:ℕ)(e:AvailableRetainedEndpoint R n)(x:ℝ),
      0 ≤ x → ((C*(R+1):ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      let δ:=endpointDeficit e
      let J:=R-δ
      let L:=J+(e.val.2.val.1:ℕ)+δ+1
      |endpointGiantBoundaryRatio G g e x-endpointPrefix G e g x| ≤
        (1/(g:ℝ)^(R+1))*(n+1:ℝ)^(J+1)*((c*L:ℕ):ℝ)^(c*(J+1))*
          (1+x)^(2*J+2)*exp (x/2) := by
  obtain ⟨c,hc,hlocal⟩:=local_shifted_volume_classical G
  let C:=max 8 (2*c)
  have hC:8 ≤ C:=le_max_left _ _
  have hcC:c ≤ C:=(by have hh:2*c ≤ C:=le_max_right _ _;omega)
  refine ⟨c,C,hc,hC,?_⟩
  intro R n g e x hx hdom
  let δ:=endpointDeficit e
  let J:=R-δ
  let L:=J+(e.val.2.val.1:ℕ)+δ+1
  obtain ⟨hδ,hd,hp,hdim,hh,ha⟩:=endpoint_local_conditions e
  have hL:L ≤ 2*(R+1):=by dsimp [L,J,δ];omega
  have hbaseNat:c*L ≤ C*(R+1):=by
    have hh:2*c ≤ C:=le_max_right _ _
    nlinarith
  have hbase:((c*L:ℕ):ℝ) ≤ ((C*(R+1):ℕ):ℝ):=by exact_mod_cast hbaseNat
  have hbig:(1:ℝ) ≤ ((C*(R+1):ℕ):ℝ):=by exact_mod_cast (show 1 ≤ C*(R+1) by nlinarith)
  have hpower:((c*L:ℕ):ℝ)^c ≤ ((C*(R+1):ℕ):ℝ)^C:=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase c).trans (pow_le_pow_right₀ hbig hcC)
  have hdom':((c*L:ℕ):ℝ)^c*(n+1:ℝ) ≤ g:=
    (mul_le_mul_of_nonneg_right hpower (by positivity)).trans hdom
  have hmain:=(hlocal J e.val.2.val.1 δ n (n-e.val.2.val.2) 1 (fun _=>x)
    hδ hp hdim (fun _=>hx)).1 g hdom'
  have horder:δ+J+1=R+1:=by dsimp [δ,J];omega
  have hsum:(∑i:Fin 1,(fun _=>x) i)=x:=by simp
  rw [horder,hsum] at hmain
  exact hmain

end WP.V5.Spectral.RetainedProof
