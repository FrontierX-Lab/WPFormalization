import Papers.WP.Proof.HigherOrder.V5AllocatedLinearENNRealBound

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma allocated_linear_ennreal_path (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      let ns := rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M
      ∀ j k q : ℕ, ∀ role : LinearAllocation, 1 ≤ j → scalarOrder role+k+q = j-1 →
      ∀ a ∈ Ioc (0:ℝ) (σ1-σ0), ∀ d : List ℕ, 1 ≤ d.length →
      ∀ v dir n, IsDegreePath v dir n d → ∀ z ∈ kernelReferenceDomain,
      ENNReal.ofReal (allocatedPathNorm P z v dir n k q role) ≤
        ENNReal.ofReal (C*((d.sum:ℝ)+d.length+1)*Real.exp ((σ0+a*(k:ℝ)/j)*d.sum)*
          Real.exp (a/(M:ℝ))*(a/(M:ℝ))^q/(q.factorial:ℝ)*pathWeight M d.length j a^(j-1))*
          ns k .profile*scalarSupProduct ns role := by
  obtain ⟨C,hC,hpoint⟩ := allocated_linear_real_pointwise P σ0 σ1 hσ0 hσ01 hσρ
  have hden : 0 < Real.exp σ0-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hσ0)
  refine ⟨2*C/(Real.exp σ0-1),by positivity,?_⟩
  intro M hM
  dsimp only
  intro j k q role hj horder a ha d hd v dir n hv z hz
  let ns := fun i row => (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M i row).toReal
  let Z := pathWeight M d.length j a
  let τ := σ0+a*(k:ℝ)/j
  let R := Real.exp (a/(M:ℝ))*(a/(M:ℝ))^q/(q.factorial:ℝ)*ns k .profile*realScalarSupProduct ns role
  have hap : 0 < a := ha.1
  have hZ : 0 ≤ Z := by dsimp [Z,pathWeight];positivity
  have hRscalar : 0 ≤ realScalarSupProduct ns role := realScalarSupProduct_nonneg ns
    (fun _ _ => ENNReal.toReal_nonneg) role
  have hR : 0 ≤ R := by dsimp [R,ns];positivity
  have hτ : σ0 ≤ τ := by
    dsimp [τ]
    have he : 0 ≤ a*(k:ℝ)/j := by positivity
    linarith
  have hpoint' : ∀ s < n, ‖allocatedLinearTerm P z (v s) (dir s) k q role‖ ≤
      C*(2*((v s).sum:ℝ)+(v s).length+1)*Z^(j-1)*Real.exp (τ*(v s).sum)*R := by
    intro s hs
    obtain ⟨hlen,hdir,_hraise⟩ := hv.2.2 s hs
    have hb := hpoint M hM j k q role hj horder a ha (v s) (by omega) (dir s) hdir z hz
    have hp : Z^k*Z^(scalarOrder role)*Z^q = Z^(j-1) := by
      rw [←pow_add,←pow_add]
      congr 1
      omega
    rw [hlen] at hb
    change ‖allocatedLinearTerm P z (v s) (dir s) k q role‖ ≤
      C*(2*((v s).sum:ℝ)+d.length+1)*Z^k*Real.exp (a/(M:ℝ))*Z^(scalarOrder role)*
        ((a/(M:ℝ))^q*Z^q/(q.factorial:ℝ))*Real.exp (τ*(v s).sum)*
        ns k .profile*realScalarSupProduct ns role at hb
    calc
      _ ≤ C*(2*((v s).sum:ℝ)+d.length+1)*Z^k*Real.exp (a/(M:ℝ))*Z^(scalarOrder role)*
        ((a/(M:ℝ))^q*Z^q/(q.factorial:ℝ))*Real.exp (τ*(v s).sum)*
        ns k .profile*realScalarSupProduct ns role := hb
      _ = C*(2*((v s).sum:ℝ)+(v s).length+1)*(Z^k*Z^(scalarOrder role)*Z^q)*Real.exp (τ*(v s).sum)*R := by
        rw [hlen]
        dsimp [R]
        ring
      _ = _ := by rw [hp]
  have hb := allocated_arbitrary_path_norm_bound P z role k q (j-1) C Z R σ0 τ hC.le hZ hR hσ0 hτ
    d v dir n hv hpoint'
  have he : allocatedPathNorm P z v dir n k q role ≤
      ((2*C/(Real.exp σ0-1))*((d.sum:ℝ)+d.length+1)*Real.exp (τ*d.sum)*
        Real.exp (a/(M:ℝ))*(a/(M:ℝ))^q/(q.factorial:ℝ)*Z^(j-1))*
        ns k .profile*realScalarSupProduct ns role := by
    exact hb.trans_eq (by dsimp [R];ring)
  have henne := ENNReal.ofReal_le_ofReal he
  rw [ofReal_raw_path_norm_product P σ0 σ1 hσ0 hσ01 hσρ M hM k role _ (by positivity)] at henne
  exact henne

end WP.HigherOrder.V5
